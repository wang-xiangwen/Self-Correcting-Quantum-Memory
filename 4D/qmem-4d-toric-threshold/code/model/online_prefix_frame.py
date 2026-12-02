"""Cold online minimum, canonical prefix and conditional homology.

Every native phase shares the same work ledger. Homology queries use fresh
models; their constraints never enter the live canonical prefix model. This
module accepts no saved minimum, prefix, source seed or proof bank input.
"""
from __future__ import annotations

from copy import deepcopy
from time import perf_counter
from uuid import uuid4

import numpy as np

from frame import _Budget, _ResourceStop
from geometry import SECTORS, binary_vector
from mip_frame import SCIPR1B
from parity_basis import validate_parity_policy
from channel_frame import _solve_shared_native, _unique_gf2_suffix
from coset_frame import PINNED_SCIP_VERSION, _native_area_matches, _linear_h
from coset_algebra import (geometry_binding, original_group_domains, feasible_fill,
                           verify_witness, quotient_receipt)
from certificate_cache import VerifiedCertificateCache, certificate_key
from online_prefix_proof import (BACKEND, CONTRACT, STATUS, KIND, OnlinePrefixResult,
    validate_online_options, verify_online_result, pack_online_result,
    minimum_recipe, minimum_commit_complete, class_recipe, suffix_rank_receipt)

_NO_LEX_POLICY=object()
_NO_PARITY_POLICY=object()


class _OnlineSCIP(SCIPR1B):
    lex_block_bits = 8

    def __init__(self, owner):
        self.owner = owner
        super().__init__(owner.geometry, max_nodes=owner.max_nodes, max_weight=owner.max_weight,
            cache_entries=0, max_time_seconds=owner.max_time_seconds,
            max_solve_calls=owner.max_solve_calls, random_seed=owner.random_seed,
            native_diagnostics=owner.native_diagnostics,parity_policy=owner.parity_policy)
        if self.solver_version != PINNED_SCIP_VERSION:
            raise RuntimeError('online prefix requires pinned SCIP')

    def _solve_mip(self, solver, record, budget, verify=None):
        owner = self.owner; phase = record.get('phase')
        kind = {'minimum': 'minimum', 'lex_binary_block': 'lex',
                'exclude_other_homology_at_canonical_prefix': 'class'}.get(phase)
        if kind is None: raise RuntimeError('undeclared online native phase')
        budget.check_deadline(); remaining = owner._deadline-perf_counter()
        seconds = min(remaining, owner.query_time_seconds if kind == 'class' else remaining)
        if kind=='lex' and owner.lex_policy is not None:
            level=record['policy_level'];width=record['requested_width']
            if (type(level) is not int or not 0<=level<len(owner.lex_policy['widths']) or
                    width!=owner.lex_policy['widths'][level] or record['coefficient_bits']!=width):
                raise RuntimeError('adaptive native lex width/level differs from declared policy')
            slice_seconds=owner.lex_policy['slice_seconds'][level]
            if record['policy_slice_seconds']!=slice_seconds:
                raise RuntimeError('adaptive native lex slice differs from declared policy')
            seconds=min(remaining,slice_seconds)
        if seconds <= 0: raise _ResourceStop('max_time_seconds')
        used_native = owner._metrics['mip_nodes_this_call']
        allocation = owner.max_nodes-budget.nodes-used_native
        if allocation <= 0: raise _ResourceStop('max_nodes_shared_python_and_native')
        if owner._metrics['solves_this_call'] >= owner.max_solve_calls:
            raise _ResourceStop('max_solve_calls')
        entry = {'kind': kind, 'group_index': owner._active_group_index,
            'allocated_time_seconds': seconds, 'remaining_whole_seconds': remaining,
            'python_nodes_before_native': budget.nodes, 'native_nodes_before': used_native,
            'solves_before': owner._metrics['solves_this_call'], 'allocated_nodes': allocation,
            'native': record}
        if kind=='lex' and owner.lex_policy is not None:
            entry.update(policy_level=level,requested_width=width,policy_slice_seconds=slice_seconds)
        owner._meta['call_log'].append(entry)
        if owner.native_diagnostics:
            record['native_diagnostic_context']={'group_index':owner._active_group_index,
                'call_index':len(owner._meta['call_log'])-1}
        old_deadline = self._deadline
        self._deadline = min(owner._deadline, perf_counter()+seconds)
        try:
            return _solve_shared_native(self, solver, record, budget, verify)
        finally:
            self._deadline = old_deadline

    def _minimum(self, edge_ids, candidates, budget, group_info):
        started=perf_counter()
        try:
            return super()._minimum(edge_ids, candidates, budget, group_info)
        finally:
            # The inherited method records these only after its exact integer
            # witness and both native minimum bounds have all been checked.
            try:
                if (group_info.get('objective_witness_parity_verified') is True and
                        type(group_info.get('minimum_face_count')) is int):
                    self.owner._commit_minimum(group_info)
            finally:
                self.owner._capture_minimum_diagnostics(group_info,'MINIMUM_ATTEMPT_FINISHED',
                    elapsed=perf_counter()-started)

    def _minimum_model_ready(self,group_info,budget):
        self.owner._capture_minimum_diagnostics(group_info,'MODEL_READY_BEFORE_NATIVE')
        budget.check_deadline()

    def _lex_minimum(self, solver, variables, objective, total, bits, minimum,
                     target, candidates, budget, group_info):
        if self.owner.lex_policy is not None:
            return self._adaptive_lex_minimum(solver,variables,objective,total,bits,minimum,
                target,candidates,budget,group_info)
        owner = self.owner; owner._commit_minimum(group_info)
        solver.SetHint([], []); solver.Add(total == minimum)
        prefix = []; selected = []
        while True:
            budget.check_deadline()
            if len(selected) == minimum:
                owner._complete('CANONICAL_ZERO_SUFFIX', {'prefix_length': len(prefix),
                    'fixed_zero_suffix': len(candidates)-len(prefix)})
                return tuple(selected)
            if len(candidates)-len(prefix) <= 128:
                exact = _unique_gf2_suffix(self.geometry, tuple(sorted(target)), tuple(candidates),
                                           tuple(prefix), minimum, budget)
                if exact is not None:
                    owner._complete('UNIQUE_GF2_SUFFIX', exact[1])
                    return exact[0]
            if len(prefix) in owner.milestones:
                rank = suffix_rank_receipt(self.geometry, candidates, prefix, budget)
                if rank['residual_homology_rank'] == 0:
                    owner._complete('EXACT_PREFIX_KERNEL', rank)
                    return tuple(f for f, bit in zip(candidates, bits) if bit)
                reference = tuple(f for f, bit in zip(candidates, bits) if bit)
                if owner._class_query(self, minimum, prefix, reference, budget):
                    return reference
            start = len(prefix)
            if start >= len(candidates): raise RuntimeError('online fixed-area prefix did not complete')
            budget.spend(); end = min(start+8, len(candidates)); before = list(prefix)
            coefficients = [1 << (end-start-1-i) for i in range(end-start)]
            objective.Clear(); objective.SetMaximization()
            for variable, coefficient in zip(variables[start:end], coefficients):
                objective.SetCoefficient(variable, coefficient)
            record = {'phase': 'lex_binary_block', 'candidate_positions': [start, end],
                      'coefficient_bits': end-start}
            group_info['lex_checks'].append(record)
            def witness():
                found, area = self._witness_mip(variables, candidates, target, minimum, dict(enumerate(before)))
                score = sum(c*bit for c, bit in zip(coefficients, found[start:end]))
                if not _native_area_matches(objective.Value(), score):
                    raise RuntimeError('online lex objective differs from its exact integer witness')
                return {'face_count': area, 'selected_native_faces': [int(f) for f, bit in zip(candidates, found) if bit],
                    'exact_boundary_verified': True, 'exact_prefix_verified': True,
                    'objective_value_verified': True}
            status = self._solve_mip(solver, record, budget, witness)
            if status != self._mip.Solver.OPTIMAL: raise _ResourceStop('scip_lex_not_decided')
            bits, _ = self._witness_mip(variables, candidates, target, minimum, dict(enumerate(before)))
            score = sum(c*bit for c, bit in zip(coefficients, bits[start:end]))
            if not _native_area_matches(objective.Value(), score) or not _native_area_matches(objective.BestBound(), score):
                raise RuntimeError('online OPTIMAL lex block differs from exact score/bound')
            decisions = bits[start:end]
            record.update(objective_witness=score, decisions=list(decisions))
            for i, bit in enumerate(decisions, start):
                budget.spend(); solver.Add(variables[i] == bit)
                prefix.append(bit)
                if bit: selected.append(candidates[i])
            owner._active_record['prefix_decisions'] = list(prefix)
            event = {'kind': 'lex', 'call_index': len(owner._meta['call_log'])-1,
                'start': start, 'end': end, 'decisions': list(decisions), 'objective_witness': score,
                'prefix_before': before, 'witness': [int(f) for f, bit in zip(candidates, bits) if bit]}
            owner._active_record['progress_events'].append(event)
            owner._emit_progress(event)

    def _adaptive_lex_minimum(self,solver,variables,objective,total,bits,minimum,
                              target,candidates,budget,group_info):
        owner=self.owner;owner._commit_minimum(group_info)
        solver.SetHint([],[]);solver.Add(total==minimum)
        prefix=[];selected=[];level=0;checked_milestones=set();checked_suffixes=set()
        widths=owner.lex_policy['widths'];slices=owner.lex_policy['slice_seconds']
        while True:
            budget.check_deadline()
            if len(selected)==minimum:
                owner._complete('CANONICAL_ZERO_SUFFIX',{'prefix_length':len(prefix),
                    'fixed_zero_suffix':len(candidates)-len(prefix)})
                return tuple(selected)
            if len(candidates)-len(prefix)<=128 and len(prefix) not in checked_suffixes:
                exact=_unique_gf2_suffix(self.geometry,tuple(sorted(target)),tuple(candidates),
                    tuple(prefix),minimum,budget)
                if exact is not None:
                    owner._complete('UNIQUE_GF2_SUFFIX',exact[1]);return exact[0]
                checked_suffixes.add(len(prefix))
            if len(prefix) in owner.milestones and len(prefix) not in checked_milestones:
                rank=suffix_rank_receipt(self.geometry,candidates,prefix,budget)
                if rank['residual_homology_rank']==0:
                    owner._complete('EXACT_PREFIX_KERNEL',rank)
                    return tuple(f for f,bit in zip(candidates,bits) if bit)
                reference=tuple(f for f,bit in zip(candidates,bits) if bit)
                if owner._class_query(self,minimum,prefix,reference,budget):return reference
                checked_milestones.add(len(prefix))
            start=len(prefix)
            if start>=len(candidates):raise RuntimeError('adaptive fixed-area prefix did not complete')
            boundary=min([m for m in owner.milestones if m>start]+[len(candidates)])
            while level<len(widths) and widths[level]>boundary-start:level+=1
            if level>=len(widths):raise RuntimeError('adaptive policy has no width fitting the remaining prefix')
            width=widths[level];end=start+width;before=list(prefix);budget.spend()
            coefficients=[1<<(width-1-i) for i in range(width)]
            objective.Clear();objective.SetMaximization()
            for variable,coefficient in zip(variables[start:end],coefficients):
                objective.SetCoefficient(variable,coefficient)
            record={'phase':'lex_binary_block','candidate_positions':[start,end],'coefficient_bits':width,
                'policy_level':level,'requested_width':width,'policy_slice_seconds':slices[level]}
            group_info['lex_checks'].append(record);calls_before=len(owner._meta['call_log']);event=None
            def witness():
                found,area=self._witness_mip(variables,candidates,target,minimum,dict(enumerate(before)))
                score=sum(c*bit for c,bit in zip(coefficients,found[start:end]))
                if not _native_area_matches(objective.Value(),score):
                    raise RuntimeError('adaptive lex objective differs from exact integer witness')
                return {'face_count':area,'selected_native_faces':[int(f) for f,bit in zip(candidates,found) if bit],
                    'exact_boundary_verified':True,'exact_prefix_verified':True,'objective_value_verified':True}
            def make_event(outcome,decisions=None,score=None):
                incumbent=record.get('incumbent_witness',{})
                return {'kind':'lex','call_index':len(owner._meta['call_log'])-1,'outcome':outcome,
                    'start':start,'end':end,'prefix_before':before,'policy_level':level,
                    'requested_width':width,'decisions':decisions,'objective_witness':score,
                    'witness':deepcopy(incumbent.get('selected_native_faces'))}
            try:
                status=self._solve_mip(solver,record,budget,witness)
                if status==self._mip.Solver.OPTIMAL:
                    found,_=self._witness_mip(variables,candidates,target,minimum,dict(enumerate(before)))
                    score=sum(c*bit for c,bit in zip(coefficients,found[start:end]))
                    if not _native_area_matches(objective.Value(),score) or not _native_area_matches(objective.BestBound(),score):
                        raise RuntimeError('adaptive OPTIMAL block differs from exact score/bound')
                    decisions=found[start:end]
                    # Charge every fixation before changing the live prefix model.
                    for _ in decisions:budget.spend()
                    for i,bit in enumerate(decisions,start):solver.Add(variables[i]==bit)
                    bits=found;prefix.extend(decisions)
                    selected.extend(candidates[i] for i in range(start,end) if bits[i])
                    record.update(objective_witness=score,decisions=list(decisions))
                    owner._active_record['prefix_decisions']=list(prefix)
                    event=make_event('COMMITTED_OPTIMAL',list(decisions),score)
                elif status in (self._mip.Solver.FEASIBLE,self._mip.Solver.NOT_SOLVED):
                    event=make_event('UNDECIDED_NO_PREFIX_COMMIT')
                else:
                    raise RuntimeError('adaptive fixed-minimum lex returned invalid status: '+record.get('status',str(status)))
                owner._active_record['progress_events'].append(event);owner._emit_progress(event)
            except _ResourceStop:
                if event is None and len(owner._meta['call_log'])>calls_before:
                    partial=make_event('UNDECIDED_NO_PREFIX_COMMIT')
                    partial.update(resource_interrupted=True,reported_native_status=record.get('status'))
                    owner._active_record['progress_events'].append(partial);owner._emit_progress(partial)
                raise
            if status==self._mip.Solver.OPTIMAL:level=0
            else:
                level+=1
                if level>=len(widths):raise _ResourceStop('scip_adaptive_lex_last_width_not_decided')


class OnlinePrefixR1B:
    frame_id = 'online_original_channel_prefix_r1b'
    backend_id = 'cold_minimum_eight_bit_prefix_conditional_homology_v1'

    def __init__(self, g, *, max_nodes, max_weight, cache_entries, max_time_seconds,
                 max_solve_calls, random_seed, milestones, query_time_seconds,
                 progress_callback=None, native_diagnostics=False,lex_policy=_NO_LEX_POLICY,
                 parity_policy=_NO_PARITY_POLICY):
        self.geometry = g
        self.options = {'backend': BACKEND, 'contract': CONTRACT, 'max_nodes': max_nodes,
            'max_weight': max_weight, 'cache_entries': cache_entries,
            BACKEND: {'max_time_seconds': max_time_seconds, 'max_solve_calls': max_solve_calls,
                'random_seed': random_seed, 'milestones': deepcopy(milestones),
                'query_time_seconds': query_time_seconds}}
        if lex_policy is not _NO_LEX_POLICY:self.options[BACKEND]['lex_policy']=deepcopy(lex_policy)
        if parity_policy is not _NO_PARITY_POLICY:self.options[BACKEND]['parity_policy']=parity_policy
        validate_online_options(self.options)
        self.parity_policy=validate_parity_policy(self.options[BACKEND].get('parity_policy','LEGACY'),g.dimension)
        self.lex_policy=deepcopy(self.options[BACKEND].get('lex_policy'))
        if progress_callback is not None and not callable(progress_callback):
            raise ValueError('online progress callback must be callable')
        if type(native_diagnostics) is not bool:
            raise ValueError('native_diagnostics must be Boolean')
        self.native_diagnostics=native_diagnostics
        self.max_nodes = max_nodes; self.max_weight = max_weight; self.cache_entries = cache_entries
        self.max_time_seconds = max_time_seconds; self.max_solve_calls = max_solve_calls
        self.random_seed = random_seed; self.milestones = tuple(milestones)
        self.query_time_seconds = query_time_seconds; self.progress_callback = progress_callback
        self.session_id = uuid4().hex
        self._native = None
        self._cache = VerifiedCertificateCache(cache_entries, result_type=OnlinePrefixResult, positive_status=STATUS)

    def _refresh(self):
        self._meta.update(**self._metrics, nodes_this_call=self._budget.nodes,
            total_work_nodes_this_call=self._budget.nodes+self._metrics['mip_nodes_this_call'],
            walltime_this_call=perf_counter()-self._started)

    def _emit_progress(self, event):
        self._refresh()
        if self.progress_callback is not None:
            self.progress_callback(deepcopy({'schema': 'OSC_ONLINE_PREFIX_PARTIAL_FACTS_V1',
                'is_decoder_result': False, 'event': event, 'metadata': self._meta}))

    def _commit_minimum(self, evidence):
        record = self._active_record
        if minimum_commit_complete(record,self._meta['call_log']):return
        if (record.get('minimum_evidence') is not None or record.get('minimum_face_count') is not None
                or any(event.get('kind')=='minimum' for event in record.get('progress_events',[]) if type(event) is dict)):
            raise ValueError('incomplete existing minimum publication')
        native = evidence.get('minimum_solve', {})
        if (native.get('status') != 'OPTIMAL' or evidence.get('objective_witness_parity_verified') is not True
                or type(evidence.get('minimum_face_count')) is not int):
            return
        call_indices = [i for i in range(len(self._meta['call_log']))
            if self._meta['call_log'][i]['kind'] == 'minimum' and
               self._meta['call_log'][i]['group_index'] == self._active_group_index]
        if len(call_indices)!=1:raise ValueError('minimum publication requires one matching current native call')
        call_index=call_indices[0]
        self._budget.spend();prepared=deepcopy(evidence)
        recipe = minimum_recipe(self.geometry, record['domain'], prepared, self.options,budget=self._budget)
        event = {'kind': 'minimum', 'call_index': call_index, 'model_recipe': recipe,
                 'witness': deepcopy(native['incumbent_witness']['selected_native_faces'])}
        publication={'minimum_face_count':prepared['minimum_face_count'],'minimum_evidence':prepared,
            'progress_events':[*record['progress_events'],event]}
        candidate=dict(record);candidate.update(publication)
        self._budget.spend()
        if not minimum_commit_complete(candidate,self._meta['call_log'],model_recipe=recipe):
            raise ValueError('prepared minimum publication does not match actual call/model')
        self._budget.check_deadline()
        # No callback or fallible recipe construction may observe half a
        # publication. Callback failure after this update is an observer error;
        # the complete current minimum fact remains stored, never a full result.
        record.update(publication)
        self._emit_progress(event)

    def _capture_minimum_diagnostics(self,evidence,state,*,elapsed=None):
        record=self._active_record;model=evidence.get('minimum_model_snapshot',{})
        recipe=None;replay_stop=None;diagnostic_reuse=False
        if model.get('build_state')=='COMPLETE_BEFORE_NATIVE':
            keys=['candidates','boundary_integer_rows','area_lower','area_upper','redundant_affine_upper']
            if self.parity_policy=='BASIS_LP_SHADOW':
                keys+=['parity_policy','native_boundary_integer_rows','lp_shadow_rows','parity_basis_certificate']
            try:
                recipe=minimum_recipe(self.geometry,record['domain'],evidence,self.options,budget=self._budget)
            except _ResourceStop as error:
                # Native termination may consume the whole deadline. Preserve
                # its actual record even when a fresh diagnostic replay cannot
                # be paid. This earlier recipe is never a positive proof input.
                if self.parity_policy!='BASIS_LP_SHADOW':raise
                replay_stop=error;previous=record.get('minimum_diagnostics',{})
                previous_model=previous.get('evidence',{}).get('minimum_model_snapshot',{})
                previous_recipe=previous.get('model_recipe')
                if (type(previous_recipe) is dict and previous.get('admission')=='UNADMITTED_DIAGNOSTIC_ONLY'
                        and all(previous_model.get(key)==model.get(key) for key in keys)
                        and all(previous_recipe.get(key)==model.get(key) for key in keys)):
                    recipe=deepcopy(previous_recipe);diagnostic_reuse=True
            if recipe is not None:
                for key in keys:
                    if recipe[key]!=model[key]:raise RuntimeError('minimum diagnostic recipe differs from actual built model')
        diagnostic={'schema':'OSC_ONLINE_MINIMUM_DIAGNOSTICS_V1','is_decoder_result':False,
            'admission':'UNADMITTED_DIAGNOSTIC_ONLY','state':state,'domain':deepcopy(record['domain']),
            'model_recipe':recipe,'evidence':deepcopy(evidence),
            'minimum_proof_stored_separately':minimum_commit_complete(record,self._meta['call_log'],model_recipe=recipe)}
        if elapsed is not None:diagnostic['minimum_attempt_elapsed_seconds']=elapsed
        if self.parity_policy=='BASIS_LP_SHADOW':
            diagnostic['model_recipe_validation']={
                'current_budget_replay':recipe is not None and replay_stop is None,
                'reuse_pre_native_unadmitted_diagnostic_recipe':diagnostic_reuse,
                'stop_reason':None if replay_stop is None else str(replay_stop),
                'scope':'diagnostic snapshot only; positive commit and consumer receipt verification must independently replay in their caller budget'}
        record['minimum_diagnostics']=diagnostic
        self._emit_progress({'kind':'minimum_diagnostic','state':state,
            'group_index':self._active_group_index,'is_decoder_result':False})
        if replay_stop is not None:raise replay_stop

    def _complete(self, kind, receipt):
        self._active_record['certificate_kind'] = kind
        self._active_record['completion_receipt'] = deepcopy(receipt)

    def _class_query(self, native, minimum, prefix, reference, budget):
        group = self._active_record; domain = group['domain']; g = self.geometry
        verify_witness(g, domain['edges'], domain['candidates'], reference, self.max_weight)
        mask = np.zeros(g.n_faces, bool); mask[list(reference)] = True
        if (len(reference) != minimum or
                [int(mask[f]) for f in domain['candidates'][:len(prefix)]] != list(prefix)):
            raise RuntimeError('online class reference lacks the current minimum/prefix')
        recipe = class_recipe(g, domain, minimum, prefix, reference)
        solver = native._new_solver(); variables = []; incident = {}; target = set(domain['edges'])
        for index, face in enumerate(domain['candidates']):
            budget.spend(); variables.append(solver.BoolVar('f_'+str(index)))
            for edge in g.face_edges[face]: incident.setdefault(int(edge), []).append(index)
        for edge in sorted(set(incident) | target):
            budget.spend(); ids = incident.get(edge, []); bit = int(edge in target)
            k = solver.IntVar(0, (len(ids)-bit)//2, 'k_'+str(edge))
            solver.Add(sum(variables[i] for i in ids)-2*k == bit)
        solver.Add(sum(variables) == minimum)
        for index, bit in enumerate(prefix): budget.spend(); solver.Add(variables[index] == bit)
        href = list(_linear_h(g, reference)); flags = []
        from coset_algebra import homology_forms
        positions = {f: i for i, f in enumerate(domain['candidates'])}
        for axis, (cut, bit) in enumerate(zip(homology_forms(g), href)):
            budget.spend(); ids = [positions[f] for f in cut if f in positions]
            flag = solver.BoolVar('different_h_'+str(axis)); flags.append(flag)
            k = solver.IntVar(0, (len(ids)+1-bit)//2, 'h_k_'+str(axis))
            solver.Add(sum(variables[i] for i in ids)+flag-2*k == bit)
        solver.Add(sum(flags) >= 1); solver.Objective().Clear(); solver.Objective().SetMinimization()
        report = {'phase': 'exclude_other_homology_at_canonical_prefix'}
        def witness():
            bits, area = native._witness_mip(variables, tuple(domain['candidates']), frozenset(target),
                                            minimum, dict(enumerate(prefix)))
            chosen = [int(f) for f, bit in zip(domain['candidates'], bits) if bit]; h = list(_linear_h(g, chosen))
            if h == href: raise RuntimeError('online class alternative has unchanged homology')
            return {'selected_native_faces': chosen, 'face_count': area, 'H': h,
                    'exact_boundary_area_prefix_homology_verified': True}
        status = native._solve_mip(solver, report, budget, witness)
        event = {'kind': 'class', 'call_index': len(self._meta['call_log'])-1,
                 'prefix': list(prefix), 'reference': list(reference), 'model_recipe': recipe}
        group['progress_events'].append(event); self._emit_progress(event)
        if status == native._mip.Solver.INFEASIBLE:
            self._complete('PREFIX_HOMOLOGY_INFEASIBLE', {'final_call_index': event['call_index']})
            return True
        return False

    def fill(self, syndrome, sector=SECTORS[0]):
        self._started = perf_counter(); self._deadline = self._started+self.max_time_seconds
        g = self.geometry; syndrome = binary_vector(syndrome, g.n_edges, 'online syndrome')
        if sector not in SECTORS or np.any(g.boundary_vertices(syndrome)) or int(g.winding(syndrome)):
            raise ValueError('valid even zero-total-winding online syndrome required')
        self._budget = budget = _Budget(self.max_nodes, deadline=self._deadline)
        self._metrics = {'solves_this_call': 0, 'mip_nodes_this_call': 0, 'solver_walltime_this_call': 0.}
        self._meta = meta = {'schema': 'OSC_ONLINE_PREFIX_CERTIFICATE_V1', 'frame_id': self.frame_id,
            'backend': self.backend_id, 'session_id': self.session_id, 'decoder_options': deepcopy(self.options),
            'geometry_binding': geometry_binding(g), 'sector': sector,
            'native_diagnostics_enabled':self.native_diagnostics,
            'syndrome_edges': np.flatnonzero(syndrome).tolist(), 'cache_hit': False, 'receipt_verified': False,
            'cache_producer_cost_scope': 'Verified current-session proof snapshot before cache-insertion recheck; outgoing call includes that recheck'}
        reference_inputs = {'session_id': self.session_id}
        key = certificate_key(g, syndrome, sector, self.options, reference_inputs=reference_inputs)
        hit = None; chosen = None
        try:
            hit = self._cache.lookup(key, verify=lambda r: verify_online_result(g, syndrome, sector, r,
                allow_trusted_native=True, budget=budget))
            if hit is not None:
                meta.update(cache_hit=True, cached_proof=pack_online_result(hit.result),
                    cache_provenance=hit.provenance, cache_lookup_current_cost=hit.current_cost)
                chosen = hit.result.faces.copy()
            else:
                meta.update(groups=[], call_log=[], quotient_receipt=quotient_receipt(g, budget))
                domains = original_group_domains(g, syndrome, sector, budget)
                chosen = np.zeros(g.n_faces, bool)
                for index, domain in enumerate(domains):
                    self._active_group_index = index
                    record = {'domain': deepcopy(domain), 'minimum_face_count': None, 'minimum_evidence': None,
                        'prefix_decisions': [], 'progress_events': [], 'certificate_kind': None,
                        'completion_receipt': None, 'selected_native_faces': None}
                    meta['groups'].append(record); self._active_record = record
                    rank = suffix_rank_receipt(g, domain['candidates'], [], budget)
                    selected = None
                    if rank['residual_homology_rank'] == 0:
                        feasible = feasible_fill(g, domain['edges'], domain['candidates'], budget)
                        if len(feasible) <= self.max_weight:
                            selected = feasible; self._complete('EXACT_DOMAIN_KERNEL', rank)
                    if selected is None:
                        if self._native is None: self._native = _OnlineSCIP(self)
                        native = self._native; native._metrics = self._metrics; native._deadline = self._deadline
                        evidence = {'component_positions': deepcopy(domain['component_positions']),
                            'syndrome_edge_count': len(domain['edges']), 'box': deepcopy(domain['box']),
                            'candidate_face_count': len(domain['candidates'])}
                        selected = native._minimum(tuple(domain['edges']), tuple(domain['candidates']), budget, evidence)
                    record['selected_native_faces'] = list(selected)
                    chosen ^= verify_witness(g, domain['edges'], domain['candidates'], selected, self.max_weight)
                self._active_record = None
            self._refresh(); candidate = OnlinePrefixResult(chosen, STATUS, True, KIND, meta)
            verify_online_result(g, syndrome, sector, candidate, allow_trusted_native=True, budget=budget)
            meta['receipt_verified'] = True; self._refresh(); budget.check_deadline(); chosen.flags.writeable = False
            result = OnlinePrefixResult(chosen, STATUS, True, KIND, meta)
            if hit is None:
                def check_store(r):
                    accepted = verify_online_result(g, syndrome, sector, r, allow_trusted_native=True, budget=budget)
                    budget.check_deadline(); return accepted
                self._cache.store(key, result, verify=check_store)
            self._refresh(); budget.check_deadline(); return result
        except _ResourceStop as error:
            self._cache.evict(key); meta['stop_reason'] = str(error); meta['receipt_verified'] = False
            self._refresh()
            return OnlinePrefixResult(None, 'UNKNOWN_ORIGINAL_CHANNEL_ONLINE_PREFIX', False, 'UNRESOLVED', meta)
