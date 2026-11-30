"""Rational Gibbs references under iid random-word semantics, with explicit abstention.

FK CFTP uses monotone heat-bath maps for q=2. Its bounded output is a
partial observation of an exact latent sample; completion can select the
law. Never collect completed samples and discard its RESOURCE_STOP rows.
"""
from fractions import Fraction
import math
import numpy as np
from sampling import SamplerResult


class SamplingLimit(Exception):
    pass


def rational_weights(weights, size):
    if isinstance(weights,(str,int,Fraction)) and not isinstance(weights,bool):
        weights=[weights]*size
    if not isinstance(weights,(list,tuple)) or len(weights)!=size:
        raise ValueError('weights need one exact rational u=exp(-w) per check or a scalar')
    if any(isinstance(u,(bool,float,np.floating)) for u in weights):
        raise ValueError('use explicit rational strings, integers or Fraction, not floats')
    result=tuple(Fraction(u) for u in weights)
    if any(not 0<u<=1 or u.numerator.bit_length()+u.denominator.bit_length()>4096 for u in result):
        raise ValueError('each finite nonnegative penalty requires 0<u<=1 and bounded integer encoding')
    return result


class RationalWords:
    def __init__(self,rng,*,max_words,max_integer_draws):
        if not isinstance(rng,np.random.Generator) or type(rng.bit_generator).__name__!='PCG64':
            raise ValueError('explicit PCG64 generator required')
        if any(type(v) is not int or v<1 for v in (max_words,max_integer_draws)):
            raise ValueError('positive explicit random-word/integer-draw caps required')
        self.rng=rng;self.max_words=max_words;self.max_integer_draws=max_integer_draws
        self.words=0;self.integer_draws=0

    def below(self,n):
        if type(n) is not int or n<1:raise ValueError('positive integer range required')
        if n==1:return 0
        bits=(n-1).bit_length();words=(bits+63)//64
        for _ in range(self.max_integer_draws):
            if self.words+words>self.max_words:raise SamplingLimit('random_word_cap')
            raw=0
            for i in range(words):raw |= int(self.rng.bit_generator.random_raw()) << (64*i)
            self.words+=words;self.integer_draws+=1
            value=raw&((1<<bits)-1)
            if value<n:return value
        raise SamplingLimit('integer_rejection_cap')

    def bernoulli(self,p):
        return self.below(p.denominator)<p.numerator


def _metadata(method,weights,kind):
    return dict(algorithm=method,target='product u_i^s_i on legal '+kind,
        rational_weights=[str(u) for u in weights],iid_random_word_model=True,
        floating_probability_rounding=False,storage_time_advanced=False,
        empty_fallback=False,must_retain_original_denominator=True)


def recommended_initial_horizon(n_edges):
    """Deterministic coupon-scale allocation, never a coupling-time certificate."""
    if type(n_edges) is not int or not 1<=n_edges<2**31:
        raise ValueError('bounded positive graph edge count required')
    target=max(1,math.ceil(n_edges*math.log(max(2,n_edges))))
    return 1 << (target-1).bit_length()


def sample_rational_rejection(geometry,weights,rng,*,kind,max_trials,
                              max_random_words,max_integer_draws=64):
    if kind not in ('loops','charge'):raise ValueError('kind must be loops or charge')
    if type(max_trials) is not int or max_trials<1:raise ValueError('positive max_trials required')
    size=geometry.n_edges if kind=='loops' else geometry.n_vertices
    u=rational_weights(weights,size);prob=tuple(x/(1+x) for x in u)
    words=RationalWords(rng,max_words=max_random_words,max_integer_draws=max_integer_draws)
    meta=_metadata('rational_product_legal_rejection_v1',u,kind)
    trials=0
    try:
        for _ in range(max_trials):
            trials+=1
            state=np.fromiter((words.bernoulli(p) for p in prob),dtype=bool,count=size)
            legal=(not bool(state.sum()%2)) if kind=='charge' else (
                not np.any(geometry.boundary_vertices(state)) and geometry.winding(state)==0)
            if legal:
                meta.update(trials=trials,random_words=words.words,
                    completion_selection_may_bias=False,
                    claim='Conditional completed law is the specified rational Gibbs law under iid words; aborted rows must still be retained in experiments.')
                return SamplerResult(state,'EXACT_RATIONAL_REJECTION_REFERENCE',0.0,meta)
        reason='legal_rejection_trial_cap'
    except SamplingLimit as exc:reason=str(exc)
    meta.update(trials=trials,random_words=words.words,reason=reason)
    return SamplerResult(None,'RESOURCE_STOP',None,meta)


class RationalFKCFTP:
    """Perfect FK(2u/(1+u),2) reference plus uniform even-subgraph coupling.

    For an edge removed before the update, its conditional opening
    probability is u if its endpoints disconnect, 2u/(1+u) otherwise.
    Shared maps are monotone. All-closed/all-open coalescence at time zero
    identifies the unbounded stationary CFTP sample. A uniform cycle-space
    element has the prescribed even-subgraph law. Reject total winding,
    retaining compensating components. Any cap aborts the entire sample.
    """
    def __init__(self,geometry,weights,*,max_trials,max_updates,
                 max_connectivity_steps,max_random_words,max_integer_draws=64,
                 initial_horizon=1,replay_backend='python'):
        if any(type(v) is not int or v<1 for v in (max_trials,max_updates,max_connectivity_steps,max_random_words,max_integer_draws)):
            raise ValueError('positive explicit CFTP trial, update, connectivity and word caps required')
        self.g=geometry;self.u=rational_weights(weights,geometry.n_edges)
        self.max_trials=max_trials;self.max_updates=max_updates
        self.max_connectivity_steps=max_connectivity_steps
        self.max_random_words=max_random_words;self.max_integer_draws=max_integer_draws
        if type(initial_horizon) is not int or initial_horizon<1:
            raise ValueError('positive deterministic initial CFTP horizon required')
        if initial_horizon.bit_length()>63:raise ValueError('initial horizon exceeds bounded integer encoding')
        if replay_backend not in ('python','native'):
            raise ValueError('explicit replay_backend must be python or native')
        self.initial_horizon=initial_horizon;self.replay_backend=replay_backend
        self.adjacency=[[] for _ in range(geometry.n_vertices)]
        for e,(a,b) in enumerate(geometry.edge_vertices):
            self.adjacency[int(a)].append((int(b),e));self.adjacency[int(b)].append((int(a),e))
        self.thresholds=[]
        for u in self.u:
            hi=2*u/(1+u);den=math.lcm(u.denominator,hi.denominator)
            self.thresholds.append((den,u.numerator*(den//u.denominator),hi.numerator*(den//hi.denominator)))
        self.native=None
        if replay_backend=='native':
            from native_cftp import NativeReplay
            self.native=NativeReplay(geometry,self.adjacency)

    def _connected(self,state,edge):
        start,target=map(int,self.g.edge_vertices[edge]);seen={start};stack=[start]
        while stack:
            a=stack.pop()
            for b,e in self.adjacency[a]:
                if self.visits>=self.max_connectivity_steps:raise SamplingLimit('connectivity_work_cap')
                self.visits+=1
                if e==edge or not state[e]:continue
                if b==target:return True
                if b not in seen:seen.add(b);stack.append(b)
        return False

    def _apply(self,state,event):
        if self.updates>=self.max_updates:raise SamplingLimit('cftp_update_cap')
        self.updates+=1
        edge,tier=event
        state[edge]=(tier==2 or (tier==1 and self._connected(state,edge)))

    def _fk(self,words):
        events=[];horizon=self.initial_horizon
        while True:
            if self.updates+2*horizon>self.max_updates:
                raise SamplingLimit('initial_cftp_horizon_exceeds_update_cap' if not events else
                                    'next_cftp_horizon_exceeds_update_cap')
            prefix=[]
            for _ in range(horizon-len(events)):
                edge=words.below(self.g.n_edges)
                den,lo,hi=self.thresholds[edge];v=words.below(den)
                tier=2 if v<lo else 1 if v<hi else 0
                prefix.append((edge,tier))
            events=prefix+events
            if self.native is None:
                lower=np.zeros(self.g.n_edges,bool);upper=np.ones(self.g.n_edges,bool)
                for event in events:self._apply(lower,event);self._apply(upper,event)
            else:
                event_array=np.asarray(events,dtype=np.int32)
                lower,upper,self.updates,self.visits,status=self.native.replay(
                    event_array[:,0],event_array[:,1],self.updates,self.max_updates,
                    self.visits,self.max_connectivity_steps)
                if status:raise SamplingLimit('cftp_update_cap' if status==1 else 'connectivity_work_cap')
            if np.array_equal(lower,upper):return lower,horizon
            horizon*=2
            if self.updates+2*horizon>self.max_updates:raise SamplingLimit('next_cftp_horizon_exceeds_update_cap')

    def _uniform_cycle(self,opened,words):
        n=self.g.n_vertices;parent=list(range(n));tree=[[] for _ in range(n)];chords=[]
        def root(x):
            while parent[x]!=x:parent[x]=parent[parent[x]];x=parent[x]
            return x
        for e in np.flatnonzero(opened):
            a,b=map(int,self.g.edge_vertices[e]);ra,rb=root(a),root(b)
            if ra==rb:chords.append(int(e))
            else:parent[ra]=rb;tree[a].append((b,int(e)));tree[b].append((a,int(e)))
        previous={};depth={}
        for v in range(n):
            if v in depth:continue
            depth[v]=0;stack=[v]
            while stack:
                a=stack.pop()
                for b,e in tree[a]:
                    if b in depth:continue
                    depth[b]=depth[a]+1;previous[b]=(a,e);stack.append(b)
        result=np.zeros(self.g.n_edges,bool)
        for e in chords:
            if words.below(2)==0:continue
            result[e]^=True;a,b=map(int,self.g.edge_vertices[e])
            while a!=b:
                if self.visits>=self.max_connectivity_steps:raise SamplingLimit('cycle_path_work_cap')
                self.visits+=1
                if depth[a]>=depth[b]:a,edge=previous[a]
                else:b,edge=previous[b]
                result[edge]^=True
        return result

    def sample(self,rng):
        words=RationalWords(rng,max_words=self.max_random_words,max_integer_draws=self.max_integer_draws)
        self.updates=0;self.visits=0;horizons=[];trials=0
        meta=_metadata('rational_fk2_monotone_cftp_uniform_cycle_v1',self.u,'loops')
        meta.update(completion_selection_may_bias=True,latent_target_tv_bound=0.0,
            initial_horizon=self.initial_horizon,replay_backend=self.replay_backend,
            native_replay=None if self.native is None else self.native.identity,
            conditional_completed_sample_tv_bound=None,
            sampling_contract='EXACT_LATENT_TARGET_WITH_ABSTENTION; retain every original trajectory, including sampler aborts; no completed-only Gibbs histogram.')
        try:
            for _ in range(self.max_trials):
                trials+=1;opened,horizon=self._fk(words);horizons.append(horizon)
                state=self._uniform_cycle(opened,words)
                if np.any(self.g.boundary_vertices(state)):raise RuntimeError('uniform cycle-space sampler returned odd degree')
                if self.g.winding(state)==0:
                    meta.update(trials=trials,horizons=horizons,updates=self.updates,
                                connectivity_steps=self.visits,random_words=words.words)
                    return SamplerResult(state,'COUPLED_EXACT_TARGET_OR_ABSTENTION',None,meta)
            reason='zero_total_winding_trial_cap'
        except SamplingLimit as exc:reason=str(exc)
        meta.update(trials=trials,horizons=horizons,updates=self.updates,
                    connectivity_steps=self.visits,random_words=words.words,reason=reason)
        return SamplerResult(None,'RESOURCE_STOP',None,meta)


class _DyadicWords:
    def __init__(self, rng, max_words):
        if (not isinstance(rng, np.random.Generator) or
                type(rng.bit_generator).__name__ != 'PCG64'):
            raise ValueError('explicit PCG64 generator required')
        self.rng, self.max_words, self.words = rng, max_words, 0

    def bits(self, width):
        count = (width + 63) // 64
        if self.words + count > self.max_words:
            raise RuntimeError('preflight random-word bound was violated')
        result = 0
        for index in range(count):
            result |= int(self.rng.bit_generator.random_raw()) << (64 * index)
        self.words += count
        return result & ((1 << width) - 1)


class CertifiedDyadicWormSampler:
    """Literal appD capped finite-bit worm, conditional on its caller premises.

    Only .sample uses the exact theorem T/R. It refuses infeasible worst-case
    work before accessing the RNG. The private small-step controls return no
    theorem TV claim. This class does not upgrade either empirical sampler.
    """

    def __init__(self, geometry, u, eta, *, cold_side_certificate,
                 max_total_steps, max_random_words, max_precision_bits=4096,
                 max_integer_bits=16384):
        from geometry import Geometry4D
        from sampling import certified_worm_budget

        if (not isinstance(geometry, Geometry4D) or geometry.dimension != 4 or
                geometry.L < 5 or geometry.n_vertices != geometry.L**4 or
                geometry.n_edges != 4 * geometry.n_vertices):
            raise ValueError('the appD certified worm requires the original Geometry4D, L>=5')
        if any(type(value) is not int or value < 1 for value in
               (max_total_steps, max_random_words, max_precision_bits, max_integer_bits)):
            raise ValueError('positive explicit step, random-word and encoding caps required')
        if any(value.bit_length() > 512 for value in
               (max_total_steps, max_random_words, max_precision_bits, max_integer_bits)):
            raise ValueError('resource cap integer encoding exceeds guard')
        self.u = rational_weights(u, 1)[0]
        if self.u >= 1:
            raise ValueError('appD requires the strict finite positive penalty 0<u<1')
        if isinstance(eta, (bool, float, np.floating)):
            raise ValueError('eta must be an explicit rational string, integer or Fraction')
        try:
            self.eta = Fraction(eta)
        except (TypeError, ValueError, ZeroDivisionError) as exc:
            raise ValueError('eta must be an explicit rational') from exc
        if (not 0 < self.eta <= 1 or
                self.eta.numerator.bit_length() + self.eta.denominator.bit_length() > 4096):
            raise ValueError('require 0<eta<=1 and bounded rational encoding')
        self.g = geometry
        self.max_total_steps, self.max_random_words = max_total_steps, max_random_words
        self.max_precision_bits, self.max_integer_bits = max_precision_bits, max_integer_bits
        # The exact target is u; this approximate logarithm only checks the
        # caller's declared cold-side margin, not the physical transition law.
        weight = math.log(self.u.denominator) - math.log(self.u.numerator)
        self.budget = certified_worm_budget(
            geometry, weight, self.eta, cold_side_certificate=cold_side_certificate,
            max_total_steps=max_total_steps)
        self.steps = self.budget['endpoint_steps']
        self.trials = self.budget['endpoint_trial_cap']
        self.bx = self.budget['addition_probability_bits']
        self.bv = self.budget['vertex_selection_bits']
        self.words_per_step = 2 + max(1, (self.bv + 63) // 64) + (self.bx + 63) // 64

    @staticmethod
    def _rational(value):
        return {'numerator': value.numerator, 'denominator': value.denominator}

    @staticmethod
    def _upward_float(value):
        result = float(value)
        if Fraction.from_float(result) < value:
            result = float(np.nextafter(result, math.inf))
        return result

    def _encoding_checks(self, bx=None, bv=None):
        bx, bv = self.bx if bx is None else bx, self.bv if bv is None else bv
        return {
            'positive_bit_widths': type(bx) is int and type(bv) is int and min(bx, bv) >= 1,
            'precision_bits': max(bx, bv) <= self.max_precision_bits,
            'dyadic_denominator_encoding': max(bx, bv, 3) + 1 <= self.max_integer_bits,
            'addition_numerator_encoding': self.u.numerator.bit_length() + bx <= self.max_integer_bits,
            'vertex_multiplication_encoding': self.g.n_vertices.bit_length() + bv <= self.max_integer_bits,
        }

    def preflight(self):
        checks = self._encoding_checks()
        precision_error = None
        if all(checks.values()):
            delta_record = self.budget['endpoint_tv_budget']
            delta = Fraction(delta_record['numerator'], delta_record['denominator'])
            precision_error = self.steps * (Fraction(1, 1 << self.bx) +
                                            Fraction(self.g.n_vertices, 1 << self.bv))
            checks['endpoint_precision_budget'] = precision_error <= delta / 4
        else:
            checks['endpoint_precision_budget'] = False
        total_steps = self.steps * self.trials
        required_words = total_steps * self.words_per_step
        checks.update(total_steps=total_steps <= self.max_total_steps,
                      random_words=required_words <= self.max_random_words)
        return {'status': 'WITHIN_EXPLICIT_CAPS' if all(checks.values()) else 'RESOURCE_LIMIT_EXCEEDED',
                'budget': dict(self.budget), 'checks': checks,
                'worst_total_steps': total_steps, 'worst_random_words': required_words,
                'worst_words_per_step': self.words_per_step,
                'random_word_policy': 'discard unused high bits; every fair choice has fixed word cost',
                'RNG_accessed': False,
                'cold_side_premise_independently_verified': False,
                'geometry_fingerprint': self.g.fingerprint,
                'endpoint_discretization_tv_upper': None if precision_error is None else self._rational(precision_error),
                'target_rational_u': str(self.u), 'target_eta': self._rational(self.eta)}

    def _threshold(self, bits):
        if not all(self._encoding_checks(bits, self.bv).values()):
            raise ValueError('dyadic integer encoding exceeds explicit cap')
        return (self.u.numerator << bits) // self.u.denominator

    def _vertex(self, value, bits):
        if (type(value) is not int or type(bits) is not int or bits < 1 or value < 0 or
                value.bit_length() > bits or
                not all(self._encoding_checks(self.bx, bits).values())):
            raise ValueError('invalid dyadic vertex draw or integer encoding')
        return (self.g.n_vertices * value) >> bits

    def _endpoint(self, words, *, steps):
        """Fresh empty state, exactly steps transitions; no first-even stopping."""
        if type(steps) is not int or steps < 0 or steps > self.max_total_steps:
            raise ValueError('explicit bounded endpoint step count required')
        threshold = self._threshold(self.bx)
        occupied = np.zeros(self.g.n_edges, dtype=bool)
        odd = set()
        counts = {'steps': steps, 'lazy_steps': 0, 'move_proposals': 0, 'moves_accepted': 0}
        for _ in range(steps):
            if words.bits(1) == 0:
                counts['lazy_steps'] += 1
                continue
            if not odd:
                vertex = self._vertex(words.bits(self.bv), self.bv)
            elif len(odd) == 2:
                vertex = sorted(odd)[words.bits(1)]
            else:
                raise RuntimeError('worm left the even-or-two-odd space')
            neighbor = words.bits(3)
            axis = neighbor // 2
            anchor = list(self.g.vertex_coords(vertex))
            if neighbor % 2:
                anchor[axis] = (anchor[axis] - 1) % self.g.L
            edge = int(self.g.edge_id(anchor, axis))
            counts['move_proposals'] += 1
            if not occupied[edge] and words.bits(self.bx) >= threshold:
                continue
            occupied[edge] ^= True
            counts['moves_accepted'] += 1
            for endpoint in self.g.edge_vertices[edge]:
                endpoint = int(endpoint)
                if endpoint in odd:
                    odd.remove(endpoint)
                else:
                    odd.add(endpoint)
        return occupied, odd, counts

    def _run_endpoints(self, rng, *, steps, trials):
        """Engineering control only; this helper never returns a certified TV."""
        if type(steps) is not int or steps < 0 or type(trials) is not int or trials < 1:
            raise ValueError('explicit finite engineering step/trial counts required')
        required = steps * trials * self.words_per_step
        if (steps * trials > self.max_total_steps or required > self.max_random_words or
                not all(self._encoding_checks().values())):
            return SamplerResult(None, 'RESOURCE_STOP', None,
                                 {'engineering_control_only': True, 'RNG_accessed': False})
        words = _DyadicWords(rng, self.max_random_words)
        counters = {'steps': 0, 'endpoint_trials': 0, 'lazy_steps': 0,
                    'move_proposals': 0, 'moves_accepted': 0,
                    'rejected_odd_endpoints': 0, 'rejected_winding_endpoints': 0}
        fallback = True
        result = None
        for _ in range(trials):
            state, odd, counts = self._endpoint(words, steps=steps)
            counters['endpoint_trials'] += 1
            for key, value in counts.items():
                counters[key] += value
            if not np.array_equal(self.g.boundary_vertices(state).nonzero()[0], np.asarray(sorted(odd))):
                raise RuntimeError('worm odd-vertex tracking is inconsistent')
            if odd:
                counters['rejected_odd_endpoints'] += 1
            elif self.g.winding(state) != 0:
                counters['rejected_winding_endpoints'] += 1
            else:
                result, fallback = state, False
                break
        if result is None:
            result = np.zeros(self.g.n_edges, dtype=bool)
        return SamplerResult(result, 'ENGINEERING_CONTROL_ONLY', None,
                             {**counters, 'random_words': words.words,
                              'empty_fallback': fallback, 'engineering_control_only': True,
                              'actual_endpoint_steps': steps, 'actual_trial_cap': trials,
                              'claim': 'kernel/work control only; theorem T/R not asserted'})

    def sample(self, rng):
        admission = self.preflight()
        if admission['status'] != 'WITHIN_EXPLICIT_CAPS':
            return SamplerResult(None, 'RESOURCE_STOP', None,
                                 {'algorithm': 'appD_certified_dyadic_worm_v1',
                                  'preflight': admission, 'RNG_accessed': False,
                                  'empty_fallback': False, 'steps': 0, 'random_words': 0})
        result = self._run_endpoints(rng, steps=self.steps, trials=self.trials)
        if result.status != 'ENGINEERING_CONTROL_ONLY':
            raise RuntimeError('the admitted appD run failed its worst-case preflight')
        delta_record = self.budget['endpoint_tv_budget']
        delta = Fraction(delta_record['numerator'], delta_record['denominator'])
        step_error = Fraction(1, 1 << self.bx) + Fraction(self.g.n_vertices, 1 << self.bv)
        endpoint_error = self.steps * step_error
        if endpoint_error > delta / 4:
            raise RuntimeError('issued finite-bit precision misses appD endpoint budget')
        metadata = dict(result.metadata)
        metadata.update(algorithm='appD_certified_dyadic_worm_v1', preflight=admission,
                        engineering_control_only=False, iid_random_word_model=True,
                        RNG_accessed=True, storage_time_advanced=False,
                        target_rational_u=str(self.u), target_hamiltonian_rounded=False,
                        finite_probability_bits=self.bx, finite_vertex_bits=self.bv,
                        dyadic_addition_numerator=self._threshold(self.bx),
                        dyadic_addition_denominator_power=self.bx,
                        per_step_tv_error_upper=self._rational(step_error),
                        endpoint_discretization_tv_upper=self._rational(endpoint_error),
                        ideal_endpoint_mixing_tv_upper=self._rational(delta / 2),
                        tv_bound_rational=self._rational(self.eta), tv_float_rounding='UPWARD',
                        cold_side_premise_independently_verified=False,
                        tv_bound_is_conditional_on='appD theorem, true supplied cold premise, exact rational u and iid random-word semantics',
                        empty_fallback_is_paid_by_theorem=True,
                        sampling_contract='FIXED_ENDPOINTS_WITH_PAID_EMPTY_FALLBACK_NOT_ABSTENTION',
                        must_retain_original_denominator=True,
                        claim='Fresh fixed-T endpoints with first acceptance or paid EMPTY fallback; conditional total TV <= eta.')
        return SamplerResult(result.syndrome, 'CONDITIONAL_CERTIFIED_DYADIC_WORM',
                             self._upward_float(self.eta), metadata)
