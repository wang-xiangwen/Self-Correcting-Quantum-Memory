"""The literal R1-B section with a bounded exhaustive reference backend."""
from __future__ import annotations

from collections import OrderedDict
from copy import deepcopy
from dataclasses import dataclass
from itertools import combinations
from functools import lru_cache
import math
from time import perf_counter
from typing import Any

import numpy as np

from geometry import SECTORS, binary_vector


@dataclass(frozen=True)
class FillResult:
    faces: np.ndarray | None
    status: str
    parity_verified: bool
    minimum_status: str
    tie_status: str
    metadata: dict[str, Any]

    @property
    def exact(self) -> bool:
        return self.status == "CANONICAL_EXACT"


@dataclass(frozen=True)
class _GroupProof:
    selected: tuple[int, ...]
    evidence: dict[str, Any]


class _ResourceStop(Exception):
    pass


@dataclass
class _Budget:
    limit: int
    nodes: int = 0
    deadline: float | None = None

    def check_deadline(self) -> None:
        if self.deadline is not None and perf_counter() >= self.deadline:
            raise _ResourceStop("max_time_seconds")

    def spend(self) -> None:
        self.check_deadline()
        if self.nodes >= self.limit:
            raise _ResourceStop("max_nodes")
        self.nodes += 1


def _integer(value: int, name: str, minimum: int) -> int:
    if isinstance(value, bool) or not isinstance(value, (int, np.integer)):
        raise ValueError(f"{name} must be an integer")
    value = int(value)
    if value < minimum:
        raise ValueError(f"{name} must be >= {minimum}")
    return value


@lru_cache(maxsize=16)
def _parity_facets(degree,bit):
    """Forbidden-assignment facets: their Boolean points have XOR==bit."""
    if type(degree) is not int or not 1<=degree<=6 or bit not in (0,1):
        raise ValueError('parity facets require degree1..6 and a binary target')
    return tuple((tuple(-1 if mask&(1<<i) else 1 for i in range(degree)),
                  1-mask.bit_count())
                 for mask in range(1<<degree) if mask.bit_count()%2!=bit)


class CanonicalR1B:
    """Return exact groupwise minima/ties or an explicit resource UNKNOWN.

    max_nodes is shared by component grouping and all filling searches in one
    call. max_weight limits each group's face count, not the final XOR count.
    """

    frame_id = "canonical_r1b"
    backend_id = "exhaustive_sparse_boundary_v1"

    def __init__(
        self,
        geometry: Any,
        *,
        max_nodes: int,
        max_weight: int,
        cache_entries: int = 0,
    ) -> None:
        self.geometry = geometry
        self.max_nodes = _integer(max_nodes, "max_nodes", 1)
        self.max_weight = _integer(max_weight, "max_weight", 0)
        self.cache_entries = _integer(cache_entries, "cache_entries", 0)
        self._cache: OrderedDict[tuple[Any, ...], FillResult | _GroupProof] = OrderedDict()
        self._active_group_cache_entries: int | None = None

    def _trim_cache(self, capacity: int) -> None:
        while len(self._cache) > capacity:
            self._cache.popitem(last=False)

    def _remember(self, key: tuple[Any, ...], value: FillResult | _GroupProof,
                  capacity: int) -> None:
        if capacity:
            self._cache[key] = value
            self._cache.move_to_end(key)
            self._trim_cache(capacity)

    def _fill_cache_key(self, syndrome: np.ndarray, sector: str) -> tuple[Any, ...]:
        return ("fill", self.geometry.fingerprint, sector, self.max_weight,
                tuple(map(int, self.geometry.face_rank(sector))),
                np.packbits(syndrome, bitorder="little").tobytes())

    def _validate_group(self, selected: tuple[int, ...], edge_ids: tuple[int, ...],
                        candidates: tuple[int, ...], evidence: dict[str, Any]) -> np.ndarray:
        if (any(type(face) is not int for face in selected)
                or len(set(selected)) != len(selected)
                or len(selected) > self.max_weight
                or evidence.get("minimum_face_count") != len(selected)
                or evidence.get("selected_native_faces") != list(selected)):
            raise RuntimeError("group proof has an invalid selected-face witness")
        positions = {face: index for index, face in enumerate(candidates)}
        if (any(face not in positions for face in selected)
                or tuple(sorted(selected, key=positions.__getitem__)) != selected):
            raise RuntimeError("group proof violates its ordered candidate domain")
        if "minimum_solve_status" in evidence and (
                evidence["minimum_solve_status"] != "OPTIMAL"
                or not evidence.get("objective_witness_parity_verified")
                or not evidence.get("lex_completed")):
            raise RuntimeError("group proof has incomplete minimum or tie evidence")
        faces = np.zeros(self.geometry.n_faces, dtype=np.bool_)
        if selected:
            faces[np.asarray(selected, dtype=np.int64)] = True
        if not np.array_equal(self.geometry.boundary(faces), self._mask(edge_ids)):
            raise RuntimeError("group proof fails exact boundary verification")
        return faces

    def _cached_fill(self, key: tuple[Any, ...], syndrome: np.ndarray) -> FillResult:
        result = self._cache[key]
        if (not isinstance(result, FillResult) or not result.exact
                or result.faces is None or not result.parity_verified
                or not np.array_equal(self.geometry.boundary(result.faces), syndrome)):
            raise RuntimeError("cached filling fails exact boundary verification")
        self._cache.move_to_end(key)
        return self._copy_result(result, cache_hit=True)

    @staticmethod
    def _copy_result(result: FillResult, *, cache_hit: bool) -> FillResult:
        faces = None if result.faces is None else result.faces.copy()
        if faces is not None:
            faces.flags.writeable = False
        metadata = deepcopy(result.metadata)
        metadata["cache_hit"] = cache_hit
        if cache_hit:
            metadata["nodes_this_call"] = 0
            metadata["group_cache_hits"] = 0
            metadata["group_cache_misses"] = 0
            metadata["group_records_scope"] = "cached whole-fill proof evidence, not current-call costs"
            for group in metadata.get("groups", []):
                group["native_solves_in_proof_call"] = group.get("native_solves_this_group", 0)
                group["native_solves_this_group"] = 0
                group["group_record_scope"] = "cached whole-fill proof evidence, not current-call costs"
        return FillResult(
            faces, result.status, result.parity_verified,
            result.minimum_status, result.tie_status, metadata,
        )

    def _mask(self, edge_ids: tuple[int, ...]) -> np.ndarray:
        edges = np.zeros(self.geometry.n_edges, dtype=np.bool_)
        if edge_ids:
            edges[np.asarray(edge_ids, dtype=np.int64)] = True
        return edges

    def _groups(
        self, syndrome: np.ndarray, budget: _Budget
    ) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
        components = sorted(
            tuple(sorted(int(e) for e in c))
            for c in self.geometry.component_edges(syndrome)
        )
        groups: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
        pending: list[tuple[int, tuple[int, ...], int]] = []
        for position, component in enumerate(components):
            budget.spend()
            label = int(self.geometry.winding(self._mask(component)))
            if label == 0:
                groups.append(((position,), component))
            else:
                pending.append((position, component, label))

        while pending:
            selected: tuple[int, ...] | None = None
            for size in range(2, min(self.geometry.dimension + 1, len(pending)) + 1):
                for indices in combinations(range(len(pending)), size):
                    budget.spend()
                    label = 0
                    for index in indices:
                        label ^= pending[index][2]
                    if label == 0:
                        selected = indices
                        break
                if selected is not None:
                    break
            if selected is None:
                raise RuntimeError("zero-total winding has no dimension-plus-one group")
            selected_set = set(selected)
            positions = tuple(pending[i][0] for i in selected)
            edges = tuple(sorted(e for i in selected for e in pending[i][1]))
            groups.append((positions, edges))
            pending = [p for i, p in enumerate(pending) if i not in selected_set]
        return groups

    def _search_weight(
        self,
        candidates: tuple[int, ...],
        target: frozenset[int],
        weight: int,
        budget: _Budget,
    ) -> tuple[int, ...] | None:
        budget.spend()
        if weight == 0:
            return () if not target else None
        if len(target) > 4 * weight or weight > len(candidates):
            return None

        # A lazy DFS avoids materializing combinations or full-width masks.
        stack: list[tuple[int, int, frozenset[int]]] = [(0, weight, target)]
        chosen: list[int] = []
        while stack:
            start, remaining, residual = stack[-1]
            if remaining == 0:
                if not residual:
                    return tuple(chosen)
                stack.pop()
                if stack:
                    chosen.pop()
                continue
            if start > len(candidates) - remaining:
                stack.pop()
                if stack:
                    chosen.pop()
                continue
            stack[-1] = (start + 1, remaining, residual)
            budget.spend()
            face = candidates[start]
            edges = tuple(int(e) for e in self.geometry.face_edges[face])
            next_residual = residual.symmetric_difference(edges)
            if len(next_residual) > 4 * (remaining - 1):
                continue
            chosen.append(face)
            stack.append((start + 1, remaining - 1, next_residual))
        return None

    def _minimum(
        self,
        edge_ids: tuple[int, ...],
        candidates: tuple[int, ...],
        budget: _Budget,
        group_info: dict[str, Any],
    ) -> tuple[int, ...]:
        target = frozenset(edge_ids)
        lower = (len(target) + 3) // 4
        upper = min(self.max_weight, len(candidates))
        group_info["boundary_cardinality_lower_bound"] = lower
        group_info["searched_weight_range"] = [lower, upper]
        group_info["last_completed_weight"] = lower - 1
        for weight in range(lower, upper + 1):
            found = self._search_weight(candidates, target, weight, budget)
            if found is not None:
                group_info["minimum_face_count"] = weight
                group_info["selected_native_faces"] = list(found)
                return found
            group_info["last_completed_weight"] = weight
        if upper == len(candidates):
            raise RuntimeError("legal group has no filling in its prescribed domain")
        raise _ResourceStop("max_weight")

    def fill(
        self, syndrome: np.ndarray, sector: str = "Z_errors_X_checks"
    ) -> FillResult:
        if sector not in SECTORS:
            raise ValueError(f"unknown sector: {sector}")
        syndrome = binary_vector(syndrome, self.geometry.n_edges, "syndrome")
        if np.any(self.geometry.boundary_vertices(syndrome)):
            raise ValueError("syndrome must have even degree at every vertex")
        if int(self.geometry.winding(syndrome)) != 0:
            raise ValueError("syndrome must have zero TOTAL winding")

        capacity = _integer(self.cache_entries, "cache_entries", 0)
        group_capacity = (capacity if self._active_group_cache_entries is None else
                          self._active_group_cache_entries)
        self._trim_cache(max(capacity, group_capacity))
        key = self._fill_cache_key(syndrome, sector) if capacity else None
        if key is not None and key in self._cache:
            return self._cached_fill(key, syndrome)

        budget = _Budget(self.max_nodes)
        metadata: dict[str, Any] = {
            "frame_id": self.frame_id,
            "backend": self.backend_id,
            "geometry_fingerprint": self.geometry.fingerprint,
            "sector": sector,
            "group_order": "zero-winding singletons, then minimum-cardinality lex zero sums",
            "component_edge_order": "native coordinate lex then axis",
            "tie_order": ("sorted selected NATIVE DUAL face lists" if self.geometry.dimension == 3
                          else "sorted selected PHYSICAL face lists"),
            "trust": "complete integer combinatorial traversal; no external solver",
            "max_nodes": self.max_nodes,
            "max_weight_per_group": self.max_weight,
            "groups": [],
            "cache_hit": False,
            "group_cache_hits": 0,
            "group_cache_misses": 0,
            "cache_capacity_scope": "one shared LRU for whole fills and exact groups",
        }
        try:
            groups = self._groups(syndrome, budget)
            faces = np.zeros(self.geometry.n_faces, dtype=np.bool_)
            ranks = self.geometry.face_rank(sector)
            for positions, edge_ids in groups:
                group_info: dict[str, Any] = {
                    "component_positions": list(positions),
                    "syndrome_edge_count": len(edge_ids),
                    "start_nodes": budget.nodes,
                }
                metadata["groups"].append(group_info)
                box = self.geometry.intrinsic_box(edge_ids) if len(positions) == 1 else None
                group_info["box"] = None if box is None else [list(c) for c in box]
                native_candidates = (
                    range(self.geometry.n_faces)
                    if box is None else self.geometry.allowed_faces(box)
                )
                candidates = tuple(sorted(native_candidates, key=lambda f: int(ranks[f])))
                group_info["candidate_face_count"] = len(candidates)
                group_key = ("group", self.geometry.fingerprint, sector, candidates,
                             edge_ids, self.max_weight)
                budget.check_deadline()
                cached = self._cache.get(group_key) if group_capacity else None
                if cached is not None:
                    if not isinstance(cached, _GroupProof):
                        raise RuntimeError("cached group has an invalid proof type")
                    local_faces = self._validate_group(
                        cached.selected, edge_ids, candidates, cached.evidence)
                    self._cache.move_to_end(group_key)
                    group_info.update({
                        "group_cache_hit": True,
                        "proof_evidence_origin": "previous completed exact group; no native solve in this call",
                        "minimum_face_count": len(cached.selected),
                        "selected_native_faces": list(cached.selected),
                        "cached_proof_evidence": deepcopy(cached.evidence),
                        "native_solves_this_group": 0,
                    })
                    metadata["group_cache_hits"] += 1
                else:
                    before_solves = getattr(self, "_metrics", {}).get("solves_this_call", 0)
                    selected = tuple(self._minimum(edge_ids, candidates, budget, group_info))
                    local_faces = self._validate_group(selected, edge_ids, candidates, group_info)
                    group_info.update({
                        "group_cache_hit": False,
                        "proof_evidence_origin": "completed in this call",
                        "native_solves_this_group": (
                            getattr(self, "_metrics", {}).get("solves_this_call", 0) - before_solves),
                    })
                    if group_capacity:
                        evidence = deepcopy({name: value for name, value in group_info.items()
                                             if name not in ("component_positions", "start_nodes", "end_nodes")})
                        self._remember(group_key, _GroupProof(selected, evidence), group_capacity)
                    metadata["group_cache_misses"] += 1
                budget.check_deadline()
                faces ^= local_faces
                group_info["end_nodes"] = budget.nodes
            if not np.array_equal(self.geometry.boundary(faces), syndrome):
                raise RuntimeError("groupwise fillings do not reproduce syndrome")
        except _ResourceStop as stop:
            metadata["stop_reason"] = str(stop)
            metadata["nodes_this_call"] = budget.nodes
            metadata["canonical_filling_completed"] = False
            return FillResult(
                None, "UNKNOWN_RESOURCE", False,
                "UNRESOLVED", "UNRESOLVED", metadata,
            )

        metadata["nodes_this_call"] = budget.nodes
        metadata["canonical_filling_completed"] = True
        metadata["final_xor_face_count"] = int(np.count_nonzero(faces))
        faces.flags.writeable = False
        result = FillResult(
            faces, "CANONICAL_EXACT", True,
            "GROUPWISE_EXHAUSTIVE_MINIMUM",
            ("GROUPWISE_NATIVE_DUAL_SELECTED_LIST_EXACT" if self.geometry.dimension == 3
             else "GROUPWISE_PHYSICAL_SELECTED_LIST_EXACT"), metadata,
        )
        if key is not None:
            self._remember(key, self._copy_result(result, cache_hit=False), capacity)
        return result


class CPSATR1B(CanonicalR1B):
    """Integer CP-SAT minima followed by bounded binary lex objectives.

    Solver OPTIMAL/INFEASIBLE statuses are trusted optimization results, not
    independently checked formal proof certificates. Parity and objective
    witnesses are checked again in exact integer arithmetic.
    """

    backend_id = "cp_sat_integer_parity_lex_v1"
    solver_version_required = "9.14.6206"
    # Integer sums below 2**40 are exact in both int64 and binary64 reports.
    lex_block_bits = 40
    parity_formulation = 'linear'
    heuristic_steps = 400000

    def __init__(
        self,
        geometry: Any,
        *,
        max_nodes: int,
        max_weight: int,
        cache_entries: int = 0,
        max_time_seconds: float,
        max_solve_calls: int,
        random_seed: int,
    ) -> None:
        super().__init__(
            geometry, max_nodes=max_nodes, max_weight=max_weight,
            cache_entries=cache_entries,
        )
        if isinstance(max_time_seconds, (bool, np.bool_)):
            raise ValueError("max_time_seconds must be a positive finite number")
        self.max_time_seconds = float(max_time_seconds)
        if not math.isfinite(self.max_time_seconds) or self.max_time_seconds <= 0:
            raise ValueError("max_time_seconds must be a positive finite number")
        self.max_solve_calls = _integer(max_solve_calls, "max_solve_calls", 1)
        self.random_seed = _integer(random_seed, "random_seed", 0)
        if self.random_seed > 2**31 - 1:
            raise ValueError("random_seed must be <= 2**31-1")
        try:
            import ortools
            from ortools.sat.python import cp_model
        except ImportError as error:
            raise RuntimeError(
                "CPSATR1B requires the pinned ortools==9.14.6206 environment"
            ) from error
        if ortools.__version__ != self.solver_version_required:
            raise RuntimeError(
                f"unsupported OR-Tools version {ortools.__version__}; "
                f"expected {self.solver_version_required}"
            )
        self._cp_model = cp_model
        self.solver_version = ortools.__version__
        self._deadline: float | None = None
        self._metrics: dict[str, Any] = {}
        self._affine_bases: OrderedDict[tuple[int, ...], Any] = OrderedDict()

    def _affine_hint(self, candidates, target, budget):
        """A feasible boundary solution supplies a hint, never optimality.

        Column elimination records original-face combinations in Python ints.
        Null columns are genuine closed surfaces and can improve this hint
        without changing its boundary or restricting the optimization domain.
        """
        key=tuple(candidates)
        cached=key in self._affine_bases
        if cached:
            basis,cycles=self._affine_bases[key]
            self._affine_bases.move_to_end(key)
        else:
            basis={};cycles=[]
            for index,face in enumerate(candidates):
                budget.spend()
                value=0
                for edge in self.geometry.face_edges[face]:value^=1<<int(edge)
                combination=1<<index
                while value:
                    budget.spend();pivot=value.bit_length()-1
                    old=basis.get(pivot)
                    if old is None:
                        basis[pivot]=(value,combination);break
                    value^=old[0];combination^=old[1]
                if not value:cycles.append(combination)
            self._affine_bases[key]=(basis,tuple(cycles))
            while len(self._affine_bases)>4:self._affine_bases.popitem(last=False)
        value=0
        for edge in target:value^=1<<int(edge)
        combination=0
        while value:
            budget.spend();pivot=value.bit_length()-1
            old=basis.get(pivot)
            if old is None:raise RuntimeError('legal group has no filling in its prescribed domain')
            value^=old[0];combination^=old[1]
        weight=combination.bit_count()
        for _ in range(3):
            changed=False
            for cycle in cycles:
                budget.spend();trial=combination^cycle;size=trial.bit_count()
                if size<weight:combination,weight=trial,size;changed=True
            if not changed:break
        bits=[(combination>>index)&1 for index in range(len(candidates))]
        residual=set()
        for face,bit in zip(candidates,bits):
            if bit:residual.symmetric_difference_update(map(int,self.geometry.face_edges[face]))
        if residual!=set(target):raise RuntimeError('affine hint failed exact boundary verification')
        return bits,{'basis_cache_hit':cached,'basis_rank':len(basis),
                     'closed_cycles':len(cycles),'hint_weight':weight,
                     'role':'feasible witness/hint only; not an optimality claim'}

    def _groups(
        self, syndrome: np.ndarray, budget: _Budget
    ) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
        budget.deadline = self._deadline
        budget.check_deadline()
        groups = super()._groups(syndrome, budget)
        budget.check_deadline()
        return groups

    def _configure_solver(self,solver,record):
        """Optional exact native strategy; the original default is unchanged."""
        return None

    def _solve(
        self, model: Any, record: dict[str, Any], budget: _Budget,
        *,incumbent_verifier=None,
    ) -> tuple[Any, Any]:
        budget.check_deadline()
        if self._metrics["solves_this_call"] >= self.max_solve_calls:
            record["status"] = "NOT_RUN_SOLVE_CALL_CAP"
            raise _ResourceStop("max_solve_calls")
        remaining = self._deadline - perf_counter()
        if remaining <= 0:
            record["status"] = "NOT_RUN_DEADLINE"
            raise _ResourceStop("max_time_seconds")
        solver = self._cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = remaining
        solver.parameters.num_search_workers = 1
        solver.parameters.random_seed = self.random_seed
        solver.parameters.log_search_progress = False
        self._configure_solver(solver,record)
        self._metrics["solves_this_call"] += 1
        status = solver.solve(model)
        record.update({
            "status": solver.status_name(status),
            "solver_walltime_seconds": float(solver.wall_time),
            "native_conflicts": int(solver.num_conflicts),
            "native_branches": int(solver.num_branches),
        })
        self._metrics["solver_walltime_this_call"] += float(solver.wall_time)
        self._metrics["conflicts_this_call"] += int(solver.num_conflicts)
        self._metrics["branches_this_call"] += int(solver.num_branches)
        if status in (self._cp_model.FEASIBLE,self._cp_model.OPTIMAL):
            objective=float(solver.objective_value);bound=float(solver.best_objective_bound)
            record['reported_objective']=objective if math.isfinite(objective) else None
            record['reported_best_bound']=bound if math.isfinite(bound) else None
            if incumbent_verifier is not None:
                # Preserve a checked feasible witness even when the cooperative
                # deadline expires immediately after the native solver returns.
                record['incumbent_witness']=incumbent_verifier(solver)
                record['incumbent_does_not_complete_canonical_tie']=True
                record['reported_primal_minus_bound']=(objective-bound
                    if math.isfinite(objective) and math.isfinite(bound) else None)
        budget.check_deadline()
        if status == self._cp_model.MODEL_INVALID:
            raise RuntimeError("CP-SAT rejected the integer parity model")
        return solver, status

    def _witness(
        self,
        solver: Any,
        variables: list[Any],
        candidates: tuple[int, ...],
        target: frozenset[int],
        expected_weight: int | None,
        prefix: dict[int, int],
    ) -> tuple[list[int], int]:
        values = [solver.value(variable) for variable in variables]
        if any(
            not isinstance(value, (int, np.integer)) or value not in (0, 1)
            for value in values
        ):
            raise RuntimeError("CP-SAT witness is not a binary integer vector")
        bits = [int(value) for value in values]
        if any(bits[index] != value for index, value in prefix.items()):
            raise RuntimeError("CP-SAT witness violates its fixed lex prefix")
        objective = sum(bits)
        if expected_weight is not None and objective != expected_weight:
            raise RuntimeError("CP-SAT witness has the wrong integer face count")
        if objective > self.max_weight:
            raise RuntimeError("CP-SAT witness violates the face-count cap")
        residual: set[int] = set()
        for face, value in zip(candidates, bits):
            if value:
                residual.symmetric_difference_update(
                    int(e) for e in self.geometry.face_edges[face]
                )
        if residual != target:
            raise RuntimeError("CP-SAT witness fails independent exact GF(2) parity")
        return bits, objective

    def _minimum(
        self,
        edge_ids: tuple[int, ...],
        candidates: tuple[int, ...],
        budget: _Budget,
        group_info: dict[str, Any],
    ) -> tuple[int, ...]:
        cp = self._cp_model
        if type(self.lex_block_bits) is not int or not 1<=self.lex_block_bits<=40:
            raise ValueError('lex blocks must contain 1 through40 bits')
        if self.parity_formulation not in ('linear','facets','xor'):
            raise ValueError('unsupported exact parity formulation')
        budget.check_deadline()
        target = frozenset(edge_ids)
        group_info.update({
            "minimum_solve_status": "NOT_RUN",
            "lex_checks": [],
            "objective_witness_parity_verified": False,
            "lex_completed": False,
            "tie_algorithm": "fixed_cardinality_binary_blocks_v1",
            "lex_block_bits": self.lex_block_bits,
            "parity_formulation": self.parity_formulation,
        })
        if len(target) > 4 * min(self.max_weight, len(candidates)):
            group_info["minimum_solve_status"] = "WEIGHT_CAP_REJECTED_BY_BOUNDARY_BOUND"
            raise _ResourceStop("max_weight")

        model_started=perf_counter();model = cp.CpModel()
        variables: list[Any] = []
        incident: dict[int, list[Any]] = {}
        for index, face in enumerate(candidates):
            budget.spend()
            variable = model.new_bool_var(f"f_{index}")
            variables.append(variable)
            for edge in self.geometry.face_edges[face]:
                incident.setdefault(int(edge), []).append(variable)
        parity_started=perf_counter();facet_count=0
        for edge in sorted(set(incident) | target):
            budget.spend()
            row = incident.get(edge, [])
            bit = int(edge in target)
            if not row:
                model.add(False)
                continue
            if self.parity_formulation=='linear':
                parity=model.new_int_var(0,(len(row)-bit)//2,f'k_{edge}')
                model.add(sum(row)-2*parity==bit)
                if bit:model.add(sum(row)>=1)
            elif self.parity_formulation=='xor':
                model.add_bool_xor(row if bit else [row[0].Not(),*row[1:]])
                if bit:model.add(sum(row)>=1)
            else:
                for coefficients,lower in _parity_facets(len(row),bit):
                    budget.spend();model.add(sum(c*v for c,v in zip(coefficients,row))>=lower)
                    facet_count+=1
        group_info.update(parity_facet_count=facet_count,parity_build_seconds=perf_counter()-parity_started)
        total = sum(variables)
        model.add(total >= (len(target)+3)//4)
        model.add(total <= min(self.max_weight, len(candidates)))
        hint,hint_info=self._affine_hint(candidates,target,budget)
        group_info['affine_hint']=hint_info
        from mip_frame import improve_feasible_hint
        hint_steps=min(self.heuristic_steps,400000,max(0,(budget.limit-budget.nodes)//4))
        hint,local_info=improve_feasible_hint(self.geometry,candidates,hint,budget,
            seed=self.random_seed,steps=hint_steps)
        group_info['local_surface_hint']=local_info
        if sum(hint)<=self.max_weight:
            model.add(total<=sum(hint))
            for variable,value in zip(variables,hint):model.add_hint(variable,value)
        model.minimize(total)
        budget.check_deadline()
        problem_error = model.validate()
        if problem_error:
            raise RuntimeError(f"invalid CP-SAT parity model: {problem_error}")
        group_info['minimum_model_build_seconds']=perf_counter()-model_started
        budget.check_deadline()

        minimum_record: dict[str, Any] = {"phase": "minimum"}
        group_info["minimum_solve"] = minimum_record
        def verify_incumbent(solver):
            incumbent,area=self._witness(solver,variables,candidates,target,None,{})
            if float(solver.objective_value)!=float(area):
                raise RuntimeError('reported feasible objective differs from exact integer witness')
            return {'selected_native_faces':[int(f) for f,b in zip(candidates,incumbent) if b],
                    'face_count':area,'exact_boundary_verified':True,'objective_value_verified':True,
                    'role':'Feasible minimum-phase incumbent only; not a canonical result'}
        try:
            solver, status = self._solve(model, minimum_record, budget,incumbent_verifier=verify_incumbent)
        finally:
            group_info["minimum_solve_status"] = minimum_record.get(
                "status", "NOT_COMPLETED_RESOURCE"
            )
        if status != cp.OPTIMAL:
            if status == cp.INFEASIBLE:
                raise _ResourceStop("cp_sat_infeasible_with_weight_cap")
            raise _ResourceStop("cp_sat_minimum_not_optimal")
        bits, minimum = self._witness(
            solver, variables, candidates, target, None, {}
        )
        if not math.isclose(
            float(solver.objective_value), minimum, rel_tol=0.0, abs_tol=1e-9
        ):
            raise RuntimeError("reported CP-SAT objective differs from integer witness")
        if not math.isclose(
            float(solver.best_objective_bound), minimum, rel_tol=0.0, abs_tol=1e-9
        ):
            raise RuntimeError("CP-SAT OPTIMAL bound differs from integer witness")
        group_info.update({
            "minimum_face_count": minimum,
            "objective_witness_parity_verified": True,
            "solver_objective": float(solver.objective_value),
            "solver_best_bound": float(solver.best_objective_bound),
        })
        budget.check_deadline()
        model.clear_objective()
        model.add(total == minimum)
        prefix: dict[int, int] = {}
        selected: list[int] = []
        for start in range(0,len(candidates),self.lex_block_bits):
            if len(selected) == minimum:
                break
            budget.spend()
            end=min(len(candidates),start+self.lex_block_bits)
            block=variables[start:end]
            coefficients=[1<<(len(block)-1-index) for index in range(len(block))]
            score=sum(c*v for c,v in zip(coefficients,block))
            model.clear_objective();model.maximize(score)
            model.clear_hints()
            for variable,value in zip(variables,bits):model.add_hint(variable,value)
            record: dict[str, Any] = {
                "phase": "lex_binary_block",
                "candidate_positions": [start,end],
                "native_faces": [int(face) for face in candidates[start:end]],
                "coefficient_bits": len(block),
                "maximum_integer_objective": (1<<len(block))-1,
            }
            group_info["lex_checks"].append(record)
            solver, status = self._solve(model, record, budget)
            if status!=cp.OPTIMAL:
                raise _ResourceStop("cp_sat_lex_not_decided")
            bits,_=self._witness(solver,variables,candidates,target,minimum,prefix)
            integer_score=sum(c*b for c,b in zip(coefficients,bits[start:end]))
            if float(solver.objective_value)!=float(integer_score) or float(solver.best_objective_bound)!=float(integer_score):
                raise RuntimeError('CP-SAT block objective/bound differs from exact integer witness')
            record.update(objective_witness=integer_score,solver_objective=float(solver.objective_value),
                          solver_best_bound=float(solver.best_objective_bound),
                          decisions=bits[start:end])
            for index in range(start,end):
                budget.spend();value=bits[index];prefix[index]=value
                model.add(variables[index]==value)
                if value:selected.append(candidates[index])
            budget.check_deadline()

        if len(selected) != minimum:
            raise RuntimeError("lex prefix did not select the known minimum face count")
        final = np.zeros(self.geometry.n_faces, dtype=np.bool_)
        final[np.asarray(selected, dtype=np.int64)] = True
        if not np.array_equal(self.geometry.boundary(final), self._mask(edge_ids)):
            raise RuntimeError("completed CP-SAT lex witness fails exact parity")
        group_info.update({
            "selected_native_faces": list(selected),
            "lex_completed": True,
            "fixed_zero_suffix": len(candidates) - len(prefix),
        })
        budget.check_deadline()
        return tuple(selected)

    def _decorate(
        self, result: FillResult, started: float, *, cache_hit: bool
    ) -> FillResult:
        metadata = deepcopy(result.metadata)
        if perf_counter() >= self._deadline:
            metadata["stop_reason"] = "max_time_seconds"
            metadata["completed_outside_wall_budget"] = result.exact
            metadata["canonical_filling_completed"] = False
            result = FillResult(
                None, "UNKNOWN_RESOURCE", False,
                "UNRESOLVED", "UNRESOLVED", metadata,
            )
        metadata.update({
            "backend": self.backend_id,
            "solver_name": "OR-Tools CP-SAT",
            "solver_version": self.solver_version,
            "trust": (
                "trusted pinned integer solver OPTIMAL/INFEASIBLE statuses; "
                "independent exact parity/objective witnesses; "
                "NOT an independently checked formal optimality certificate"
            ),
            "node_budget_scope": "shared Python grouping/model-build/lex work, not native CP branches",
            "native_worker_count": 1,
            "random_seed": self.random_seed,
            "max_solve_calls": self.max_solve_calls,
            "max_time_seconds": self.max_time_seconds,
            "deadline_scope": "whole fill with cooperative checks, including validation/build; not OS preemption",
            "group_records_scope": (
                "cached proof evidence, not current-call costs"
                if cache_hit else (
                    "current-fill assembly and costs; cached_proof_evidence is historical, not a native solve in this call"
                    if metadata.get("group_cache_hits") else "current-fill proof and cost evidence")
            ),
            "cache_hit": cache_hit,
            "walltime_this_call": perf_counter() - started,
            **self._metrics,
        })
        if cache_hit:
            metadata["nodes_this_call"] = 0
        trivial_empty = result.exact and not metadata["groups"]
        if trivial_empty:
            minimum_status = "TRIVIAL_EMPTY_MINIMUM"
            tie_status = "TRIVIAL_EMPTY_SELECTED_LIST"
            metadata["minimum_and_tie_evidence"] = "TRIVIAL_EMPTY_NO_SOLVER_CLAIM"
        elif result.exact:
            minimum_status = "CP_SAT_OPTIMAL"
            tie_status = ("CP_SAT_NATIVE_DUAL_SELECTED_LIST_COMPLETE" if self.geometry.dimension == 3
                          else "CP_SAT_PHYSICAL_SELECTED_LIST_COMPLETE")
            metadata["minimum_and_tie_evidence"] = "TRUSTED_CP_SAT_INTEGER_STATUSES"
        else:
            minimum_status = "UNRESOLVED"
            tie_status = "UNRESOLVED"
            metadata["minimum_and_tie_evidence"] = "UNRESOLVED"
        return FillResult(
            result.faces, result.status, result.parity_verified,
            minimum_status, tie_status, metadata,
        )

    def fill(
        self, syndrome: np.ndarray, sector: str = "Z_errors_X_checks"
    ) -> FillResult:
        started = perf_counter()
        self._deadline = started + self.max_time_seconds
        self._metrics = {
            "solves_this_call": 0,
            "solver_walltime_this_call": 0.0,
            "conflicts_this_call": 0,
            "branches_this_call": 0,
            "mip_nodes_this_call": 0,
        }
        if sector not in SECTORS:
            raise ValueError(f"unknown sector: {sector}")
        syndrome = binary_vector(syndrome, self.geometry.n_edges, "syndrome")
        cache_entries = _integer(self.cache_entries, "cache_entries", 0)
        self._trim_cache(cache_entries)
        key = self._fill_cache_key(syndrome, sector) if cache_entries else None
        if key is not None and key in self._cache:
            result = self._cached_fill(key, syndrome)
            return self._decorate(result, started, cache_hit=True)
        previous_group_capacity = self._active_group_cache_entries
        self._active_group_cache_entries = cache_entries
        self.cache_entries = 0
        try:
            result = super().fill(syndrome, sector)
        finally:
            self.cache_entries = cache_entries
            self._active_group_cache_entries = previous_group_capacity
        result = self._decorate(result, started, cache_hit=False)
        if result.exact and cache_entries:
            self._remember(key, self._copy_result(result, cache_hit=False), cache_entries)
        return result
