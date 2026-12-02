"""Original-label continuous-time heat-bath reference process."""
from __future__ import annotations

from dataclasses import asdict, dataclass
import json
import math
from numbers import Integral
from pathlib import Path
import sys
from typing import Any

import numpy as np

from geometry import Geometry4D, binary_vector

VERSION = "proposal-ctmc-v1"


def _index(value, size: int, name: str) -> int:
    if isinstance(value, (bool, np.bool_)) or not isinstance(value, Integral):
        raise ValueError(f"{name} must be an integer index")
    value = int(value)
    if not 0 <= value < size:
        raise ValueError(f"{name} outside geometry")
    return value


def _positive(value: float, name: str, *, zero: bool = False) -> float:
    if isinstance(value, (bool, np.bool_)):
        raise ValueError(f"{name} must be a finite number")
    result = float(value)
    if not math.isfinite(result) or result < 0 or (result == 0 and not zero):
        raise ValueError(f"invalid {name}")
    return result


def acceptance_probability(delta: float) -> float:
    delta = float(delta)
    if not math.isfinite(delta):
        raise ValueError("nonfinite energy increment")
    if delta >= 0:
        x = math.exp(-delta)
        return x / (1.0 + x)
    return 1.0 / (1.0 + math.exp(delta))


@dataclass
class CSSState:
    errors: np.ndarray
    syndromes: np.ndarray

    @classmethod
    def from_fillings(cls, geometry: Geometry4D, z_primal, x_dual) -> "CSSState":
        errors = np.stack([
            binary_vector(z_primal, geometry.n_faces, "Z error faces"),
            binary_vector(x_dual, geometry.n_faces, "X dual error faces"),
        ])
        return cls(errors.copy(), np.stack([geometry.boundary(e) for e in errors]))

    def validate(self, geometry: Geometry4D) -> None:
        if self.errors.shape != (2, geometry.n_faces) or self.syndromes.shape != (2, geometry.n_edges):
            raise ValueError("state shape differs from geometry")
        for sector in range(2):
            error = binary_vector(self.errors[sector], geometry.n_faces, "error")
            syndrome = binary_vector(self.syndromes[sector], geometry.n_edges, "syndrome")
            if not np.array_equal(geometry.boundary(error), syndrome):
                raise ValueError("syndrome is not boundary of error")


@dataclass(frozen=True)
class PendingEvent:
    time: float
    sector: int
    native_face: int
    physical_face: int
    uniform: float


@dataclass(frozen=True)
class AdvanceResult:
    complete: bool
    reached_time: float
    proposals_this_call: int
    reason: str


class ProposalCTMC:
    def __init__(self, geometry: Geometry4D, state: CSSState, w_X: float,
                 w_Z: float, gamma: float, rng: np.random.Generator,
                 *, binding: dict[str, Any] | None = None,
                 check_penalties=None):
        self.geometry = geometry
        state.validate(geometry)
        self.state = CSSState(state.errors.copy(), state.syndromes.copy())
        self.w_X = _positive(w_X, "w_X", zero=True)
        self.w_Z = _positive(w_Z, "w_Z", zero=True)
        if not all(math.isfinite(4 * w) for w in (self.w_X, self.w_Z)):
            raise ValueError("penalty is outside floating-point energy range")
        if any(acceptance_probability(4 * w) == 0 for w in (self.w_X, self.w_Z)):
            raise ValueError("positive uphill heat-bath rate underflows in this reference kernel")
        self.check_penalties = None
        if check_penalties is not None:
            profile = np.asarray(check_penalties)
            if (profile.shape != (2, geometry.n_edges) or profile.dtype.kind not in "fiu"
                    or not np.all(np.isfinite(profile)) or np.any(profile < 0)):
                raise ValueError("check_penalties needs two finite nonnegative native-edge profiles")
            profile = profile.astype(float, copy=True)
            upper = np.sum(profile[:, geometry.face_edges], axis=2)
            if not np.all(np.isfinite(upper)) or np.any(upper > 700):
                raise ValueError("profile uphill rates exceed reliable floating-point range")
            profile.flags.writeable = False
            self.check_penalties = profile
        self.gamma = _positive(gamma, "gamma")
        self.total_proposal_rate = 2 * geometry.n_faces * self.gamma
        if not math.isfinite(self.total_proposal_rate):
            raise ValueError("proposal clock overflow")
        if not math.isfinite(1.0 / self.total_proposal_rate):
            raise ValueError("proposal waiting-time scale overflow")
        if type(rng.bit_generator).__name__ != "PCG64":
            raise ValueError("v0.1 replay requires explicit PCG64")
        self.rng = rng
        self.binding = json.loads(json.dumps(binding or {}, allow_nan=False))
        self.time = 0.0
        self.proposals = 0
        self.accepted = 0
        self.pending: PendingEvent | None = None
        self.resume_history: list[dict[str, Any]] = []

    def energy_delta(self, sector: int, native_face: int) -> float:
        sector = _index(sector, 2, "sector")
        native_face = _index(native_face, self.geometry.n_faces, "native face")
        if self.check_penalties is not None:
            edges = self.geometry.face_edges[native_face]
            signs = 1 - 2 * self.state.syndromes[sector, edges].astype(np.int8)
            return float(np.dot(self.check_penalties[sector, edges], signs))
        occupied = int(self.state.syndromes[sector, self.geometry.face_edges[native_face]].sum())
        return (self.w_X if sector == 0 else self.w_Z) * (4 - 2 * occupied)

    def _schedule(self) -> None:
        wait = float(self.rng.exponential(1.0 / self.total_proposal_rate))
        event_time = self.time + wait
        if not math.isfinite(event_time) or event_time <= self.time:
            raise ArithmeticError("floating-point event clock cannot advance")
        label = int(self.rng.integers(2 * self.geometry.n_faces))
        sector, physical = divmod(label, self.geometry.n_faces)
        native = physical if sector == 0 else int(self.geometry.physical_to_dual[physical])
        self.pending = PendingEvent(event_time, sector, native, physical, float(self.rng.random()))

    def apply_proposal(self, sector: int, native_face: int, uniform: float) -> bool:
        sector = _index(sector, 2, "sector")
        native_face = _index(native_face, self.geometry.n_faces, "native face")
        if isinstance(uniform, (bool, np.bool_)) or not math.isfinite(uniform) or not 0 <= uniform < 1:
            raise ValueError("proposal uniform outside [0,1)")
        probability = acceptance_probability(self.energy_delta(sector, native_face))
        accepted = uniform < probability
        self.proposals += 1
        if accepted:
            self.state.errors[sector, native_face] ^= True
            self.state.syndromes[sector, self.geometry.face_edges[native_face]] ^= True
            self.accepted += 1
        return accepted

    def advance_to(self, target: float, *, max_proposals: int) -> AdvanceResult:
        target = _positive(target, "target time", zero=True)
        if target < self.time:
            raise ValueError("cannot move the physical clock backwards")
        if isinstance(max_proposals, bool) or not isinstance(max_proposals, int) or max_proposals < 0:
            raise ValueError("max_proposals must be a nonnegative integer")
        processed = 0
        if self.pending is None:
            self._schedule()
        while self.pending.time <= target:
            if processed == max_proposals:
                return AdvanceResult(False, self.time, processed, "PROPOSAL_BUDGET")
            event = self.pending
            self.time = event.time
            self.apply_proposal(event.sector, event.native_face, event.uniform)
            processed += 1
            self.pending = None
            self._schedule()
        self.time = target
        return AdvanceResult(True, self.time, processed, "COMPLETE")

    def save_checkpoint(self, path: str | Path, *, overwrite: bool = False) -> None:
        path = Path(path)
        metadata = {
            "version": VERSION, "geometry": self.geometry.fingerprint,
            "w_X": self.w_X, "w_Z": self.w_Z, "gamma": self.gamma,
            "time": self.time, "proposals": self.proposals, "accepted": self.accepted,
            "pending": asdict(self.pending) if self.pending else None,
            "rng": self.rng.bit_generator.state, "binding": self.binding,
            "numpy_version": np.__version__,
            "python_version": sys.version.split()[0],
            "resume_history": self.resume_history,
        }
        if self.check_penalties is not None:
            metadata["check_penalties"] = self.check_penalties.tolist()
        mode = "wb" if overwrite else "xb"
        with path.open(mode) as stream:
            np.savez_compressed(stream, errors=self.state.errors, syndromes=self.state.syndromes,
                                metadata=np.array(json.dumps(metadata, allow_nan=False)))

    @classmethod
    def load_checkpoint(cls, path: str | Path, geometry: Geometry4D,
                        *, expected_binding: dict[str, Any]) -> "ProposalCTMC":
        with np.load(path, allow_pickle=False) as data:
            if set(data.files) != {"errors", "syndromes", "metadata"}:
                raise ValueError("unexpected checkpoint arrays")
            metadata = json.loads(str(data["metadata"].item()))
            errors = data["errors"].copy()
            syndromes = data["syndromes"].copy()
        if metadata["version"] != VERSION or metadata["geometry"] != geometry.fingerprint:
            raise ValueError("checkpoint algorithm/geometry mismatch")
        if (metadata["numpy_version"] != np.__version__ or metadata["python_version"] != sys.version.split()[0]
                or metadata["binding"] != expected_binding):
            raise ValueError("checkpoint runtime/protocol binding mismatch")
        rng = np.random.Generator(np.random.PCG64(0))
        rng.bit_generator.state = metadata["rng"]
        result = cls(geometry, CSSState(errors, syndromes), metadata["w_X"],
                     metadata["w_Z"], metadata["gamma"], rng, binding=expected_binding,
                     check_penalties=metadata.get("check_penalties"))
        result.time = _positive(metadata["time"], "checkpoint time", zero=True)
        result.resume_history = metadata.get("resume_history", [])
        if not isinstance(result.resume_history, list) or not all(isinstance(x, dict) for x in result.resume_history):
            raise ValueError("invalid resume history")
        for name in ("proposals", "accepted"):
            value = metadata[name]
            if isinstance(value, bool) or not isinstance(value, int) or value < 0:
                raise ValueError("invalid checkpoint counters")
            setattr(result, name, value)
        if result.accepted > result.proposals:
            raise ValueError("accepted counter exceeds proposals")
        if metadata["pending"] is not None:
            event = PendingEvent(**metadata["pending"])
            sector = _index(event.sector, 2, "pending sector")
            native = _index(event.native_face, geometry.n_faces, "pending native face")
            physical = _index(event.physical_face, geometry.n_faces, "pending physical face")
            if (isinstance(event.time, bool) or not math.isfinite(event.time) or event.time <= result.time or
                    isinstance(event.uniform, bool) or not math.isfinite(event.uniform) or not 0 <= event.uniform < 1):
                raise ValueError("invalid pending event")
            expected = native if sector == 0 else int(geometry.dual_to_physical[native])
            if expected != physical:
                raise ValueError("pending physical/dual label mismatch")
            result.pending = PendingEvent(float(event.time), sector, native, physical, float(event.uniform))
        return result
