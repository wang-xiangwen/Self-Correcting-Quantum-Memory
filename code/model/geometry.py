"""Periodic four-dimensional cubical chains over GF(2)."""

from __future__ import annotations

from itertools import combinations, product
import hashlib
import json
from numbers import Integral
from typing import Iterable, Sequence

import numpy as np


SECTORS = ("Z_errors_X_checks", "X_errors_Z_checks")
ORDER_ID = "coordinate_lex_then_orientation_lex_v1"
DUAL_MAP_ID = "shift_y_by_J_complement_v1"


def binary_vector(values, size: int, name: str = "chain") -> np.ndarray:
    """Validate a one-dimensional binary chain without rounding or coercion."""
    array = np.asarray(values)
    if array.shape != (size,) or array.dtype.kind not in "biu":
        raise ValueError(f"{name} must be a binary integer vector of length {size}")
    if np.any((array != 0) & (array != 1)):
        raise ValueError(f"{name} contains a value outside {{0, 1}}")
    return array.astype(np.bool_, copy=False)


def _integer(value, name: str) -> int:
    if isinstance(value, (bool, np.bool_)) or not isinstance(value, Integral):
        raise ValueError(f"{name} must be an integer")
    return int(value)


class Geometry4D:
    dimension = 4
    order_id = ORDER_ID
    dual_map_version = DUAL_MAP_ID
    face_orientations = tuple(combinations(range(4), 2))

    def __init__(self, L: int, *, allow_test_sizes: bool = False,
                 max_geometry_bytes: int = 268435456):
        self.L = _integer(L, "L")
        if not isinstance(allow_test_sizes, bool):
            raise ValueError("allow_test_sizes must be boolean")
        if self.L < (3 if allow_test_sizes else 5):
            raise ValueError("L must be at least 5 (at least 3 for explicit test geometry)")
        self.n_vertices = self.L**self.dimension
        self.n_edges = self.dimension * self.n_vertices
        self.n_faces = len(self.face_orientations) * self.n_vertices
        max_geometry_bytes = _integer(max_geometry_bytes, "max_geometry_bytes")
        if max_geometry_bytes <= 0 or 4096 * self.n_vertices > max_geometry_bytes:
            raise ValueError("geometry exceeds conservative allocation work cap before construction")
        self.geometry_allocation_estimate = 4096 * self.n_vertices
        self._orientation_index = {
            orientation: i for i, orientation in enumerate(self.face_orientations)
        }
        self._coords = np.asarray(
            list(product(range(self.L), repeat=self.dimension)), dtype=np.int64
        )
        self.edge_vertices = np.empty((self.n_edges, 2), dtype=np.int64)
        self.face_edges = np.empty((self.n_faces, 4), dtype=np.int64)
        self.dual_to_physical = np.empty(self.n_faces, dtype=np.int64)
        self._primal_rank = np.arange(self.n_faces, dtype=np.int64)
        for vertex, coord_array in enumerate(self._coords):
            coord = tuple(int(v) for v in coord_array)
            for axis in range(self.dimension):
                endpoint = list(coord)
                endpoint[axis] = (endpoint[axis] + 1) % self.L
                self.edge_vertices[self.dimension * vertex + axis] = (
                    vertex,
                    self.vertex_id(endpoint),
                )
            for orientation_index, (a, b) in enumerate(self.face_orientations):
                face = len(self.face_orientations) * vertex + orientation_index
                plus_a, plus_b = list(coord), list(coord)
                plus_a[a] = (plus_a[a] + 1) % self.L
                plus_b[b] = (plus_b[b] + 1) % self.L
                self.face_edges[face] = (
                    self.edge_id(coord, a),
                    self.edge_id(plus_a, b),
                    self.edge_id(plus_b, a),
                    self.edge_id(coord, b),
                )
                shifted = list(coord)
                shifted[a] = (shifted[a] + 1) % self.L
                shifted[b] = (shifted[b] + 1) % self.L
                complement = tuple(axis for axis in range(self.dimension) if axis not in (a, b))
                self.dual_to_physical[face] = (self.face_id(shifted, complement)
                    if self.dimension == 4 else self.edge_id(shifted, complement[0]))
        self.physical_to_dual = np.empty(self.n_faces, dtype=np.int64)
        if np.unique(self.dual_to_physical).size != self.n_faces:
            raise RuntimeError("shifted dual face map is not a bijection")
        self.physical_to_dual[self.dual_to_physical] = self._primal_rank
        incidence = [[] for _ in range(self.n_edges)]
        for face, edges in enumerate(self.face_edges):
            for edge in edges:
                incidence[int(edge)].append(face)
        if any(len(faces) != 2 * (self.dimension - 1) for faces in incidence):
            raise RuntimeError("incorrect edge-face incidence degree")
        self.edge_faces = np.asarray(incidence, dtype=np.int64)
        self._winding_edges = tuple(
            np.asarray(
                [
                    self.dimension * vertex + axis
                    for vertex, coord in enumerate(self._coords)
                    if int(coord[axis]) == self.L - 1
                ],
                dtype=np.int64,
            )
            for axis in range(self.dimension)
        )
        self._homology_faces = tuple(
            np.asarray(
                [
                    len(self.face_orientations) * vertex + orientation_index
                    for vertex, coord in enumerate(self._coords)
                    if int(coord[a]) == self.L - 1
                    and int(coord[b]) == self.L - 1
                ],
                dtype=np.int64,
            )
            for orientation_index, (a, b) in enumerate(self.face_orientations)
        )
        descriptor = {
            "dimension": self.dimension,
            "L": self.L,
            "order": ORDER_ID,
            "dual_map": self.dual_map_version,
            "homology": "orientation_lex_two_cut_cocycles_v1",
        }
        self.fingerprint = hashlib.sha256(
            json.dumps(descriptor, sort_keys=True, separators=(",", ":")).encode()
        ).hexdigest()
        for array in (
            self._coords,
            self.edge_vertices,
            self.face_edges,
            self.edge_faces,
            self.dual_to_physical,
            self.physical_to_dual,
            self._primal_rank,
            *self._winding_edges,
            *self._homology_faces,
        ):
            array.setflags(write=False)

    def _coordinate(self, coords: Sequence[int]) -> tuple[int, int, int, int]:
        try:
            values = tuple(coords)
        except TypeError as exc:
            raise ValueError("coordinates must have dimension-many integer entries") from exc
        if len(values) != self.dimension:
            raise ValueError("coordinates must have dimension-many integer entries")
        return tuple(_integer(v, "coordinate") % self.L for v in values)

    def _axis(self, axis) -> int:
        result = _integer(axis, "axis")
        if not 0 <= result < self.dimension:
            raise ValueError("axis outside geometry dimension")
        return result

    def _orientation(self, orientation: Sequence[int], size: int) -> tuple[int, ...]:
        try:
            result = tuple(sorted(self._axis(v) for v in orientation))
        except TypeError as exc:
            raise ValueError(f"orientation must contain {size} distinct axes") from exc
        if len(result) != size or len(set(result)) != size:
            raise ValueError(f"orientation must contain {size} distinct axes")
        return result

    @staticmethod
    def _index(value, size: int, name: str) -> int:
        result = _integer(value, name)
        if not 0 <= result < size:
            raise ValueError(f"{name} is outside 0..{size - 1}")
        return result

    def vertex_id(self, coords: Sequence[int]) -> int:
        result = 0
        for value in self._coordinate(coords):
            result = result * self.L + value
        return result

    def vertex_coords(self, vertex: int) -> tuple[int, int, int, int]:
        index = self._index(vertex, self.n_vertices, "vertex")
        return tuple(int(value) for value in self._coords[index])

    def edge_id(self, coords: Sequence[int], axis: int) -> int:
        return self.dimension * self.vertex_id(coords) + self._axis(axis)

    def face_id(self, coords: Sequence[int], orientation: Sequence[int]) -> int:
        orient = self._orientation(orientation, 2)
        return len(self.face_orientations) * self.vertex_id(coords) + self._orientation_index[orient]

    def edge_label(self, edge: int) -> tuple[tuple[int, int, int, int], int]:
        index = self._index(edge, self.n_edges, "edge")
        vertex, axis = divmod(index, self.dimension)
        return self.vertex_coords(vertex), axis

    def face_label(
        self, face: int
    ) -> tuple[tuple[int, int, int, int], tuple[int, int]]:
        index = self._index(face, self.n_faces, "face")
        vertex, orientation = divmod(index, len(self.face_orientations))
        return self.vertex_coords(vertex), self.face_orientations[orientation]

    def face_rank(self, sector: str) -> np.ndarray:
        if sector == SECTORS[0]:
            return self._primal_rank
        if sector == SECTORS[1]:
            return self.dual_to_physical
        raise ValueError(f"unknown sector {sector!r}")

    def boundary(self, faces) -> np.ndarray:
        chain = binary_vector(faces, self.n_faces, "faces")
        result = np.zeros(self.n_edges, dtype=np.bool_)
        selected = self.face_edges[np.flatnonzero(chain)].ravel()
        np.logical_xor.at(result, selected, True)
        return result

    def boundary_vertices(self, edges) -> np.ndarray:
        chain = binary_vector(edges, self.n_edges, "edges")
        result = np.zeros(self.n_vertices, dtype=np.bool_)
        selected = self.edge_vertices[np.flatnonzero(chain)].ravel()
        np.logical_xor.at(result, selected, True)
        return result

    def winding(self, edges) -> int:
        chain = binary_vector(edges, self.n_edges, "edges")
        if np.any(self.boundary_vertices(chain)):
            raise ValueError("winding requires an even edge chain")
        return sum(
            (int(np.count_nonzero(chain[cut])) & 1) << axis
            for axis, cut in enumerate(self._winding_edges)
        )

    def homology(self, faces) -> int:
        chain = binary_vector(faces, self.n_faces, "faces")
        if np.any(self.boundary(chain)):
            raise ValueError("homology requires a closed face chain")
        return sum(
            (int(np.count_nonzero(chain[cut])) & 1) << orientation
            for orientation, cut in enumerate(self._homology_faces)
        )

    def component_edges(self, syndrome) -> list[tuple[int, ...]]:
        chain = binary_vector(syndrome, self.n_edges, "syndrome")
        selected = [int(edge) for edge in np.flatnonzero(chain)]
        by_vertex: dict[int, list[int]] = {}
        for edge in selected:
            for vertex in self.edge_vertices[edge]:
                by_vertex.setdefault(int(vertex), []).append(edge)
        unseen = set(selected)
        components = []
        while unseen:
            first = min(unseen)
            unseen.remove(first)
            stack = [first]
            component = []
            while stack:
                edge = stack.pop()
                component.append(edge)
                for vertex in self.edge_vertices[edge]:
                    for neighbor in by_vertex[int(vertex)]:
                        if neighbor in unseen:
                            unseen.remove(neighbor)
                            stack.append(neighbor)
            components.append(tuple(sorted(component)))
        return sorted(components)

    def _edge_ids(self, edge_ids: Iterable[int]) -> tuple[int, ...]:
        try:
            result = tuple(
                self._index(edge, self.n_edges, "edge") for edge in edge_ids
            )
        except TypeError as exc:
            raise ValueError("edge_ids must be an iterable of edge indices") from exc
        if not result:
            raise ValueError("intrinsic_box requires a nonempty edge support")
        if len(set(result)) != len(result):
            raise ValueError("edge_ids contains duplicates")
        return result

    def intrinsic_box(self, edge_ids: Iterable[int]):
        selected = self._edge_ids(edge_ids)
        vertices = np.unique(self.edge_vertices[list(selected)].ravel())
        box = []
        for axis in range(self.dimension):
            projection = sorted({int(self._coords[v, axis]) for v in vertices})
            gaps = [
                (projection[(i + 1) % len(projection)] - value) % self.L
                if len(projection) > 1
                else self.L
                for i, value in enumerate(projection)
            ]
            gap = max(gaps)
            length = self.L - gap
            if 2 * length >= self.L:
                return None
            gap_index = gaps.index(gap)
            start = projection[(gap_index + 1) % len(projection)]
            box.append((start, length))
        return tuple(box)

    def allowed_faces(self, box) -> tuple[int, ...]:
        try:
            values = tuple(box)
        except TypeError as exc:
            raise ValueError("box must contain dimension-many (start, edge_length) pairs") from exc
        if len(values) != self.dimension:
            raise ValueError("box must contain dimension-many (start, edge_length) pairs")
        normalized = []
        for pair in values:
            try:
                start, length = pair
            except (TypeError, ValueError) as exc:
                raise ValueError("each box interval needs start and edge_length") from exc
            start = self._index(start, self.L, "box start")
            length = _integer(length, "box edge_length")
            if length < 0 or 2 * length >= self.L:
                raise ValueError("box interval edge_length must satisfy 0 <= length < L/2")
            normalized.append((start, length))
        faces = []
        offsets = [range(length + 1) for _, length in normalized]
        for local in product(*offsets):
            coord = tuple(
                (start + offset) % self.L
                for (start, _), offset in zip(normalized, local)
            )
            for orientation in self.face_orientations:
                if all(local[axis] < normalized[axis][1] for axis in orientation):
                    faces.append(self.face_id(coord, orientation))
        return tuple(sorted(faces))

    def coordinate_membrane(
        self, orientation: Sequence[int], fixed_other_coordinates=None
    ) -> np.ndarray:
        orient = self._orientation(orientation, 2)
        if fixed_other_coordinates is None:
            fixed = (0,) * self.dimension
        else:
            fixed = self._coordinate(fixed_other_coordinates)
        result = np.zeros(self.n_faces, dtype=np.bool_)
        for first, second in product(range(self.L), repeat=2):
            coord = list(fixed)
            coord[orient[0]], coord[orient[1]] = first, second
            result[self.face_id(coord, orient)] = True
        return result

    def cube_boundary(self, coords: Sequence[int], axes3: Sequence[int]) -> np.ndarray:
        coord = self._coordinate(coords)
        axes = self._orientation(axes3, 3)
        result = np.zeros(self.n_faces, dtype=np.bool_)
        for orientation in combinations(axes, 2):
            omitted = next(axis for axis in axes if axis not in orientation)
            other = list(coord)
            other[omitted] = (other[omitted] + 1) % self.L
            result[self.face_id(coord, orientation)] ^= True
            result[self.face_id(other, orientation)] ^= True
        return result


class Geometry3D(Geometry4D):
    """Native dual-face section and exact dual-to-primal-edge map in 3D."""
    dimension = 3
    face_orientations = tuple(combinations(range(3), 2))
    dual_map_version = "3d_dualface_plus_orientation_to_primaledge_v1"

    def face_rank(self, sector: str) -> np.ndarray:
        if sector not in SECTORS:
            raise ValueError(f"unknown sector {sector!r}")
        return self._primal_rank
