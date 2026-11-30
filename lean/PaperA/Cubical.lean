module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.ZMod.Basic

/-! Cubical chains in four coordinates, with unit weights and coefficients in 𝔽₂.
An elementary cell records its coordinate projections. Endpoints are sorted so
that traversing a side in reverse still denotes the same physical cell.
The predicates for legal elementary cells on the torus are in ShortBox. -/

@[expose] public section
namespace PaperA.Cubical
noncomputable section
open scoped Classical
open Classical in
def push {A B : Type*} (f : A → B) (keep : B → Prop) :
    (A →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2) where
  toFun c := (c.mapDomain f).filter keep
  map_add' c d := by rw [Finsupp.mapDomain_add, Finsupp.filter_add]
  map_smul' r c := by
    change (((Finsupp.lmapDomain (ZMod 2) (ZMod 2) f) (r • c)).filter keep) = _
    rw [map_smul, Finsupp.filter_smul]
    rfl

abbrev Chain (A : Type*) := A →₀ ZMod 2
abbrev Axis := Fin 4
abbrev Shape (V : Type*) := Axis → V × V

def atom {A : Type*} (x : A) : Chain A := Finsupp.single x 1

theorem push_single {A B : Type*} (f : A → B) (keep : B → Prop) (x : A) (r : ZMod 2) :
    push f keep (Finsupp.single x r) =
      if keep (f x) then Finsupp.single (f x) r else 0 := by
  classical
  change ((Finsupp.single x r).mapDomain f).filter keep = _
  rw [Finsupp.mapDomain_single]
  split <;> rename_i h
  · exact Finsupp.filter_single_of_pos _ h
  · exact Finsupp.filter_single_of_neg _ h

theorem push_origin {A B : Type*} (f : A → B) (keep : B → Prop) (c : Chain A)
    {y : B} (hy : y ∈ (push f keep c).support) : keep y ∧ ∃ x ∈ c.support, f x = y := by
  classical
  obtain ⟨h, hkeep⟩ := Finset.mem_filter.mp hy
  exact ⟨hkeep, Finset.mem_image.mp (Finsupp.mapDomain_support h)⟩

theorem push_weight {A B : Type*} (f : A → B) (keep : B → Prop) (c : Chain A) :
    (push f keep c).support.card ≤ c.support.card := by
  classical
  refine (Finset.card_le_card (t := c.support.image f) ?_).trans Finset.card_image_le
  intro y hy
  exact Finset.mem_image.mpr (push_origin f keep c hy).2

theorem push_fixed {A : Type*} (f : A → A) (keep : A → Prop) (c : Chain A)
    (fixes : ∀ x ∈ c.support, f x = x) (keeps : ∀ x ∈ c.support, keep x) :
    push f keep c = c := by
  classical
  have hid : c.mapDomain f = c := (Finsupp.mapDomain_congr (g := id) fixes).trans
    (Finsupp.mapDomain_id)
  change (c.mapDomain f).filter keep = c
  rw [hid, Finsupp.filter_eq_self_iff]
  exact fun x hx => keeps x (Finsupp.mem_support_iff.mpr hx)

structure Edge (V : Type*) where
  axis : Axis
  shape : Shape V

structure Face (V : Type*) where
  first : Axis
  second : Axis
  ordered : first < second
  shape : Shape V

variable {V W : Type*} [LinearOrder W]

def mapShape (f : Axis → V → W) (s : Shape V) : Shape W := fun k =>
  (min (f k (s k).1) (f k (s k).2), max (f k (s k).1) (f k (s k).2))

def mapEdge (f : Axis → V → W) (e : Edge V) : Edge W := ⟨e.axis, mapShape f e.shape⟩
def mapFace (f : Axis → V → W) (p : Face V) : Face W :=
  ⟨p.first, p.second, p.ordered, mapShape f p.shape⟩

def spans (s : Shape V) (i : Axis) : Prop := (s i).1 ≠ (s i).2
def keepEdge (e : Edge V) : Prop := spans e.shape e.axis
def keepFace (p : Face V) : Prop := spans p.shape p.first ∧ spans p.shape p.second

def pushEdges (f : Axis → V → W) := push (mapEdge f) keepEdge
def pushFaces (f : Axis → V → W) := push (mapFace f) keepFace

def slice (s : Shape V) (i : Axis) (v : V) : Shape V := Function.update s i (v,v)

theorem map_slice (f : Axis → V → W) (s : Shape V) (i : Axis) (x : V) :
    mapShape f (slice s i x) = slice (mapShape f s) i (f i x) := by
  funext k
  by_cases h : k = i
  · subst k; simp [mapShape, slice]
  · simp [mapShape, slice, Function.update_of_ne h]

/-- The two sides parallel to j, obtained by fixing coordinate i. -/
def sides (s : Shape V) (i j : Axis) : Chain (Edge V) :=
  atom ⟨j, slice s i (s i).1⟩ + atom ⟨j, slice s i (s i).2⟩

def boundaryFace (p : Face V) : Chain (Edge V) :=
  sides p.shape p.first p.second + sides p.shape p.second p.first

def boundary₂ : Chain (Face V) →ₗ[ZMod 2] Chain (Edge V) :=
  Finsupp.linearCombination (ZMod 2) boundaryFace

def boundaryEdge (e : Edge V) : Chain (Shape V) :=
  atom (slice e.shape e.axis (e.shape e.axis).1) + atom (slice e.shape e.axis (e.shape e.axis).2)

def boundary₁ : Chain (Edge V) →ₗ[ZMod 2] Chain (Shape V) :=
  Finsupp.linearCombination (ZMod 2) boundaryEdge

private theorem slice_other (s : Shape V) {i j : Axis} (h : j ≠ i) (v : V) :
    slice s i v j = s j := Function.update_of_ne h ..

private theorem corner_swap (s : Shape V) {i j : Axis} (h : i ≠ j) (u v : V) :
    slice (slice s i u) j v = slice (slice s j v) i u := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [slice, Function.update]

/-- Four corners of an elementary face each occur twice over 𝔽₂. -/
theorem boundary_boundary (c : Chain (Face V)) : boundary₁ (boundary₂ c) = 0 := by
  suffices eqn : boundary₁.comp (boundary₂ (V := V)) = 0 from LinearMap.congr_fun eqn c
  apply Finsupp.lhom_ext
  intro p r
  have same : boundary₁ (sides p.shape p.first p.second) =
      boundary₁ (sides p.shape p.second p.first) := by
    simp only [sides, atom, map_add, boundary₁, Finsupp.linearCombination_single,
      boundaryEdge, one_smul, slice_other _ p.ordered.ne, slice_other _ p.ordered.ne.symm]
    simp only [corner_swap _ p.ordered.ne]
    ac_rfl
  simp only [LinearMap.comp_apply, boundary₂, Finsupp.linearCombination_single, map_smul,
    boundaryFace, map_add, same, ZModModule.add_self, smul_zero, LinearMap.zero_apply]

private theorem sorted_sum {M : Type*} [AddCommMonoid M] (g : W → M) (u v : W) :
    g (min u v) + g (max u v) = g u + g v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

private theorem sides_zero (s : Shape V) (i j : Axis) (h : ¬spans s i) : sides s i j = 0 := by
  have eq : (s i).1 = (s i).2 := not_ne_iff.mp h
  simp [sides, eq, ZModModule.add_self]

private theorem push_sides (f : Axis → V → W) (s : Shape V) {i j : Axis} (h : i ≠ j) :
    pushEdges f (sides s i j) =
      if spans (mapShape f s) j then sides (mapShape f s) i j else 0 := by
  classical
  have hk (v : V) : keepEdge (mapEdge f ⟨j, slice s i v⟩) ↔ spans (mapShape f s) j := by
    simp [keepEdge, mapEdge, spans, mapShape, slice, Function.update_of_ne h.symm]
  simp only [sides, pushEdges, map_add, atom, push_single, hk]
  split <;> rename_i hsp
  · simp only [mapEdge, map_slice]
    exact (sorted_sum (fun v => Finsupp.single (Edge.mk j (slice (mapShape f s) i v)) (1 : ZMod 2))
      (f i (s i).1) (f i (s i).2)).symm
  · simp

theorem boundary₂_push (f : Axis → V → W) (c : Chain (Face V)) :
    boundary₂ (pushFaces f c) = pushEdges f (boundary₂ c) := by
  classical
  suffices eqn : boundary₂.comp (pushFaces f) = (pushEdges f).comp boundary₂ from
    LinearMap.congr_fun eqn c
  apply Finsupp.lhom_ext
  intro p r
  simp only [LinearMap.comp_apply, pushFaces, push_single, boundary₂, Finsupp.linearCombination_single,
    map_smul, boundaryFace, map_add, push_sides f _ p.ordered.ne, push_sides f _ p.ordered.ne.symm]
  by_cases hi : spans (mapShape f p.shape) p.first <;>
    by_cases hj : spans (mapShape f p.shape) p.second <;>
    simp [keepFace, mapFace, sides_zero, *, boundaryFace]

theorem boundary₁_push (f : Axis → V → W) (c : Chain (Edge V)) :
    boundary₁ (pushEdges f c) = Finsupp.lmapDomain (ZMod 2) (ZMod 2) (mapShape f) (boundary₁ c) := by
  classical
  let u := Finsupp.lmapDomain (ZMod 2) (ZMod 2) (mapShape f)
  suffices eqn : boundary₁.comp (pushEdges f) = u.comp boundary₁ from LinearMap.congr_fun eqn c
  apply Finsupp.lhom_ext
  intro e r
  simp only [LinearMap.comp_apply, pushEdges, push_single, boundary₁, Finsupp.linearCombination_single,
    map_smul, boundaryEdge, map_add, u, atom, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    map_slice]
  by_cases h : keepEdge (mapEdge f e)
  · rw [ite_eq_left h, Finsupp.linearCombination_single]
    simp only [boundaryEdge, mapEdge, atom]
    exact congrArg (r • ·) (sorted_sum (fun v => Finsupp.single (slice (mapShape f e.shape) e.axis v)
      (1 : ZMod 2)) _ _)
  · have heq : f e.axis (e.shape e.axis).1 = f e.axis (e.shape e.axis).2 := by
      rcases le_total (f e.axis (e.shape e.axis).1) (f e.axis (e.shape e.axis).2) with hl | hl
      · simpa [keepEdge, mapEdge, spans, mapShape, min_eq_left hl, max_eq_right hl] using h
      · exact (show f e.axis (e.shape e.axis).2 = f e.axis (e.shape e.axis).1 by
          simpa [keepEdge, mapEdge, spans, mapShape, min_eq_right hl, max_eq_left hl] using h).symm
    simp [h, heq, ZModModule.add_self]

end
end PaperA.Cubical
