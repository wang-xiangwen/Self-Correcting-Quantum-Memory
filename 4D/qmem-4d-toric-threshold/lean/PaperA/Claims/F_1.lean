module

public import PaperA.FiniteCayleyGap
public import PaperA.NativeCellGap
public import PaperA.SlabCellGap

/-!
# F.1 · A uniform finite-cell comparison

Paper label: ae:lem:finite-cell-gap.

Checked Lean declarations:
- `PaperA.FiniteCayleyGap.uniformCayley_gap_two`
- `PaperA.FiniteCayleyGap.boltzmannCayley_gap`
- `PaperA.NativeCellGap.nativeCellGibbs_eq_boltzmann`
- `PaperA.NativeCellGap.couplingChecks_subset_cellChecks`
- `PaperA.NativeCellGap.slabCell_edgeBound`
- `PaperA.NativeCellGap.slabCell_gap`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.CubicalAxisChange block
/-
module

public import PaperA.CellCoordinates

/-! Permuting the four axes, with no change to cell degrees or to the
binary cubical boundary. -/

@[expose] public section
namespace PaperA.Cubical.Grid

noncomputable section
open scoped BigOperators Classical
open Tile

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- Reindex the coordinate tiles by an axis permutation. -/
def axisWordEquiv (p : Equiv.Perm Axis) : Equiv.Perm (Word L 4) where
  toFun w := four (fun i => tiles w (p.symm i))
  invFun w := four (fun i => tiles w (p i))
  left_inv w := by simp only [tiles_four, Equiv.symm_apply_apply, four_tiles]
  right_inv w := by simp only [tiles_four, Equiv.apply_symm_apply, four_tiles]

omit [NeZero L] in
theorem axisWordEquiv_four (p : Equiv.Perm Axis) (t : Axis → Tile L) :
    axisWordEquiv p (four t) = four (fun i => t (p.symm i)) := by
  simp only [axisWordEquiv, Equiv.coe_fn_mk, tiles_four]

omit [NeZero L] in
theorem axisWordEquiv_tiles (p : Equiv.Perm Axis) (w : Word L 4) (i : Axis) :
    tiles (axisWordEquiv p w) (p i) = tiles w i := by
  simp only [axisWordEquiv, Equiv.coe_fn_mk, tiles_four, Equiv.symm_apply_apply]

omit [NeZero L] in
theorem axisWordEquiv_symm (p : Equiv.Perm Axis) :
    (axisWordEquiv (L := L) p).symm = axisWordEquiv p.symm := by
  apply Equiv.ext
  intro w
  rfl

omit [NeZero L] in
theorem axisWordEquiv_degree (p : Equiv.Perm Axis) (w : Word L 4) :
    degree (axisWordEquiv p w) = degree w := by
  have h : dirs (axisWordEquiv p w) = (dirs w).map p.toEmbedding := by
    ext i
    obtain ⟨j, rfl⟩ := p.surjective i
    simp only [dirs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    rw [axisWordEquiv_tiles p w j]
  rw [degree_dirs, h, Finset.card_map, ← degree_dirs]

omit [NeZero L] in
private theorem update_axisEquiv (p : Equiv.Perm Axis) (t : Axis → Tile L) (i : Axis) (a : Tile L) :
    (fun j => Function.update t i a (p.symm j)) = Function.update (fun j => t (p.symm j)) (p i) a := by
  funext j
  by_cases hj : j = p i
  · subst j
    simp
  · have hne : p.symm j ≠ i := fun h => hj (by rw [← h, p.apply_symm_apply])
    simp [Function.update_of_ne hj, Function.update_of_ne hne]

private theorem axisWordEquiv_endTerms (p : Equiv.Perm Axis) (t : Axis → Tile L) (i : Axis) :
    recode (axisWordEquiv p) (endTerms t i) = endTerms (fun j => t (p.symm j)) (p i) := by
  cases h : t i with
  | vertex x => simp only [endTerms, Equiv.symm_apply_apply, h, map_zero]
  | edge x =>
    simp only [endTerms, Equiv.symm_apply_apply, h, map_add, recode_atom]
    have hupdate (a : Tile L) :
        axisWordEquiv p (four (Function.update t i a)) =
          four (Function.update (fun j => t (p.symm j)) (p i) a) := by
      rw [axisWordEquiv_four p (Function.update t i a), update_axisEquiv p t i a]
    rw [hupdate (vertex x), hupdate (vertex (x + 1))]

private theorem axisWordEquiv_d_atom (p : Equiv.Perm Axis) (w : Word L 4) :
    recode (axisWordEquiv p) (d 4 (atom w)) = d 4 (recode (axisWordEquiv p) (atom w)) := by
  calc
    _ = ∑ i, recode (axisWordEquiv p) (endTerms (tiles w) i) := by
      rw [← four_tiles w, d_four, map_sum]
      simp only [tiles_four]
    _ = ∑ i, endTerms (fun j => tiles w (p.symm j)) (p i) :=
      Finset.sum_congr rfl fun i _ => axisWordEquiv_endTerms p (tiles w) i
    _ = ∑ i, endTerms (fun j => tiles w (p.symm j)) i := Equiv.sum_comp p _
    _ = _ := by
      rw [recode_atom]
      change _ = d 4 (atom (four (fun i => tiles w (p.symm i))))
      rw [d_four]

/-- In characteristic two, permuting axes commutes with the cubical boundary. -/
theorem axisWordEquiv_d (p : Equiv.Perm Axis) (c : Chain (Word L 4)) :
    recode (axisWordEquiv p) (d 4 c) = d 4 (recode (axisWordEquiv p) c) := by
  let R : Map (Word L 4) (Word L 4) := recode (axisWordEquiv p)
  suffices h : R.comp (d 4) = (d 4).comp R from LinearMap.congr_fun h c
  apply Finsupp.lhom_ext
  intro w s
  have h : Finsupp.single w s = s • atom w := by simp [atom]
  rw [h]
  simp only [LinearMap.comp_apply, map_smul]
  exact congrArg (s • ·) (axisWordEquiv_d_atom p w)

omit [NeZero L] in
theorem axisWordEquiv_support (p : Equiv.Perm Axis) (c : Chain (Word L 4)) :
    (recode (axisWordEquiv p) c).support = c.support.image (axisWordEquiv p) :=
  Finsupp.mapDomain_support_of_injective (axisWordEquiv p).injective c

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.CubicalAxisChange

-- P1 SOURCE PaperA.FiniteCayleyGap block
/-
module

public import PaperA.PauliKilledReduction

/-! Uniform Poincaré comparison for the rate-one Cayley form of a finite
binary vector space, using the listed moves with their multiplicities. -/

@[expose] public section
namespace PaperA.FiniteCayleyGap

noncomputable section
open scoped BigOperators Classical

variable {A J : Type*} [AddCommGroup A] [Module (ZMod 2) A] [Fintype A]

def unitJumpSq (u : A) (f : A → ℝ) : ℝ :=
  ∑ x, (f (x + u) - f x) ^ 2

def uniformMean (f : A → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card A

private def projectMove (u : A) (f : A → ℝ) (x : A) : ℝ :=
  (f x + f (x + u)) / 2

omit [Module (ZMod 2) A] in
private theorem sum_shift (u : A) (f : A → ℝ) :
    (∑ x, f (x + u)) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight u) f

omit [Module (ZMod 2) A] in
private theorem sum_projectMove (u : A) (f : A → ℝ) :
    (∑ x, projectMove u f x) = ∑ x, f x := by
  simp only [projectMove, ← Finset.sum_div, Finset.sum_add_distrib, sum_shift]
  ring

omit [Fintype A] in
private theorem projectMove_invariant (u : A) (f : A → ℝ) (x : A) :
    projectMove u f (x + u) = projectMove u f x := by
  rw [projectMove, projectMove, add_assoc, ZModModule.add_self, add_zero, add_comm]

omit [Module (ZMod 2) A] [Fintype A] in
private theorem projectMove_preserves (u v : A) (f : A → ℝ)
    (h : ∀ x, f (x + v) = f x) (x : A) :
    projectMove u f (x + v) = projectMove u f x := by
  rw [projectMove, projectMove, h x, add_right_comm, h (x + u)]

omit [Module (ZMod 2) A] in
private theorem sum_sq_projectMove (u : A) (f : A → ℝ) :
    (∑ x, f x ^ 2) = (∑ x, projectMove u f x ^ 2) + unitJumpSq u f / 4 := by
  symm
  unfold unitJumpSq
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  calc
    _ = ∑ x, (f x ^ 2 + f (x + u) ^ 2) / 2 := by
      apply Finset.sum_congr rfl
      intro x _
      unfold projectMove
      ring
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, sum_shift u (fun x => f x ^ 2)]
      ring

omit [Module (ZMod 2) A] in
private theorem unitJumpSq_projectMove_le (u v : A) (f : A → ℝ) :
    unitJumpSq v (projectMove u f) ≤ unitJumpSq v f := by
  let d (x : A) := f (x + v) - f x
  calc
    _ ≤ ∑ x, (d x ^ 2 + d (x + u) ^ 2) / 2 := by
      unfold unitJumpSq
      apply Finset.sum_le_sum
      intro x _
      unfold projectMove
      rw [add_right_comm x v u]
      change ((f (x + v) + f (x + u + v)) / 2 - (f x + f (x + u)) / 2) ^ 2 ≤ _
      have h : ((f (x + v) + f (x + u + v)) / 2 - (f x + f (x + u)) / 2) =
          (d x + d (x + u)) / 2 := by unfold d; ring
      rw [h]
      nlinarith only [sq_nonneg (d x - d (x + u))]
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, sum_shift u (fun x => d x ^ 2)]
      unfold unitJumpSq
      change ((∑ x, d x ^ 2) + ∑ x, d x ^ 2) / 2 = ∑ x, d x ^ 2
      ring

private theorem projectGenerators (u : J → A) (S : Finset J) (f : A → ℝ) :
    ∃ g : A → ℝ,
      (∀ j ∈ S, ∀ x, g (x + u j) = g x) ∧
      (∀ v, (∀ x, f (x + v) = f x) → ∀ x, g (x + v) = g x) ∧
      (∑ x, g x) = (∑ x, f x) ∧
      (∑ x, f x ^ 2) ≤ (∑ x, g x ^ 2) + (∑ j ∈ S, unitJumpSq (u j) f) / 4 := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, by simp⟩
  | @insert j S hj ih =>
    let p := projectMove (u j) f
    obtain ⟨g, hg, hpreserve, hsum, hsq⟩ := ih p
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hpreserve _ (projectMove_invariant _ _)
      · exact hg i hi
    · exact fun v hv => hpreserve v (projectMove_preserves _ v f hv)
    · rw [hsum]
      exact sum_projectMove _ _
    · have hcon : ∑ i ∈ S, unitJumpSq (u i) p ≤ ∑ i ∈ S, unitJumpSq (u i) f :=
        Finset.sum_le_sum (fun i _ => unitJumpSq_projectMove_le (u j) (u i) f)
      rw [sum_sq_projectMove (u j) f, Finset.sum_insert hj]
      change (∑ x, p x ^ 2) + unitJumpSq (u j) f / 4 ≤
        (∑ x, g x ^ 2) + (unitJumpSq (u j) f + ∑ i ∈ S, unitJumpSq (u i) f) / 4
      linarith

omit [Fintype A] in
private theorem invariant_of_spanning_moves (u : J → A) (hspan : Submodule.span (ZMod 2) (Set.range u) = ⊤)
    (g : A → ℝ) (hg : ∀ j x, g (x + u j) = g x) (v x : A) : g (x + v) = g x := by
  have hv : v ∈ Submodule.span (ZMod 2) (Set.range u) := hspan ▸ Submodule.mem_top
  suffices hh : ∀ z, g (z + v) = g z from hh x
  induction hv using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨j, rfl⟩ := hl
    exact hg j
  | zero => intro z; rw [add_zero]
  | add v u _ _ h₁ h₂ =>
    intro z
    rw [← add_assoc, h₂, h₁]
  | smul r u _ hu =>
    by_cases h : r = 0
    · simp [h]
    · rw [PaperA.NativeChecks.zmod_two_eq_one_of_ne_zero r h, one_smul]
      exact hu

private theorem centered_sq_le [Fintype J] (u : J → A)
    (hspan : Submodule.span (ZMod 2) (Set.range u) = ⊤) (f : A → ℝ)
    (hf : (∑ x, f x) = 0) :
    (∑ x, f x ^ 2) ≤ (∑ j, unitJumpSq (u j) f) / 4 := by
  obtain ⟨g, hg, _, hs, hsq⟩ := projectGenerators u Finset.univ f
  have he (x : A) : g x = g 0 := by
    simpa only [zero_add] using invariant_of_spanning_moves u hspan g
      (fun j => hg j (Finset.mem_univ _)) x 0
  have hz : (Fintype.card A : ℝ) * g 0 = 0 := by
    rw [hf] at hs
    simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hs
    exact hs
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hg0 : g 0 = 0 := (mul_eq_zero.mp hz).resolve_left hcard
  simpa only [he, hg0, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add] using hsq

/-- The factor 2 Poincaré inequality in counting measure. Dividing by the
cardinality gives the form with normalized uniform measure. -/
theorem uniformCayley_gap_two [Fintype J] (u : J → A)
    (hspan : Submodule.span (ZMod 2) (Set.range u) = ⊤) (f : A → ℝ) :
    2 * ∑ x, (f x - uniformMean f) ^ 2 ≤ (1 / 2 : ℝ) * ∑ j, unitJumpSq (u j) f := by
  let g (x : A) := f x - uniformMean f
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hg : (∑ x, g x) = 0 := by
    simp only [g, uniformMean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    field_simp
    ring
  have he (j : J) : unitJumpSq (u j) g = unitJumpSq (u j) f := by
    unfold unitJumpSq
    apply Finset.sum_congr rfl
    intro x _
    unfold g
    ring
  have h := centered_sq_le u hspan g hg
  simp only [he] at h
  change 2 * (∑ x, g x ^ 2) ≤ _
  linarith

section Weighted

variable {X I : Type*} [Fintype X]

def finiteMean (μ f : X → ℝ) : ℝ := ∑ x, μ x * f x

def finiteVariance (μ f : X → ℝ) : ℝ :=
  ∑ x, μ x * (f x - finiteMean μ f) ^ 2

theorem finiteVariance_le_at (μ f : X → ℝ) (hμ : (∑ x, μ x) = 1) (c : ℝ) :
    finiteVariance μ f ≤ ∑ x, μ x * (f x - c) ^ 2 := by
  let m := finiteMean μ f
  have hc : (∑ x, μ x * (f x - m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul]
    exact sub_self _
  calc
    _ ≤ finiteVariance μ f + (m - c) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = ∑ x, μ x * (f x - c) ^ 2 := by
      symm
      calc
        _ = ∑ x, (μ x * (f x - m) ^ 2 + (2 * (m - c)) * (μ x * (f x - m)) +
            μ x * (m - c) ^ 2) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hc, hμ, mul_zero,
            add_zero, one_mul, finiteVariance, m]

def cellPartition (w : ℝ) (e : X → ℕ) : ℝ :=
  ∑ x, Real.exp (-(w * e x))

def cellGibbs (w : ℝ) (e : X → ℕ) (x : X) : ℝ :=
  Real.exp (-(w * e x)) / cellPartition w e

theorem cellPartition_pos [Nonempty X] (w : ℝ) (e : X → ℕ) :
    0 < cellPartition w e := by
  unfold cellPartition
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem cellGibbs_sum [Nonempty X] (w : ℝ) (e : X → ℕ) :
    ∑ x, cellGibbs w e x = 1 := by
  unfold cellGibbs
  rw [← Finset.sum_div]
  exact div_self (cellPartition_pos w e).ne'

end Weighted

/-- Boltzmann comparison for a cell whose energy counts at most the given
number of internal checks. The rates keep their original scale. -/
theorem boltzmannCayley_gap [Fintype J] (u : J → A)
    (hspan : Submodule.span (ZMod 2) (Set.range u) = ⊤)
    (w rateMin : ℝ) (hw : 0 ≤ w) (hMin : 0 ≤ rateMin) (e : A → ℕ) (M : ℕ)
    (he : ∀ x, e x ≤ M) (rate : A → J → ℝ) (hr : ∀ x j, rateMin ≤ rate x j)
    (f : A → ℝ) :
    (2 * rateMin * Real.exp (-(w * M))) * finiteVariance (cellGibbs w e) f ≤
      (1 / 2 : ℝ) * ∑ x, ∑ j, cellGibbs w e x * rate x j * (f (x + u j) - f x) ^ 2 := by
  let Z := cellPartition w e
  let μ := cellGibbs w e
  let m := uniformMean f
  let b := Real.exp (-(w * M))
  have hZ : 0 < Z := cellPartition_pos w e
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hhi (x : A) : μ x ≤ 1 / Z := by
    change Real.exp (-(w * e x)) / Z ≤ 1 / Z
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) hZ.le
  have hlo (x : A) : b / Z ≤ μ x := by
    change b / Z ≤ Real.exp (-(w * e x)) / Z
    apply div_le_div_of_nonneg_right _ hZ.le
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast he x) hw)
  have hVar : finiteVariance μ f ≤ (1 / Z) * ∑ x, (f x - m) ^ 2 := by
    refine (finiteVariance_le_at μ f (cellGibbs_sum w e) m).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hhi x) (sq_nonneg _))
  have hHeat : (b / Z * rateMin) * ((1 / 2 : ℝ) * ∑ j, unitJumpSq (u j) f) ≤
      (1 / 2 : ℝ) * ∑ x, ∑ j, μ x * rate x j * (f (x + u j) - f x) ^ 2 := by
    have hcomm : (∑ x, ∑ j, μ x * rate x j * (f (x + u j) - f x) ^ 2) =
        ∑ j, ∑ x, μ x * rate x j * (f (x + u j) - f x) ^ 2 := Finset.sum_comm
    unfold unitJumpSq
    rw [mul_left_comm, hcomm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro x _
    have hmul := mul_le_mul (hlo x) (hr x j) hMin
      (le_trans (div_nonneg hb hZ.le) (hlo x))
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  change (2 * rateMin * b) * finiteVariance μ f ≤ _
  calc
    _ ≤ (2 * rateMin * b) * ((1 / Z) * ∑ x, (f x - m) ^ 2) :=
      mul_le_mul_of_nonneg_left hVar (by positivity)
    _ = (b / Z * rateMin) * (2 * ∑ x, (f x - m) ^ 2) := by ring
    _ ≤ (b / Z * rateMin) * ((1 / 2 : ℝ) * ∑ j, unitJumpSq (u j) f) :=
      mul_le_mul_of_nonneg_left (uniformCayley_gap_two u hspan f) (by positivity)
    _ ≤ _ := hHeat

end
end PaperA.FiniteCayleyGap
-/
-- P1 END PaperA.FiniteCayleyGap

-- P1 SOURCE PaperA.NativeCellGap block
/-
module

public import PaperA.FiniteCayleyGap
public import PaperA.LocalAgreement

/-! The finite-cell Poincaré comparison on affine orbits of the actual
syndrome updates, with the original label multiplicities and rates. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical symmDiff
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LocalAgreement
open PaperA.FiniteCayleyGap

variable {L : ℕ} [NeZero L]

/-- The subspace spanned by the physical face increments retained in the cell. -/
def cellShiftSpace (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) : Submodule (ZMod 2) (EC L × EC L) :=
  Submodule.span (ZMod 2) (Set.range fun a : ↥R => singleFaceSyndromeDelta hL a.val)

instance (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) : Fintype (cellShiftSpace hL R) := by
  let _ : Finite (EC L) := Finite.of_injective
    (fun c : EC L => (c : Edge (Fin L) → ZMod 2)) (fun _ _ h => Finsupp.ext (congrFun h))
  let _ : Finite (cellShiftSpace hL R) := Finite.of_injective (fun d => d.val) Subtype.val_injective
  exact Fintype.ofFinite _

def cellMove (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (a : ↥R) : cellShiftSpace hL R :=
  ⟨singleFaceSyndromeDelta hL a.val, Submodule.subset_span ⟨a, rfl⟩⟩

theorem cellMove_spans (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) :
    Submodule.span (ZMod 2) (Set.range (cellMove hL R)) = ⊤ := by
  let S := cellShiftSpace hL R
  apply Submodule.map_injective_of_injective S.subtype_injective
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
  rfl

theorem cellShift_fillable (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (g : cellShiftSpace hL R) :
    FillableSector g.val.1 ∧ FillableSector g.val.2 := by
  obtain ⟨z, hg⟩ := g
  change FillableSector z.1 ∧ FillableSector z.2
  change z ∈ Submodule.span (ZMod 2) (Set.range fun a : ↥R => singleFaceSyndromeDelta hL a.val) at hg
  induction hg using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨a, rfl⟩ := hc
    let s := updateSyndrome hL a.val zeroSyndrome
    have hs : s.val = singleFaceSyndromeDelta hL a.val := by
      change zeroSyndrome.val + singleFaceSyndromeDelta hL a.val = _
      rw [show (zeroSyndrome (L := L)).val = 0 from rfl, zero_add]
    simpa only [hs] using s.property
  | zero => exact (zeroSyndrome (L := L)).property
  | add z t _ _ hz ht => exact (addSyndromes ⟨z, hz⟩ ⟨t, ht⟩).property
  | smul a z _ hz =>
    by_cases h : a = 0
    · rw [h, zero_smul]
      exact (zeroSyndrome (L := L)).property
    · rw [PaperA.NativeChecks.zmod_two_eq_one_of_ne_zero a h, one_smul]
      exact hz

/-- Write a syndrome on an affine cell orbit as its base plus the cell increment. -/
def cellSyndrome (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (base : Syndrome (L := L))
    (g : cellShiftSpace hL R) : Syndrome (L := L) :=
  addSyndromes base ⟨g.val, cellShift_fillable hL R g⟩

theorem cellSyndrome_injective (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (base : Syndrome (L := L)) :
    Function.Injective (cellSyndrome hL R base) := by
  intro g h he
  apply Subtype.ext
  exact add_left_cancel (congrArg Subtype.val he)

theorem cellSyndrome_move (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (base : Syndrome (L := L))
    (g : cellShiftSpace hL R) (a : ↥R) :
    cellSyndrome hL R base (g + cellMove hL R a) = updateSyndrome hL a.val (cellSyndrome hL R base g) := by
  apply Subtype.ext
  change base.val + (g.val + singleFaceSyndromeDelta hL a.val) =
    (base.val + g.val) + singleFaceSyndromeDelta hL a.val
  rw [add_assoc]

def checkCoefficient (χ : Check (L := L)) : (EC L × EC L) →ₗ[ZMod 2] ZMod 2 :=
  match χ with
  | .inl e => (Finsupp.lapply e).comp (LinearMap.fst (ZMod 2) (EC L) (EC L))
  | .inr e => (Finsupp.lapply e).comp (LinearMap.snd (ZMod 2) (EC L) (EC L))

theorem mem_syndromeChecks_iff_coefficient (s : Syndrome (L := L)) (χ : Check (L := L)) :
    χ ∈ syndromeChecks s ↔ checkCoefficient χ s.val ≠ 0 := by
  cases χ <;> simp [syndromeChecks, checkCoefficient, Finsupp.mem_support_iff]

/-- Every increment in a cell vanishes at checks outside its active edge set. -/
theorem cellShift_checkCoefficient_zero (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L))
    (E : Finset (Check (L := L))) (hE : ∀ a ∈ R, couplingChecks hL a ⊆ E)
    (g : cellShiftSpace hL R) (χ : Check (L := L)) (hχ : χ ∉ E) :
    checkCoefficient χ g.val = 0 := by
  have hspan : cellShiftSpace hL R ≤ (checkCoefficient χ).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    let s₀ := zeroSyndrome (L := L)
    let s := updateSyndrome hL a.val s₀
    have hzero : syndromeChecks s₀ = ∅ := by simp [s₀, syndromeChecks, zeroSyndrome]
    have hchecks : syndromeChecks s = couplingChecks hL a.val := by
      change syndromeChecks (updateSyndrome hL a.val s₀) = _
      rw [syndromeChecks_update, hzero]
      ext e
      simp [Finset.mem_symmDiff]
    have hv : s.val = singleFaceSyndromeDelta hL a.val := by
      change s₀.val + singleFaceSyndromeDelta hL a.val = _
      rw [show s₀.val = 0 from rfl, zero_add]
    have hn : χ ∉ syndromeChecks s := by
      rw [hchecks]
      exact fun h => hχ (hE a.val a.property h)
    have hd : checkCoefficient χ s.val = 0 := by simpa only [mem_syndromeChecks_iff_coefficient, not_not] using hn
    change checkCoefficient χ (singleFaceSyndromeDelta hL a.val) = 0
    rwa [← hv]
  exact hspan g.property

/-- A cell orbit leaves all checks outside the active edge set fixed. -/
theorem cellSyndrome_exterior (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (E : Finset (Check (L := L)))
    (hE : ∀ a ∈ R, couplingChecks hL a ⊆ E) (base : Syndrome (L := L)) (g : cellShiftSpace hL R) :
    syndromeChecks (cellSyndrome hL R base g) \ E = syndromeChecks base \ E := by
  have hno (χ : Check (L := L)) (hχ : χ ∉ E) :
      χ ∉ syndromeChecks (⟨g.val, cellShift_fillable hL R g⟩ : Syndrome (L := L)) := by
    rw [mem_syndromeChecks_iff_coefficient, not_not]
    exact cellShift_checkCoefficient_zero hL R E hE g χ hχ
  unfold cellSyndrome
  rw [syndromeChecks_add]
  ext χ
  by_cases h : χ ∈ E
  · simp [h]
  · simp [Finset.mem_symmDiff, h, hno χ h]

/-- Genuine conditional Gibbs probability on a cell orbit, expressed in
the affine coordinates. -/
def nativeCellGibbs (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (base : Syndrome (L := L))
    (w : ℝ) (g : cellShiftSpace hL R) : ℝ :=
  syndromeGibbsWeight (fun _ => w) (fun _ => w) (cellSyndrome hL R base g) /
    (∑ z, syndromeGibbsWeight (fun _ => w) (fun _ => w) (cellSyndrome hL R base z))

theorem nativeCellGibbs_eq_boltzmann (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L))
    (E : Finset (Check (L := L))) (hE : ∀ a ∈ R, couplingChecks hL a ⊆ E)
    (base : Syndrome (L := L)) (w : ℝ) (g : cellShiftSpace hL R) :
    nativeCellGibbs hL R base w g =
      cellGibbs w (fun z => (syndromeChecks (cellSyndrome hL R base z) ∩ E).card) g := by
  let e (z : cellShiftSpace hL R) := (syndromeChecks (cellSyndrome hL R base z) ∩ E).card
  let N := (syndromeChecks base \ E).card
  let Z := partitionFunction (syndromeEnergy (L := L) (fun _ => w) (fun _ => w))
  let C := Real.exp (-(w * N)) / Z
  have hC : 0 < C := div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)
  have he (z : cellShiftSpace hL R) :
      (syndromeChecks (cellSyndrome hL R base z)).card = e z + N := by
    rw [← Finset.card_inter_add_card_sdiff _ E, cellSyndrome_exterior hL R E hE base z]
  have hw (z : cellShiftSpace hL R) :
      syndromeGibbsWeight (fun _ => w) (fun _ => w) (cellSyndrome hL R base z) =
        C * Real.exp (-(w * e z)) := by
    unfold syndromeGibbsWeight gibbsWeight
    rw [homogeneousEnergy, he z, Nat.cast_add, add_mul, neg_add, Real.exp_add]
    change _ = (Real.exp (-(w * N)) / Z) * _
    rw [mul_comm w (e z : ℝ), mul_comm w (N : ℝ), mul_div_assoc, mul_comm]
  unfold nativeCellGibbs cellGibbs cellPartition
  simp only [hw, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hC.ne'

/-- The Dirichlet form retaining the original cell labels on the cell orbit. -/
def nativeCellDirichletForm (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (base : Syndrome (L := L))
    (w γ : ℝ) (f : cellShiftSpace hL R → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ g, ∑ a : ↥R,
    nativeCellGibbs hL R base w g *
      (γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a.val (cellSyndrome hL R base g)))) *
        (f (g + cellMove hL R a) - f g) ^ 2

/-- The uniform finite-cell gap of Appendix U, on every actual affine
syndrome orbit and for each exterior and charge background. -/
theorem nativeCell_gap (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (E : Finset (Check (L := L)))
    (hE : ∀ a ∈ R, couplingChecks hL a ⊆ E) (edgeBound : ℕ) (hcard : E.card ≤ edgeBound)
    (base : Syndrome (L := L)) (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ)
    (f : cellShiftSpace hL R → ℝ) :
    (2 * γ * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * edgeBound))) *
        finiteVariance (nativeCellGibbs hL R base w) f ≤ nativeCellDirichletForm hL R base w γ f := by
  let e (z : cellShiftSpace hL R) := (syndromeChecks (cellSyndrome hL R base z) ∩ E).card
  let c := γ * (1 + Real.exp (4 * w))⁻¹
  let rate (x : cellShiftSpace hL R) (a : ↥R) :=
    γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a.val (cellSyndrome hL R base x)))
  have hc : 0 ≤ c := by unfold c; positivity
  have hr (x : cellShiftSpace hL R) (a : ↥R) : c ≤ rate x a := by
    unfold c rate
    rw [bohrDrop_eq_localCount, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left hγ (by positivity)
    apply add_le_add le_rfl
    apply Real.exp_le_exp.mpr
    have hcount : 0 ≤ (localCount hL a.val (cellSyndrome hL R base x) : ℝ) := by positivity
    nlinarith only [mul_nonneg hw hcount]
  have he (x : cellShiftSpace hL R) : e x ≤ edgeBound :=
    (Finset.card_le_card Finset.inter_subset_right).trans hcard
  have h := boltzmannCayley_gap (cellMove hL R) (cellMove_spans hL R) w c hw hc e edgeBound he rate hr f
  have hG : nativeCellGibbs hL R base w = cellGibbs w e :=
    funext (nativeCellGibbs_eq_boltzmann hL R E hE base w)
  unfold nativeCellDirichletForm
  rw [hG]
  change (2 * γ * (1 + Real.exp (4 * w))⁻¹ * _) * _ ≤ _
  convert h using 1
  unfold c
  ring

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.NativeCellGap

-- P1 SOURCE PaperA.OccupiedComponents block
/-
module
public import PaperA.Cubical
public import Mathlib.Logic.Relation

/-! Components of finite occupied edge sets, with adjacency by a shared vertex.
The combinatorial cancellation works for any symmetric adjacency. -/
@[expose] public section
namespace PaperA.Components
noncomputable section
open scoped Classical
variable {E : Type*} (adj : E → E → Prop)

def Connected (S : Finset E) := Relation.EqvGen (fun x y => x ∈ S ∧ y ∈ S ∧ adj x y)
def part (S : Finset E) (x : E) := S.filter (Connected adj S x)
def allParts (S : Finset E) := S.image (part adj S)

theorem same_part {S : Finset E} {x y : E} (h : Connected adj S x y) :
    part adj S x = part adj S y := by
  ext z
  simp only [part, Finset.mem_filter]
  exact and_congr_right fun _ => ⟨fun a => .trans _ _ _ (.symm _ _ h) a, fun a => .trans _ _ _ h a⟩

theorem sum_parts {A : Type*} [AddCommMonoid A] (S : Finset E) (g : E → A) :
    ∑ C ∈ allParts adj S, ∑ x ∈ C, g x = ∑ x ∈ S, g x := by
  have fiber (C) (hC : C ∈ allParts adj S) : S.filter (fun e => part adj S e = C) = C := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hC
    ext x
    constructor
    · intro h
      obtain ⟨hx, he⟩ := Finset.mem_filter.mp h
      have mem : x ∈ part adj S x := Finset.mem_filter.mpr ⟨hx,.refl _⟩
      rw [show part adj S x = part adj S y from he] at mem
      exact mem
    · intro h
      obtain ⟨hx, conn⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hx, (same_part adj conn).symm⟩
  calc
    _ = ∑ C ∈ allParts adj S, ∑ x ∈ S.filter (fun e => part adj S e = C), g x := by
      apply Finset.sum_congr rfl; intro C hC; rw [fiber C hC]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx) _

/-- Edges in original components touching the updated face, together with all
edges touching that face directly. -/
def affected (S : Finset E) (touch : E → Prop) (x : E) : Prop :=
  touch x ∨ ∃ a ∈ S, touch a ∧ Connected adj S a x

theorem affected_old {S : Finset E} {touch : E → Prop} {x : E} (hx : x ∈ S) :
    affected adj S touch x ↔ ∃ a ∈ S, touch a ∧ Connected adj S a x :=
  ⟨fun h => h.elim (fun ht => ⟨x,hx,ht,.refl _⟩) id, Or.inr⟩

private theorem along {S : Finset E} {P : E → Prop}
    (step : ∀ x ∈ S, ∀ y ∈ S, adj x y → (P x ↔ P y)) {x y} (h : Connected adj S x y) :
    P x ↔ P y := by
  induction h with
  | rel x y h => exact step x h.1 y h.2.1 h.2.2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem transfer {S T : Finset E} {P : E → Prop}
    (step : ∀ x ∈ S, ∀ y ∈ S, adj x y → (P x ↔ P y))
    (incl : ∀ x, ¬P x → x ∈ S → x ∈ T) {x y} (h : Connected adj S x y) :
    ¬P x → Connected adj T x y := by
  induction h with
  | rel x y h =>
    intro hx
    exact .rel _ _ ⟨incl x hx h.1, incl y (hx ∘ (step x h.1 y h.2.1 h.2.2).mpr) h.2.1, h.2.2⟩
  | refl => exact fun _ => .refl _
  | symm x y h ih => exact fun hy => .symm _ _ (ih (hy ∘ (along adj step h).mp))
  | trans x y z h _ ih₁ ih₂ =>
    exact fun hx => .trans _ _ _ (ih₁ hx) (ih₂ (hx ∘ (along adj step h).mpr))

private theorem exterior_eq {S T : Finset E} {P : E → Prop}
    (ss : ∀ x ∈ S, ∀ y ∈ S, adj x y → (P x ↔ P y))
    (st : ∀ x ∈ T, ∀ y ∈ T, adj x y → (P x ↔ P y))
    (mem : ∀ x, ¬P x → (x ∈ S ↔ x ∈ T)) {x} (hx : ¬P x) : part adj S x = part adj T x := by
  ext y
  simp only [part, Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨(mem y (hx ∘ (along adj ss h).mpr)).mp hy, transfer adj ss (fun z hz => (mem z hz).mp) h hx⟩
  · rintro ⟨hy, h⟩
    exact ⟨(mem y (hx ∘ (along adj st h).mpr)).mpr hy, transfer adj st (fun z hz => (mem z hz).mpr) h hx⟩

private theorem exterior_parts {S T : Finset E} {P : E → Prop}
    (ss : ∀ x ∈ S, ∀ y ∈ S, adj x y → (P x ↔ P y))
    (st : ∀ x ∈ T, ∀ y ∈ T, adj x y → (P x ↔ P y))
    (mem : ∀ x, ¬P x → (x ∈ S ↔ x ∈ T)) :
    (allParts adj S).filter (fun C => ¬∀ x ∈ C, P x) =
    (allParts adj T).filter (fun C => ¬∀ x ∈ C, P x) := by
  have incl (U V : Finset E) (mv : ∀ x, ¬P x → x ∈ U → x ∈ V)
      (eqv : ∀ x, ¬P x → part adj U x = part adj V x)
      {C : Finset E} (hc : C ∈ allParts adj U) (outside : ¬∀ x ∈ C, P x) : C ∈ allParts adj V := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hc
    simp only [not_forall] at outside
    obtain ⟨x, hx, hn⟩ := outside
    obtain ⟨hu, conn⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr ⟨x, mv x hn hu, (eqv x hn).symm.trans (same_part adj conn).symm⟩
  ext C
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨incl S T (fun x hn => (mem x hn).mp) (fun _ => exterior_eq adj ss st mem) h.1 h.2,h.2⟩,
    fun h => ⟨incl T S (fun x hn => (mem x hn).mpr) (fun _ hn => (exterior_eq adj ss st mem hn).symm) h.1 h.2,h.2⟩⟩

/-- Every component containing an unaffected edge keeps its complete edge list. -/
theorem unchanged_parts
    (sym : ∀ {x y}, adj x y → adj y x) (S T D : Finset E) (touch : E → Prop)
    (flip : ∀ x, x ∉ D → (x ∈ S ↔ x ∈ T)) (hit : ∀ x ∈ D, touch x)
    (near : ∀ x ∈ D, ∀ y, adj x y → touch y) :
    (allParts adj S).filter (fun C => ¬∀ x ∈ C, affected adj S touch x) =
    (allParts adj T).filter (fun C => ¬∀ x ∈ C, affected adj S touch x) := by
  let P := affected adj S touch
  have step {x y : E} (hx : x ∈ S ∨ x ∈ D) (hy : y ∈ S ∨ y ∈ D) (h : adj x y) : P x ↔ P y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [show P x ↔ _ from affected_old adj hx, show P y ↔ _ from affected_old adj hy]
      have link : Connected adj S x y := .rel _ _ ⟨hx,hy,h⟩
      exact ⟨fun ⟨a,ha,t,r⟩ => ⟨a,ha,t,.trans _ _ _ r link⟩,
        fun ⟨a,ha,t,r⟩ => ⟨a,ha,t,.trans _ _ _ r (.symm _ _ link)⟩⟩
    · exact ⟨fun _ => Or.inl (hit y hy), fun _ => Or.inl (near y hy x (sym h))⟩
    · exact ⟨fun _ => Or.inl (near x hx y h), fun _ => Or.inl (hit x hx)⟩
    · exact ⟨fun _ => Or.inl (hit y hy), fun _ => Or.inl (hit x hx)⟩
  have covers {x} (h : x ∈ T) : x ∈ S ∨ x ∈ D := by
    by_cases hd : x ∈ D
    · exact Or.inr hd
    · exact Or.inl ((flip x hd).mpr h)
  exact exterior_parts adj (P := P) (fun _ hx _ hy => step (Or.inl hx) (Or.inl hy))
    (fun _ hx _ hy => step (covers hx) (covers hy)) (fun x hn => flip x (fun hd => hn (Or.inl (hit x hd))))
/-- A fixed function of the component edge list cancels on all unchanged components. -/
theorem cancel_unchanged {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (sym : ∀ {x y}, adj x y → adj y x) (S T D : Finset E) (touch : E → Prop)
    (flip : ∀ x, x ∉ D → (x ∈ S ↔ x ∈ T)) (hit : ∀ x ∈ D, touch x)
    (near : ∀ x ∈ D, ∀ y, adj x y → touch y) (F : Finset E → A) :
    (∑ C ∈ allParts adj S, F C) + (∑ C ∈ allParts adj T, F C) =
      (∑ C ∈ (allParts adj S).filter (fun C => ∀ x ∈ C, affected adj S touch x), F C) +
      (∑ C ∈ (allParts adj T).filter (fun C => ∀ x ∈ C, affected adj S touch x), F C) := by
  have eqn := unchanged_parts adj sym S T D touch flip hit near
  let good := fun C : Finset E => ∀ x ∈ C, affected adj S touch x
  rw [← Finset.sum_filter_add_sum_filter_not (allParts adj S) good F,
    ← Finset.sum_filter_add_sum_filter_not (allParts adj T) good F, eqn, add_add_add_comm,
    ZModModule.add_self, add_zero]

end
end PaperA.Components
-/
-- P1 END PaperA.OccupiedComponents

-- P1 SOURCE PaperA.PauliSlabAxisFrame block
/-
module

public import PaperA.PauliSlabLocalForm
public import PaperA.SlabGoodNetwork
public import PaperA.CubicalAxisChange
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Put the two periodic coordinates first for each of the physical slab
orientations, and transport the scan back to the original face labels. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Slab
open PaperA.PauliGibbs PaperA.PauliQuotient PaperA.ThermalDynamics
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabFilling PaperA.PauliSlabOrbit
open PaperA.PauliSlabPotential PaperA.PauliSlabReindex PaperA.PauliSlabFKLaw PaperA.SlabNetworkFilms

variable {L k : ℕ} [NeZero L]

/-- The scan orders the two tangent axes, followed by the two transverse axes. -/
def slabAxisFrame (j : SlabDirection) : Equiv.Perm Axis :=
  let I := tangentDirection j
  let tangent := (I.val.orderIsoOfFin I.property).toEquiv
  let normal : Fin 2 ≃ ↥(I.valᶜ : Finset Axis) := ((I.valᶜ : Finset Axis).orderIsoOfFin (by
    rw [Finset.card_compl, I.property]
    decide)).toEquiv
  let normal' := normal.trans (Equiv.subtypeEquivRight
    (fun a => (Finset.mem_compl : a ∈ I.valᶜ ↔ a ∉ I.val)))
  (finSumFinEquiv (m := 2) (n := 2)).symm.trans
    ((Equiv.sumCongr tangent normal').trans (Equiv.sumCompl (· ∈ I.val)))

theorem slabAxisFrame_transverse (j : SlabDirection) (t : Fin 2) :
    slabAxisFrame j (Fin.natAdd 2 t) = transverseAxis (tangentDirection j) t := by
  have h : (finSumFinEquiv (m := 2) (n := 2)).symm (Fin.natAdd 2 t) = .inr t :=
    finSumFinEquiv_symm_apply_natAdd (m := 2) t
  simp only [slabAxisFrame, Equiv.trans_apply, h]
  rfl

theorem slabAxisFrame_tangent (j : SlabDirection) (t : Fin 2) :
    slabAxisFrame j (Fin.castAdd 2 t) ∈ (tangentDirection j).val := by
  have h : (finSumFinEquiv (m := 2) (n := 2)).symm (Fin.castAdd 2 t) = .inl t :=
    finSumFinEquiv_symm_apply_castAdd (n := 2) t
  simp only [slabAxisFrame, Equiv.trans_apply, h]
  exact ((tangentDirection j).val.orderIsoOfFin (tangentDirection j).property t).property

def slabScanArcs (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) : Fin 2 → Arc L :=
  fun i => blockArc (B i) hk hsize

omit [NeZero L] in
theorem slabScanArcs_width (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    ∀ i, (slabScanArcs B hk hsize i).width + 1 = k :=
  fun _ => Nat.sub_add_cancel hk

/-- Embedding a patch imposes precisely the original block conditions on its
transverse coordinates; the physical tangent coordinates are unrestricted. -/
theorem scanPatch_inside_physical {n : ℕ} (m : ScanMesh L n) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) (c : CoarseVertex n) (z : Word L 4)
    (hz : insideWord (m.patch (slabScanArcs B hk hsize) c) z) :
    insideProduct (slabProduct j B hk hsize) (axisWordEquiv (slabAxisFrame j) z) := by
  rw [← four_tiles (axisWordEquiv (slabAxisFrame j) z), insideProduct_four_iff]
  intro a
  by_cases ha : ∃ t, transverseAxis (tangentDirection j) t = a
  · rw [slabProduct, dite_eq_left ha]
    let t := Classical.choose ha
    have h : a = slabAxisFrame j (Fin.natAdd 2 t) :=
      (Classical.choose_spec ha).symm.trans (slabAxisFrame_transverse j t).symm
    change insideTile (slabScanArcs B hk hsize t) (tiles (axisWordEquiv (slabAxisFrame j) z) a)
    rw [h, axisWordEquiv_tiles]
    have ht (i : Fin 2) : insideTile (slabScanArcs B hk hsize i) (tiles z (Fin.natAdd 2 i)) := by
      rcases hz with ⟨_, _, h2, h3, _⟩
      fin_cases i
      · exact h2
      · exact h3
    exact ht t
  · simp [slabProduct, ha, insideAxis]

/-- Pull the internal physical edges back to the scan coordinates. -/
def framedEdgeCode (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) :
    SlabInternalEdge k j B ↪ Word L 4 :=
  (physicalEdgeCode hL j B).trans (axisWordEquiv (slabAxisFrame j)).symm.toEmbedding

abbrev framedEdgeWords (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (ω : Finset (SlabInternalEdge k j B)) : Set (Word L 4) :=
  framedEdgeCode hL j B '' (↑ω : Set (SlabInternalEdge k j B))

def framedScanMove (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    SlabChain L →ₗ[ZMod 2] slabFaceQuotient j B hk hsize :=
  (slabScanMove j B hk hsize).comp (recode (axisWordEquiv (slabAxisFrame j)))

theorem scanPatch_chain_mem_physical {n : ℕ} (m : ScanMesh L n) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) (c : CoarseVertex n) :
    localChains (m.patch (slabScanArcs B hk hsize) c) 2 ≤
      (SlabFaceChains j B hk hsize).comap (recode (axisWordEquiv (slabAxisFrame j))) := by
  intro f hf z hz
  rw [axisWordEquiv_support] at hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨scanPatch_inside_physical m j B hk hsize c w (hf hw).1,
    (axisWordEquiv_degree _ _).trans (hf hw).2⟩

/-- Transfer the strip coverage of both endpoints back to any affine syndrome. -/
theorem framedAffineFilmStep_support_subset (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (b : Bits (SlabInternalEdge k j B))
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (tie : Word L 4 ↪ ℕ)
    (films : Finset (SlabInternalEdge k j B) → CoarseVertex (L / r) → SlabChain L)
    (s : ScanStep (slabFaceQuotient j B hk hsize) (fun ω c =>
      filmWord ((ScanMesh.atSpacing L r hr hmesh).patch (slabScanArcs B hk hsize) c) tie (films ω c)))
    (hfilm : ∀ c, films s.old c ∈
      localChains ((ScanMesh.atSpacing L r hr hmesh).patch (slabScanArcs B hk hsize) c) 2)
    (hbd : ∀ c, (↑(d 4 (films s.old c)).support : Set (Word L 4)) ⊆ framedEdgeWords hL j B s.old)
    (hstart : affineSlabSupport j B hk hsize b s.start ⊆ s.old) :
    let patch := (ScanMesh.atSpacing L r hr hmesh).patch (slabScanArcs B hk hsize)
    let step (w : Word L 4) := framedScanMove j B hk hsize (atom w)
    let y := s.departure (fun ω => completedFilmMoves patch tie (films ω) step) step
    let opened := s.old ∪ fieldStrip (framedEdgeCode hL j B) (patch s.cell) s.label
    affineSlabSupport j B hk hsize b y ⊆ opened ∧
      affineSlabSupport j B hk hsize b (y + step s.label) ⊆ opened := by
  let m := ScanMesh.atSpacing L r hr hmesh
  let T := slabScanArcs B hk hsize
  let patch := m.patch T
  let e := axisWordEquiv (L := L) (slabAxisFrame j)
  let move := framedScanMove j B hk hsize
  let opened := s.old ∪ fieldStrip (framedEdgeCode hL j B) (patch s.cell) s.label
  let S := (SlabFaceChains j B hk hsize).comap (recode e)
  obtain ⟨c₀, c₁, hm₀, hm₁, hb₀, hb₁, hd₀, hd₁⟩ :=
    filmStep_chain_spec r k hr hmesh T (slabScanArcs_width B hk hsize) tie films s
      (framedEdgeWords hL j B s.old) S (scanPatch_chain_mem_physical m j B hk hsize)
      hfilm hbd move.toAddMonoidHom
  have hcover (c : SlabChain L) (hc : c ∈ S)
      (hb : (↑(d 4 c).support : Set (Word L 4)) ⊆
        framedEdgeWords hL j B s.old ∪ scanStrip (patch s.cell) 0 (scanAnchor (patch s.cell) 0 s.label)) :
      affineSlabSupport j B hk hsize b (s.start + move c) ⊆ opened := by
    change affineSlabSupport j B hk hsize b (s.start + slabScanMove j B hk hsize (recode e c)) ⊆ opened
    apply affineSlabSupport_add_subset_of_boundary j B hk hsize b s.start opened hc
      (hstart.trans Finset.subset_union_left)
    intro a ha
    have hex : edgeWord a ∈ (recode e (d 4 c)).support := by
      rw [axisWordEquiv_d]
      exact Finsupp.mem_support_iff.mpr ha
    rw [axisWordEquiv_support] at hex
    obtain ⟨z, hz, hez⟩ := Finset.mem_image.mp hex
    have hz' : z = framedEdgeCode hL j B a := e.injective (hez.trans (e.apply_symm_apply _).symm)
    subst z
    rcases hb hz with hω | hD
    · obtain ⟨a', ha', haa⟩ := hω
      exact Finset.mem_union_left _ ((framedEdgeCode hL j B).injective haa ▸ ha')
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)
  let step (w : Word L 4) := move (atom w)
  let y := s.departure (fun ω => completedFilmMoves patch tie (films ω) step) step
  change y = s.start + move c₀ at hd₀
  change y + step s.label = s.start + move c₁ at hd₁
  change affineSlabSupport j B hk hsize b y ⊆ opened ∧
    affineSlabSupport j B hk hsize b (y + step s.label) ⊆ opened
  constructor
  · rw [hd₀]
    exact hcover c₀ hm₀ hb₀
  · rw [hd₁]
    exact hcover c₁ hm₁ hb₁

theorem framedFilmStep_support_subset (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (base : PauliClass L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (tie : Word L 4 ↪ ℕ)
    (films : Finset (SlabInternalEdge k j B) → CoarseVertex (L / r) → SlabChain L)
    (s : ScanStep (slabFaceQuotient j B hk hsize) (fun ω c =>
      filmWord ((ScanMesh.atSpacing L r hr hmesh).patch (slabScanArcs B hk hsize) c) tie (films ω c)))
    (hfilm : ∀ c, films s.old c ∈
      localChains ((ScanMesh.atSpacing L r hr hmesh).patch (slabScanArcs B hk hsize) c) 2)
    (hbd : ∀ c, (↑(d 4 (films s.old c)).support : Set (Word L 4)) ⊆ framedEdgeWords hL j B s.old)
    (hstart : slabScanSupport hL j B hk hsize base s.start ⊆ s.old) :
    let patch := (ScanMesh.atSpacing L r hr hmesh).patch (slabScanArcs B hk hsize)
    let step (w : Word L 4) := framedScanMove j B hk hsize (atom w)
    let y := s.departure (fun ω => completedFilmMoves patch tie (films ω) step) step
    let opened := s.old ∪ fieldStrip (framedEdgeCode hL j B) (patch s.cell) s.label
    slabScanSupport hL j B hk hsize base y ⊆ opened ∧
      slabScanSupport hL j B hk hsize base (y + step s.label) ⊆ opened :=
  framedAffineFilmStep_support_subset hL j B hk hsize (internalBits hL j B base)
    r hr hmesh tie films s hfilm hbd hstart

/-- The good-network event in the named slab's own internal edge field. -/
def physicalSlabGood (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    (ω : Finset (SlabInternalEdge k j B)) : Prop :=
  letI : NeZero (L / r) := ⟨(Nat.div_pos (by omega) hr).ne'⟩
  (ScanMesh.atSpacing L r hr hmesh).GoodNetwork (slabScanArcs B hk hsize) (framedEdgeWords hL j B ω)

def affineSlabSheet (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) : slabFaceQuotient j B hk hsize :=
  framedScanMove j B hk hsize
    (sweep (0 : Fin L) L (sweep 0 L (atom (ScanMesh.transverseRoot (slabScanArcs B hk hsize)))))

/-- The reference sheet, viewed as a translation of the original Pauli class. -/
def framedSheetClass (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) : PauliClass L :=
  quotientTranslationMap hL j B hk hsize (affineSlabSheet j B hk hsize)

/-- The scan comparison for every affine edge background on the slab quotient. -/
theorem affineGoodNetwork_weightedWordPaths_le {Y : Type*} [SeminormedAddCommGroup Y] [Fintype (Word L 4)]
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (b : Bits (SlabInternalEdge k j B))
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ) (hw : 0 ≤ w)
    (f : slabFaceQuotient j B hk hsize → Y) :
    let T := slabScanArcs B hk hsize
    let G := physicalSlabGood hL j B hk hsize r hr hmesh
    let S := affineSlabSupport j B hk hsize b
    let move := framedScanMove j B hk hsize
    let root := atom (ScanMesh.transverseRoot T)
    let σ := move (sweep (0 : Fin L) L (sweep 0 L root))
    (∑ a, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
        affineJoint (Real.exp (-w)) S a ω * ‖f (a + σ) - f a‖ ^ 2 else 0) ≤
      filmPathScale L k r w *
        ∑ y, ∑ i : Word L 4, affineGibbs (Real.exp (-w)) S y * ‖f (y + move (atom i)) - f y‖ ^ 2 := by
  let : NeZero (L / r) := ⟨(Nat.div_pos (by omega) hr).ne'⟩
  let m := ScanMesh.atSpacing L r hr hmesh
  let T := slabScanArcs B hk hsize
  let G := physicalSlabGood hL j B hk hsize r hr hmesh
  let films (ω : Finset (SlabInternalEdge k j B)) := m.networkFilms T (framedEdgeWords hL j B ω)
  let root := atom (ScanMesh.transverseRoot T)
  let move := framedScanMove j B hk hsize
  let S := affineSlabSupport j B hk hsize b
  let tie := (Fintype.equivFin (Word L 4)).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  have hfilm (ω : Finset (SlabInternalEdge k j B)) (c : CoarseVertex (L / r)) :
      films ω c ∈ localChains (m.patch T c) 2 := m.networkFilms_mem T _ c
  exact filmScan_weightedPaths_le r k hr hmesh T (slabScanArcs_width B hk hsize)
    (framedEdgeCode hL j B) tie films hfilm (Real.exp (-w)) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)) S G root
    (fun ω hg => (m.networkFilms_boundary_and_sum T (framedEdgeWords hL j B ω) hg).2)
    move.toAddMonoidHom (fun s hg hs =>
      (framedAffineFilmStep_support_subset hL j B hk hsize b r hr hmesh tie films s (hfilm s.old)
        (m.networkFilms_boundary_and_sum T (framedEdgeWords hL j B s.old) hg).1 hs).1) f

/-- The good-network path comparison in any packed slab, in either sector,
with its actual conditional Gibbs weights and original physical labels. -/
theorem physicalGoodNetwork_weightedPaths_le {Y : Type*} [SeminormedAddCommGroup Y] [Fintype (Word L 4)]
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (base : PauliClass L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ) (hw : 0 ≤ w) (f : PauliClass L → Y) :
    (∑ x : SlabOrbitPoint hL k j B base, ∑ ω : Finset (SlabInternalEdge k j B),
        if physicalSlabGood hL j B hk hsize r hr hmesh ω then
          slabAuxiliaryJoint hL k j B w base x ω * ‖f (x.val + framedSheetClass hL j B hk hsize) - f x.val‖ ^ 2
        else 0) ≤ filmPathScale L k r w * slabOrbitJumpSum hL j B w base f := by
  let T := slabScanArcs B hk hsize
  let G := physicalSlabGood hL j B hk hsize r hr hmesh
  let root := atom (ScanMesh.transverseRoot T)
  let Q := quotientOrbitEquiv hL j B hk hsize base
  let M := quotientTranslationMap hL j B hk hsize
  let move := framedScanMove j B hk hsize
  have hword := affineGoodNetwork_weightedWordPaths_le hL j B hk hsize (internalBits hL j B base)
    r hr hmesh w hw (fun a => f (Q a).val)
  have horbit := weightedPaths_to_slabOrbit hL j B hk hsize w base G
    (move (sweep (0 : Fin L) L (sweep 0 L root))) (fun z => move (atom z)) (filmPathScale L k r w) f hword
  have hsum (x : SlabOrbitPoint hL k j B base) :
      (∑ z : Word L 4, slabConditionalGibbs hL j B w base x * ‖f (x.val + M (move (atom z))) - f x.val‖ ^ 2) =
        ∑ a ∈ slabLabels hL k j B, slabConditionalGibbs hL j B w base x *
          ‖f (PauliQuotient.move hL a x.val) - f x.val‖ ^ 2 := by
    let energy (z : Word L 4) := ‖f (x.val + M (slabScanMove j B hk hsize (atom z))) - f x.val‖ ^ 2
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    apply congrArg (slabConditionalGibbs hL j B w base x * ·)
    calc
      _ = ∑ z : Word L 4, energy (axisWordEquiv (slabAxisFrame j) z) := by
        simp only [move, framedScanMove, LinearMap.comp_apply, recode_atom, energy]
      _ = ∑ z : Word L 4, energy z := Equiv.sum_comp _ energy
      _ = _ := sum_cubicalMoves_eq_sum_slabLabels hL j B hk hsize f x.val
  exact horbit.trans (le_of_eq (congrArg (filmPathScale L k r w * ·)
    (Finset.sum_congr rfl fun x _ => hsum x)))

/-- The defective physical slab form for the good network, including the
chain construction and changes of axes for every direction and sector. -/
theorem physicalGoodNetwork_localForm {Y : Type*} [SeminormedAddCommGroup Y] [Fintype (Word L 4)]
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (base : PauliClass L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ) (hw : 0 ≤ w) (f : PauliClass L → Y) :
    filmKappa L k r w / 4 *
        (slabOrbitShiftNormSq hL j B w base (framedSheetClass hL j B hk hsize) f -
          slabBadRemainder hL j B w base (framedSheetClass hL j B hk hsize)
            (physicalSlabGood hL j B hk hsize r hr hmesh) f) ≤
      slabOrbitHeatBathForm hL j B w base f := by
  apply slabOrbitLocalForm_of_weightedPaths hL j B r hr hmesh hk w hw base
    (framedSheetClass hL j B hk hsize) (physicalSlabGood hL j B hk hsize r hr hmesh) f
  exact physicalGoodNetwork_weightedPaths_le hL j B hk hsize base r hr hmesh w hw f

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.PauliSlabAxisFrame

-- P1 SOURCE PaperA.SlabCellGap block
/-
module

public import PaperA.NativeCellGap
public import PaperA.PauliSlabAxisFrame

/-! The finite-cell gap for the actual cubical boxes of Appendix U,
including the original internal-check bound. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.LocalAgreement PaperA.NativeCheckAlgebra PaperA.PauliSlabPotential
open PaperA.FiniteCayleyGap PaperA.PauliSlabScan PaperA.SlabNetworkFilms.ScanMesh

variable {L k : ℕ} [NeZero L]

def shapeInCell (C : Axis → Arc L) (s : Shape (Fin L)) : Prop :=
  ∀ i, (C i).contains (s i).1 ∧ (C i).contains (s i).2

def cellLabels (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L) : Finset (SingleFaceLabel L) :=
  Finset.univ.filter fun a => a.kind = kind ∧ shapeInCell C (labelSectorFace hL a).shape

def cellChecks (kind : PauliKind) (C : Axis → Arc L) : Finset (Check (L := L)) :=
  Finset.univ.filter fun c => match c with
    | .inl e => kind = .z ∧ legalEdge e ∧ shapeInCell C e.shape
    | .inr e => kind = .x ∧ legalEdge e ∧ shapeInCell C e.shape

omit [NeZero L] in
private theorem boundary_shapeInCell {C : Axis → Arc L} {f : Face (Fin L)}
    (hf : shapeInCell C f.shape) {e : Edge (Fin L)} (he : e ∈ (boundaryFace f).support) :
    shapeInCell C e.shape := by
  intro i
  have h₁ := boundary_corners f he (fun l => (e.shape l).1) (fun _ => Or.inl rfl) i
  have h₂ := boundary_corners f he (fun l => (e.shape l).2) (fun _ => Or.inr rfl) i
  constructor
  · rcases h₁ with h | h <;> change (e.shape i).1 = _ at h <;> rw [h]
    · exact (hf i).1
    · exact (hf i).2
  · rcases h₂ with h | h <;> change (e.shape i).2 = _ at h <;> rw [h]
    · exact (hf i).1
    · exact (hf i).2

/-- Each retained label flips only the internal checks of its own cell. -/
theorem couplingChecks_subset_cellChecks (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    {a : SingleFaceLabel L} (ha : a ∈ cellLabels hL kind C) :
    couplingChecks hL a ⊆ cellChecks kind C := by
  obtain ⟨hj, hf⟩ := (Finset.mem_filter.mp ha).2
  have hlegal := labelSectorFace_legal hL a
  intro c hc
  have hh := (Finset.mem_filter.mp hc).2
  rw [nativeCheckCouplingFlip_eq_singleFaceDeltaBit] at hh
  cases hk : a.kind <;> cases c <;>
    simp [singleFaceDeltaBit, singleFaceSyndromeDelta, hk, decide_coeff_one_iff_mem_support] at hh
  all_goals
    rename_i e
    have he : e ∈ (boundaryFace (labelSectorFace hL a)).support := by
      simpa [labelSectorFace, hk] using hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hj.symm.trans hk, boundary_legal hlegal e he, boundary_shapeInCell hf he⟩

private def cellEdgeRecord {kind : PauliKind} {C : Axis → Arc L} (c : ↥(cellChecks kind C)) : Edge (Fin L) :=
  Sum.elim id id c.val

private theorem cellEdgeRecord_spec {kind : PauliKind} {C : Axis → Arc L} (c : ↥(cellChecks kind C)) :
    legalEdge (cellEdgeRecord c) ∧ shapeInCell C (cellEdgeRecord c).shape := by
  have h := (Finset.mem_filter.mp c.property).2
  cases he : c.val <;> rw [he] at h <;> simpa [cellEdgeRecord, he] using h.2

private theorem cellEdgeRecord_injective (kind : PauliKind) (C : Axis → Arc L) :
    Function.Injective (cellEdgeRecord (kind := kind) (C := C)) := by
  intro c d h
  have hc := (Finset.mem_filter.mp c.property).2
  have hd := (Finset.mem_filter.mp d.property).2
  apply Subtype.ext
  cases he : c.val <;> cases hf : d.val <;> rw [he] at hc <;> rw [hf] at hd <;>
    simp only [cellEdgeRecord, he, hf, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl h
  · exact (PauliKind.noConfusion (hc.1.symm.trans hd.1))
  · exact (PauliKind.noConfusion (hc.1.symm.trans hd.1))
  · exact congrArg Sum.inr h

private theorem edge_anchor_in_cell (hL : 5 ≤ L) {C : Axis → Arc L} {e : Edge (Fin L)}
    (he : legalEdge e) (hC : shapeInCell C e.shape) (i : Axis) :
    (C i).contains (baseOf (edgeKey e) i) := by
  unfold edgeKey
  have hs := (word_shape hL {e.axis} e.shape (by simpa [legalEdge] using he)).2
  have hh := congrFun hs i
  have hin := hC i
  rw [← hh] at hin
  by_cases hi : i ∈ ({e.axis} : Finset Axis)
  · let x := baseOf (word {e.axis} e.shape) i
    change (C i).contains x
    have hends : (C i).contains (min x (x + 1)) ∧ (C i).contains (max x (x + 1)) := by
      simpa only [cellShape, ite_eq_left hi, x] using hin
    rcases le_total x (x + 1) with h | h
    · simpa only [min_eq_left h] using hends.1
    · simpa only [max_eq_left h] using hends.2
  · simpa only [cellShape, ite_eq_right hi] using hin.1

private def cellEdgeCode (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (c : ↥(cellChecks kind C)) : Axis × ((i : Axis) → Fin ((C i).width + 1)) :=
  ⟨(cellEdgeRecord c).axis, fun i =>
    ⟨(baseOf (edgeKey (cellEdgeRecord c)) i - (C i).start).val,
      Nat.lt_succ_of_le (edge_anchor_in_cell hL (cellEdgeRecord_spec c).1 (cellEdgeRecord_spec c).2 i)⟩⟩

private theorem cellEdgeCode_injective (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L) :
    Function.Injective (cellEdgeCode hL kind C) := by
  intro c d h
  let e := cellEdgeRecord c
  let f := cellEdgeRecord d
  have haxis : e.axis = f.axis := congrArg Prod.fst h
  have hbase : baseOf (edgeKey e) = baseOf (edgeKey f) := by
    funext i
    have he := congrArg (fun x => (x.2 i).val) h
    exact sub_left_inj.mp (Fin.ext he)
  have he : dirs (edgeKey e) = {e.axis} :=
    (word_shape hL _ e.shape (by simpa [legalEdge] using (cellEdgeRecord_spec c).1)).1
  have hf : dirs (edgeKey f) = {f.axis} :=
    (word_shape hL _ f.shape (by simpa [legalEdge] using (cellEdgeRecord_spec d).1)).1
  apply cellEdgeRecord_injective kind C
  apply key_injective hL (cellEdgeRecord_spec c).1 (cellEdgeRecord_spec d).1
  rw [← native_word (edgeKey e), ← native_word (edgeKey f), he, hf, hbase, haxis]

/-- At most one internal edge per direction and lifted anchor. -/
theorem cellChecks_card_le (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L) :
    (cellChecks kind C).card ≤ 4 * ∏ i : Axis, ((C i).width + 1) := by
  have h := Fintype.card_le_of_injective (cellEdgeCode hL kind C) (cellEdgeCode_injective hL kind C)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi] using h

/-- A cell with its tangent intervals followed by the two slab intervals. -/
def slabCellArcs (j : SlabDirection) (A D : Arc L) (T : Fin 2 → Arc L) : Axis → Arc L :=
  fun i => box A D T ((slabAxisFrame j).symm i)

theorem slabCell_edgeBound (hL : 5 ≤ L) (j : SlabDirection) (ell : ℕ)
    (A D : Arc L) (T : Fin 2 → Arc L) (hA : A.width ≤ ell) (hD : D.width ≤ ell)
    (hT : ∀ i, (T i).width + 1 = k) :
    (cellChecks (slabKind j) (slabCellArcs j A D T)).card ≤ 4 * (ell + 1) ^ 2 * k ^ 2 := by
  let C := slabCellArcs j A D T
  have hprod : (∏ i : Axis, ((C i).width + 1)) =
      (A.width + 1) * (D.width + 1) * k * k := by
    have he := Equiv.prod_comp (slabAxisFrame j) (fun i : Axis => (C i).width + 1)
    have hC (i : Axis) : C (slabAxisFrame j i) = box A D T i := by
      simp [C, slabCellArcs]
    rw [← he]
    simp only [hC, Fin.prod_univ_four, show box A D T 0 = A from rfl, show box A D T 1 = D from rfl,
      show box A D T 2 = T 0 from rfl, show box A D T 3 = T 1 from rfl, hT]
  have hwidth : (A.width + 1) * (D.width + 1) ≤ (ell + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.succ_le_succ hA) (Nat.succ_le_succ hD)
  calc
    _ ≤ 4 * ∏ i : Axis, ((C i).width + 1) := cellChecks_card_le hL (slabKind j) C
    _ = 4 * ((A.width + 1) * (D.width + 1)) * k ^ 2 := by rw [hprod]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hwidth)

/-- The finite-cell estimate of Appendix U, with the original edge-count
constant and the actual conditional Gibbs measure. -/
theorem slabCell_gap (hL : 5 ≤ L) (j : SlabDirection) (ell : ℕ)
    (A D : Arc L) (T : Fin 2 → Arc L) (hA : A.width ≤ ell) (hD : D.width ≤ ell)
    (hT : ∀ i, (T i).width + 1 = k)
    (base : Syndrome (L := L)) (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ)
    (f : cellShiftSpace hL (cellLabels hL (slabKind j) (slabCellArcs j A D T)) → ℝ) :
    let R := cellLabels hL (slabKind j) (slabCellArcs j A D T)
    let e : ℕ := 4 * (ell + 1) ^ 2 * k ^ 2
    (2 * γ * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * (e : ℝ)))) * finiteVariance (nativeCellGibbs hL R base w) f ≤
      nativeCellDirichletForm hL R base w γ f :=
  nativeCell_gap hL _ (cellChecks (slabKind j) (slabCellArcs j A D T))
    (fun _ h => couplingChecks_subset_cellChecks hL _ _ h) _
    (slabCell_edgeBound hL j ell A D T hA hD hT) base w γ hw hγ f

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCellGap
