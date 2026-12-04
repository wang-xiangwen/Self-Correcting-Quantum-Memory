module

public import PaperA.CompletePauliFiberDecay
public import PaperA.CompletePauliGibbs
public import PaperA.CompletePauliLift
public import PaperA.NativeAllDecoder
public import PaperA.NativeGibbsSpectral
public import PaperA.NativeWarmSource

/-!
# C.1 · Exact lift and operational norm

Paper label: prop:exact-lift.

Checked Lean declarations:
- `PaperA.CompletePauliLift.referenceGenerator_blockChannel`
- `PaperA.CompletePauliLift.nativeEvolution_comp_blockChannel`
- `PaperA.CompletePauliLift.thermalEncoder_eq_frame`
- `PaperA.CompletePauliLift.encodedEvolution_eq_warmLaw`
- `PaperA.CompletePauliLift.warmLaw_zero_in_coordinates`
- `PaperA.CompletePauliLift.kernel_detailedBalance`
- `PaperA.CompletePauliLift.weight_stationary`
- `PaperA.CompletePauliLift.generator_comp_logicalAverage`
- `PaperA.CompletePauliLift.centeredWarmDensity_in_coordinates`
- `PaperA.CompletePauliLift.centeredWarmDensity_normSq`
- `PaperA.CompletePauliLift.nativeDiamond_eq_warmLaw_l1`
- `PaperA.CompletePauliLift.nativeDiamond_le_of_fiberGap`
- `PaperA.CompletePauliLift.physicalGibbsState_eq_normalized_exp`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.CompletePauliFiberDecay block
/-
module

public import PaperA.CompletePauliGibbs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The fixed thermal Pauli source has squared centered density norm 4095.
Any valid logical-fiber gap of the complete KMS chain yields the stated
warm-source exponential bound with this exact constant. -/

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped BigOperators Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.PauliGibbs PaperA.LogicalFiber PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

def weightedNormSq (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (f : PauliClass L → ℝ) : ℝ :=
  ∑ x, weight hL wX wZ x * (f x)^2

def dirichletForm (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (f : PauliClass L → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, ∑ a : SingleFaceLabel L,
    weight hL wX wZ x * rate hL wX wZ r x a * (f (move hL a x) - f x)^2

theorem dirichletForm_eq_neg_weighted (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (f : PauliClass L → ℝ) :
    dirichletForm hL wX wZ r f = -(∑ x, weight hL wX wZ x * f x * (generator hL wX wZ r *ᵥ f) x) := by
  let ν := weight hL wX wZ
  let u := rate hL wX wZ r
  let T := move hL
  let first (x : PauliClass L) (a : SingleFaceLabel L) :=
    ν x * f x * (u x a * (f (T a x) - f x))
  let correction (x : PauliClass L) (a : SingleFaceLabel L) :=
    (1 / 2 : ℝ) * (ν x * u x a * ((f (T a x))^2 - (f x)^2))
  have hcancel : (∑ x, ∑ a, correction x a) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    have h := involutive_weighted_transport_cancel (T a) (move_involutive hL a)
      (fun x => ν x * u x a) (fun x => rate_detailedBalance hL wX wZ r hkms x a) (fun x => (f x)^2)
    change (∑ x, ν x * u x a * ((f (T a x))^2 - (f x)^2)) = 0 at h
    simp only [correction, ← Finset.mul_sum, h, mul_zero]
  have hsum : (∑ x, ν x * f x * (generator hL wX wZ r *ᵥ f) x) = ∑ x, ∑ a, first x a := by
    apply Finset.sum_congr rfl
    intro x _
    rw [generator_mulVec, Finset.mul_sum]
  calc
    _ = ∑ x, ∑ a, (-first x a + correction x a) := by
      simp only [dirichletForm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro a _
      change (1 / 2 : ℝ) * (ν x * u x a * (f (T a x) - f x)^2) = _
      dsimp only [first, correction]
      ring
    _ = _ := by
      rw [hsum]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, hcancel, add_zero]

private theorem hasDerivAt_evolve_apply {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (f : I → ℝ) (x : I) (t : ℝ) :
    HasDerivAt (fun s => evolve Q s f x) ((Q *ᵥ evolve Q t f) x) t := by
  let A : Matrix I I ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => (M *ᵥ f) x
        map_add' := by intro M N; simp [Matrix.add_mulVec]
        map_smul' := by intro c M; simp [Matrix.smul_mulVec] }
  have h := A.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' Q t)
  change HasDerivAt (fun s => evolve Q s f x) (((Q * NormedSpace.exp (t • Q)) *ᵥ f) x) t at h
  rwa [← Matrix.mulVec_mulVec] at h

theorem weightedNormSq_evolve_le_of_gap (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (gap : ℝ)
    (hgap : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      gap * weightedNormSq hL wX wZ f ≤ dirichletForm hL wX wZ r f)
    (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) (t : ℝ) (ht : 0 ≤ t) :
    weightedNormSq hL wX wZ (evolve (generator hL wX wZ r) t f) ≤
      Real.exp (-(2 * gap * t)) * weightedNormSq hL wX wZ f := by
  let Q := generator hL wX wZ r
  let u (s : ℝ) := evolve Q s f
  let ν := weight hL wX wZ
  let N (s : ℝ) := weightedNormSq hL wX wZ (u s)
  let E (s : ℝ) := dirichletForm hL wX wZ r (u s)
  have hN (s : ℝ) : HasDerivAt N (-2 * E s) s := by
    have ht (x : PauliClass L) : HasDerivAt (fun a => ν x * (u a x)^2)
        (2 * (ν x * u s x * (Q *ᵥ u s) x)) s := by
      have h := ((hasDerivAt_evolve_apply Q f x s).pow 2).const_mul (ν x)
      convert h using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    change HasDerivAt (fun a => ∑ x, ν x * (u a x)^2) (-2 * dirichletForm hL wX wZ r (u s)) s
    rw [dirichletForm_eq_neg_weighted hL wX wZ r hkms, neg_mul_neg, Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun x _ => ht x)
  let G (s : ℝ) := Real.exp (2 * gap * s) * N s
  have hD (s : ℝ) : HasDerivAt G (Real.exp (2 * gap * s) * (2 * gap * N s - 2 * E s)) s := by
    have h := (((hasDerivAt_id s).const_mul (2 * gap)).exp).mul (hN s)
    change HasDerivAt G ((Real.exp (2 * gap * s) * (2 * gap * 1)) * N s +
      Real.exp (2 * gap * s) * (-2 * E s)) s at h
    convert h using 1
    ring
  have hAnti : AntitoneOn G (Set.Ici 0) := by
    have hd : Differentiable ℝ G := fun s => (hD s).differentiableAt
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hd.continuous.continuousOn hd.differentiableOn
    intro s _
    rw [(hD s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
    have hzero : logicalAverage hL (u s) = 0 := by
      change logicalAverage hL (evolve Q s f) = 0
      rw [logicalAverage_evolve, hf, evolve, Matrix.mulVec_zero]
    linarith only [hgap (u s) hzero]
  have h := hAnti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  change Real.exp (2 * gap * t) * N t ≤ Real.exp (2 * gap * 0) *
    weightedNormSq hL wX wZ (evolve Q 0 f) at h
  simp only [mul_zero, Real.exp_zero, one_mul, evolve_zero] at h
  change N t ≤ Real.exp (-(2 * gap * t)) * weightedNormSq hL wX wZ f
  rw [Real.exp_neg, mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using h)

/-- The source is supported on exactly one fixed origin of every syndrome fiber. -/
def centeredWarmDensity (hL : 5 ≤ L) (origin : Syndrome (L := L) → PauliClass L)
    (x : PauliClass L) : ℝ :=
  (if x = origin (syndrome hL x) then 4096 else 0) - 1

theorem logicalAverage_centeredWarmDensity (hL : 5 ≤ L) (origin : Syndrome (L := L) → PauliClass L)
    (ho : ∀ s, syndrome hL (origin s) = s) :
    logicalAverage hL (centeredWarmDensity hL origin) = 0 := by
  funext x
  let s := syndrome hL x
  let o : SyndromeFiber hL s := ⟨origin s, ho s⟩
  have hcard : Fintype.card (SyndromeFiber hL s) = 4096 :=
    Nat.card_eq_fintype_card.symm.trans (syndromeFiber_card hL s)
  have hone (y : SyndromeFiber hL s) : y.val = origin (syndrome hL y.val) ↔ y = o := by
    rw [y.property]
    exact ⟨fun h => Subtype.ext (show y.val = o.val from h), congrArg Subtype.val⟩
  rw [logicalAverage_eq_fiber_average]
  change (4096 : ℝ)⁻¹ * (∑ y : SyndromeFiber hL s, centeredWarmDensity hL origin y.val) = 0
  simp only [centeredWarmDensity, hone, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  norm_num

theorem centeredWarmDensity_normSq (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s) :
    weightedNormSq hL wX wZ (centeredWarmDensity hL origin) = 4095 := by
  let π := syndromeGibbsWeight wX wZ
  have hπ : ∑ s, π s = 1 := (syndromeGibbsLaw wX wZ).normalized
  unfold weightedNormSq
  rw [← Finset.sum_fiberwise Finset.univ (syndrome hL)]
  calc
    _ = ∑ s, π s * 4095 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
        (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]
      let o : SyndromeFiber hL s := ⟨origin s, ho s⟩
      have hcard : Fintype.card (SyndromeFiber hL s) = 4096 :=
        Nat.card_eq_fintype_card.symm.trans (syndromeFiber_card hL s)
      have hterm (y : SyndromeFiber hL s) :
          weight hL wX wZ y.val * (centeredWarmDensity hL origin y.val)^2 =
            (if y = o then π s / 4096 * (4095 : ℝ)^2 else 0) +
              (if y = o then 0 else π s / 4096) := by
        have he : y.val = origin (syndrome hL y.val) ↔ y = o := by
          rw [y.property]
          exact ⟨fun h => Subtype.ext (show y.val = o.val from h), congrArg Subtype.val⟩
        have hw : weight hL wX wZ y.val = π s / 4096 := by rw [weight, y.property]
        rw [hw]
        by_cases hy : y = o
        · rw [centeredWarmDensity, ite_eq_left (he.mpr hy), ite_eq_left hy, ite_eq_left hy, add_zero]
          norm_num
        · have hn : y.val ≠ origin (syndrome hL y.val) := fun q => hy (he.mp q)
          rw [centeredWarmDensity, ite_eq_right hn, ite_eq_right hy, ite_eq_right hy, zero_add]
          ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ o)]
      have he : (∑ y : SyndromeFiber hL s, if y = o then 0 else π s / 4096) =
          4095 * (π s / 4096) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o), ite_eq_left rfl, add_zero]
        have hno (y : SyndromeFiber hL s) (hy : y ∈ Finset.univ.erase o) : y ≠ o :=
          Finset.ne_of_mem_erase hy
        rw [Finset.sum_congr rfl (fun y hy => ite_eq_right (hno y hy)), Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, hcard]
        norm_num [nsmul_eq_mul]
      rw [he]
      ring
    _ = _ := by rw [← Finset.sum_mul, hπ, one_mul]

/-- The weighted L¹ distance for the evolved centered thermal source. -/
theorem centeredWarmDensity_evolve_l1_le (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (gap : ℝ)
    (hgap : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      gap * weightedNormSq hL wX wZ f ≤ dirichletForm hL wX wZ r f)
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ x, weight hL wX wZ x * |evolve (generator hL wX wZ r) t (centeredWarmDensity hL origin) x|) ≤
      Real.sqrt 4095 * Real.exp (-gap * t) := by
  let ν := weight hL wX wZ
  let f := centeredWarmDensity hL origin
  let u := evolve (generator hL wX wZ r) t f
  have hν (x : PauliClass L) : 0 ≤ ν x := (weight_pos hL wX wZ x).le
  have hterm (x : PauliClass L) : Real.sqrt (ν x) * (Real.sqrt (ν x) * |u x|) = ν x * |u x| := by
    rw [← mul_assoc, Real.mul_self_sqrt (hν x)]
  have hsq (x : PauliClass L) : (Real.sqrt (ν x) * |u x|)^2 = ν x * (u x)^2 := by
    rw [mul_pow, Real.sq_sqrt (hν x), sq_abs]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun x => Real.sqrt (ν x)) (fun x => Real.sqrt (ν x) * |u x|)
  simp only [hterm, Real.sq_sqrt (hν _), hsq, show (∑ x, ν x) = 1 from weight_sum hL wX wZ,
    Real.sqrt_one, one_mul] at hcs
  have hdecay := weightedNormSq_evolve_le_of_gap hL wX wZ r hkms gap hgap f
    (logicalAverage_centeredWarmDensity hL origin ho) t ht
  rw [show f = centeredWarmDensity hL origin from rfl, centeredWarmDensity_normSq hL wX wZ origin ho] at hdecay
  have hexp : Real.exp (-(2 * gap * t)) = Real.exp (-gap * t)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  exact hcs.trans ((Real.sqrt_le_sqrt hdecay).trans_eq (by
    rw [Real.sqrt_mul (Real.exp_nonneg _), hexp, Real.sqrt_sq (Real.exp_nonneg _), mul_comm]))

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.CompletePauliFiberDecay

-- P1 SOURCE PaperA.CompletePauliGibbs block
/-
module

public import PaperA.CompletePauliLift

/-! Gibbs detailed balance and logical averaging for the complete Pauli
generator, without a heat-bath form or a positive rate floor. -/

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped BigOperators Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.PauliGibbs PaperA.LogicalFiber PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

def weight (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (x : PauliClass L) : ℝ :=
  syndromeGibbsWeight wX wZ (syndrome hL x) / 4096

theorem weight_pos (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (x : PauliClass L) :
    0 < weight hL wX wZ x := by
  unfold weight syndromeGibbsWeight gibbsWeight
  exact div_pos (div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)) (by norm_num)

theorem weight_sum_fiber (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (s : Syndrome (L := L)) :
    (∑ x : SyndromeFiber hL s, weight hL wX wZ x.val) = syndromeGibbsWeight wX wZ s := by
  have hcard : Fintype.card (SyndromeFiber hL s) = 4096 :=
    Nat.card_eq_fintype_card.symm.trans (syndromeFiber_card hL s)
  have h (x : SyndromeFiber hL s) : weight hL wX wZ x.val = syndromeGibbsWeight wX wZ s / 4096 := by
    rw [weight, x.property]
  simp only [h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  ring

theorem weight_sum (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) :
    (∑ x, weight hL wX wZ x) = 1 := by
  rw [← Finset.sum_fiberwise Finset.univ (syndrome hL) (weight hL wX wZ)]
  calc
    _ = ∑ s, syndromeGibbsWeight wX wZ s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
        (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]
      exact weight_sum_fiber hL wX wZ s
    _ = 1 := (syndromeGibbsLaw wX wZ).normalized

theorem rate_detailedBalance (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (x : PauliClass L) (a : SingleFaceLabel L) :
    weight hL wX wZ x * rate hL wX wZ r x a =
      weight hL wX wZ (move hL a x) * rate hL wX wZ r (move hL a x) a := by
  have h := syndromeGibbs_KMS_balance hL wX wZ a (syndrome hL x) (r a) (hkms a)
  unfold weight rate
  rw [syndrome_move, div_mul_eq_mul_div, div_mul_eq_mul_div, h]

theorem generator_detailedBalance (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (x y : PauliClass L) :
    weight hL wX wZ x * generator hL wX wZ r x y =
      weight hL wX wZ y * generator hL wX wZ r y x := by
  by_cases hxy : x = y
  · subst y
    rfl
  simp only [generator, Matrix.of_apply, hxy, Ne.symm hxy, ite_false, sub_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : move hL a x = y
  · have hy : move hL a y = x := h ▸ move_involutive hL a x
    rw [ite_eq_left h, ite_eq_left hy]
    simpa only [h] using rate_detailedBalance hL wX wZ r hkms x a
  · have hy : move hL a y ≠ x := fun hy => h (hy ▸ move_involutive hL a y)
    simp [h, hy]

theorem kernel_detailedBalance (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (t : ℝ) (x y : PauliClass L) :
    weight hL wX wZ x * NormedSpace.exp (t • generator hL wX wZ r) x y =
      weight hL wX wZ y * NormedSpace.exp (t • generator hL wX wZ r) y x := by
  let Q := generator hL wX wZ r
  let W := Matrix.diagonal (weight hL wX wZ)
  have hQ : SemiconjBy W Q Qᵀ := by
    change W * Q = Qᵀ * W
    ext i j
    simpa only [W, Q, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, mul_comm
      (generator hL wX wZ r j i) (weight hL wX wZ j)] using generator_detailedBalance hL wX wZ r hkms i j
  have h := (hQ.smul_right t).exp_right
  change W * NormedSpace.exp (t • Q) = NormedSpace.exp (t • Qᵀ) * W at h
  rw [← Matrix.transpose_smul, Matrix.exp_transpose] at h
  have he := congrArg (fun M : Matrix (PauliClass L) (PauliClass L) ℝ => M x y) h
  simpa only [W, Q, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
    mul_comm (NormedSpace.exp (t • generator hL wX wZ r) y x) (weight hL wX wZ y)] using he

theorem weight_stationary (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (t : ℝ) (y : PauliClass L) :
    (∑ x, weight hL wX wZ x * NormedSpace.exp (t • generator hL wX wZ r) x y) = weight hL wX wZ y := by
  simp_rw [kernel_detailedBalance hL wX wZ r hkms t _ y, ← Finset.mul_sum]
  have hrow : (∑ x, NormedSpace.exp (t • generator hL wX wZ r) y x) = 1 := by
    simpa only [evolve, Matrix.mulVec, dotProduct, mul_one] using
      evolve_of_mulVec_zero (generator hL wX wZ r) (fun _ => 1) (generator_mulVec_one hL wX wZ r) t y
  rw [hrow, mul_one]

private theorem generator_comp_translate (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (k : logicalKernel hL) :
    (generator hL wX wZ r).mulVecLin.comp (translate hL k) =
      (translate hL k).comp (generator hL wX wZ r).mulVecLin := by
  apply LinearMap.ext
  intro f
  funext x
  have hm (a : SingleFaceLabel L) : move hL a x + k.val = move hL a (x + k.val) := add_right_comm x _ _
  change (generator hL wX wZ r *ᵥ translate hL k f) x = (generator hL wX wZ r *ᵥ f) (x + k.val)
  rw [generator_mulVec, generator_mulVec]
  simp only [translate, LinearMap.funLeft_apply, hm, rate, syndrome_add_kernel hL x k]

theorem generator_comp_logicalAverage (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) :
    (generator hL wX wZ r).mulVecLin.comp (logicalAverage hL) =
      (logicalAverage hL).comp (generator hL wX wZ r).mulVecLin := by
  apply LinearMap.ext
  intro f
  simp only [logicalAverage, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun F : (PauliClass L → ℝ) →ₗ[ℝ] PauliClass L → ℝ => F f)
    (generator_comp_translate hL wX wZ r k)

theorem logicalAverage_evolve (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (t : ℝ) (f : PauliClass L → ℝ) :
    logicalAverage hL (evolve (generator hL wX wZ r) t f) =
      evolve (generator hL wX wZ r) t (logicalAverage hL f) := by
  let Q := generator hL wX wZ r
  let P := LinearMap.toMatrix' (logicalAverage hL)
  let K := NormedSpace.exp (t • Q)
  have hP : Matrix.toLin' P = logicalAverage hL := Matrix.toLin'_toMatrix' _
  have hgen : Commute P Q := by
    change P * Q = Q * P
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, hP]
    exact (generator_comp_logicalAverage hL wX wZ r).symm
  have hK : Commute P K := (hgen.smul_right t).exp_right
  have hmul (g : PauliClass L → ℝ) : P *ᵥ g = logicalAverage hL g :=
    LinearMap.toMatrix'_mulVec _ _
  change logicalAverage hL (K *ᵥ f) = K *ᵥ logicalAverage hL f
  rw [← hmul, ← hmul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hK.eq]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.CompletePauliGibbs

-- P1 SOURCE PaperA.CompletePauliLift block
/-
module

public import PaperA.ExactPauliLift
public import PaperA.PauliGibbs

/-! The exact physical Pauli lift for the complete, frequency-aggregated
Davies generator with general single-face rates and energy profiles. -/

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped BigOperators Classical Kronecker Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeDavies PaperA.PauliQuotient PaperA.PauliBlockChannel
open PaperA.ExactPauliLift PaperA.DiamondNorm PaperA.FiniteChainEvolution
open PaperA.NativeCheckAlgebra PaperA.SyndromeSectors PaperA.FiniteBlockEvolution
open PaperA.FiniteBlockMajorant

variable {L : ℕ} [NeZero L]

abbrev Rates (L : ℕ) [NeZero L] := SingleFaceLabel L → ℝ → ℝ

def rate (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (x : PauliClass L) (a : SingleFaceLabel L) : ℝ :=
  r a (bohrDrop hL wX wZ a (syndrome hL x))

/-- Generator in row convention retaining each original single-face label. -/
def generator (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) :
    Matrix (PauliClass L) (PauliClass L) ℝ :=
  Matrix.of fun x y => ∑ a : SingleFaceLabel L,
    ((if move hL a x = y then rate hL wX wZ r x a else 0) -
      (if x = y then rate hL wX wZ r x a else 0))

theorem generator_mulVec (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (f : PauliClass L → ℝ) (x : PauliClass L) :
    (generator hL wX wZ r *ᵥ f) x = ∑ a : SingleFaceLabel L,
      rate hL wX wZ r x a * (f (move hL a x) - f x) := by
  simp only [generator, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, sub_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [Finset.sum_sub_distrib, ite_mul, mul_sub]

theorem generator_mulVec_one (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) :
    generator hL wX wZ r *ᵥ (fun _ => 1) = 0 := by
  funext x
  rw [generator_mulVec]
  simp

theorem generator_offDiagonal_nonneg (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hr : ∀ a ω, 0 ≤ r a ω) (x y : PauliClass L) (hne : x ≠ y) :
    0 ≤ generator hL wX wZ r x y := by
  simp only [generator, Matrix.of_apply, hne, ite_false, sub_zero]
  exact Finset.sum_nonneg fun a _ => by
    split
    · exact hr _ _
    · exact le_rfl

theorem kernel_probability (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hr : ∀ a ω, 0 ≤ r a ω) (t : ℝ) (ht : 0 ≤ t) (x : PauliClass L) :
    (∀ y, 0 ≤ NormedSpace.exp (t • generator hL wX wZ r) x y) ∧
      ∑ y, NormedSpace.exp (t • generator hL wX wZ r) x y = 1 := by
  constructor
  · intro y
    have h := evolve_nonneg (generator hL wX wZ r) (generator_offDiagonal_nonneg hL wX wZ r hr)
      t ht (Pi.single y 1) (fun z => by by_cases hz : z = y <;> simp [hz]) x
    simpa only [evolve, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using h
  · simpa only [evolve, Matrix.mulVec, dotProduct, mul_one] using
      evolve_of_mulVec_zero (generator hL wX wZ r) (fun _ => 1) (generator_mulVec_one hL wX wZ r) t x

private theorem generator_weighted_sum {M : Type*} [AddCommGroup M] [Module ℂ M]
    (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (q : PauliClass L) (B : PauliClass L → M) :
    (∑ x, (generator hL wX wZ r q x : ℂ) • B x) =
      ∑ a : SingleFaceLabel L, (rate hL wX wZ r q a : ℂ) • (B (move hL a q) - B q) := by
  simp only [generator, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_sub, Finset.sum_smul, sub_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [Finset.sum_sub_distrib, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_smul, smul_sub]

variable {J R : Type*} [Fintype J] [Fintype R] [DecidableEq R]

/-- The general native aggregated generator preserves the exact Pauli block
span, also after tensoring with an arbitrary finite reference. -/
theorem referenceGenerator_blockChannel (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (q : PauliClass L) (Y : Matrix (J × R) (J × R) ℂ) :
    referenceDaviesGenerator hL wX wZ HLS r (amplify R (blockChannel hL V q) Y) =
      ∑ x, (generator hL wX wZ r q x : ℂ) • amplify R (blockChannel hL V x) Y := by
  let B (x : PauliClass L) := amplify R (blockChannel hL V x) Y
  let s := syndrome hL q
  have hB := amplify_blockChannel_supported hL V hV q Y
  have hblock : referenceProjector R hL s * B q * referenceProjector R hL s = B q := by
    rw [show referenceProjector R hL s * B q = B q from hB.1]
    exact hB.2
  have hmove (a : SingleFaceLabel L) :
      referenceCoupling R a * B q * (referenceCoupling R a)ᴴ = B (move hL a q) := by
    dsimp only [B]
    rw [blockChannel_move hL V hV, amplify_comp, amplify_sandwich]
    rfl
  obtain ⟨h, _, haction, _⟩ := daviesBlockReduction (R := R) hL wX wZ HLS ha hs r
  change referenceDaviesGenerator hL wX wZ HLS r (B q) = _
  rw [haction s s (B q) hblock, generator_weighted_sum]
  unfold syndromeBlockAction
  simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_smul, zero_add, ite_true, hmove]
  refine Finset.sum_congr rfl fun a _ => ?_
  let u := r a (bohrDrop hL wX wZ a s)
  change (u : ℂ) • B (move hL a q) - (((u + u) / 2 : ℝ) : ℂ) • B q =
    (u : ℂ) • (B (move hL a q) - B q)
  rw [show (u + u) / 2 = u by ring, smul_sub]

theorem nativeGenerator_blockChannel (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (q : PauliClass L) (Y : Matrix J J ℂ) :
    nativeDaviesLinear hL wX wZ HLS r (blockChannel hL V q Y) =
      ∑ x, (generator hL wX wZ r q x : ℂ) • blockChannel hL V x Y := by
  have h := referenceGenerator_blockChannel hL wX wZ r HLS ha hs V hV q
    (Y ⊗ₖ (1 : Matrix Unit Unit ℂ))
  simp only [amplify_kronecker, referenceDaviesGenerator_kronecker] at h
  ext i j
  have he := congrArg (fun Z : RefOperator L Unit => Z (i, ()) (j, ())) h
  rw [nativeDaviesLinear_apply]
  simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one, Matrix.sum_apply, Matrix.smul_apply] using he

def nativeGenerator (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (HLS : NativeOperator L) : MatrixEnd (PhysicalConfig (L := L)) :=
  (nativeDaviesLinear hL wX wZ HLS r).toContinuousLinearMap

def nativeEvolution (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (HLS : NativeOperator L) (t : ℝ) : NativeOperator L →ₗ[ℂ] NativeOperator L :=
  (NormedSpace.exp ((t : ℂ) • nativeGenerator hL wX wZ r HLS)).toLinearMap

theorem nativeEvolution_comp_blockChannel (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (q : PauliClass L) :
    (nativeEvolution hL wX wZ r HLS t).comp (blockChannel hL V q) =
      ∑ x, (NormedSpace.exp (t • generator hL wX wZ r) q x : ℂ) • blockChannel hL V x := by
  apply LinearMap.ext
  intro Y
  let B (x : PauliClass L) : PhysicalConfig (L := L) → PhysicalConfig (L := L) → ℂ :=
    blockChannel hL V x Y
  simp only [nativeEvolution, LinearMap.sum_apply, LinearMap.smul_apply]
  exact exp_action_eq_sum (nativeGenerator hL wX wZ r HLS) (generator hL wX wZ r) B
    (fun x => nativeGenerator_blockChannel hL wX wZ r HLS ha hs V hV x Y) t q

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.CompletePauliLift

-- P1 SOURCE PaperA.NativeAllDecoder block
/-
module

public import PaperA.AllDecoderConverse
public import PaperA.NativeWarmSource
public import PaperA.CompletePauliFiberDecay
public import PaperA.PauliDiamondNorm
public import PaperA.DiagonalPauliComparison

/-! Appendix C's decoder converse for the actual thermally initialized
physical channel with complete KMS rates. -/

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped BigOperators Classical ComplexOrder Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeDavies PaperA.PauliQuotient PaperA.PauliBlockChannel
open PaperA.NativeCheckAlgebra PaperA.SyndromePreparation PaperA.LogicalFiber
open PaperA.PauliDiamondNorm PaperA.DiagonalPauliComparison PaperA.FiniteChainEvolution
open PaperA.AllDecoderConverse PaperA.QuantumChannels PaperA.DiamondNorm

variable {L : ℕ} [NeZero L]

private theorem syndromeWeight_nonneg (wX wZ : Edge (Fin L) → ℝ) (s : Syndrome (L := L)) :
    0 ≤ syndromeGibbsWeight wX wZ s :=
  (syndromeGibbsLaw wX wZ).weight_nonneg s

private theorem syndromeWeight_sum (wX wZ : Edge (Fin L) → ℝ) :
    ∑ s, syndromeGibbsWeight wX wZ s = 1 :=
  (syndromeGibbsLaw wX wZ).normalized

/-- The row law of the thermally initialized source at time t. -/
def warmLaw (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (origin : Syndrome (L := L) → PauliClass L) (t : ℝ) (x : PauliClass L) : ℝ :=
  ∑ s, syndromeGibbsWeight wX wZ s * NormedSpace.exp (t • generator hL wX wZ r) (origin s) x

theorem warmLaw_zero (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s) (x : PauliClass L) :
    warmLaw hL wX wZ r origin 0 x =
      if x = origin (syndrome hL x) then syndromeGibbsWeight wX wZ (syndrome hL x) else 0 := by
  unfold warmLaw
  rw [zero_smul, NormedSpace.exp_zero, Finset.sum_eq_single (syndrome hL x)]
  · by_cases hx : x = origin (syndrome hL x)
    · rw [Matrix.one_apply, ite_eq_left hx.symm, mul_one, ite_eq_left hx]
    · rw [Matrix.one_apply_ne' hx, mul_zero, ite_eq_right hx]
  · intro s _ hs
    have hne : origin s ≠ x := fun h => hs ((ho s).symm.trans (congrArg (syndrome hL) h))
    rw [Matrix.one_apply_ne hne, mul_zero]
  · simp

theorem logicalCoordinate_eq_zero_iff (hL : 5 ≤ L) (R : R1BData (L := L)) (x : PauliClass L) :
    (quotientCoordinates hL R x).2 = 0 ↔ x = correctionOrigin hL R (syndrome hL x) := by
  let s := syndrome hL x
  let k := fiberEquivKernel hL s (correctionRepresentative hL R s) ⟨x, rfl⟩
  let e := logicalKernelCoordinates hL
  change e k = 0 ↔ x = _
  rw [← map_zero e, e.injective.eq_iff]
  constructor
  · intro h
    have hc : x - correctionOrigin hL R s = 0 := congrArg Subtype.val h
    exact sub_eq_zero.mp hc
  · intro h
    apply Subtype.ext
    change x - correctionOrigin hL R s = 0
    exact sub_eq_zero.mpr h

/-- In the correction frame the initial law is the Gibbs law on syndromes
times a point mass at logical label zero. -/
theorem warmLaw_zero_in_coordinates (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (R : R1BData (L := L)) (x : PauliClass L) :
    warmLaw hL wX wZ r (correctionOrigin hL R) 0 x =
      if (quotientCoordinates hL R x).2 = 0 then syndromeGibbsWeight wX wZ (quotientCoordinates hL R x).1
      else 0 := by
  rw [warmLaw_zero hL wX wZ r (correctionOrigin hL R) (syndrome_correctionOrigin hL R)]
  have hiff := logicalCoordinate_eq_zero_iff hL R x
  by_cases hx : x = correctionOrigin hL R (syndrome hL x)
  · rw [ite_eq_left hx, ite_eq_left (hiff.mpr hx)]
    rfl
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hiff.mp h))]

theorem centeredWarmDensity_in_coordinates (hL : 5 ≤ L) (R : R1BData (L := L)) (x : PauliClass L) :
    centeredWarmDensity hL (correctionOrigin hL R) x =
      (if (quotientCoordinates hL R x).2 = 0 then 4096 else 0) - 1 := by
  unfold centeredWarmDensity
  have hiff := logicalCoordinate_eq_zero_iff hL R x
  by_cases hx : x = correctionOrigin hL R (syndrome hL x)
  · rw [ite_eq_left hx, ite_eq_left (hiff.mpr hx)]
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hiff.mp h))]

theorem warmLaw_probability (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (origin : Syndrome (L := L) → PauliClass L) (t : ℝ) (ht : 0 ≤ t) :
    (∀ x, 0 ≤ warmLaw hL wX wZ r origin t x) ∧ (∑ x, warmLaw hL wX wZ r origin t x) = 1 := by
  have hK (s : Syndrome (L := L)) := kernel_probability hL wX wZ r hr t ht (origin s)
  constructor
  · intro x
    exact Finset.sum_nonneg fun s _ => mul_nonneg (syndromeWeight_nonneg wX wZ s) ((hK s).1 x)
  · unfold warmLaw
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hK _).2, mul_one, syndromeWeight_sum]

private theorem weighted_centeredWarmDensity (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (origin : Syndrome (L := L) → PauliClass L) (x : PauliClass L) :
    weight hL wX wZ x * centeredWarmDensity hL origin x =
      (if x = origin (syndrome hL x) then syndromeGibbsWeight wX wZ (syndrome hL x) else 0) -
        weight hL wX wZ x := by
  by_cases hx : x = origin (syndrome hL x)
  · rw [centeredWarmDensity, ite_eq_left hx, ite_eq_left hx, weight]
    ring
  · rw [centeredWarmDensity, ite_eq_right hx, ite_eq_right hx]
    ring

theorem warmLaw_sub_weight_eq_evolve (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s)
    (t : ℝ) (y : PauliClass L) :
    warmLaw hL wX wZ r origin t y - weight hL wX wZ y =
      weight hL wX wZ y * evolve (generator hL wX wZ r) t (centeredWarmDensity hL origin) y := by
  let ν := weight hL wX wZ
  let π := syndromeGibbsWeight wX wZ
  let K := NormedSpace.exp (t • generator hL wX wZ r)
  let f := centeredWarmDensity hL origin
  let m₀ (x : PauliClass L) := if x = origin (syndrome hL x) then π (syndrome hL x) else 0
  have hm : (∑ x, m₀ x * K x y) = warmLaw hL wX wZ r origin t y := by
    rw [← Finset.sum_fiberwise Finset.univ (syndrome hL) (fun x => m₀ x * K x y)]
    unfold warmLaw
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
      (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]
    let o : SyndromeFiber hL s := ⟨origin s, ho s⟩
    rw [Finset.sum_eq_single o]
    · have h₀ : m₀ o.val = π s := by
        have he : o.val = origin (syndrome hL o.val) := congrArg origin o.property.symm
        dsimp only [m₀]
        rw [ite_eq_left he, o.property]
      rw [h₀]
    · intro x _ hx
      have hno : x.val ≠ origin (syndrome hL x.val) := by
        intro he
        apply hx
        exact Subtype.ext (show x.val = o.val from he.trans (congrArg origin x.property))
      simp [m₀, hno]
    · simp
  symm
  calc
    _ = ∑ x, ν x * f x * K x y := by
      change ν y * (∑ x, K y x * f x) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have hbal : ν y * K y x = ν x * K x y := kernel_detailedBalance hL wX wZ r hkms t y x
      rw [← mul_assoc, hbal]
      ring
    _ = (∑ x, m₀ x * K x y) - ∑ x, ν x * K x y := by
      simp_rw [show ∀ x, ν x * f x = m₀ x - ν x from weighted_centeredWarmDensity hL wX wZ origin,
        sub_mul, Finset.sum_sub_distrib]
    _ = _ := by rw [hm, show (∑ x, ν x * K x y) = ν y from weight_stationary hL wX wZ r hkms t y]

/-- The physical Gibbs state is the thermal mixture of normalized syndrome
projectors. Each projector has physical rank 64. -/
def physicalGibbsState (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) : NativeOperator L :=
  ∑ s, (syndromeGibbsWeight wX wZ s : ℂ) • syndromeState hL s

theorem physicalGibbsState_posSemidef (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) :
    (physicalGibbsState hL wX wZ).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro s _
  exact (syndromeState_posSemidef hL s).smul (RCLike.ofReal_nonneg.mpr (syndromeWeight_nonneg wX wZ s))

theorem physicalGibbsState_trace (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) :
    Matrix.trace (physicalGibbsState hL wX wZ) = 1 := by
  simp only [physicalGibbsState, Matrix.trace_sum, Matrix.trace_smul, syndromeState_trace,
    smul_eq_mul, mul_one, ← Complex.ofReal_sum, syndromeWeight_sum, Complex.ofReal_one]

/-- The native encoded storage channel with the fixed physical correction
held fixed at all times. -/
def encodedEvolution (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (HLS : NativeOperator L)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (t : ℝ) :
    Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] NativeOperator L :=
  (nativeEvolution hL wX wZ r HLS t).comp (thermalEncoder hL R wX wZ V)

theorem encodedEvolution_eq_warmLaw (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (t : ℝ) :
    encodedEvolution hL wX wZ r HLS R V t =
      ∑ x, (warmLaw hL wX wZ r (correctionOrigin hL R) t x : ℂ) • blockChannel hL V x := by
  apply LinearMap.ext
  intro X
  simp only [encodedEvolution, thermalEncoder, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  have hb (s : Syndrome (L := L)) :
      nativeEvolution hL wX wZ r HLS t (blockChannel hL V (correctionOrigin hL R s) X) =
        ∑ y, (NormedSpace.exp (t • generator hL wX wZ r) (correctionOrigin hL R s) y : ℂ) • blockChannel hL V y X := by
    have h := LinearMap.congr_fun (nativeEvolution_comp_blockChannel hL wX wZ r HLS ha hs V hcode t
      (correctionOrigin hL R s)) X
    simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] using h
  simp_rw [hb, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [warmLaw, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]

theorem encodedEvolution_isChannel (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (t : ℝ) (ht : 0 ≤ t) :
    IsChannel (encodedEvolution hL wX wZ r HLS R V t) := by
  rw [encodedEvolution_eq_warmLaw hL wX wZ r HLS ha hs R V hcode]
  let μ := warmLaw hL wX wZ r (correctionOrigin hL R) t
  have hμ := warmLaw_probability hL wX wZ r hr (correctionOrigin hL R) t ht
  have hblock (x : PauliClass L) := blockChannel_isChannel hL V hV x
  constructor
  · intro X
    change Matrix.trace ((∑ x, (μ x : ℂ) • blockChannel hL V x) X) = _
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum, Matrix.trace_smul,
      fun x => (hblock x).1 X, smul_eq_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, show ∑ x, μ x = 1 from hμ.2,
      Complex.ofReal_one, one_mul]
  · intro d X hX
    change (amplify (Fin d) (∑ x, (μ x : ℂ) • blockChannel hL V x) X).PosSemidef
    simp only [amplify_sum_apply, amplify_smul_apply]
    exact Matrix.posSemidef_sum _ fun x _ => ((hblock x).2 d X hX).smul (RCLike.ofReal_nonneg.mpr (hμ.1 x))

theorem nativeDiamond_eq_warmLaw_l1 (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (t : ℝ) :
    diamondNorm (encodedEvolution hL wX wZ r HLS R V t - replacer (physicalGibbsState hL wX wZ)) =
      ∑ x, |warmLaw hL wX wZ r (correctionOrigin hL R) t x - weight hL wX wZ x| := by
  have hrep : (∑ x, (weight hL wX wZ x : ℂ) • blockChannel hL V x) =
      replacer (I := Fin 64) (physicalGibbsState hL wX wZ) :=
    sum_fiberUniform_blockChannel hL V hV hcode (syndromeGibbsWeight wX wZ)
  rw [encodedEvolution_eq_warmLaw hL wX wZ r HLS ha hs R V hcode, ← hrep]
  let μ := warmLaw hL wX wZ r (correctionOrigin hL R) t
  let ν := weight hL wX wZ
  change diamondNorm ((∑ x, (μ x : ℂ) • blockChannel hL V x) -
    (∑ x, (ν x : ℂ) • blockChannel hL V x)) = ∑ x, |μ x - ν x|
  rw [← Finset.sum_sub_distrib]
  have h (x : PauliClass L) :
      (μ x : ℂ) • blockChannel hL V x - (ν x : ℂ) • blockChannel hL V x =
      ((μ x - ν x : ℝ) : ℂ) • blockChannel hL V x := by
    rw [Complex.ofReal_sub]
    exact (sub_smul (μ x : ℂ) (ν x : ℂ) (blockChannel hL V x)).symm
  simp_rw [h]
  exact diamondNorm_signed_blockChannel hL V hV hcode (fun x => μ x - ν x)

/-- The manuscript's exact exponential approach bound with the warm source,
valid for the complete KMS generator with a logical-fiber gap. -/
theorem nativeDiamond_le_of_fiberGap (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (gap : ℝ) (hgap : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      gap * weightedNormSq hL wX wZ f ≤ dirichletForm hL wX wZ r f) (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm (encodedEvolution hL wX wZ r HLS R V t - replacer (physicalGibbsState hL wX wZ)) ≤
      min 2 (Real.sqrt 4095 * Real.exp (-gap * t)) := by
  rw [nativeDiamond_eq_warmLaw_l1 hL wX wZ r HLS ha hs R V hV hcode]
  apply le_min
  · let μ := warmLaw hL wX wZ r (correctionOrigin hL R) t
    let ν := weight hL wX wZ
    have hp := warmLaw_probability hL wX wZ r hr (correctionOrigin hL R) t ht
    calc
      _ ≤ ∑ x, (μ x + ν x) := Finset.sum_le_sum fun x _ =>
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp.1 x), abs_of_nonneg (weight_pos hL wX wZ x).le])
      _ = 2 := by rw [Finset.sum_add_distrib, show ∑ x, μ x = 1 from hp.2,
          show ∑ x, ν x = 1 from weight_sum hL wX wZ]; norm_num
  · simp_rw [warmLaw_sub_weight_eq_evolve hL wX wZ r hkms (correctionOrigin hL R)
      (syndrome_correctionOrigin hL R) t, abs_mul, abs_of_nonneg (weight_pos hL wX wZ _).le]
    exact centeredWarmDensity_evolve_l1_le hL wX wZ r hkms gap hgap (correctionOrigin hL R)
      (syndrome_correctionOrigin hL R) t ht

/-- The pointwise conclusion of the paper's all-decoder proposition on the
actual thermally initialized physical channel. -/
theorem native_decoder_error_ge (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (ht : 0 ≤ t) (D : Decoder (PhysicalConfig (L := L)) 64) :
    Targets.replacementThreshold -
        diamondNorm (encodedEvolution hL wX wZ r HLS R V t - replacer (physicalGibbsState hL wX wZ)) ≤
      diamondNorm (D.val.comp (encodedEvolution hL wX wZ r HLS R V t) - LinearMap.id) := by
  have h := recovery_error_ge_of_replacer 64 (by decide) (encodedEvolution hL wX wZ r HLS R V t)
    (encodedEvolution_isChannel hL wX wZ r hr HLS ha hs R V hV hcode t ht)
    (physicalGibbsState hL wX wZ) (physicalGibbsState_posSemidef hL wX wZ) (physicalGibbsState_trace hL wX wZ)
    D.val D.property
  convert h using 1
  norm_num [Targets.replacementThreshold]

/-- The optimized initial-interval lifetime in Appendix C, directly from
the gap of the native complete-frequency KMS Pauli generator. -/
theorem native_optimalLifetime_le_of_fiberGap (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (gap : ℝ) (hgap : 0 < gap) (hc : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      gap * weightedNormSq hL wX wZ f ≤ dirichletForm hL wX wZ r f)
    (ε : ℝ) (hε : 0 < ε) (hεc : ε < Targets.replacementThreshold) :
    Targets.lifetime (fun t => optimalDecoderError 64 (encodedEvolution hL wX wZ r HLS R V t)) ε ≤
      ENNReal.ofReal (Real.log (Real.sqrt 4095 / (Targets.replacementThreshold - ε)) / gap) := by
  apply optimalLifetime_le_of_fiber_decay (encodedEvolution hL wX wZ r HLS R V)
    (encodedEvolution_isChannel hL wX wZ r hr HLS ha hs R V hV hcode)
    (physicalGibbsState hL wX wZ) (physicalGibbsState_posSemidef hL wX wZ) (physicalGibbsState_trace hL wX wZ)
    gap ε hgap hε hεc
  intro t ht
  exact (nativeDiamond_le_of_fiberGap hL wX wZ r hr hkms HLS ha hs R V hV hcode gap hc t ht).trans (min_le_right _ _)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeAllDecoder

-- P1 SOURCE PaperA.NativeGibbsSpectral block
/-
module

public import PaperA.NativeAllDecoder
public import PaperA.NativeSyndromeCount
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Identification of the syndrome mixture with the normalized exponential
of the physical Hamiltonian, and the thermal encoder's Gibbs input identity. -/

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped BigOperators Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.NativeSyndromeResolution PaperA.NativeSyndromeCount
open PaperA.SyndromePreparation PaperA.NativePauli PaperA.NativeCorrection PaperA.PauliBlockChannel

variable {L : ℕ} [NeZero L]

private theorem exp_neg_nativeHamiltonian_mul_projector (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (s : Syndrome (L := L)) :
    NormedSpace.exp (-nativeHamiltonian hL wX wZ) * nativeSyndromeProjector hL s =
      (Real.exp (-syndromeEnergy wX wZ s) : ℂ) • nativeSyndromeProjector hL s := by
  let E : ℂ := (-syndromeEnergy wX wZ s : ℝ)
  let P := nativeSyndromeProjector hL s
  let H := -nativeHamiltonian hL wX wZ
  let S : NativeOperator L := algebraMap ℂ (NativeOperator L) E
  have hscalar : S = E • (1 : NativeOperator L) := Algebra.algebraMap_eq_smul_one E
  have h : SemiconjBy P S H := by
    change P * S = H * P
    rw [hscalar, Matrix.mul_smul, Matrix.mul_one]
    change E • P = (-nativeHamiltonian hL wX wZ) * nativeSyndromeProjector hL s
    rw [Matrix.neg_mul, nativeHamiltonian_mul_projector, ← neg_smul]
    simp [E, P]
  have hexp : NormedSpace.exp S = (Real.exp (-syndromeEnergy wX wZ s) : ℂ) • (1 : NativeOperator L) := by
    have hmap := NormedSpace.map_exp (algebraMap ℂ (NativeOperator L)) (continuous_algebraMap _ _) E
    change (algebraMap ℂ (NativeOperator L)) (NormedSpace.exp E) = NormedSpace.exp S at hmap
    rw [← hmap, ← Complex.exp_eq_exp_ℂ,
      show E = ((-syndromeEnergy wX wZ s : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_exp, Algebra.algebraMap_eq_smul_one]
  have h' := h.exp_right
  change P * NormedSpace.exp S = NormedSpace.exp H * P at h'
  rw [hexp, Matrix.mul_smul, Matrix.mul_one] at h'
  exact h'.symm

theorem exp_neg_nativeHamiltonian (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) :
    NormedSpace.exp (-nativeHamiltonian hL wX wZ) =
      ∑ s, (Real.exp (-syndromeEnergy wX wZ s) : ℂ) • nativeSyndromeProjector hL s := by
  rw [← Finset.sum_congr rfl (fun s _ => exp_neg_nativeHamiltonian_mul_projector hL wX wZ s),
    ← Matrix.mul_sum, nativeSyndromeProjectors_complete, Matrix.mul_one]

/-- The native replacer state is exactly exp(-H) divided by its physical trace. -/
theorem physicalGibbsState_eq_normalized_exp (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) :
    physicalGibbsState hL wX wZ =
      (Matrix.trace (NormedSpace.exp (-nativeHamiltonian hL wX wZ)))⁻¹ •
        NormedSpace.exp (-nativeHamiltonian hL wX wZ) := by
  let Z : ℝ := partitionFunction (syndromeEnergy (L := L) wX wZ)
  have hZ : 0 < Z := syndromePartitionFunction_pos wX wZ
  have htrace : Matrix.trace (NormedSpace.exp (-nativeHamiltonian hL wX wZ)) = (64 : ℂ) * (Z : ℂ) := by
    rw [exp_neg_nativeHamiltonian, Matrix.trace_sum]
    simp only [Matrix.trace_smul, nativeSyndromeProjector_trace, smul_eq_mul, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum]
    exact mul_comm _ _
  rw [htrace, exp_neg_nativeHamiltonian, physicalGibbsState, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [syndromeState, smul_smul, smul_smul]
  have hcoef : (syndromeGibbsWeight wX wZ s : ℂ) * (1 / 64 : ℂ) =
      ((64 : ℂ) * (Z : ℂ))⁻¹ * (Real.exp (-syndromeEnergy wX wZ s) : ℂ) := by
    unfold syndromeGibbsWeight gibbsWeight
    change (((Real.exp (-syndromeEnergy wX wZ s) / Z : ℝ) : ℂ) * (1 / 64 : ℂ)) = _
    rw [Complex.ofReal_div]
    have hZ' : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
    field_simp [hZ']
  rw [hcoef]

/-- Feeding the completely mixed logical state through the fixed thermal
frame produces the physical Gibbs state. -/
theorem thermalEncoder_maximallyMixed (hL : 5 ≤ L) (R : R1BData (L := L)) (wX wZ : Edge (Fin L) → ℝ)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome) :
    thermalEncoder hL R wX wZ V ((1 / 64 : ℂ) • (1 : Matrix (Fin 64) (Fin 64) ℂ)) =
      physicalGibbsState hL wX wZ := by
  have hPV : nativeSyndromeProjector hL zeroSyndrome * V = V := by
    rw [← hCode, Matrix.mul_assoc, hV, Matrix.mul_one]
  simp only [thermalEncoder, physicalGibbsState, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [correction_blockChannel hL R V hPV]
  change _ • ((r1bNativeCorrection R hL s * V) * ((1 / 64 : ℂ) • (1 : Matrix (Fin 64) (Fin 64) ℂ)) *
    (r1bNativeCorrection R hL s * V)ᴴ) = _
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc, r1bNativeCorrection_frame_range R hL V hCode]
  rfl

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeGibbsSpectral

-- P1 SOURCE PaperA.PauliGibbs block
/-
module

public import PaperA.LogicalFiber
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The reversible Gibbs law of the native Pauli quotient and the corresponding
evolution of probability densities. -/

@[expose] public section
namespace PaperA.PauliGibbs
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient
open PaperA.LogicalFiber PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

/-- The native Gibbs law, divided uniformly over the 4096 classes above each syndrome. -/
def pauliGibbsWeight (hL : 5 ≤ L) (w : ℝ) (x : PauliClass L) : ℝ :=
  syndromeGibbsWeight (fun _ => w) (fun _ => w) (syndrome hL x) / 4096

theorem pauliGibbsWeight_pos (hL : 5 ≤ L) (w : ℝ) (x : PauliClass L) :
    0 < pauliGibbsWeight hL w x := by
  unfold pauliGibbsWeight syndromeGibbsWeight gibbsWeight
  exact div_pos (div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)) (by norm_num)

private theorem pauliGibbsWeight_sum_fiber (hL : 5 ≤ L) (w : ℝ) (s : Syndrome (L := L)) :
    (∑ x ∈ Finset.univ.filter (fun x => syndrome hL x = s), pauliGibbsWeight hL w x) =
      syndromeGibbsWeight (fun _ => w) (fun _ => w) s := by
  let π (s : Syndrome (L := L)) := syndromeGibbsWeight (fun _ => w) (fun _ => w) s
  rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
    (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]
  have hterm (x : SyndromeFiber hL s) : pauliGibbsWeight hL w x.val = π s / 4096 := by
    change π (syndrome hL x.val) / 4096 = _
    rw [x.property]
  have hcard : Fintype.card (SyndromeFiber hL s) = 4096 :=
    Nat.card_eq_fintype_card.symm.trans (syndromeFiber_card hL s)
  simp only [hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  ring

/-- Summing a syndrome observable against the quotient Gibbs law gives
its expectation against the native syndrome Gibbs law. -/
theorem pauliGibbsWeight_sum_pullback (hL : 5 ≤ L) (w : ℝ) (g : Syndrome (L := L) → ℝ) :
    (∑ x : PauliClass L, pauliGibbsWeight hL w x * g (syndrome hL x)) =
      ∑ s, syndromeGibbsWeight (fun _ => w) (fun _ => w) s * g s := by
  rw [← Finset.sum_fiberwise Finset.univ (syndrome hL)
    (fun x => pauliGibbsWeight hL w x * g (syndrome hL x))]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x => syndrome hL x = s), pauliGibbsWeight hL w x * g s := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := by rw [← Finset.sum_mul, pauliGibbsWeight_sum_fiber]

theorem pauliGibbsWeight_sum (hL : 5 ≤ L) (w : ℝ) :
    ∑ x : PauliClass L, pauliGibbsWeight hL w x = 1 := by
  have h := pauliGibbsWeight_sum_pullback hL w (fun _ => 1)
  simp only [mul_one] at h
  exact h.trans (syndromeGibbsLaw (L := L) (fun _ => w) (fun _ => w)).normalized

/-- Applying the same physical Pauli jump twice returns to the original class. -/
theorem move_involutive (hL : 5 ≤ L) (a : SingleFaceLabel L) :
    Function.Involutive (move hL a) := by
  intro x
  unfold move
  rw [add_assoc, ZModModule.add_self, add_zero]

private theorem heatBath_kms (γ ω : ℝ) :
    γ / (1 + Real.exp (-(-ω))) = Real.exp (-ω) * (γ / (1 + Real.exp (-ω))) := by
  rw [neg_neg, Real.exp_neg]
  have hp := Real.exp_pos ω
  have hd : 0 < 1 + Real.exp ω := by positivity
  have hi : 0 < 1 + (Real.exp ω)⁻¹ := by positivity
  field_simp [hp.ne', hd.ne', hi.ne']
  ring

/-- The Gibbs-weighted rate agrees with the reverse rate for each labeled jump. -/
theorem move_detailedBalance (hL : 5 ≤ L) (w γ : ℝ)
    (x : PauliClass L) (a : SingleFaceLabel L) :
    pauliGibbsWeight hL w x * rate hL w γ x a =
      pauliGibbsWeight hL w (move hL a x) * rate hL w γ (move hL a x) a := by
  have h := syndromeGibbs_KMS_balance hL (fun _ => w) (fun _ => w) a (syndrome hL x)
    (fun ω => γ / (1 + Real.exp (-ω))) (heatBath_kms γ)
  unfold pauliGibbsWeight rate
  rw [syndrome_move]
  simp only [div_mul_eq_mul_div, h]

/-- Detailed balance for the actual heat-bath quotient generator. -/
theorem generator_detailedBalance (hL : 5 ≤ L) (w γ : ℝ) (x y : PauliClass L) :
    pauliGibbsWeight hL w x * generator hL w γ x y =
      pauliGibbsWeight hL w y * generator hL w γ y x := by
  by_cases hxy : x = y
  · subst y
    rfl
  simp only [generator, Matrix.of_apply, hxy, Ne.symm hxy, ite_false, sub_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : move hL a x = y
  · have hy : move hL a y = x := by rw [← h, move_involutive hL a x]
    rw [ite_eq_left h, ite_eq_left hy]
    simpa only [h] using move_detailedBalance hL w γ x a
  · have hy : move hL a y ≠ x := fun hy => h (hy ▸ move_involutive hL a y)
    simp only [ite_eq_right h, ite_eq_right hy, mul_zero]

/-- The finite-time Pauli kernel satisfies the same Gibbs detailed balance. -/
theorem kernel_detailedBalance (hL : 5 ≤ L) (w γ t : ℝ) (x y : PauliClass L) :
    pauliGibbsWeight hL w x * NormedSpace.exp (t • generator hL w γ) x y =
      pauliGibbsWeight hL w y * NormedSpace.exp (t • generator hL w γ) y x := by
  let Q := generator hL w γ
  let W := Matrix.diagonal (pauliGibbsWeight hL w)
  have hgen : SemiconjBy W Q Qᵀ := by
    change W * Q = Qᵀ * W
    ext i j
    simpa only [W, Q, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, mul_comm
      (generator hL w γ j i) (pauliGibbsWeight hL w j)] using generator_detailedBalance hL w γ i j
  have hexp := (hgen.smul_right t).exp_right
  change W * NormedSpace.exp (t • Q) = NormedSpace.exp (t • Qᵀ) * W at hexp
  rw [← Matrix.transpose_smul, Matrix.exp_transpose] at hexp
  have he := congrArg (fun A : Matrix (PauliClass L) (PauliClass L) ℝ => A x y) hexp
  change pauliGibbsWeight hL w x * NormedSpace.exp (t • Q) x y =
    pauliGibbsWeight hL w y * NormedSpace.exp (t • Q) y x
  simpa only [W, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
    mul_comm (NormedSpace.exp (t • Q) y x) (pauliGibbsWeight hL w y)] using he

/-- The normalized quotient Gibbs law is stationary under the finite-time kernel. -/
theorem pauliGibbsWeight_stationary (hL : 5 ≤ L) (w γ t : ℝ) (y : PauliClass L) :
    (∑ x, pauliGibbsWeight hL w x * NormedSpace.exp (t • generator hL w γ) x y) =
      pauliGibbsWeight hL w y := by
  let Q := generator hL w γ
  let K := NormedSpace.exp (t • Q)
  have hz : Q *ᵥ (fun _ => 1) = 0 := by
    funext x
    simpa only [Q, Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using
      generator_row_sum hL w γ x
  have hrow : ∑ x, K y x = 1 := by
    simpa only [evolve, K, Matrix.mulVec, dotProduct, mul_one] using
      evolve_of_mulVec_zero Q (fun _ => 1) hz t y
  change (∑ x, pauliGibbsWeight hL w x * K x y) = _
  have hbal (x : PauliClass L) :
      pauliGibbsWeight hL w x * K x y = pauliGibbsWeight hL w y * K y x :=
    kernel_detailedBalance hL w γ t x y
  simp_rw [hbal]
  rw [← Finset.mul_sum, hrow, mul_one]

/-- Forward evolution of a row measure, divided by its Gibbs reference
weight, is the observable semigroup applied to the initial density. -/
theorem pauliDensity_evolve (hL : 5 ≤ L) (w γ t : ℝ) (μ : PauliClass L → ℝ)
    (y : PauliClass L) :
    evolve (generator hL w γ) t (fun x => μ x / pauliGibbsWeight hL w x) y =
      (∑ x, μ x * NormedSpace.exp (t • generator hL w γ) x y) / pauliGibbsWeight hL w y := by
  let ν := pauliGibbsWeight hL w
  let K := NormedSpace.exp (t • generator hL w γ)
  apply (eq_div_iff (pauliGibbsWeight_pos hL w y).ne').2
  change (∑ x, K y x * (μ x / ν x)) * ν y = ∑ x, μ x * K x y
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  have hbal : ν x * K x y = ν y * K y x := kernel_detailedBalance hL w γ t x y
  calc
    _ = (μ x / ν x) * (ν y * K y x) := by ring
    _ = _ := by
      rw [← hbal, ← mul_assoc, div_mul_cancel₀ _ (pauliGibbsWeight_pos hL w x).ne']

/-- The unit point mass at a Pauli class, as a density relative to Gibbs weights. -/
def pointMassDensity (hL : 5 ≤ L) (w : ℝ) (x y : PauliClass L) : ℝ :=
  (if y = x then 1 else 0 : ℝ) / pauliGibbsWeight hL w y

/-- In particular, evolution of a point mass density gives the corresponding
row of the Pauli kernel divided by the target Gibbs weight. -/
theorem pauliPointMassDensity_evolve (hL : 5 ≤ L) (w γ t : ℝ) (x y : PauliClass L) :
    evolve (generator hL w γ) t (pointMassDensity hL w x) y =
      NormedSpace.exp (t • generator hL w γ) x y / pauliGibbsWeight hL w y := by
  let K := NormedSpace.exp (t • generator hL w γ)
  change evolve (generator hL w γ) t
    (fun z => (if z = x then 1 else 0 : ℝ) / pauliGibbsWeight hL w z) y = _
  rw [pauliDensity_evolve]
  change (∑ z, (if z = x then 1 else 0 : ℝ) * K z y) / pauliGibbsWeight hL w y =
    K x y / pauliGibbsWeight hL w y
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

/-- The finite-time Pauli semigroup commutes with the logical fiber average. -/
theorem logicalAverage_evolve (hL : 5 ≤ L) (w γ t : ℝ) (f : PauliClass L → ℝ) :
    logicalAverage hL (evolve (generator hL w γ) t f) =
      evolve (generator hL w γ) t (logicalAverage hL f) := by
  let Q := generator hL w γ
  let P := LinearMap.toMatrix' (logicalAverage hL)
  let K := NormedSpace.exp (t • Q)
  have hP : Matrix.toLin' P = logicalAverage hL := Matrix.toLin'_toMatrix' _
  have hgen : Commute P Q := by
    change P * Q = Q * P
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, hP]
    exact (generator_comp_logicalAverage hL w γ).symm
  have hK : Commute P K := (hgen.smul_right t).exp_right
  have hmul (g : PauliClass L → ℝ) : P *ᵥ g = logicalAverage hL g :=
    LinearMap.toMatrix'_mulVec _ _
  change logicalAverage hL (K *ᵥ f) = K *ᵥ logicalAverage hL f
  calc
    _ = P *ᵥ (K *ᵥ f) := (hmul _).symm
    _ = K *ᵥ (P *ᵥ f) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hK.eq]
    _ = _ := by rw [hmul]

private theorem logicalAverage_div_gibbsWeight (hL : 5 ≤ L) (w : ℝ)
    (f : PauliClass L → ℝ) (y : PauliClass L) :
    logicalAverage hL (fun z => f z / pauliGibbsWeight hL w z) y =
      logicalAverage hL f y / pauliGibbsWeight hL w y := by
  rw [logicalAverage_eq_fiber_average, logicalAverage_eq_fiber_average]
  have hν (z : SyndromeFiber hL (syndrome hL y)) :
      pauliGibbsWeight hL w z.val = pauliGibbsWeight hL w y := by
    unfold pauliGibbsWeight
    rw [z.property]
  simp_rw [hν, div_eq_mul_inv, ← Finset.sum_mul, mul_assoc]

/-- The component of a point mass density in the kernel of logical averaging. -/
def centeredPointMassDensity (hL : 5 ≤ L) (w : ℝ) (x : PauliClass L) : PauliClass L → ℝ :=
  pointMassDensity hL w x - logicalAverage hL (pointMassDensity hL w x)

theorem logicalAverage_centeredPointMassDensity (hL : 5 ≤ L) (w : ℝ) (x : PauliClass L) :
    logicalAverage hL (centeredPointMassDensity hL w x) = 0 := by
  rw [centeredPointMassDensity, map_sub, logicalAverage_idempotent, sub_self]

/-- The centered Gibbs density evolves from the centered point mass. -/
theorem centeredPointMassDensity_evolve (hL : 5 ≤ L) (w γ t : ℝ) (x y : PauliClass L) :
    evolve (generator hL w γ) t (centeredPointMassDensity hL w x) y =
      (NormedSpace.exp (t • generator hL w γ) x y -
        logicalAverage hL (fun z => NormedSpace.exp (t • generator hL w γ) x z) y) /
          pauliGibbsWeight hL w y := by
  let Q := generator hL w γ
  let f := pointMassDensity hL w x
  let p (z : PauliClass L) := NormedSpace.exp (t • Q) x z
  have he : evolve Q t f = (fun z => p z / pauliGibbsWeight hL w z) :=
    funext (pauliPointMassDensity_evolve hL w γ t x)
  have hsub : evolve Q t (f - logicalAverage hL f) =
      evolve Q t f - evolve Q t (logicalAverage hL f) := Matrix.mulVec_sub _ _ _
  change evolve Q t (f - logicalAverage hL f) y =
    (p y - logicalAverage hL p y) / pauliGibbsWeight hL w y
  rw [hsub, Pi.sub_apply, ← logicalAverage_evolve, he, logicalAverage_div_gibbsWeight, sub_div]

private theorem logicalAverage_pointMassDensity (hL : 5 ≤ L) (w : ℝ) (x y : PauliClass L) :
    logicalAverage hL (pointMassDensity hL w x) y =
      if syndrome hL y = syndrome hL x then
        1 / syndromeGibbsWeight (fun _ => w) (fun _ => w) (syndrome hL x) else 0 := by
  let F := Finset.univ.filter (fun z => syndrome hL z = syndrome hL y)
  have hsum : (∑ z : SyndromeFiber hL (syndrome hL y), pointMassDensity hL w x z.val) =
      ∑ z ∈ F, pointMassDensity hL w x z :=
    (Finset.sum_subtype (p := fun z => syndrome hL z = syndrome hL y) F (by simp [F])
      (pointMassDensity hL w x)).symm
  rw [logicalAverage_eq_fiber_average, hsum]
  by_cases h : syndrome hL y = syndrome hL x
  · have hx : x ∈ F := by simp [F, h]
    rw [ite_eq_left h, Finset.sum_eq_single_of_mem x hx]
    · let π := syndromeGibbsWeight (fun _ => w) (fun _ => w) (syndrome hL x)
      have hπ : 0 < π := div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)
      rw [pointMassDensity, ite_eq_left rfl]
      change (4096 : ℝ)⁻¹ * (1 / (π / 4096)) = 1 / π
      field_simp [hπ.ne']
    · intro z _ hne
      simp [pointMassDensity, hne]
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    · exact mul_zero _
    · intro z hz
      have hne : z ≠ x := by
        intro he
        subst z
        exact h ((Finset.mem_filter.mp hz).2.symm)
      simp [pointMassDensity, hne]

/-- Squared finite Gibbs-weighted L² norm on the Pauli quotient. -/
def pauliWeightedNormSq (hL : 5 ≤ L) (w : ℝ) (f : PauliClass L → ℝ) : ℝ :=
  ∑ y, pauliGibbsWeight hL w y * (f y) ^ 2

/-- The point source in the paper has squared centered norm 4095 divided by its syndrome weight. -/
theorem centeredPointMassDensity_normSq (hL : 5 ≤ L) (w : ℝ) (x : PauliClass L) :
    pauliWeightedNormSq hL w (centeredPointMassDensity hL w x) =
      4095 / syndromeGibbsWeight (fun _ => w) (fun _ => w) (syndrome hL x) := by
  let π := syndromeGibbsWeight (fun _ => w) (fun _ => w) (syndrome hL x)
  let F := Finset.univ.filter (fun y => syndrome hL y = syndrome hL x)
  let g (y : PauliClass L) := pauliGibbsWeight hL w y * (centeredPointMassDensity hL w x y) ^ 2
  have hπ : 0 < π := div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)
  have hx : x ∈ F := by simp [F]
  have hcard : F.card = 4096 := by
    have hF : Fintype.card (SyndromeFiber hL (syndrome hL x)) = F.card :=
      Fintype.card_of_subtype F (fun y => by simp [F])
    rw [← hF, ← Nat.card_eq_fintype_card, syndromeFiber_card]
  have hcardErase : (F.erase x).card = 4095 := by
    rw [Finset.card_erase_of_mem hx, hcard]
  have houtside (y : PauliClass L) (_ : y ∈ Finset.univ) (hy : y ∉ F) : g y = 0 := by
    have hs : syndrome hL y ≠ syndrome hL x := fun h => hy (by simp [F, h])
    have hne : y ≠ x := fun h => hs (congrArg (syndrome hL) h)
    change pauliGibbsWeight hL w y *
      (pointMassDensity hL w x y - logicalAverage hL (pointMassDensity hL w x) y) ^ 2 = 0
    rw [logicalAverage_pointMassDensity, ite_eq_right hs, pointMassDensity, ite_eq_right hne]
    simp
  have hother (y : PauliClass L) (hy : y ∈ F.erase x) :
      g y = (π / 4096) * (1 / π) ^ 2 := by
    have hs : syndrome hL y = syndrome hL x := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
    have hne := (Finset.mem_erase.mp hy).1
    have hν : pauliGibbsWeight hL w y = π / 4096 := by
      unfold pauliGibbsWeight
      rw [hs]
    change pauliGibbsWeight hL w y *
      (pointMassDensity hL w x y - logicalAverage hL (pointMassDensity hL w x) y) ^ 2 = _
    rw [logicalAverage_pointMassDensity, ite_eq_left hs, pointMassDensity, ite_eq_right hne, zero_div, hν]
    change (π / 4096) * (0 - 1 / π) ^ 2 = _
    ring
  have hxterm : g x = (π / 4096) * (1 / (π / 4096) - 1 / π) ^ 2 := by
    change pauliGibbsWeight hL w x *
      (pointMassDensity hL w x x - logicalAverage hL (pointMassDensity hL w x) x) ^ 2 = _
    rw [logicalAverage_pointMassDensity, ite_eq_left rfl, pointMassDensity, ite_eq_left rfl]
    rfl
  change (∑ y, g y) = 4095 / π
  have hsum : (∑ y ∈ F, g y) = ∑ y, g y :=
    Finset.sum_subset (Finset.filter_subset _ _) houtside
  rw [← hsum, ← Finset.sum_erase_add F g hx, Finset.sum_congr rfl hother,
    Finset.sum_const, nsmul_eq_mul, hcardErase, hxterm]
  field_simp [hπ.ne']
  ring

end
end PaperA.PauliGibbs
-/
-- P1 END PaperA.PauliGibbs
