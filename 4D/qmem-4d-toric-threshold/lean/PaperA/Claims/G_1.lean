module

public import PaperA.ExactPauliLift
public import PaperA.PauliDiamondNorm

/-!
# G.1 · Exact lift and the signed norm identity

Paper label: ae:lem:exact-lift.

Checked Lean declarations:
- `PaperA.ExactPauliLift.nativeEvolutionMap_comp_blockChannel`
- `PaperA.ExactPauliLift.amplify_nativeEvolution_comp_blockChannel`
- `PaperA.PauliDiamondNorm.diamondNorm_signed_blockChannel`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.DiamondBounds block
/-
module

public import PaperA.DiamondNorm
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! A reference-dimension independent bound for the diamond norm test set. -/

@[expose] public section
namespace PaperA.DiamondBounds
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix
open Matrix PaperA.TraceNorm PaperA.DiamondNorm

private theorem contraction_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : IsContraction A) (hB : IsContraction B) :
    IsContraction (A * B) := by
  unfold IsContraction at hA hB ⊢
  have h := hA.conjTranspose_mul_mul_same B
  have he : 1 - (A * B)ᴴ * (A * B) = (1 - Bᴴ * B) + Bᴴ * (1 - Aᴴ * A) * B := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, mul_one, mul_assoc]
    abel
  rw [he]
  exact hB.add h

theorem traceNorm_mul_contractions_le {n : Type*} [Fintype n] [DecidableEq n]
    (A B Y : Matrix n n ℂ) (hA : IsContraction Aᴴ) (hB : IsContraction Bᴴ) :
    traceNorm (A * Y * B) ≤ traceNorm Y := by
  obtain ⟨V, hV, he⟩ := exists_contraction_tracePairing (A * Y * B)
  let W := Aᴴ * V * Bᴴ
  have hW : IsContraction W := contraction_mul _ _ (contraction_mul _ _ hA hV) hB
  have hpair : tracePairing V (A * Y * B) = tracePairing W Y := by
    unfold tracePairing
    congr 1
    rw [← mul_assoc Vᴴ (A * Y) B, Matrix.trace_mul_comm]
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [← he, hpair]
  exact tracePairing_le_traceNorm W Y hW

private theorem traceNorm_mul_rectangular_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix J I ℂ) (B : Matrix I J ℂ) (Y : Matrix I I ℂ)
    (hA : (1 - A * Aᴴ).PosSemidef) (hB : (1 - B * Bᴴ).PosSemidef) :
    traceNorm (A * Y * B) ≤ traceNorm Y := by
  obtain ⟨V, hV, he⟩ := exists_contraction_tracePairing (A * Y * B)
  let W := Aᴴ * V * Bᴴ
  have hW : IsContraction W := by
    change (1 - Wᴴ * W).PosSemidef
    have hV' := hV
    change (1 - Vᴴ * V).PosSemidef at hV'
    have hd : 1 - Wᴴ * W =
        (1 - B * Bᴴ) + B * (1 - Vᴴ * V) * Bᴴ + B * (Vᴴ * (1 - A * Aᴴ) * V) * Bᴴ := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [hd]
    exact (hB.add (hV'.mul_mul_conjTranspose_same B)).add
      ((hA.conjTranspose_mul_mul_same V).mul_mul_conjTranspose_same B)
  have hp : tracePairing V (A * Y * B) = tracePairing W Y := by
    unfold tracePairing
    congr 1
    rw [← Matrix.mul_assoc Vᴴ (A * Y) B, Matrix.trace_mul_comm]
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← he, hp]
  exact tracePairing_le_traceNorm W Y hW

variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R]

private theorem unitWithReference_contraction (i : I) (j : J) :
    let M := Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix R R ℂ)
    (1 - M * Mᴴ).PosSemidef := by
  dsimp only
  let P := Matrix.single i i (1 : ℂ) ⊗ₖ (1 : Matrix R R ℂ)
  have hgram : (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix R R ℂ)) *
      (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix R R ℂ))ᴴ = P := by
    simp [P, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, ← Matrix.mul_kronecker_mul]
  have hPstar : Pᴴ = P := by simp [P, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single]
  have hP : P * P = P := by simp [P, ← Matrix.mul_kronecker_mul]
  have he : (1 - P)ᴴ * (1 - P) = 1 - P := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPstar,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]
    abel
  rw [hgram, ← he]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)

private theorem mat_sum_units (X : Matrix I I ℂ) :
    X = ∑ p : I × I, X p.1 p.2 • Matrix.single p.1 p.2 1 := by
  simpa only [Fintype.sum_prod_type, Matrix.smul_single, smul_eq_mul, mul_one] using
    Matrix.matrix_eq_sum_single X

set_option maxHeartbeats 600000 in
/-- Every finite-dimensional system map has a bound uniform in the reference
dimension, obtained by expanding in left and right matrix units. -/
theorem traceNorm_amplify_le (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (Y : Matrix (I × R) (I × R) ℂ) :
    traceNorm (amplify R F Y) ≤
      (∑ p : (I × I) × (J × J), ‖F (Matrix.single p.1.1 p.1.2 1) p.2.1 p.2.2‖) * traceNorm Y := by
  let EI (i j : I) := Matrix.single i j (1 : ℂ)
  let EJ (i j : J) := Matrix.single i j (1 : ℂ)
  let A (p : (I × I) × (J × J)) := Matrix.single p.2.1 p.1.1 (1 : ℂ)
  let B (p : (I × I) × (J × J)) := Matrix.single p.1.2 p.2.2 (1 : ℂ)
  let c (p : (I × I) × (J × J)) := F (EI p.1.1 p.1.2) p.2.1 p.2.2
  let W (p : (I × I) × (J × J)) := A p ⊗ₖ (1 : Matrix R R ℂ)
  let Z (p : (I × I) × (J × J)) := B p ⊗ₖ (1 : Matrix R R ℂ)
  let G : Matrix (I × R) (I × R) ℂ →ₗ[ℂ] Matrix (J × R) (J × R) ℂ :=
    ∑ p, c p • (mulRightLinearMap (J × R) ℂ (Z p)).comp (mulLeftLinearMap (I × R) ℂ (W p))
  have hsystem (X : Matrix I I ℂ) :
      (∑ p, c p • (A p * X * B p)) = F X := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ p : I × I, X p.1 p.2 • F (EI p.1 p.2) := by
        apply Finset.sum_congr rfl
        intro p _
        have hterm (q : J × J) :
            c (p, q) • (A (p, q) * X * B (p, q)) =
              X p.1 p.2 • (F (EI p.1 p.2) q.1 q.2 • EJ q.1 q.2) := by
          simp [c, A, B, EJ, Matrix.smul_single, smul_eq_mul, mul_comm]
        simp_rw [hterm, ← Finset.smul_sum]
        exact congrArg (fun U : Matrix J J ℂ => X p.1 p.2 • U) (mat_sum_units (F (EI p.1 p.2))).symm
      _ = _ := by
        have h := congrArg F (mat_sum_units X)
        simp only [map_sum, map_smul, EI] at h ⊢
        exact h.symm
  have hG := amplify_eq_of_kronecker F G (fun U V => by
    let K : Matrix J J ℂ →ₗ[ℂ] Matrix (J × R) (J × R) ℂ :=
      { toFun := fun X => X ⊗ₖ V
        map_add' := fun X X' => Matrix.add_kronecker X X' V
        map_smul' := fun r X => Matrix.smul_kronecker r X V }
    have hpiece (p : (I × I) × (J × J)) :
        W p * (U ⊗ₖ V) * Z p = K (A p * U * B p) := by
      change (A p ⊗ₖ (1 : Matrix R R ℂ)) * (U ⊗ₖ V) *
        (B p ⊗ₖ (1 : Matrix R R ℂ)) = _
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rfl
    change G (U ⊗ₖ V) = K (F U)
    simp only [G, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      mulLeftLinearMap_apply, mulRightLinearMap_apply, hpiece, ← map_smul K, ← map_sum K,
      hsystem])
  rw [hG]
  change traceNorm (G Y) ≤ (∑ p, ‖c p‖) * traceNorm Y
  simp only [G, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    mulLeftLinearMap_apply, mulRightLinearMap_apply, Finset.sum_mul]
  apply (traceNorm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p _
  rw [traceNorm_smul]
  exact mul_le_mul_of_nonneg_left (traceNorm_mul_rectangular_le _ _ _
    (unitWithReference_contraction _ _) (unitWithReference_contraction _ _))
    (norm_nonneg _)

theorem diamondValues_bddAbove (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) :
    BddAbove (diamondValues F) := by
  let C := ∑ p : (I × I) × (J × J), ‖F (Matrix.single p.1.1 p.1.2 1) p.2.1 p.2.2‖
  refine ⟨C, ?_⟩
  rintro _ ⟨d, Y, hY, rfl⟩
  exact (traceNorm_amplify_le F Y).trans
    (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => norm_nonneg _) hY)

/-- A single normalized finite-reference test is a lower bound on the diamond norm. -/
theorem test_le_diamondNorm (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (d : ℕ)
    (Y : Matrix (I × Fin d) (I × Fin d) ℂ) (hY : traceNorm Y ≤ 1) :
    traceNorm (amplify (Fin d) F Y) ≤ diamondNorm F :=
  le_csSup (diamondValues_bddAbove F) ⟨d, Y, hY, rfl⟩

theorem diamondNorm_add_le (F G : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) :
    diamondNorm (F + G) ≤ diamondNorm F + diamondNorm G := by
  apply diamondNorm_le
  intro d Y hY
  change traceNorm (amplify (Fin d) F Y + amplify (Fin d) G Y) ≤ _
  exact (traceNorm_add_le _ _).trans
    (add_le_add (test_le_diamondNorm F d Y hY) (test_le_diamondNorm G d Y hY))

/-- Triangle inequality for two differences with a common left endpoint. -/
theorem diamondNorm_sub_triangle_left
    (F G H : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) :
    diamondNorm (G - H) ≤ diamondNorm (F - H) + diamondNorm (F - G) := by
  apply diamondNorm_le
  intro d Y hY
  have h : amplify (Fin d) (G - H) Y =
      amplify (Fin d) (F - H) Y + (-1 : ℂ) • amplify (Fin d) (F - G) Y := by
    ext i j
    change G (referenceBlock Y i.2 j.2) i.1 j.1 - H (referenceBlock Y i.2 j.2) i.1 j.1 =
      F (referenceBlock Y i.2 j.2) i.1 j.1 - H (referenceBlock Y i.2 j.2) i.1 j.1 +
        (-1 : ℂ) * (F (referenceBlock Y i.2 j.2) i.1 j.1 - G (referenceBlock Y i.2 j.2) i.1 j.1)
    ring
  rw [h]
  refine (traceNorm_add_le _ _).trans ?_
  rw [traceNorm_smul, norm_neg, norm_one, one_mul]
  exact add_le_add (test_le_diamondNorm (F - H) d Y hY) (test_le_diamondNorm (F - G) d Y hY)

end
end PaperA.DiamondBounds
-/
-- P1 END PaperA.DiamondBounds

-- P1 SOURCE PaperA.EntanglementWitness block
/-
module

public import PaperA.DiamondBounds

/-! The maximally entangled test and the separable-state distance used
in the recovery lower bound preceding G.12. -/

@[expose] public section
namespace PaperA.EntanglementWitness
noncomputable section

open scoped BigOperators Classical ComplexOrder Matrix
open Matrix PaperA.TraceNorm PaperA.DiamondNorm PaperA.DiamondBounds

/-- Euclidean normalization, independent of the entrywise topology. -/
def Normalized {n : Type*} [Fintype n] (v : n → ℂ) : Prop :=
  ∑ i, ‖v i‖ ^ 2 = 1

/-- The matrix |v⟩⟨v|. -/
def pureState {n : Type*} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec v (star v)

private theorem dotProduct_star_self_eq {n : Type*} [Fintype n] (v : n → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

theorem pureState_selfAdjoint {n : Type*} (v : n → ℂ) : (pureState v)ᴴ = pureState v := by
  simp [pureState, Matrix.conjTranspose_vecMulVec]

theorem pureState_idempotent {n : Type*} [Fintype n] (v : n → ℂ) (hv : Normalized v) :
    pureState v * pureState v = pureState v := by
  unfold Normalized at hv
  simp [pureState, Matrix.vecMulVec_mul_vecMulVec, dotProduct_star_self_eq, hv]

theorem pureState_trace {n : Type*} [Fintype n] (v : n → ℂ) (hv : Normalized v) :
    Matrix.trace (pureState v) = 1 := by
  unfold Normalized at hv
  rw [pureState, Matrix.trace_vecMulVec, dotProduct_comm, dotProduct_star_self_eq, hv]
  rfl

theorem pureState_posSemidef {n : Type*} [Fintype n] (v : n → ℂ) (hv : Normalized v) :
    (pureState v).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (pureState v)
  rwa [pureState_selfAdjoint, pureState_idempotent v hv] at h

private theorem real_part_sum {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re := by
  simpa only [Complex.reCLM_apply] using map_sum Complex.reCLM f Finset.univ

/-- The trace norm of an orthogonal projector equals its trace. -/
theorem traceNorm_projection {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ)
    (hP : Pᴴ = P) (hidem : P * P = P) : traceNorm P = (Matrix.trace P).re := by
  let G := Pᴴ * P
  let hG := Matrix.isHermitian_conjTranspose_mul_self P
  let eigs := hG.eigenvalues
  let U := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star hG.eigenvectorUnitary)
  let D := Matrix.diagonal (fun i => (eigs i : ℂ))
  have hg : G = P := by dsimp [G]; rw [hP, hidem]
  have hd : U G = D := by
    simpa only [U, G, D, eigs, RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using
      hG.conjStarAlgAut_star_eigenvectorUnitary
  have hdi : D * D = D := by
    rw [← hd, ← map_mul, hg, hidem]
  have heigs (i : n) : eigs i = 0 ∨ eigs i = 1 := by
    have he := congrArg (fun A : Matrix n n ℂ => A i i) hdi
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at he
    have he' : eigs i * eigs i = eigs i := by exact_mod_cast he
    have hz : eigs i * (eigs i - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (by linarith)
  have ht : (Matrix.trace P).re = ∑ i, eigs i := by
    rw [← hg, hG.trace_eq_sum_eigenvalues, real_part_sum]
    simp [eigs]
  rw [ht]
  change (∑ i, Real.sqrt (eigs i)) = ∑ i, eigs i
  exact Finset.sum_congr rfl fun i _ => by rcases heigs i with h | h <;> simp [h]

theorem traceNorm_pureState {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ)
    (hv : Normalized v) : traceNorm (pureState v) = 1 := by
  rw [traceNorm_projection _ (pureState_selfAdjoint v) (pureState_idempotent v hv),
    pureState_trace v hv, Complex.one_re]

private theorem trace_pure_mul_pure {n : Type*} [Fintype n] (v w : n → ℂ) :
    (Matrix.trace (pureState v * pureState w)).re = ‖star v ⬝ᵥ w‖ ^ 2 := by
  have hc : star (star v ⬝ᵥ w) = v ⬝ᵥ star w := by
    simp [dotProduct]
  simp only [pureState, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
    Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
  rw [← hc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Product of two pure vectors in the system-reference entry convention. -/
def productVector {I R : Type*} (u : I → ℂ) (v : R → ℂ) : I × R → ℂ :=
  fun ij => u ij.1 * v ij.2

theorem productVector_normalized {I R : Type*} [Fintype I] [Fintype R]
    (u : I → ℂ) (v : R → ℂ) (hu : Normalized u) (hv : Normalized v) :
    Normalized (productVector u v) := by
  unfold Normalized at *
  rw [Fintype.sum_prod_type]
  simpa only [productVector, norm_mul, mul_pow, ← Finset.mul_sum, hv, mul_one] using hu

/-- Finite convex combinations of pure product density matrices. -/
def Separable {I R : Type*} [Fintype I] [Fintype R] (ρ : Matrix (I × R) (I × R) ℂ) : Prop :=
  ∃ k : ℕ, ∃ p : Fin k → ℝ, ∃ u : Fin k → I → ℂ, ∃ v : Fin k → R → ℂ,
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ (∀ a, Normalized (u a)) ∧ (∀ a, Normalized (v a)) ∧
      ρ = ∑ a, (p a : ℂ) • pureState (productVector (u a) (v a))

theorem separable_trace {I R : Type*} [Fintype I] [Fintype R]
    {ρ : Matrix (I × R) (I × R) ℂ} (hρ : Separable ρ) : Matrix.trace ρ = 1 := by
  obtain ⟨k, p, u, v, _, hp, hu, hv, rfl⟩ := hρ
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    pureState_trace _ (productVector_normalized _ _ (hu _) (hv _)), mul_one,
    ← Complex.ofReal_sum, hp, Complex.ofReal_one]

/-- The diagonal maximally entangled vector in dimension m. -/
def bellVector (m : ℕ) (ij : Fin m × Fin m) : ℂ :=
  if ij.1 = ij.2 then ((Real.sqrt (m : ℝ))⁻¹ : ℝ) else 0

def bellState (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  pureState (bellVector m)

theorem bellVector_normalized (m : ℕ) (hm : 0 < m) : Normalized (bellVector m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hrow (i : Fin m) : ∑ j : Fin m, ‖bellVector m (i, j)‖ ^ 2 = (m : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single i]
    · simp [bellVector, Complex.norm_real, Real.norm_eq_abs]
    · intro j _ hj
      simp [bellVector, hj.symm]
    · simp
  unfold Normalized
  rw [Fintype.sum_prod_type]
  simp [hrow, nsmul_eq_mul, ne_of_gt hm']

private theorem bell_overlap_product (m : ℕ) (hm : 0 < m) (u v : Fin m → ℂ)
    (hu : Normalized u) (hv : Normalized v) :
    (Matrix.trace (bellState m * pureState (productVector u v))).re ≤ (m : ℝ)⁻¹ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : star (bellVector m) ⬝ᵥ productVector u v =
      (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) * ∑ i, u i * v i := by
    unfold dotProduct
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [bellVector, productVector]
    · intro j _ hj
      simp [bellVector, hj.symm]
    · simp
  have hcs : ‖∑ i, u i * v i‖ ≤ 1 := by
    calc
      _ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by simpa only [norm_mul] using norm_sum_le Finset.univ (fun i => u i * v i)
      _ ≤ √(∑ i, ‖u i‖ ^ 2) * √(∑ i, ‖v i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = 1 := by rw [show (∑ i, ‖u i‖ ^ 2) = 1 from hu, show (∑ i, ‖v i‖ ^ 2) = 1 from hv]; simp
  rw [bellState, trace_pure_mul_pure, hd, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (m : ℝ))⁻¹), inv_pow, Real.sq_sqrt hm'.le]
  have hsq : ‖∑ i, u i * v i‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hcs 2
  exact mul_le_of_le_one_right (by positivity) hsq

/-- A separable output has at most 1/m overlap with the maximally entangled state. -/
theorem separable_bell_overlap_le (m : ℕ) (hm : 0 < m)
    {ρ : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ} (hρ : Separable ρ) :
    (Matrix.trace (bellState m * ρ)).re ≤ (m : ℝ)⁻¹ := by
  obtain ⟨k, p, u, v, hp0, hp, hu, hv, rfl⟩ := hρ
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    real_part_sum, Complex.re_ofReal_mul]
  calc
    _ ≤ ∑ a, p a * (m : ℝ)⁻¹ := by
      exact Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (bell_overlap_product m hm (u a) (v a) (hu a) (hv a)) (hp0 a)
    _ = _ := by rw [← Finset.sum_mul, hp, one_mul]

/-- The trace-norm lower bound obtained by testing with the reflection 2P − I. -/
theorem projection_test_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    (P X : Matrix n n ℂ) (hP : Pᴴ = P) (hidem : P * P = P)
    (htP : Matrix.trace P = 1) (htX : Matrix.trace X = 1) :
    2 * (1 - (Matrix.trace (P * X)).re) ≤ traceNorm (P - X) := by
  let V := P + P - 1
  have hVstar : Vᴴ = V := by simp [V, hP]
  have hV : IsContraction V := by
    have h : Vᴴ * V = 1 := by
      rw [hVstar]
      simp only [V, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hidem]
      abel
    rw [IsContraction, h, sub_self]
    exact Matrix.PosSemidef.zero
  have hpair := tracePairing_le_traceNorm V (P - X) hV
  have he : tracePairing V (P - X) = 2 * (1 - (Matrix.trace (P * X)).re) := by
    rw [tracePairing, hVstar]
    simp only [V, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.one_mul, hidem, Matrix.trace_sub, Matrix.trace_add,
      htP, htX, Complex.sub_re, Complex.add_re, Complex.one_re]
    ring
  rwa [he] at hpair

/-- The maximally entangled test gives the unhalved distance 2(1 − 1/m)
from every separable state. -/
theorem separable_bell_distance_ge (m : ℕ) (hm : 0 < m)
    {ρ : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ} (hρ : Separable ρ) :
    2 * (1 - (m : ℝ)⁻¹) ≤ traceNorm (bellState m - ρ) := by
  have hv := bellVector_normalized m hm
  have h := projection_test_lower_bound (bellState m) ρ
    (pureState_selfAdjoint _) (pureState_idempotent _ hv) (pureState_trace _ hv) (separable_trace hρ)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (separable_bell_overlap_le m hm hρ) 1)
    (by norm_num)).trans h

/-- The actual matrix tested by the diamond norm is an admissible input. -/
theorem bellState_traceNorm (m : ℕ) (hm : 0 < m) : traceNorm (bellState m) = 1 :=
  traceNorm_pureState _ (bellVector_normalized m hm)

/-- A map is entanglement breaking if it produces a separable state on every
joint input state of the system and a finite reference. -/
def IsEntanglementBreaking {I J : Type*} [Fintype I] [Fintype J]
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) : Prop :=
  ∀ (d : ℕ) (Y : Matrix (I × Fin d) (I × Fin d) ℂ),
    Y.PosSemidef → Matrix.trace Y = 1 → Separable (amplify (Fin d) F Y)

/-- An entanglement-breaking map is at least 2(1 − 1/m) from the identity
in the unhalved diamond norm. -/
theorem entanglementBreaking_diamond_distance_ge (m : ℕ) (hm : 0 < m)
    (F : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (hF : IsEntanglementBreaking F) :
    2 * (1 - (m : ℝ)⁻¹) ≤ diamondNorm (F - LinearMap.id) := by
  let Φ := bellState m
  let ρ := amplify (Fin m) F Φ
  have hv := bellVector_normalized m hm
  have hρ : Separable ρ := hF m Φ (pureState_posSemidef _ hv) (pureState_trace _ hv)
  have h := test_le_diamondNorm (F - LinearMap.id) m Φ (bellState_traceNorm m hm).le
  have hd : amplify (Fin m) (F - LinearMap.id) Φ = ρ - Φ := by
    ext i j
    rfl
  have hflip : ρ - Φ = (-1 : ℂ) • (Φ - ρ) := by rw [neg_one_smul, neg_sub]
  rw [hd, hflip, traceNorm_smul, norm_neg, norm_one, one_mul] at h
  exact (separable_bell_distance_ge m hm hρ).trans h

/-- An approximation by an entanglement-breaking map gives the recovery
lower bound with the diamond approximation error subtracted. -/
theorem diamond_distance_ge_of_entanglementBreaking_approx (m : ℕ) (hm : 0 < m)
    (F M : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (hM : IsEntanglementBreaking M) (ε : ℝ) (happrox : diamondNorm (F - M) ≤ ε) :
    2 * (1 - (m : ℝ)⁻¹) - ε ≤ diamondNorm (F - LinearMap.id) := by
  have hlower := entanglementBreaking_diamond_distance_ge m hm M hM
  have htriangle := diamondNorm_sub_triangle_left F M LinearMap.id
  linarith

end
end PaperA.EntanglementWitness
-/
-- P1 END PaperA.EntanglementWitness

-- P1 SOURCE PaperA.ExactPauliLift block
/-
module

public import PaperA.PauliBlockChannel
public import PaperA.FiniteBlockEvolution

/-! Native syndrome support and exact Davies evolution of Pauli block channels. -/

@[expose] public section
namespace PaperA.ExactPauliLift
noncomputable section

open scoped BigOperators Classical Kronecker Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeDavies PaperA.SyndromeSectors PaperA.PairChain
open PaperA.PauliQuotient PaperA.PauliBlockChannel PaperA.DiamondNorm
open PaperA.SectorMajorant PaperA.SyndromePreparation PaperA.LocalAgreement
open PaperA.NativeCheckAlgebra
open PaperA.FiniteBlockEvolution PaperA.DaviesComparison PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

private theorem mem_span_faceChains (hL : 5 ≤ L) (c : TwoChain L) :
    c ∈ Submodule.span (ZMod 2) (Set.range (faceChain hL)) := by
  let S := Submodule.span (ZMod 2) (Set.range (faceChain hL))
  have h : c.val ∈ S.map (grade 2).subtype := by
    rw [← expand_atoms c.val]
    apply Submodule.sum_mem
    intro w hw
    apply Submodule.smul_mem
    obtain ⟨p, hp, he⟩ := every_face hL w (c.property hw)
    refine ⟨faceChain hL ⟨p, hp⟩, Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    exact congrArg atom he
  obtain ⟨b, hb, he⟩ := h
  have he' : b = c := Subtype.ext he
  exact he' ▸ hb

/-- All Pauli classes are generated by the actual single-face X and Z updates. -/
theorem labelClass_span (hL : 5 ≤ L) :
    Submodule.span (ZMod 2) (Set.range (labelClass hL)) = (⊤ : Submodule (ZMod 2) (PauliClass L)) := by
  let S := Submodule.span (ZMod 2) (Set.range (labelClass hL))
  let Z := (LinearMap.inl (ZMod 2) (SectorClass L) (SectorClass L)).comp (cubeBoundaries L).mkQ
  let X := (LinearMap.inr (ZMod 2) (SectorClass L) (SectorClass L)).comp (cubeBoundaries L).mkQ
  have hmem {F : TwoChain L →ₗ[ZMod 2] PauliClass L}
      (hF : ∀ p : PhysicalFace (L := L), F (faceChain hL p) ∈ S) (c : TwoChain L) : F c ∈ S := by
    change c ∈ S.comap F
    apply (Submodule.span_le.mpr ?_) (mem_span_faceChains hL c)
    rintro _ ⟨p, rfl⟩
    exact hF p
  apply top_unique
  intro q _
  obtain ⟨z, hz⟩ := (cubeBoundaries L).mkQ_surjective q.1
  obtain ⟨x, hx⟩ := (cubeBoundaries L).mkQ_surjective q.2
  have hZ : Z z ∈ S := by
    apply hmem
    intro p
    exact Submodule.subset_span ⟨⟨.z, p.val, p.property⟩, rfl⟩
  have hX : X x ∈ S := by
    apply hmem
    intro p
    let b := dualToPhysicalFace hL p
    apply Submodule.subset_span
    refine ⟨⟨.x, b.val, b.property⟩, ?_⟩
    change (0, sectorClass (faceChain hL ((dualToPhysicalFace hL).symm b))) =
      (0, sectorClass (faceChain hL p))
    rw [Equiv.symm_apply_apply]
  have hq : Z z + X x = q := by
    change ((cubeBoundaries L).mkQ z + 0, 0 + (cubeBoundaries L).mkQ x) = q
    simp only [add_zero, zero_add, hz, hx]
  exact hq ▸ S.add_mem hZ hX

/-- A property of Pauli classes follows by checking zero and checking each
native single-face jump. -/
theorem pauliClass_induction (hL : 5 ≤ L) (P : PauliClass L → Prop) (h0 : P 0)
    (hstep : ∀ a q, P q → P (move hL a q)) (q : PauliClass L) : P q := by
  have hq : q ∈ Submodule.span (ZMod 2) (Set.range (labelClass hL)) := by
    rw [labelClass_span hL]
    exact Submodule.mem_top
  have hh : ∀ y, P y → P (y + q) := by
    induction hq using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b, rfl⟩ := ha
      exact hstep b
    | zero =>
      intro y hy
      simpa only [add_zero] using hy
    | add a b _ _ ha hb =>
      intro y hy
      rw [← add_assoc]
      exact hb _ (ha _ hy)
    | smul a b _ hb =>
      by_cases ha : a = 0
      · intro y hy
        simpa only [ha, zero_smul, add_zero] using hy
      · simpa only [PaperA.NativeChecks.zmod_two_eq_one_of_ne_zero a ha, one_smul] using hb
  simpa only [zero_add] using hh 0 h0

variable {J R : Type*} [Fintype J] [Fintype R] [DecidableEq R]

/-- With the reference left untouched, the block channel is supported on
both sides by the projector of its actual native syndrome. -/
theorem amplify_blockChannel_supported (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) J ℂ)
    (hV : nativeSyndromeProjector hL zeroSyndrome * V = V) (q : PauliClass L)
    (Y : Matrix (J × R) (J × R) ℂ) :
    let B := amplify R (blockChannel hL V q) Y
    let P := referenceProjector R hL (syndrome hL q)
    P * B = B ∧ B * P = B := by
  let supported (x : PauliClass L) : Prop :=
    let B := amplify R (blockChannel hL V x) Y
    let P := referenceProjector R hL (syndrome hL x)
    P * B = B ∧ B * P = B
  change supported q
  apply pauliClass_induction hL supported
  · have hzero : syndrome (L := L) hL 0 = zeroSyndrome := by
      apply Subtype.ext
      change (sectorBoundary hL 0, sectorBoundary hL 0) = (0, 0)
      simp
    let W := V ⊗ₖ (1 : Matrix R R ℂ)
    let P := referenceProjector R hL (zeroSyndrome (L := L))
    have hw : P * W = W := by
      simp only [P, W, referenceProjector, ← Matrix.mul_kronecker_mul, hV, Matrix.one_mul]
    have hP : Pᴴ = P := by
      simp only [P, referenceProjector, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        PaperA.NativeCheckAlgebra.nativeSyndromeProjector_selfAdjoint]
    have hw' : Wᴴ * P = Wᴴ := by
      simpa only [Matrix.conjTranspose_mul, hP] using congrArg Matrix.conjTranspose hw
    unfold supported
    rw [hzero, blockChannel_zero hL V hV, amplify_sandwich]
    change P * (W * Y * Wᴴ) = W * Y * Wᴴ ∧ W * Y * Wᴴ * P = W * Y * Wᴴ
    constructor
    · rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hw]
    · rw [Matrix.mul_assoc (W * Y), hw']
  · intro a x hx
    let B := amplify R (blockChannel hL V x) Y
    let s := syndrome hL x
    let U := referenceCoupling R a
    let Z := U * B * Uᴴ
    let P := referenceProjector R hL (updateSyndrome hL a s)
    unfold supported
    rw [syndrome_move, blockChannel_move hL V hV, amplify_comp, amplify_sandwich]
    change P * Z = Z ∧ Z * P = Z
    exact coupling_block_supported (R := R) hL a s s B hx.1 hx.2

theorem generator_weighted_sum {M : Type*} [AddCommGroup M] [Module ℂ M]
    (hL : 5 ≤ L) (w γ : ℝ) (q : PauliClass L) (B : PauliClass L → M) :
    (∑ r, (generator hL w γ q r : ℂ) • B r) =
      ∑ a : SingleFaceLabel L, (rate hL w γ q a : ℂ) • (B (move hL a q) - B q) := by
  simp only [generator, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_sub,
    Finset.sum_smul, sub_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [Finset.sum_sub_distrib, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_smul, smul_sub]

/-- The complete frequency-aggregated Davies generator acts on the amplified
block channel by the row of Q at its initial Pauli class. -/
theorem referenceDaviesGenerator_blockChannel (hL : 5 ≤ L) (w γ : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (q : PauliClass L) (Y : Matrix (J × R) (J × R) ℂ) :
    referenceDaviesGenerator hL (fun _ => w) (fun _ => w) HLS
      (fun _ ω => γ / (1 + Real.exp (-ω))) (amplify R (blockChannel hL V q) Y) =
      ∑ r, (generator hL w γ q r : ℂ) • amplify R (blockChannel hL V r) Y := by
  let B (r : PauliClass L) := amplify R (blockChannel hL V r) Y
  let s := syndrome hL q
  have hB := amplify_blockChannel_supported hL V hV q Y
  have hblock : referenceProjector R hL s * B q * referenceProjector R hL (addSyndromes s zeroSyndrome) = B q := by
    rw [addSyndromes_zero, show referenceProjector R hL s * B q = B q from hB.1]
    exact hB.2
  have hmove (a : SingleFaceLabel L) :
      referenceCoupling R a * B q * (referenceCoupling R a)ᴴ = B (move hL a q) := by
    dsimp only [B]
    rw [blockChannel_move hL V hV, amplify_comp, amplify_sandwich]
    rfl
  obtain ⟨h, _, hg⟩ := referenceDaviesGenerator_pairBlock (R := R) hL w γ HLS ha hs
  have he := hg zeroSyndrome s (B q) hblock
  have hphase : phase w h zeroSyndrome s = 0 := by simp [phase, addSyndromes_zero]
  rw [killing_zero_difference, add_zero, hphase, Complex.ofReal_zero, mul_zero, add_zero] at he
  change referenceDaviesGenerator hL (fun _ => w) (fun _ => w) HLS
    (fun _ ω => γ / (1 + Real.exp (-ω))) (B q) = ∑ r, (generator hL w γ q r : ℂ) • B r
  rw [he, generator_weighted_sum]
  simp only [hmove, jumpRate_zero_difference, jumpTotal, Complex.ofReal_sum, Finset.sum_smul,
    rate, ← nativeHeatBath_eq_localRate, smul_sub, Finset.sum_sub_distrib, s]

/-- The native matrix generator satisfies the same exact block identity
without an auxiliary reference. -/
theorem nativeHeatBathGenerator_blockChannel (hL : 5 ≤ L) (w γ : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (q : PauliClass L) (Y : Matrix J J ℂ) :
    Matrix.of (nativeHeatBathGenerator hL w γ HLS (blockChannel hL V q Y)) =
      ∑ r, (generator hL w γ q r : ℂ) • blockChannel hL V r Y := by
  have h := referenceDaviesGenerator_blockChannel hL w γ HLS ha hs V hV q (Y ⊗ₖ (1 : Matrix Unit Unit ℂ))
  simp only [amplify_kronecker, referenceDaviesGenerator_kronecker] at h
  ext i j
  have he := congrArg (fun Z : RefOperator L Unit => Z (i, ()) (j, ())) h
  change (nativeDaviesLinear hL (fun _ => w) (fun _ => w) HLS
    (fun _ ω => γ / (1 + Real.exp (-ω))) (blockChannel hL V q Y)) i j = _
  rw [nativeDaviesLinear_apply]
  simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one, Matrix.sum_apply,
    Matrix.smul_apply] using he

/-- The native Davies semigroup on an amplified Pauli block is the exact
mixture given by the corresponding row of exp(t Q). -/
theorem referenceHeatBathEvolution_blockChannel (hL : 5 ≤ L) (w γ : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (q : PauliClass L) (Y : Matrix (J × R) (J × R) ℂ) :
    Matrix.of (referenceHeatBathEvolution hL w γ HLS t (amplify R (blockChannel hL V q) Y)) =
      ∑ r, (NormedSpace.exp (t • generator hL w γ) q r : ℂ) • amplify R (blockChannel hL V r) Y := by
  let B (r : PauliClass L) :
      (PhysicalConfig (L := L) × R) → (PhysicalConfig (L := L) × R) → ℂ :=
    amplify R (blockChannel hL V r) Y
  let G := referenceHeatBathGenerator (R := R) hL w γ HLS
  have hstep (r : PauliClass L) : G (B r) = ∑ a, (generator hL w γ r a : ℂ) • B a := by
    change referenceDaviesLinear hL (fun _ => w) (fun _ => w) HLS
      (fun _ ω => γ / (1 + Real.exp (-ω))) (amplify R (blockChannel hL V r) Y) =
        ∑ a, (generator hL w γ r a : ℂ) • amplify R (blockChannel hL V a) Y
    rw [referenceDaviesLinear_apply]
    exact referenceDaviesGenerator_blockChannel hL w γ HLS ha hs V hV r Y
  exact exp_action_eq_sum G (generator hL w γ) B hstep t q

/-- The semigroup identity in `ae:lem:exact-lift` as an equality of native linear maps. -/
theorem nativeEvolutionMap_comp_blockChannel (hL : 5 ≤ L) (w γ : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (q : PauliClass L) :
    (nativeEvolutionMap hL w γ HLS t).comp (blockChannel hL V q) =
      ∑ r, (NormedSpace.exp (t • generator hL w γ) q r : ℂ) • blockChannel hL V r := by
  apply LinearMap.ext
  intro Y
  let B (r : PauliClass L) : PhysicalConfig (L := L) → PhysicalConfig (L := L) → ℂ :=
    blockChannel hL V r Y
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  exact exp_action_eq_sum (nativeHeatBathGenerator hL w γ HLS) (generator hL w γ) B
    (fun r => nativeHeatBathGenerator_blockChannel hL w γ HLS ha hs V hV r Y) t q

/-- Amplifying the composition leaves an arbitrary finite reference untouched. -/
theorem amplify_nativeEvolution_comp_blockChannel (hL : 5 ≤ L) (w γ : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (q : PauliClass L) (Y : Matrix (J × R) (J × R) ℂ) :
    amplify R ((nativeEvolutionMap hL w γ HLS t).comp (blockChannel hL V q)) Y =
      ∑ r, (NormedSpace.exp (t • generator hL w γ) q r : ℂ) • amplify R (blockChannel hL V r) Y := by
  rw [amplify_comp, amplify_nativeEvolutionMap]
  exact referenceHeatBathEvolution_blockChannel hL w γ HLS ha hs V hV t q Y

omit [Fintype J] [Fintype R] [DecidableEq R] in
/-- The coefficients in the exact lift are probabilities for nonnegative time
and nonnegative bath rate scale. -/
theorem pauliKernel_probability (hL : 5 ≤ L) (w γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) (q : PauliClass L) :
    (∀ r, 0 ≤ NormedSpace.exp (t • generator hL w γ) q r) ∧
      ∑ r, NormedSpace.exp (t • generator hL w γ) q r = 1 := by
  constructor
  · intro r
    have h := evolve_nonneg (generator hL w γ) (generator_offDiagonal_nonneg hL w γ hγ)
      t ht (Pi.single r 1) (fun j => by by_cases hj : j = r <;> simp [hj]) q
    simpa only [evolve, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using h
  · have hzero : (generator hL w γ) *ᵥ (fun _ => 1) = 0 := by
      funext j
      simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using generator_row_sum hL w γ j
    simpa only [evolve, Matrix.mulVec, dotProduct, mul_one] using
      evolve_of_mulVec_zero (generator hL w γ) (fun _ => 1) hzero t q

end
end PaperA.ExactPauliLift
-/
-- P1 END PaperA.ExactPauliLift

-- P1 SOURCE PaperA.FiniteBlockEvolution block
/-
module

public import PaperA.FiniteBlockMajorant

/-! A finite generator identity propagates to the full operator exponential. -/

@[expose] public section
namespace PaperA.FiniteBlockEvolution
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.FiniteBlockMajorant

/-- A family whose generator action is given by the rows of a real matrix
evolves with the corresponding rows of that matrix's exponential. -/
theorem exp_action_eq_sum {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (G : MatrixEnd A) (Q : Matrix I I ℝ) (B : I → A → A → ℂ)
    (hstep : ∀ r, G (B r) = ∑ a, (Q r a : ℂ) • B a) (t : ℝ) (q : I) :
    NormedSpace.exp ((t : ℂ) • G) (B q) =
      ∑ r, (NormedSpace.exp (t • Q) q r : ℂ) • B r := by
  have hpow (n : ℕ) (r : I) : (G ^ n) (B r) = ∑ a, ((Q ^ n) r a : ℂ) • B a := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, one_apply_eq_self, Finset.sum_eq_single r]
      · simp
      · intro a _ ha
        simp [Ne.symm ha]
      · simp
    | succ n ih =>
      rw [pow_succ' G, mul_apply_eq_comp, ih]
      simp only [map_sum, map_smul, hstep, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [pow_succ Q, Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_smul]
      simp only [Complex.ofReal_mul]
  let mix : Matrix I I ℝ →L[ℝ] (A → A → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun C => ∑ r, C q r • B r
        map_add' := by intro C D; simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro c C
          simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hmix (C : Matrix I I ℝ) : mix C = ∑ r, (C q r : ℂ) • B r := rfl
  let ev : MatrixEnd A →L[ℂ] (A → A → ℂ) := ContinuousLinearMap.apply ℂ _ (B q)
  have hG := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • G)).mapL ev
  have hQ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).mapL mix
  have hscale (n : ℕ) : (((t : ℂ) • G) ^ n) (B q) = (t : ℂ) ^ n • (G ^ n) (B q) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' ((t : ℂ) • G), pow_succ' G, mul_apply_eq_comp, mul_apply_eq_comp, ih]
      simp only [smul_apply, map_smul, pow_succ' (t : ℂ), mul_smul]
      exact smul_comm _ _ _
  change ev (NormedSpace.exp ((t : ℂ) • G)) = ∑ r, (NormedSpace.exp (t • Q) q r : ℂ) • B r
  rw [← hmix]
  apply hG.unique
  convert hQ using 1
  · funext n
    change ((((Nat.factorial n : ℂ)⁻¹) • (((t : ℂ) • G) ^ n)) (B q)) =
      mix ((Nat.factorial n : ℝ)⁻¹ • ((t • Q) ^ n))
    rw [smul_apply, hscale, hpow, smul_pow, smul_smul, hmix]
    simp only [Finset.smul_sum, smul_smul,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast, mul_assoc]
  · rfl

end
end PaperA.FiniteBlockEvolution
-/
-- P1 END PaperA.FiniteBlockEvolution

-- P1 SOURCE PaperA.PauliDiamondNorm block
/-
module

public import PaperA.PauliBlockChannel
public import PaperA.EntanglementWitness

/-! The diamond norm of signed sums of physical Pauli block channels. -/

@[expose] public section
namespace PaperA.PauliDiamondNorm
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix
open Matrix PaperA.NativePauli PaperA.PauliQuotient PaperA.PauliBlockChannel
open PaperA.DiamondNorm PaperA.TraceNorm PaperA.EntanglementWitness
open PaperA.NativeCheckAlgebra PaperA.NativeCodeSpace PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

/-- The isometry used in the block channel, with the chosen Pauli representative. -/
def blockEmbedding {J : Type*} [Fintype J] (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) J ℂ) (q : PauliClass L) :
    Matrix (PhysicalConfig (L := L)) J ℂ :=
  wordPauli hL (chooseSectorRepresentative q.1) (chooseSectorRepresentative q.2) * V

/-- The physical embedding of each Pauli block is isometric. -/
theorem blockEmbedding_isometry {J : Type*} [Fintype J] [DecidableEq J]
    (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : Vᴴ * V = 1)
    (q : PauliClass L) : (blockEmbedding hL V q)ᴴ * blockEmbedding hL V q = 1 := by
  let P := wordPauli hL (chooseSectorRepresentative q.1) (chooseSectorRepresentative q.2)
  change (P * V)ᴴ * (P * V) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P,
    show Pᴴ * P = 1 from wordPauli_adjoint_mul hL _ _, Matrix.one_mul, hV]

/-- Tensoring an isometry with the identity preserves its isometry equation. -/
theorem reference_isometry {J K R : Type*} [Fintype J] [DecidableEq J]
    [Fintype K] [Fintype R] [DecidableEq R] (U : Matrix K J ℂ) (hU : Uᴴ * U = 1) :
    (U ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (U ⊗ₖ (1 : Matrix R R ℂ)) = 1 := by
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]

/-- The signed block-channel bound before normalizing the reference input. -/
theorem traceNorm_amplify_signed_blockChannel_le {J R : Type*}
    [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : Vᴴ * V = 1)
    (b : PauliClass L → ℝ) (Y : Matrix (J × R) (J × R) ℂ) :
    traceNorm (amplify R (∑ q, (b q : ℂ) • blockChannel hL V q) Y) ≤
      (∑ q, |b q|) * traceNorm Y := by
  rw [amplify_sum_apply]
  simp_rw [amplify_smul_apply]
  rw [Finset.sum_mul]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  let U := blockEmbedding hL V q
  change |b q| * traceNorm (amplify R (sandwich U) Y) ≤ |b q| * traceNorm Y
  rw [amplify_sandwich]
  exact mul_le_mul_of_nonneg_left
    (traceNorm_isometry_conj_le _ (reference_isometry U (blockEmbedding_isometry hL V hV q)) Y) (abs_nonneg _)

private theorem traceNorm_signed_blockChannel_le {J : Type*} [Fintype J] [DecidableEq J]
    (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : Vᴴ * V = 1)
    (b : PauliClass L → ℝ) (d : ℕ) (Y : Matrix (J × Fin d) (J × Fin d) ℂ)
    (hY : traceNorm Y ≤ 1) :
    traceNorm (amplify (Fin d) (∑ q, (b q : ℂ) • blockChannel hL V q) Y) ≤ ∑ q, |b q| :=
  (traceNorm_amplify_signed_blockChannel_le hL V hV b Y).trans
    (mul_le_of_le_one_right (Finset.sum_nonneg fun q _ => abs_nonneg (b q)) hY)

/-- The upper bound for signed sums uses the isometric block action
with every finite reference. -/
theorem diamondNorm_signed_blockChannel_le {J : Type*} [Fintype J] [DecidableEq J]
    (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : Vᴴ * V = 1)
    (b : PauliClass L → ℝ) :
    diamondNorm (∑ q, (b q : ℂ) • blockChannel hL V q) ≤ ∑ q, |b q| :=
  diamondNorm_le _ _ (traceNorm_signed_blockChannel_le hL V hV b)

private theorem bell_compress_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : Matrix.trace A = 0) : bellState m * (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      bellState m = 0 := by
  let c : ℂ := ((Real.sqrt (m : ℝ))⁻¹ : ℝ)
  let M := A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hentry (i j : Fin m) : (M *ᵥ bellVector m) (i, j) = A i j * c := by
    change (∑ p : Fin m × Fin m, A i p.1 * (1 : Matrix (Fin m) (Fin m) ℂ) j p.2 *
      bellVector m p) = _
    rw [Fintype.sum_prod_type]
    have hrow (k : Fin m) :
        (∑ l : Fin m, A i k * (1 : Matrix (Fin m) (Fin m) ℂ) j l * bellVector m (k, l)) =
          A i k * bellVector m (k, j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [Matrix.one_apply_ne (Ne.symm hl)]
      · simp
    simp_rw [hrow]
    rw [Finset.sum_eq_single j]
    · simp [c, bellVector]
    · intro k _ hk
      simp [bellVector, hk]
    · simp
  have hdot : star (bellVector m) ⬝ᵥ (M *ᵥ bellVector m) = 0 := by
    rw [dotProduct, Fintype.sum_prod_type]
    have hrow (i : Fin m) :
        (∑ j : Fin m, star (bellVector m) (i, j) * (M *ᵥ bellVector m) (i, j)) =
          (c * c) * A i i := by
      rw [Finset.sum_eq_single i]
      · rw [hentry]
        have hc : star (bellVector m (i, i)) = c := by
          simp [bellVector, c]
        change star (bellVector m (i, i)) * (A i i * c) = _
        rw [hc]
        ring
      · intro j _ hj
        simp [bellVector, Ne.symm hj]
      · simp
    simp_rw [hrow, ← Finset.mul_sum]
    change (c * c) * Matrix.trace A = 0
    rw [hA, mul_zero]
  change Matrix.vecMulVec (bellVector m) (star (bellVector m)) * M *
    Matrix.vecMulVec (bellVector m) (star (bellVector m)) = 0
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec, hdot,
    zero_smul, Matrix.vecMulVec_zero]

/-- In the original maximally entangled test, the lower bound is attained
if distinct physical embeddings have vanishing compressed Pauli traces. -/
theorem traceNorm_signed_blockChannel_bellState_of_trace_orthogonal {m : ℕ} (hm : 0 < m)
    (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) (Fin m) ℂ)
    (hV : Vᴴ * V = 1) (b : PauliClass L → ℝ)
    (horth : ∀ q r : PauliClass L, q ≠ r →
      Matrix.trace ((blockEmbedding hL V q)ᴴ * blockEmbedding hL V r) = 0) :
    (∑ q, |b q|) ≤ traceNorm
      (amplify (Fin m) (∑ q, (b q : ℂ) • blockChannel hL V q) (bellState m)) := by
  let U (q : PauliClass L) := blockEmbedding hL V q ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let Φ := bellState m
  let P (q : PauliClass L) := U q * Φ * (U q)ᴴ
  have hΦstar : Φᴴ = Φ := pureState_selfAdjoint _
  have hΦmul : Φ * Φ = Φ := pureState_idempotent _ (bellVector_normalized m hm)
  have hΦtrace : Matrix.trace Φ = 1 := pureState_trace _ (bellVector_normalized m hm)
  have hU (q) : (U q)ᴴ * U q = 1 := reference_isometry _ (blockEmbedding_isometry hL V hV q)
  have hstar (q) : (P q)ᴴ = P q := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hΦstar, Matrix.mul_assoc]
  have htrace (q) : Matrix.trace (P q) = 1 := by
    change Matrix.trace (U q * Φ * (U q)ᴴ) = 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU q, Matrix.one_mul, hΦtrace]
  have hmul (q r) : P q * P r = if q = r then P q else 0 := by
    have hprod : P q * P r = U q * (Φ * ((U q)ᴴ * U r) * Φ) * (U r)ᴴ := by
      simp only [P, Matrix.mul_assoc]
    rw [hprod]
    by_cases h : q = r
    · subst r
      rw [ite_eq_left rfl, hU, Matrix.mul_one, hΦmul]
    · rw [ite_eq_right h]
      have hgram : (U q)ᴴ * U r =
          ((blockEmbedding hL V q)ᴴ * blockEmbedding hL V r) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := by
        simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hgram, bell_compress_eq_zero _ (horth q r h), Matrix.mul_zero, Matrix.zero_mul]
  rw [amplify_sum_apply]
  simp_rw [amplify_smul_apply]
  have hout (q : PauliClass L) : amplify (Fin m) (blockChannel hL V q) Φ = P q := by
    change amplify (Fin m) (sandwich (blockEmbedding hL V q)) Φ = _
    rw [amplify_sandwich]
    rfl
  change (∑ q, |b q|) ≤
    traceNorm (∑ q, (b q : ℂ) • amplify (Fin m) (blockChannel hL V q) Φ)
  simp_rw [hout]
  apply sum_abs_le_traceNorm_of_orthogonal_projections P b hstar htrace
  intro q r
  by_cases h : q = r
  · simpa only [ite_eq_left h] using hmul q r
  · simpa only [ite_eq_right h] using hmul q r

/-- The signed diamond norm identity follows from the trace orthogonality
of distinct physical embeddings. -/
theorem diamondNorm_signed_blockChannel_eq_of_trace_orthogonal {m : ℕ} (hm : 0 < m)
    (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) (Fin m) ℂ)
    (hV : Vᴴ * V = 1) (b : PauliClass L → ℝ)
    (horth : ∀ q r : PauliClass L, q ≠ r →
      Matrix.trace ((blockEmbedding hL V q)ᴴ * blockEmbedding hL V r) = 0) :
    diamondNorm (∑ q, (b q : ℂ) • blockChannel hL V q) = ∑ q, |b q| := by
  apply le_antisymm (diamondNorm_signed_blockChannel_le hL V hV b)
  refine (traceNorm_signed_blockChannel_bellState_of_trace_orthogonal hm hL V hV b horth).trans ?_
  apply le_csSup
  · refine ⟨∑ q, |b q|, ?_⟩
    rintro _ ⟨d, Y, hY, rfl⟩
    exact traceNorm_signed_blockChannel_le hL V hV b d Y hY
  · exact ⟨m, bellState m, (bellState_traceNorm m hm).le, rfl⟩

/-- Every 64-dimensional isometry into the zero-syndrome code has that
entire code as its image. -/
theorem code_isometry_mul_adjoint (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome := by
  let P := nativeSyndromeProjector (L := L) hL zeroSyndrome
  let R := V * Vᴴ
  have hrank : V.rank = 64 := by
    rw [← Matrix.rank_conjTranspose_mul_self, hV, Matrix.rank_one, Fintype.card_fin]
  have hrange : LinearMap.range V.mulVecLin = LinearMap.range P.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩
      refine ⟨V *ᵥ x, ?_⟩
      change P *ᵥ (V *ᵥ x) = V *ᵥ x
      rw [Matrix.mulVec_mulVec, hcode]
    · change V.rank = P.rank
      rw [hrank, nativeZeroProjector_rank]
  have hRV : R * V = V := by
    change (V * Vᴴ) * V = V
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hRP : R * P = P := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ : P *ᵥ x ∈ LinearMap.range V.mulVecLin :=
      hrange.symm ▸ LinearMap.mem_range_self P.mulVecLin x
    change V *ᵥ y = P *ᵥ x at hy
    change (R * P) *ᵥ x = P *ᵥ x
    rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, hRV]
  have hPR : P * R = R := by
    change P * (V * Vᴴ) = V * Vᴴ
    rw [← Matrix.mul_assoc, hcode]
  have hRP' : R * P = R := by
    simpa only [R, P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      nativeSyndromeProjector_selfAdjoint] using congrArg Matrix.conjTranspose hPR
  exact hRP'.symm.trans hRP

/-- The native encoded Pauli embeddings for distinct quotient classes
are orthogonal in the trace inner product. -/
theorem blockEmbedding_trace_orthogonal (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (q r : PauliClass L) (hqr : q ≠ r) :
    Matrix.trace ((blockEmbedding hL V q)ᴴ * blockEmbedding hL V r) = 0 := by
  let z := chooseSectorRepresentative q.1
  let x := chooseSectorRepresentative q.2
  let z' := chooseSectorRepresentative r.1
  let x' := chooseSectorRepresentative r.2
  let A := wordPauli hL z x
  let B := wordPauli hL z' x'
  change Matrix.trace ((A * V)ᴴ * (B * V)) = 0
  have heq : (A * V)ᴴ * (B * V) = (Vᴴ * (Aᴴ * B)) * V := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq, Matrix.trace_mul_comm, ← Matrix.mul_assoc V Vᴴ,
    code_isometry_mul_adjoint hL V hV hcode, Matrix.trace_mul_comm]
  refine trace_wordPauli_adjoint_mul_syndromeProjector hL zeroSyndrome z x z' x' ?_
  simpa only [z, x, z', x', sectorClass_chooseSectorRepresentative] using hqr

/-- The unhalved signed diamond norm identity on the original
64-dimensional four-dimensional toric code. -/
theorem diamondNorm_signed_blockChannel (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (b : PauliClass L → ℝ) :
    diamondNorm (∑ q, (b q : ℂ) • blockChannel hL V q) = ∑ q, |b q| :=
  diamondNorm_signed_blockChannel_eq_of_trace_orthogonal (by decide) hL V hV b
    (blockEmbedding_trace_orthogonal hL V hV hcode)

end
end PaperA.PauliDiamondNorm
-/
-- P1 END PaperA.PauliDiamondNorm

-- P1 SOURCE PaperA.PauliQuotient block
/-
module

public import PaperA.SyndromePreparation
public import PaperA.TorusMembraneBasis
public import PaperA.NativeCSSChains
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! The phase-free Pauli quotient in primal Z and shifted-dual X coordinates. -/

@[expose] public section
namespace PaperA.PauliQuotient
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeChecks PaperA.NativeCSSChains
open PaperA.SyndromePreparation PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

abbrev TwoChain (L : ℕ) [NeZero L] := ↥(grade (L := L) (n := 4) 2)

instance : AddCommGroup (TwoChain L) := (grade (L := L) (n := 4) 2).addCommGroup

/-- Three-cell boundaries inside all two-chains, including chains with nonzero syndrome. -/
def cubeBoundaries (L : ℕ) [NeZero L] : Submodule (ZMod 2) (TwoChain L) :=
  (LinearMap.range ((d 4).domRestrict (grade 3))).comap (grade 2).subtype

abbrev SectorClass (L : ℕ) [NeZero L] := (TwoChain L : Type) ⧸ cubeBoundaries L

/-- The first coordinate is the Z support and the second is the X support
with the shifted-dual face labels. -/
abbrev PauliClass (L : ℕ) [NeZero L] := SectorClass L × SectorClass L

noncomputable instance : Fintype (SectorClass L) := by
  let encode : Tile L → Fin L ⊕ Fin L
    | .vertex k => .inl k
    | .edge k => .inr k
  letI : Finite (Tile L) := Finite.of_injective encode (by
    intro a b h
    cases a <;> cases b <;> simp [encode] at h ⊢ <;> exact h)
  letI : Finite (Word L 4) := inferInstanceAs (Finite (Tile L × Tile L × Tile L × Tile L × Unit))
  letI : Finite (TwoChain L) := Finite.of_injective
    (fun c : TwoChain L => fun w : Word L 4 => c.val w)
    (fun _ _ h => Subtype.ext (Finsupp.ext (congrFun h)))
  letI : Finite (SectorClass L) := Finite.of_surjective (cubeBoundaries L).mkQ (cubeBoundaries L).mkQ_surjective
  exact Fintype.ofFinite _

def sectorClass (c : TwoChain L) : SectorClass L := (cubeBoundaries L).mkQ c

theorem sectorClass_cube_boundary (g : ↥(grade (L := L) (n := 4) 3)) :
    sectorClass (⟨d 4 g.val, d_grade g.property⟩ : TwoChain L) = 0 := by
  change (Submodule.Quotient.mk _ : SectorClass L) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨g, rfl⟩

def cubeGenerator (w : {w : Word L 4 // degree w = 3}) : TwoChain L :=
  ⟨d 4 (atom w.val), d_grade (by simpa only [w.property] using grade_atom w.val)⟩

theorem cubeBoundaries_eq_span : cubeBoundaries L = Submodule.span (ZMod 2) (Set.range cubeGenerator) := by
  let S := Submodule.span (ZMod 2) (Set.range (cubeGenerator (L := L)))
  apply le_antisymm
  · rintro c ⟨g, hg⟩
    have hmem : d 4 g.val ∈ S.map (grade 2).subtype := by
      rw [← expand_atoms g.val, map_sum]
      apply Submodule.sum_mem
      intro w hw
      rw [map_smul]
      apply Submodule.smul_mem
      exact ⟨cubeGenerator ⟨w, g.property hw⟩, Submodule.subset_span ⟨_, rfl⟩, rfl⟩
    have hc : d 4 g.val = c.val := hg
    rw [hc] at hmem
    obtain ⟨z, hz, he⟩ := hmem
    have he' : z = c := Subtype.ext he
    exact he' ▸ hz
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨atom w.val, by simpa only [w.property] using grade_atom w.val⟩, rfl⟩

def zCheckCube (hL : 5 ≤ L) (e : {e : Edge (Fin L) // legalEdge e}) : {w : Word L 4 // degree w = 3} :=
  ⟨dualEdgeCubeWord e.val, dualEdgeCubeWord_degree hL e.val e.property⟩

def xCheckCube (hL : 5 ≤ L) (e : {e : Edge (Fin L) // legalEdge e}) : {w : Word L 4 // degree w = 3} :=
  ⟨xCheckDualCubeWord e.val, xCheckDualCubeWord_degree hL e.val e.property⟩

theorem zCheckCube_surjective (hL : 5 ≤ L) : Function.Surjective (zCheckCube (L := L) hL) := by
  intro w
  let v := tileMap undoTile w.val
  have hv : tileMap dualTile v = w.val := dual_undo_word _
  have hd := dual_degree v
  rw [hv, w.property] at hd
  obtain ⟨e, he, heq⟩ := exists_legal_edgeKey hL v (by omega)
  refine ⟨⟨e, he⟩, Subtype.ext ?_⟩
  change tileMap dualTile (edgeKey e) = w.val
  rw [heq, hv]

theorem xCheckCube_surjective (hL : 5 ≤ L) : Function.Surjective (xCheckCube (L := L) hL) := by
  intro w
  obtain ⟨e, he, hw⟩ := exists_xCheckDualCubeWord hL w.val w.property
  exact ⟨⟨e, he⟩, Subtype.ext hw⟩

theorem zCheckLabel_eq (hL : 5 ≤ L) (e : {e : Edge (Fin L) // legalEdge e}) :
    (cubeGenerator (zCheckCube hL e)).val = recode faceKey (dualEdgeCubeBoundary e.val) :=
  (recode_dualEdgeCubeBoundary hL e.val e.property).symm

theorem xCheckLabel_eq (hL : 5 ≤ L) (e : {e : Edge (Fin L) // legalEdge e}) :
    (cubeGenerator (xCheckCube hL e)).val = ∑ p ∈ primalEdgeXSupport e.val, atom (dualFaceWord hL p) :=
  (xCheck_support_eq_boundary hL e.val e.property).symm

private theorem span_checkLabels_of_surjective {E : Type*}
    (q : E → {w : Word L 4 // degree w = 3}) (hq : Function.Surjective q) :
    Submodule.span (ZMod 2) (Set.range (cubeGenerator ∘ q)) = cubeBoundaries L := by
  rw [cubeBoundaries_eq_span]
  congr 1
  ext c
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨q e, rfl⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨e, rfl⟩ := hq w
    exact ⟨e, rfl⟩

/-- The native Z- and X-check supports generate exactly the denominator
in their respective sector quotients. -/
theorem nativeCheckLabels_span (hL : 5 ≤ L) :
    Submodule.span (ZMod 2) (Set.range (cubeGenerator ∘ zCheckCube hL)) = cubeBoundaries L ∧
    Submodule.span (ZMod 2) (Set.range (cubeGenerator ∘ xCheckCube hL)) = cubeBoundaries L :=
  ⟨span_checkLabels_of_surjective _ (zCheckCube_surjective hL),
    span_checkLabels_of_surjective _ (xCheckCube_surjective hL)⟩

/-- Read the native edge syndrome of a two-chain. -/
def boundaryOnTwoChains : TwoChain L →ₗ[ZMod 2] EC L :=
  (boundary₂.comp faceCoordinates).domRestrict (grade 2)

theorem cubeBoundaries_le_ker (hL : 5 ≤ L) :
    cubeBoundaries L ≤ LinearMap.ker (boundaryOnTwoChains (L := L)) := by
  rintro c ⟨g, hg⟩
  have hg' : d 4 g.val = c.val := hg
  change boundary₂ (faceCoordinates c.val) = 0
  have hf := faceCoordinates_legal c.val
  have he : recode edgeKey (boundary₂ (faceCoordinates c.val)) = 0 := by
    rw [← d_faces _ hf, face_roundtrip hL _ (fun _ hw => c.property hw), ← hg']
    exact LinearMap.congr_fun (d_squared (L := L) 4) g.val
  apply Finsupp.mapDomain_injOn {e | legalEdge e}
    (fun _ h₁ _ h₂ h => key_injective hL h₁ h₂ h)
    (fun {_} hz => boundary₂_valid_of_faces hf _ hz) (by simp)
  change recode edgeKey (boundary₂ (faceCoordinates c.val)) = recode edgeKey 0
  rwa [map_zero]

def sectorBoundary (hL : 5 ≤ L) : SectorClass L →ₗ[ZMod 2] EC L :=
  (cubeBoundaries L).liftQ boundaryOnTwoChains (cubeBoundaries_le_ker hL)

theorem sectorBoundary_class (hL : 5 ≤ L) (c : TwoChain L) :
    sectorBoundary hL (sectorClass c) = boundary₂ (faceCoordinates c.val) := rfl

theorem sectorBoundary_fillable (hL : 5 ≤ L) (q : SectorClass L) :
    FillableSector (sectorBoundary hL q) := by
  obtain ⟨c, rfl⟩ := (cubeBoundaries L).mkQ_surjective q
  exact ⟨faceCoordinates c.val, faceCoordinates_legal c.val, rfl⟩

def syndrome (hL : 5 ≤ L) (x : PauliClass L) : Syndrome (L := L) :=
  ⟨(sectorBoundary hL x.1, sectorBoundary hL x.2),
    sectorBoundary_fillable hL x.1, sectorBoundary_fillable hL x.2⟩

private theorem exists_sectorClass_of_fillable (hL : 5 ≤ L) {s : EC L} (hs : FillableSector s) :
    ∃ q : SectorClass L, sectorBoundary hL q = s := by
  obtain ⟨c, hc, hbc⟩ := hs
  let c' : TwoChain L := ⟨recode faceKey c, recode_faces_grade hL c hc⟩
  refine ⟨sectorClass c', ?_⟩
  change boundary₂ (faceCoordinates (recode faceKey c)) = s
  rw [physical_roundtrip hL hc, hbc]

theorem syndrome_surjective (hL : 5 ≤ L) : Function.Surjective (syndrome (L := L) hL) := by
  intro s
  obtain ⟨a, ha⟩ := exists_sectorClass_of_fillable hL s.property.1
  obtain ⟨b, hb⟩ := exists_sectorClass_of_fillable hL s.property.2
  exact ⟨(a, b), Subtype.ext (Prod.ext ha hb)⟩

private theorem atom_face_legal (p : PhysicalFace (L := L)) :
    ∀ f ∈ (atom p.val : FC L).support, legalFace f := by
  intro f hf
  change f ∈ (Finsupp.single p.val (1 : ZMod 2)).support at hf
  have he : f = p.val := Finset.mem_singleton.mp (Finsupp.support_single_subset hf)
  simpa only [he] using p.property

def faceChain (hL : 5 ≤ L) (p : PhysicalFace (L := L)) : TwoChain L :=
  ⟨atom (faceKey p.val), by
    simpa only [recode_atom] using recode_faces_grade hL (atom p.val) (atom_face_legal p)⟩

private theorem sectorBoundary_face (hL : 5 ≤ L) (p : PhysicalFace (L := L)) :
    sectorBoundary hL (sectorClass (faceChain hL p)) = boundaryFace p.val := by
  rw [sectorBoundary_class]
  change boundary₂ (faceCoordinates (atom (faceKey p.val))) = _
  rw [← recode_atom faceKey p.val, physical_roundtrip hL (atom_face_legal p)]
  simp [boundary₂, atom]

/-- The increment on the quotient uses the physical face for Z and its
inverse shifted-dual image for X. -/
def labelClass (hL : 5 ≤ L) (a : SingleFaceLabel L) : PauliClass L :=
  match a.kind with
  | .z => (sectorClass (faceChain hL ⟨a.face, a.legal⟩), 0)
  | .x => (0, sectorClass (faceChain hL ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩)))

def move (hL : 5 ≤ L) (a : SingleFaceLabel L) (x : PauliClass L) : PauliClass L :=
  x + labelClass hL a

theorem syndrome_move (hL : 5 ≤ L) (a : SingleFaceLabel L) (x : PauliClass L) :
    syndrome hL (move hL a x) = updateSyndrome hL a (syndrome hL x) := by
  apply Subtype.ext
  cases hk : a.kind
  · simp [syndrome, move, labelClass, hk, updateSyndrome, singleFaceSyndromeDelta]
    exact sectorBoundary_face hL ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩)
  · simp [syndrome, move, labelClass, hk, updateSyndrome, singleFaceSyndromeDelta]
    exact sectorBoundary_face hL ⟨a.face, a.legal⟩

def rate (hL : 5 ≤ L) (w γ : ℝ) (x : PauliClass L) (a : SingleFaceLabel L) : ℝ :=
  γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a (syndrome hL x)))

/-- Eq. `eq:B-lift-generator` on the phase-free Pauli quotient, in row convention. -/
def generator (hL : 5 ≤ L) (w γ : ℝ) : Matrix (PauliClass L) (PauliClass L) ℝ :=
  Matrix.of fun x y => ∑ a : SingleFaceLabel L,
    ((if move hL a x = y then rate hL w γ x a else 0) - (if x = y then rate hL w γ x a else 0))

theorem generator_mulVec (hL : 5 ≤ L) (w γ : ℝ) (f : PauliClass L → ℝ) (x : PauliClass L) :
    (generator hL w γ *ᵥ f) x = ∑ a : SingleFaceLabel L,
      (γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a (syndrome hL x)))) *
        (f (move hL a x) - f x) := by
  simp only [generator, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, sub_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [rate, Finset.sum_sub_distrib, ite_mul, mul_sub]

theorem generator_offDiagonal_nonneg (hL : 5 ≤ L) (w γ : ℝ) (hγ : 0 ≤ γ)
    (x y : PauliClass L) (hne : x ≠ y) : 0 ≤ generator hL w γ x y := by
  rw [generator, Matrix.of_apply]
  apply Finset.sum_nonneg
  intro a _
  simp only [hne, ite_false, sub_zero]
  split
  · unfold rate
    positivity
  · exact le_rfl

theorem generator_row_sum (hL : 5 ≤ L) (w γ : ℝ) (x : PauliClass L) :
    ∑ y, generator hL w γ x y = 0 := by
  have h := generator_mulVec hL w γ (fun _ => 1) x
  simpa only [Matrix.mulVec, dotProduct, mul_one, sub_self, mul_zero, Finset.sum_const_zero] using h

/-- Commutation with the syndrome map on observables. -/
theorem generator_pullback (hL : 5 ≤ L) (w γ : ℝ) (f : Syndrome (L := L) → ℝ) :
    generator hL w γ *ᵥ (f ∘ syndrome hL) = (syndromeGenerator hL w γ *ᵥ f) ∘ syndrome hL := by
  funext x
  change (generator hL w γ *ᵥ (f ∘ syndrome hL)) x = (syndromeGenerator hL w γ *ᵥ f) (syndrome hL x)
  rw [generator_mulVec, syndromeGenerator_mulVec]
  simp only [Function.comp_apply, syndrome_move]

theorem evolve_pullback (hL : 5 ≤ L) (w γ t : ℝ) (f : Syndrome (L := L) → ℝ) (x : PauliClass L) :
    evolve (generator hL w γ) t (f ∘ syndrome hL) x =
      evolve (syndromeGenerator hL w γ) t f (syndrome hL x) := by
  let Q := generator hL w γ
  let A := syndromeGenerator hL w γ
  have hp (n : ℕ) : Q ^ n *ᵥ (f ∘ syndrome hL) = (A ^ n *ᵥ f) ∘ syndrome hL := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' Q, pow_succ' A, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
      exact generator_pullback hL w γ (A ^ n *ᵥ f)
  have hQ := action_hasSum Q t (f ∘ syndrome hL) x
  have hA := action_hasSum A t f (syndrome hL x)
  apply hQ.unique
  convert hA using 1
  funext n
  rw [hp, Function.comp_apply]

/-- Summing over the logical fiber yields precisely the syndrome transition kernel. -/
theorem syndrome_marginal (hL : 5 ≤ L) (w γ t : ℝ) (x : PauliClass L) (r : Syndrome (L := L)) :
    (∑ y ∈ Finset.univ.filter (fun y => syndrome hL y = r),
      NormedSpace.exp (t • generator hL w γ) x y) = syndromeKernel hL w γ t (syndrome hL x) r := by
  let f (s : Syndrome (L := L)) : ℝ := if s = r then 1 else 0
  have h := evolve_pullback hL w γ t f x
  simpa [evolve, Matrix.mulVec, dotProduct, Function.comp_def, f, syndromeKernel,
    Finset.sum_filter, mul_ite] using h

/-- The prepared state uses the syndrome marginal of the actual Pauli chain.
It is the same for every initial Pauli class over the given syndrome. -/
theorem preparedState_eq_quotient_marginal (hL : 5 ≤ L) (w γ t : ℝ) (x : PauliClass L) :
    preparedState hL w γ t (syndrome hL x) =
      ∑ r, Complex.ofReal (∑ y ∈ Finset.univ.filter (fun y => syndrome hL y = r),
        NormedSpace.exp (t • generator hL w γ) x y) • syndromeState hL r := by
  unfold preparedState
  apply Finset.sum_congr rfl
  intro r _
  exact congrArg (fun c : ℝ => Complex.ofReal c • syndromeState hL r)
    (syndrome_marginal hL w γ t x r).symm

end
end PaperA.PauliQuotient
-/
-- P1 END PaperA.PauliQuotient
