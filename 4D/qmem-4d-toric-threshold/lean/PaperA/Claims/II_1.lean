module

public import PaperA.NativeThermalFrameInterface
public import PaperA.ThermalInitializationDistance
public import PaperA.ApproximateInitialization
public import PaperA.NativeSyndromePartitionVolume

/-!
# II.1 · Thermal-frame interface

Paper label: prop:thermal-interface.

Checked Lean declarations:
- `PaperA.Ising.Xi.native_thermal_frame_interface`
- `PaperA.GibbsRegional.thermal_initialization_distance`
- `PaperA.CompletePauliLift.native_thermal_initialization_distance`
- `PaperA.LowTemperature.preparedError_le`
- `PaperA.LowTemperature.preparedLife_ge`
- `PaperA.LowTemperature.native_approximate_initialization_storage`
- `PaperA.ThermalDynamics.native_empty_syndrome_density_comparison`
- `PaperA.ThermalDynamics.native_syndrome_partition_lower`
- `PaperA.ThermalDynamics.native_syndrome_log_partition_volume`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.GibbsRegionalDrift block
/-
module

public import PaperA.NativeDavies
public import PaperA.DiamondBounds
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.NoncommRing

/-! The exact bad-sector drift and its trace-norm budget for a stationary
regional generator. Total stationarity is used after summing all terms. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section
open scoped BigOperators Classical ComplexOrder Matrix Matrix.Norms.L2Operator
open Matrix PaperA.NativeDavies PaperA.TraceNorm PaperA.DiamondBounds

variable {n ι : Type*} [Fintype n] [DecidableEq n]

def commutator (A B : Matrix n n ℂ) : Matrix n n ℂ := A * B - B * A

omit [DecidableEq n] in
theorem dissipator_difference (S X ρ : Matrix n n ℂ) :
    daviesDissipator S (X * ρ) - X * daviesDissipator S ρ =
      commutator S X * ρ * Sᴴ - (1 / 2 : ℂ) • (commutator (Sᴴ * S) X * ρ) := by
  unfold daviesDissipator commutator
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.sub_mul, smul_sub, smul_add, mul_assoc]
  abel

private theorem hamiltonian_difference (H X ρ : Matrix n n ℂ) :
    commutator H (X * ρ) - X * commutator H ρ = commutator H X * ρ := by
  unfold commutator
  noncomm_ring

def generatorAction [Fintype ι] (H₀ : Matrix n n ℂ) (H S : ι → Matrix n n ℂ)
    (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • commutator H₀ Y +
    ∑ a, ((-Complex.I) • commutator (H a) Y + daviesDissipator (S a) Y)

def badDriftSummand (H S X ρB : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • (commutator H X * ρB) +
    (commutator S X * ρB * Sᴴ - (1 / 2 : ℂ) • (commutator (Sᴴ * S) X * ρB))

theorem generator_bad_drift [Fintype ι] (H₀ X ρG ρB : Matrix n n ℂ)
    (H S : ι → Matrix n n ℂ)
    (hstationary : generatorAction H₀ H S (ρG + ρB) = 0)
    (hH₀ : commutator H₀ X = 0)
    (hH : ∀ a, commutator (H a) X * ρG = 0)
    (hS : ∀ a, commutator (S a) X * ρG = 0)
    (hSS : ∀ a, commutator ((S a)ᴴ * S a) X * ρG = 0) :
    generatorAction H₀ H S (X * (ρG + ρB)) = ∑ a, badDriftSummand (H a) (S a) X ρB := by
  let ρ := ρG + ρB
  have hsub : generatorAction H₀ H S (X * ρ) =
      generatorAction H₀ H S (X * ρ) - X * generatorAction H₀ H S ρ := by
    rw [hstationary, Matrix.mul_zero, sub_zero]
  rw [hsub]
  unfold generatorAction
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, add_sub_add_comm, ← smul_sub,
    hamiltonian_difference, hH₀, Matrix.zero_mul, smul_zero, zero_add]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [add_sub_add_comm, ← smul_sub, hamiltonian_difference, dissipator_difference]
  unfold badDriftSummand ρ
  rw [Matrix.mul_add, hH a, zero_add, Matrix.mul_add, hS a, zero_add,
    Matrix.mul_add, hSS a, zero_add]

private theorem dotProduct_gram_sub (A : Matrix n n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((1 - Aᴴ * A) *ᵥ x) =
      ((‖(EuclideanSpace.equiv n ℂ).symm x‖ ^ 2 -
         ‖(EuclideanSpace.equiv n ℂ).symm (A *ᵥ x)‖ ^ 2 : ℝ) : ℂ) := by
  have h (y : n → ℂ) :
      star y ⬝ᵥ y = ((‖(EuclideanSpace.equiv n ℂ).symm y‖ ^ 2 : ℝ) : ℂ) := by
    let v := (EuclideanSpace.equiv n ℂ).symm y
    have hv := (EuclideanSpace.inner_eq_star_dotProduct v v).symm.trans
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v)
    change y ⬝ᵥ star y = (‖v‖ : ℂ) ^ 2 at hv
    simpa only [v, dotProduct_comm, Complex.ofReal_pow] using hv
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec (star x) Aᴴ, ← Matrix.star_mulVec, h, h, Complex.ofReal_sub]

theorem norm_le_one_isContraction {A : Matrix n n ℂ} (hA : ‖A‖ ≤ 1) : IsContraction A := by
  unfold IsContraction
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self A)
  · intro x
    rw [dotProduct_gram_sub, Complex.zero_le_real]
    have h := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv n ℂ).symm x)
    have hh : ‖(EuclideanSpace.equiv n ℂ).symm (A *ᵥ x)‖ ≤ ‖(EuclideanSpace.equiv n ℂ).symm x‖ := by
      have hscale := mul_le_mul_of_nonneg_right hA (norm_nonneg ((EuclideanSpace.equiv n ℂ).symm x))
      exact h.trans (by simpa only [one_mul] using hscale)
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hh 2)

theorem isContraction_norm_le_one {A : Matrix n n ℂ} (hA : IsContraction A) : ‖A‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have h := hA.dotProduct_mulVec_nonneg (EuclideanSpace.equiv n ℂ v)
  rw [dotProduct_gram_sub, Complex.zero_le_real, ContinuousLinearEquiv.symm_apply_apply] at h
  change ‖(EuclideanSpace.equiv n ℂ).symm (A *ᵥ (EuclideanSpace.equiv n ℂ v))‖ ≤ 1 * ‖v‖
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    (sub_nonneg.mp h)

/-- Trace-norm multiplication by rectangularly compatible square matrices,
with the Euclidean operator norm on the outside factors. -/
theorem traceNorm_mul_operator_le (A Y B : Matrix n n ℂ) :
    traceNorm (A * Y * B) ≤ ‖A‖ * traceNorm Y * ‖B‖ := by
  by_cases hA : A = 0
  · simp [hA]
  by_cases hB : B = 0
  · simp [hB]
  let a := ‖A‖
  let b := ‖B‖
  have ha : 0 < a := norm_pos_iff.mpr hA
  have hb : 0 < b := norm_pos_iff.mpr hB
  let A' := ((a⁻¹ : ℝ) : ℂ) • A
  let B' := ((b⁻¹ : ℝ) : ℂ) • B
  have norm_scale (X : Matrix n n ℂ) (s : ℝ) (hs : 0 < s) (hX : ‖X‖ = s) :
      ‖((s⁻¹ : ℝ) : ℂ) • X‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hX,
      inv_mul_cancel₀ hs.ne']
  have hA' : IsContraction A'ᴴ := norm_le_one_isContraction (by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_scale A a ha rfl)
  have hB' : IsContraction B'ᴴ := norm_le_one_isContraction (by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_scale B b hb rfl)
  have unscale (X : Matrix n n ℂ) (s : ℝ) (hs : 0 < s) :
      (s : ℂ) • (((s⁻¹ : ℝ) : ℂ) • X) = X := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
  have hmul : A * Y * B = ((a * b : ℝ) : ℂ) • (A' * Y * B') := by
    calc
      A * Y * B = ((a : ℂ) • A') * Y * ((b : ℂ) • B') := by rw [unscale A a ha, unscale B b hb]
      _ = _ := by
        rw [Complex.ofReal_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hmul, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (a * b) * traceNorm (A' * Y * B') ≤ (a * b) * traceNorm Y :=
      mul_le_mul_of_nonneg_left (traceNorm_mul_contractions_le A' B' Y hA' hB') (by positivity)
    _ = _ := by unfold a b; ring

private theorem opNorm_commutator_le (A X : Matrix n n ℂ) (hX : ‖X‖ ≤ 1) :
    ‖commutator A X‖ ≤ 2 * ‖A‖ := by
  calc
    _ ≤ ‖A * X‖ + ‖X * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖X‖ + ‖X‖ * ‖A‖ := add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ ≤ ‖A‖ * 1 + 1 * ‖A‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hX (norm_nonneg _)) (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
    _ = _ := by ring

private theorem traceNorm_sub_le (A B : Matrix n n ℂ) :
    traceNorm (A - B) ≤ traceNorm A + traceNorm B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B]
  exact (traceNorm_add_le _ _).trans_eq (by rw [traceNorm_smul, norm_neg, norm_one, one_mul])

theorem badDriftSummand_budget [Nonempty n] (H S X Y : Matrix n n ℂ) (hX : ‖X‖ ≤ 1) :
    traceNorm (badDriftSummand H S X Y) ≤ (3 * ‖S‖ ^ 2 + 2 * ‖H‖) * traceNorm Y := by
  have hcomm (A B : Matrix n n ℂ) :
      traceNorm (commutator A X * Y * B) ≤ 2 * ‖A‖ * traceNorm Y * ‖B‖ := by
    exact (traceNorm_mul_operator_le _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (opNorm_commutator_le A X hX)
        (traceNorm_nonneg Y)) (norm_nonneg _))
  have hC (A : Matrix n n ℂ) :
      traceNorm (commutator A X * Y) ≤ 2 * ‖A‖ * traceNorm Y := by
    simpa only [Matrix.mul_one, norm_one, mul_one] using hcomm A (1 : Matrix n n ℂ)
  have hh : traceNorm ((-Complex.I) • (commutator H X * Y)) ≤ 2 * ‖H‖ * traceNorm Y := by
    simpa only [traceNorm_smul, norm_neg, Complex.norm_I, one_mul] using hC H
  have hs : traceNorm (commutator S X * Y * Sᴴ) ≤ 2 * ‖S‖ * traceNorm Y * ‖S‖ := by
    simpa only [Matrix.l2_opNorm_conjTranspose] using hcomm S Sᴴ
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [norm_div, norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  have hss :
      traceNorm ((1 / 2 : ℂ) • (commutator (Sᴴ * S) X * Y)) ≤
        (1 / 2 : ℝ) * (2 * (‖S‖ * ‖S‖) * traceNorm Y) := by
    rw [traceNorm_smul, hhalf]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Matrix.l2_opNorm_conjTranspose_mul_self] using hC (Sᴴ * S)
  unfold badDriftSummand
  calc
    _ ≤ _ := traceNorm_add_le _ _
    _ ≤ _ := add_le_add hh ((traceNorm_sub_le _ _).trans (add_le_add hs hss))
    _ = _ := by ring

/-- The (3\|S_a\|^2+2\|H'_a\|) budget for every protected
column, with no stationarity assumption on any individual term. -/
theorem generator_corrected_column_budget [Nonempty n] [Fintype ι] (H₀ X ρG ρB : Matrix n n ℂ)
    (H S : ι → Matrix n n ℂ)
    (hstationary : generatorAction H₀ H S (ρG + ρB) = 0)
    (hH₀ : commutator H₀ X = 0) (hX : ‖X‖ ≤ 1)
    (hH : ∀ a, commutator (H a) X * ρG = 0)
    (hS : ∀ a, commutator (S a) X * ρG = 0)
    (hSS : ∀ a, commutator ((S a)ᴴ * S a) X * ρG = 0) :
    traceNorm (generatorAction H₀ H S (X * (ρG + ρB))) ≤
      (∑ a, (3 * ‖S a‖ ^ 2 + 2 * ‖H a‖)) * traceNorm ρB := by
  rw [generator_bad_drift H₀ X ρG ρB H S hstationary hH₀ hH hS hSS, Finset.sum_mul]
  exact (traceNorm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => badDriftSummand_budget _ _ _ _ hX))

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalDrift

-- P1 SOURCE PaperA.GibbsRegionalQuasilocalNative block
/-
module

public import PaperA.GibbsRegionalQuasilocalColumns
public import PaperA.GibbsRegionalNativeLocalExponential
public import PaperA.SyndromePreparation

/-! Native Gibbs-preserving bounds from a genuine local truncation.
The local map may mix output syndromes coherently. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical ComplexOrder Matrix Matrix.Norms.L2Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.TraceNorm
open PaperA.DiamondNorm PaperA.QuantumChannels PaperA.NativePauli PaperA.NativeDavies
open PaperA.NativeCheckAlgebra PaperA.RegionUpdate PaperA.SyndromePreparation PaperA.CompletePauliLift
open PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

private theorem regionalEncoderPiece_mul_gibbs (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (q : GibbsWeights (Syndrome (L := L))) (G : Finset (Syndrome (L := L)))
    (X : Matrix (Fin 64) (Fin 64) ℂ) :
    let F := canonicalRegionalFrame hL V hV hCode
    regionalEncoderPiece F q G ((1 / 64 : ℂ) • X) =
      correctedColumn F X * gibbsBlockPart hL q G := by
  let F := canonicalRegionalFrame hL V hV hCode
  have hP (s : Syndrome (L := L)) :
      frameOperator F s * frameOperatorAdj F s = nativeSyndromeProjector hL s :=
    frameOperator_range F s
  change regionalEncoderPiece F q G ((1 / 64 : ℂ) • X) = correctedColumn F X * gibbsBlockPart hL q G
  rw [regionalEncoderPiece_apply,gibbsBlockPart,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [syndromeState,← hP]
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  rw [← Matrix.mul_assoc (correctedColumn F X),correctedColumn_mul_frame]

private theorem thermalEncoderKrausMap_split (F : NativeBitstringFrameGeometry L)
    (q : GibbsWeights (Syndrome (L := L))) (G : Finset (Syndrome (L := L)))
    (X : Matrix (Fin 64) (Fin 64) ℂ) :
    thermalEncoderKrausMap F q X = regionalEncoderPiece F q G X + regionalEncoderPiece F q Gᶜ X := by
  rw [thermalEncoderKrausMap_apply,thermalEncode,regionalEncoderPiece_apply,regionalEncoderPiece_apply]
  exact (Finset.sum_add_sum_compl G _).symm

private theorem stabilizer_commutator_corrected_gibbs (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (H : NativeOperator L) (hH : H ∈ nativeStabilizerAlgebra hL) (hHa : Hᴴ = H)
    (q : GibbsWeights (Syndrome (L := L))) (G : Finset (Syndrome (L := L)))
    (X : Matrix (Fin 64) (Fin 64) ℂ) :
    let F := canonicalRegionalFrame hL V hV hCode
    commutator H (correctedColumn F X * gibbsBlockPart hL q G) = 0 := by
  let F := canonicalRegionalFrame hL V hV hCode
  obtain ⟨z,hz⟩ := nativeLambShift_scalar hL H hH hHa
  have action (s : Syndrome (L := L)) :
      H * frameOperator F s = (z s : ℂ) • frameOperator F s := by
    have hp : nativeSyndromeProjector hL s * frameOperator F s = frameOperator F s := by
      have hP : frameOperator F s * frameOperatorAdj F s = nativeSyndromeProjector hL s := frameOperator_range F s
      rw [← hP,Matrix.mul_assoc,frameOperator_isometry,Matrix.mul_one]
    calc
      _ = H * (nativeSyndromeProjector hL s * frameOperator F s) := by rw [hp]
      _ = _ := by rw [← Matrix.mul_assoc,(hz s).1,Matrix.smul_mul,hp]
  have hC : commutator H (correctedColumn F X) = 0 := by
    have h := commutator_correctedColumn_mul_good F X H Finset.univ (fun _ => (1 : ℂ))
      (fun s _ => ⟨s, z s, action s⟩)
    simpa only [one_smul,frameOperator_range,F.projectors_complete,Matrix.mul_one] using h
  have hG : commutator H (gibbsBlockPart hL q G) = 0 := by
    unfold commutator gibbsBlockPart
    rw [Matrix.mul_sum,Matrix.sum_mul]
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.mul_smul,Matrix.smul_mul,syndromeState,Matrix.mul_smul,Matrix.smul_mul,
      (hz s).1,(hz s).2]
  have hc : H * correctedColumn F X = correctedColumn F X * H := sub_eq_zero.mp hC
  have hg : H * gibbsBlockPart hL q G = gibbsBlockPart hL q G * H := sub_eq_zero.mp hG
  change commutator H (correctedColumn F X * gibbsBlockPart hL q G) = 0
  unfold commutator
  rw [← Matrix.mul_assoc,hc,Matrix.mul_assoc,hg,← Matrix.mul_assoc,sub_self]

theorem native_quasilocal_reference_drift (hL : 5 ≤ L) {r : ℕ}
    (τ : ℕ) (hcut : 2 * (2 * τ + r) < L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (wX wZ : Edge (Fin L) → ℝ)
    (H : NativeOperator L) (hH : H ∈ nativeStabilizerAlgebra hL) (hHa : Hᴴ = H)
    (M K : NativeOperator L →ₗ[ℂ] NativeOperator L)
    (truncation : ∃ (m : ℕ) (P Q : Fin m → RegionPauli L r) (u : Fin m → ℂ),
      K = ∑ i, u i • leftRightLinear ((P i).operator hL) ((Q i).operator hL))
    {W eps : ℝ} (hW : 0 ≤ W) (heps : 0 ≤ eps)
    (hK : inducedTraceBound K (W * (1 + eps))) (hrem : inducedTraceBound (M - K) (W * eps))
    (hS : ((-Complex.I) • commutatorLinear H + M)
      (gibbsBlockPart hL (syndromeGibbsLaw wX wZ) Finset.univ) = 0)
    (d : ℕ) (Y : Matrix (Fin 64 × Fin d) (Fin 64 × Fin d) ℂ) (hY : traceNorm Y ≤ 1) :
    let F := canonicalRegionalFrame hL V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let N := (-Complex.I) • commutatorLinear H + M
    traceNorm (amplify (Fin d) (N.comp E) Y) ≤
      8192 * W * (eps + (1 + eps) * regionalBadWeight wX wZ τ) := by
  let F := canonicalRegionalFrame hL V hV hCode
  let q := syndromeGibbsLaw wX wZ
  let G := goodSyndromes (L := L) τ
  let E := thermalEncoderKrausMap F q
  let EG := regionalEncoderPiece F q G
  let EB := regionalEncoderPiece F q Gᶜ
  let Dlt := M - K
  let N := (-Complex.I) • commutatorLinear H + M
  let Z (X : Matrix (Fin 64) (Fin 64) ℂ) := (1 / 64 : ℂ) • X
  let e := (1 : Matrix (Fin 64) (Fin 64) ℂ)
  let pB := regionalBadWeight wX wZ τ
  let bound := 2 * W * (eps + (1 + eps) * pB)
  have hpB : 0 ≤ pB := regionalBadWeight_nonneg _ _ _
  have split (X : Matrix (Fin 64) (Fin 64) ℂ) : E (Z X) = EG (Z X) + EB (Z X) :=
    thermalEncoderKrausMap_split F q G _
  have pieces (S : Finset (Syndrome (L := L))) (X : Matrix (Fin 64) (Fin 64) ℂ) :
      regionalEncoderPiece F q S (Z X) = correctedColumn F X * gibbsBlockPart hL q S :=
    regionalEncoderPiece_mul_gibbs hL V hV hCode q S X
  have weighted (X : Matrix (Fin 64) (Fin 64) ℂ) :
      E (Z X) = correctedColumn F X * gibbsBlockPart hL q Finset.univ := by
    rw [split,show EG (Z X) = _ from pieces G X,show EB (Z X) = _ from pieces Gᶜ X,← Matrix.mul_add]
    have join : gibbsBlockPart hL q G + gibbsBlockPart hL q Gᶜ = gibbsBlockPart hL q Finset.univ :=
      Finset.sum_add_sum_compl G _
    rw [join]
  have n_action (X : Matrix (Fin 64) (Fin 64) ℂ) :
      N (E (Z X)) = K (E (Z X)) + Dlt (E (Z X)) := by
    have hcomm : commutator H (E (Z X)) = 0 := by
      rw [weighted]
      exact stabilizer_commutator_corrected_gibbs hL V hV hCode H hH hHa q _ X
    change (-Complex.I) • commutator H (E (Z X)) + M (E (Z X)) = _
    rw [hcomm,smul_zero,zero_add]
    change M (E (Z X)) = K (E (Z X)) + (M (E (Z X)) - K (E (Z X)))
    abel
  have hstat : K (E (Z e)) + Dlt (E (Z e)) = 0 := by
    rw [← n_action,weighted,correctedColumn_one,Matrix.one_mul]
    exact hS
  have total (X : Matrix (Fin 64) (Fin 64) ℂ) (hX : ‖X‖ ≤ 1) : traceNorm (E (Z X)) ≤ 1 := by
    rw [weighted]
    refine (traceNorm_corrected_mul_le F X hX _).trans_eq ?_
    rw [traceNorm_gibbsBlockPart]
    exact q.normalized
  have bad (X : Matrix (Fin 64) (Fin 64) ℂ) (hX : ‖X‖ ≤ 1) : traceNorm (EB (Z X)) ≤ pB := by
    rw [show EB (Z X) = _ from pieces Gᶜ X]
    exact (traceNorm_corrected_mul_le F X hX _).trans_eq (traceNorm_gibbsBlockPart hL q Gᶜ)
  have he : ‖e‖ ≤ 1 := by simp [e]
  have hb : 0 ≤ bound := by positivity
  have column (X : Matrix (Fin 64) (Fin 64) ℂ) (hX : ‖X‖ ≤ 1) :
      traceNorm (N (E (Z X))) ≤ bound := by
    have factor : traceNorm (K (EG (Z X))) ≤ traceNorm (K (EG (Z e))) := by
      obtain ⟨m,P,Q,u,hrep⟩ := truncation
      rw [hrep]
      exact regional_leftRight_good_piece_traceNorm_le hL τ hcut V hV hCode q P Q u X hX _
    have hs (A : Matrix (Fin 64) (Fin 64) ℂ) :
        K (E (Z A)) = K (EG (Z A)) + K (EB (Z A)) := by rw [split,map_add]
    have eq_zero : K (EG (Z e)) = -(Dlt (E (Z e)) + K (EB (Z e))) := by
      rw [hs] at hstat
      exact eq_neg_of_add_eq_zero_left (by convert hstat using 1; abel)
    have neg_norm (U : NativeOperator L) : traceNorm (-U) = traceNorm U := by
      rw [← neg_one_smul ℂ U,traceNorm_smul,norm_neg,norm_one,one_mul]
    have kbad (A : Matrix (Fin 64) (Fin 64) ℂ) (hA : ‖A‖ ≤ 1) :
        traceNorm (K (EB (Z A))) ≤ W * (1 + eps) * pB :=
      (hK _).trans (mul_le_mul_of_nonneg_left (bad A hA) (by positivity))
    have remainder (A : Matrix (Fin 64) (Fin 64) ℂ) (hA : ‖A‖ ≤ 1) :
        traceNorm (Dlt (E (Z A))) ≤ W * eps := by
      exact (hrem _).trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (total A hA) (mul_nonneg hW heps))
    have good_bound : traceNorm (K (EG (Z X))) ≤ W * eps + W * (1 + eps) * pB := by
      rw [eq_zero,neg_norm] at factor
      exact factor.trans ((traceNorm_add_le _ _).trans (add_le_add (remainder e he) (kbad e he)))
    rw [n_action,hs]
    exact (traceNorm_add_le _ _).trans
      ((add_le_add ((traceNorm_add_le _ _).trans (add_le_add good_bound (kbad X hX))) (remainder X hX)).trans_eq
        (by unfold bound; ring))
  have amplified := traceNorm_amplify_le_dim_sq_of_normalized_column (N.comp E) hb
    (by intro X hX; rw [Fintype.card_fin]; exact column X hX) Y
  rw [Fintype.card_fin] at amplified
  calc
    _ ≤ (64 : ℝ)^2 * bound * traceNorm Y := amplified
    _ ≤ (64 : ℝ)^2 * bound := mul_le_of_le_one_right (by positivity) hY
    _ = _ := by unfold bound; ring

omit [NeZero L] in
theorem inducedTraceBound_sum {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι]
    (M : ι → Matrix P P ℂ →ₗ[ℂ] Matrix P P ℂ) (b : ι → ℝ)
    (h : ∀ i, inducedTraceBound (M i) (b i)) :
    inducedTraceBound (∑ i, M i) (∑ i, b i) := by
  intro Y
  rw [LinearMap.sum_apply,Finset.sum_mul]
  exact (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i Y)

private theorem inducedTraceBound_truncation
    (M K : NativeOperator L →ₗ[ℂ] NativeOperator L) {W eps : ℝ}
    (hM : inducedTraceBound M W) (hrem : inducedTraceBound (M - K) (W * eps)) :
    inducedTraceBound K (W * (1 + eps)) := by
  intro Y
  have split : K Y = M Y + -((M - K) Y) := by
    rw [LinearMap.sub_apply]
    abel
  rw [split]
  apply (traceNorm_add_le _ _).trans
  rw [← neg_one_smul ℂ ((M - K) Y),traceNorm_smul,norm_neg,norm_one,one_mul]
  exact (add_le_add (hM Y) (hrem Y)).trans_eq (by ring)

theorem native_quasilocal_memory_exponential_of_finite_certificate (hL : 5 ≤ L)
    {r R : ℕ} (hSize : 4*r+8 ≤ L)
    {w α : ℝ} (hw : 0 ≤ w) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (cert : PaperA.Ising.Torus.FiniteCertificate L w R α)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (wX wZ : Edge (Fin L) → ℝ)
    (hX : ∀ e : PaperA.FK.Torus.Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wX e)
    (hZ : ∀ e : PaperA.FK.Torus.Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wZ e)
    (H : NativeOperator L) (hH : H ∈ nativeStabilizerAlgebra hL) (hHa : Hᴴ = H)
    {ι : Type*} [Fintype ι]
    (M K : ι → NativeOperator L →ₗ[ℂ] NativeOperator L) (κ : ι → ℝ)
    {A a J t : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hJ : 0 ≤ J) (ht : 0 ≤ t)
    (strength : ∑ j, κ j ≤ J * (L : ℝ)^4)
    (hM : ∀ j, inducedTraceBound (M j) (κ j))
    (hrem : ∀ j, inducedTraceBound (M j - K j) (κ j * (A * Real.exp (-a * ((L / 8 : ℕ) : ℝ)))))
    (localExpansion : ∀ j, ∃ (m : ℕ) (P Q : Fin m → RegionPauli L (r + 2 * (L / 8))) (u : Fin m → ℂ),
      K j = ∑ i, u i • leftRightLinear ((P i).operator hL) ((Q i).operator hL))
    (hstationary : ((-Complex.I) • commutatorLinear H + ∑ j, M j)
      (gibbsBlockPart hL (syndromeGibbsLaw wX wZ) Finset.univ) = 0)
    (channels : ∀ s ≥ 0, IsChannel (linearExponential ((-Complex.I) • commutatorLinear H + ∑ j, M j) s)) :
    let F := canonicalRegionalFrame hL V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let T := linearExponential ((-Complex.I) • commutatorLinear H + ∑ j, M j) t
    let lam := isingDecay α R
    let rate := min (lam / 16) (a / 8)
    let C := 8192 * (A * Real.exp a + (1 + A) * regionalTailConstant α lam r)
    let envelope := C * J * t * (L : ℝ)^8 * Real.exp (-(rate * L))
    diamondNorm (T.comp E - E) ≤ min 2 envelope ∧
    diamondNorm (D.comp (T.comp E) - LinearMap.id) ≤ min 2 envelope := by
  let side := r + 2 * (L / 8)
  let τ := regionalCutoff L side
  let eps := A * Real.exp (-a * ((L / 8 : ℕ) : ℝ))
  let pB := regionalBadWeight wX wZ τ
  let F := canonicalRegionalFrame hL V hV hCode
  let q := syndromeGibbsLaw wX wZ
  let E := thermalEncoderKrausMap F q
  let D := thermalDecoderMap F
  let W := J * (L : ℝ)^4
  let N := (-Complex.I) • commutatorLinear H + ∑ j, M j
  let T := exponentialEvolutionOfChannels N channels
  have hside : 2*side+4 ≤ L := by dsimp [side]; omega
  have hcut : 2*(2*τ+side) < L := (regionalCutoff_bounds L side hside).1
  have hW : 0 ≤ W := by positivity
  have heps : 0 ≤ eps := by positivity
  have hAll : inducedTraceBound (∑ j, M j) W := fun Y =>
    (inducedTraceBound_sum M κ hM Y).trans (mul_le_mul_of_nonneg_right strength (traceNorm_nonneg Y))
  have hRem : inducedTraceBound ((∑ j, M j) - ∑ j, K j) (W * eps) := by
    rw [← Finset.sum_sub_distrib]
    intro Y
    have h := inducedTraceBound_sum (fun j => M j - K j) (fun j => κ j * eps) hrem Y
    rw [← Finset.sum_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right strength heps) (traceNorm_nonneg Y))
  have hLocal : ∃ (m : ℕ) (P Q : Fin m → RegionPauli L side) (u : Fin m → ℂ),
      (∑ j, K j) = ∑ i, u i • leftRightLinear ((P i).operator hL) ((Q i).operator hL) := by
    choose m P Q u h using localExpansion
    let equiv := Fintype.equivFin (Σ j, Fin (m j))
    let term (j : Σ j, Fin (m j)) := u j.1 j.2 •
      leftRightLinear ((P j.1 j.2).operator hL) ((Q j.1 j.2).operator hL)
    refine ⟨_, fun i => P (equiv.symm i).1 (equiv.symm i).2,
      fun i => Q (equiv.symm i).1 (equiv.symm i).2,
      fun i => u (equiv.symm i).1 (equiv.symm i).2, ?_⟩
    change (∑ j, K j) = ∑ i, term (equiv.symm i)
    rw [Equiv.sum_comp equiv.symm term,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => h j
  have hstat := PaperA.Ising.Torus.quasilocal_bad_mass_of_finite_certificate hL hSize
    hw hα hα1 hR cert wX wZ hX hZ
  refine quasilocal_gibbs_memory_of_static_and_drift T E D
    (thermalDecoderMap_comp_thermalEncoderKrausMap F q)
    (fun d Y => traceNorm_amplify_thermalEncoderKrausMap F q Y)
    (fun d Y => traceNorm_amplify_thermalDecoderMap F Y)
    hSize hα hα1 hR hA ha hJ (regionalBadWeight_nonneg _ _ _) ht hstat ?_
  intro eps₀ d Y hY
  have h := native_quasilocal_reference_drift hL τ hcut V hV hCode wX wZ H hH hHa
    (∑ j, M j) (∑ j, K j) hLocal hW heps (inducedTraceBound_truncation _ _ hAll hRem)
    hRem hstationary d Y hY
  refine h.trans_eq ?_
  change 8192 * W * (eps + (1 + eps) * pB) =
    8192 * J * (L : ℝ)^4 * (eps + (1 + eps) * pB)
  unfold W
  ring


theorem native_quasilocal_memory_exponential_of_free_decay (hL : 5 ≤ L)
    {r : ℕ} {w : ℝ} (hw : 0 < w) (decay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hSize : max (startingSize (nativeRegionalCertificateRadius hw decay)) (4*r+8) ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (wX wZ : Edge (Fin L) → ℝ)
    (hX : ∀ e : PaperA.FK.Torus.Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wX e)
    (hZ : ∀ e : PaperA.FK.Torus.Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wZ e)
    (H : NativeOperator L) (hH : H ∈ nativeStabilizerAlgebra hL) (hHa : Hᴴ = H)
    {ι : Type*} [Fintype ι]
    (M K : ι → NativeOperator L →ₗ[ℂ] NativeOperator L) (κ : ι → ℝ)
    {A a J t : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hJ : 0 ≤ J) (ht : 0 ≤ t)
    (strength : ∑ j, κ j ≤ J * (L : ℝ)^4)
    (hM : ∀ j, inducedTraceBound (M j) (κ j))
    (hrem : ∀ j, inducedTraceBound (M j - K j) (κ j * (A * Real.exp (-a * ((L / 8 : ℕ) : ℝ)))))
    (localExpansion : ∀ j, ∃ (m : ℕ) (P Q : Fin m → RegionPauli L (r + 2 * (L / 8))) (u : Fin m → ℂ),
      K j = ∑ i, u i • leftRightLinear ((P i).operator hL) ((Q i).operator hL))
    (hstationary : ((-Complex.I) • commutatorLinear H + ∑ j, M j)
      (gibbsBlockPart hL (syndromeGibbsLaw wX wZ) Finset.univ) = 0)
    (channels : ∀ s ≥ 0, IsChannel (linearExponential ((-Complex.I) • commutatorLinear H + ∑ j, M j) s)) :
    let F := canonicalRegionalFrame hL V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let T := linearExponential ((-Complex.I) • commutatorLinear H + ∑ j, M j) t
    let α := cubeCoefficient (Real.exp (-w)) (nativeRegionalCertificateRadius hw decay)
    let lam := isingDecay α (radiusParameter (nativeRegionalCertificateRadius hw decay))
    let rate := min (lam / 16) (a / 8)
    let C := 8192 * (A * Real.exp a + (1 + A) * regionalTailConstant α lam r)
    let envelope := C * J * t * (L : ℝ)^8 * Real.exp (-(rate * L))
    diamondNorm (T.comp E - E) ≤ min 2 envelope ∧
    diamondNorm (D.comp (T.comp E) - LinearMap.id) ≤ min 2 envelope := by
  let C := nativeFirstCrossing hw (Real.exp_pos (-w)) le_rfl decay
  let R := radiusParameter C.radius
  let α := cubeCoefficient (Real.exp (-w)) C.radius
  have hα : 0 < α := (by positivity : 0 < Real.exp (-w) / 2).trans_le C.alpha_low
  have hα1 : α < 1 := C.alpha_high.trans_lt (by norm_num)
  have hR : 0 < R := by dsimp [R,radiusParameter]; omega
  have hCert : startingSize C.radius ≤ L := (le_max_left _ _).trans hSize
  have hs : 4*r+8 ≤ L := (le_max_right _ _).trans hSize
  exact native_quasilocal_memory_exponential_of_finite_certificate hL hs hw.le hα hα1 hR
    (cubeTorusCertificate C hCert) V hV hCode wX wZ hX hZ H hH hHa M K κ hA ha hJ ht
    strength hM hrem localExpansion hstationary channels

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalQuasilocalNative

-- P1 SOURCE PaperA.IsingSimonLiebAlgebra block
/-
module
public import PaperA.FKLaw

/-!
# Finite Ising switching: boundary algebra and output-sum factorization

This module records the algebraic steps needed after the first-exit
switching map has been constructed.  It is deliberately independent of
the particular graph representation.

The source boundary is represented by symmetric difference, so that
the coincident-source cases (for example u = x) correctly give the
empty source set.
-/

@[expose] public section
namespace PaperA.Ising.SwitchingAlgebra

noncomputable section
open scoped Classical BigOperators symmDiff

variable {V E : Type*} [Fintype V] [Fintype E]
variable [DecidableEq V] [DecidableEq E]

/-- The mod-two source set of a two-spin insertion.  It is empty when
the two spin locations coincide. -/
def sourcePair (a b : V) : Finset V := ({a} : Finset V) ∆ {b}

@[simp] theorem sourcePair_self (a : V) : sourcePair a a = ∅ := by
  simp [sourcePair]

theorem sourcePair_symm (a b : V) : sourcePair a b = sourcePair b a := by
  ext z
  simp [sourcePair, Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

/-- Three consecutive source pairs telescope modulo two. -/
theorem sourcePair_switch (u v x y : V) :
    sourcePair u v ∆ sourcePair u x ∆ sourcePair x y =
      sourcePair y v := by
  ext z
  simp [sourcePair, Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

lemma mem_symmDiff_singleton_iff {α : Type*} [DecidableEq α]
    (A : Finset α) (a z : α) :
    z ∈ A ∆ {a} ↔ (z ∈ A ↔ z ≠ a) := by
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

/-- Erasing a known member is the same as toggling that singleton. -/
lemma erase_eq_symmDiff_singleton {α : Type*} [DecidableEq α]
    (A : Finset α) {e : α} (he : e ∈ A) :
    A.erase e = A ∆ {e} := by
  ext z
  rw [mem_symmDiff_singleton_iff]
  by_cases hze : z = e
  · subst z
    simp [he]
  · simp [hze]

/-- The two output boundary identities of the first-exit switch.

`boundary_symmDiff` is the incidence-parity law
  ∂(A △ B) = ∂A △ ∂B.
`boundary_edge` says that a single non-loop edge has its two endpoints
as odd boundary.

The statement uses `sourcePair`, not ordinary set union, so it also
covers the empty-prefix case x = u and the empty-suffix case y = v.
-/
theorem switch_output_boundary
    (boundary : Finset E → Finset V)
    (edge : V → V → E)
    (boundary_symmDiff :
      ∀ A B : Finset E,
        boundary (A ∆ B) = boundary A ∆ boundary B)
    (boundary_edge :
      ∀ x y : V, x ≠ y →
        boundary ({edge x y} : Finset E) = sourcePair x y)
    (F H Q : Finset E) (u v x y : V)
    (hF : boundary F = sourcePair u v)
    (hH : boundary H = ∅)
    (hQ : boundary Q = sourcePair u x)
    (hxy : x ≠ y)
    (he : edge x y ∈ F ∆ Q) :
    boundary (H ∆ Q) = sourcePair u x ∧
      boundary ((F ∆ Q).erase (edge x y)) = sourcePair y v := by
  constructor
  · rw [boundary_symmDiff, hH, hQ]
    simp
  · rw [erase_eq_symmDiff_singleton _ he,
      boundary_symmDiff, boundary_symmDiff,
      hF, hQ, boundary_edge x y hxy]
    exact sourcePair_switch u v x y

/-- Symmetric difference preserves a common support set. -/
theorem symmDiff_subset_of_subsets
    {A B C : Finset E} (hA : A ⊆ C) (hB : B ⊆ C) :
    A ∆ B ⊆ C := by
  intro e he
  rcases Finset.mem_symmDiff.mp he with h | h
  · exact hA h.1
  · exact hB h.1

/-- Erasing an edge cannot enlarge the support. -/
theorem erase_subset_of_subset
    (A C : Finset E) (e : E) (hA : A ⊆ C) :
    A.erase e ⊆ C := by
  intro f hf
  exact hA (Finset.mem_erase.mp hf).2

/-- The positive high-temperature weight of a finite edge set. -/
def edgeWeight (t : E → ℝ) (A : Finset E) : ℝ :=
  ∏ e ∈ A, t e

/-- Unnormalised high-temperature partition sum with a prescribed
mod-two source boundary and an allowed edge set. -/
def sourcePartition
    (allowed : Finset E) (boundary : Finset E → Finset V)
    (t : E → ℝ) (sources : Finset V) : ℝ :=
  ∑ A : Finset E,
    if A ⊆ allowed ∧ boundary A = sources then edgeWeight t A else 0

theorem edgeWeight_nonneg (t : E → ℝ) (ht : ∀ e, 0 ≤ t e)
    (A : Finset E) : 0 ≤ edgeWeight t A := by
  unfold edgeWeight
  exact Finset.prod_nonneg fun e _ => ht e

theorem sourcePartition_nonneg
    (allowed : Finset E) (boundary : Finset E → Finset V)
    (t : E → ℝ) (ht : ∀ e, 0 ≤ t e) (sources : Finset V) :
    0 ≤ sourcePartition allowed boundary t sources := by
  unfold sourcePartition
  apply Finset.sum_nonneg
  intro A _
  split
  · exact edgeWeight_nonneg t ht A
  · exact le_rfl

/-- General finite-product factorization.  Once the crossing edge and
its endpoints are fixed, the local prefix and global suffix constraints
are independent. -/
theorem sum_pair_filtered
    {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop)
    (f : α → ℝ) (g : β → ℝ) (c : ℝ) :
    (∑ a : α, ∑ b : β,
      if P a ∧ Q b then c * f a * g b else 0) =
      c * (∑ a : α, if P a then f a else 0) *
        (∑ b : β, if Q b then g b else 0) := by
  classical
  let f' : α → ℝ := fun a => if P a then f a else 0
  let g' : β → ℝ := fun b => if Q b then g b else 0
  have hterm (a : α) (b : β) :
      (if P a ∧ Q b then c * f a * g b else 0) =
        f' a * (c * g' b) := by
    by_cases hp : P a <;> by_cases hq : Q b <;>
      simp [f', g', hp, hq] <;> ring
  calc
    (∑ a : α, ∑ b : β,
        if P a ∧ Q b then c * f a * g b else 0)
      = ∑ a : α, ∑ b : β, f' a * (c * g' b) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          exact hterm a b
    _ = ∑ a : α, f' a * (∑ b : β, c * g' b) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [← Finset.mul_sum]
    _ = (∑ a : α, f' a) * (∑ b : β, c * g' b) := by
          rw [Finset.sum_mul]
    _ = c * (∑ a : α, f' a) * (∑ b : β, g' b) := by
          have hg : (∑ b : β, c * g' b) =
              c * (∑ b : β, g' b) := by
            rw [← Finset.mul_sum]
          rw [hg]
          ring
    _ = c * (∑ a : α, if P a then f a else 0) *
          (∑ b : β, if Q b then g b else 0) := by
          simp [f', g']

/-- The exact output-sum factorization needed by finite Simon--Lieb.
The predicates `localOK` and `globalOK` will be the support and source
boundary conditions for the switched prefix and suffix. -/
theorem switch_output_factor
    (crossing : Prop) (localOK globalOK : Finset E → Prop)
    (localWeight globalWeight : Finset E → ℝ) (crossWeight : ℝ) :
    (∑ H : Finset E, ∑ F : Finset E,
      if crossing ∧ localOK H ∧ globalOK F then
        crossWeight * localWeight H * globalWeight F else 0) =
      if crossing then
        crossWeight *
          (∑ H : Finset E, if localOK H then localWeight H else 0) *
          (∑ F : Finset E, if globalOK F then globalWeight F else 0)
      else 0 := by
  classical
  by_cases hc : crossing
  · simp only [hc, true_and, ↓reduceIte]
    simpa using
      (sum_pair_filtered localOK globalOK localWeight globalWeight crossWeight)
  · simp [hc]

/-- Specialisation of the factorisation to the two source partition sums. -/
theorem sourcePartition_pair_factor
    (localEdges globalEdges : Finset E)
    (boundary : Finset E → Finset V) (t : E → ℝ)
    (localSources globalSources : Finset V) (crossWeight : ℝ) :
    (∑ H : Finset E, ∑ F : Finset E,
      if H ⊆ localEdges ∧ boundary H = localSources ∧
          F ⊆ globalEdges ∧ boundary F = globalSources then
        crossWeight * edgeWeight t H * edgeWeight t F else 0) =
      crossWeight *
        sourcePartition localEdges boundary t localSources *
        sourcePartition globalEdges boundary t globalSources := by
  classical
  have partition (edges : Finset E) (sources : Finset V) :
      (∑ A : Finset E, @ite ℝ (A ⊆ edges ∧ boundary A = sources)
        (Classical.propDecidable _) (edgeWeight t A) 0) = sourcePartition edges boundary t sources := by
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : A ⊆ edges ∧ boundary A = sources <;> simp [h]
  simpa only [and_assoc, partition] using
    (sum_pair_filtered
      (fun H : Finset E => H ⊆ localEdges ∧ boundary H = localSources)
      (fun F : Finset E => F ⊆ globalEdges ∧ boundary F = globalSources)
      (fun H => edgeWeight t H) (fun F => edgeWeight t F) crossWeight)

end
end PaperA.Ising.SwitchingAlgebra
-/
-- P1 END PaperA.IsingSimonLiebAlgebra

-- P1 SOURCE PaperA.IsingStaticProtectionFiniteEnvelope block
/-
module

public import PaperA.IsingStaticProtectionFromLocality
public import PaperA.IsingStaticBondCoupling

/-! The finite envelope of Appendix T uses the exact largest nonzero
class ratio and the unconditioned doubled-torus measure. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal Topology
open Filter PaperA.Targets PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.Xi
open PaperA.FiniteBadEvents PaperA.Relay PaperA.Relay.Current PaperA.Relay.Tube

def nonzeroProtectionClasses : Finset (Bits Axis) := Finset.univ.erase 0

theorem nonzeroProtectionClasses_nonempty : nonzeroProtectionClasses.Nonempty := by
  refine ⟨fun _ => 1,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
  exact fun h => one_ne_zero (congrFun h (0 : Axis))

private theorem nonzeroClasses_card : nonzeroProtectionClasses.card = 15 := by
  unfold nonzeroProtectionClasses
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  norm_num [Bits,Fintype.card_pi,Axis]

variable {L : ℕ} [NeZero L]

def protectionClassRatio (L : ℕ) [NeZero L] (w : ℝ) (b : Bits Axis) : ℝ :=
  classPartition (graph L) (fun _ => w) h b / classPartition (graph L) (fun _ => w) h 0

def protectionMaxClassRatio (L : ℕ) [NeZero L] (w : ℝ) : ℝ :=
  nonzeroProtectionClasses.sup' nonzeroProtectionClasses_nonempty (protectionClassRatio L w)

def AxialClassDominance (L : ℕ) [NeZero L] (w : ℝ) : Prop :=
  ∀ b : Bits Axis, b ≠ 0 → protectionClassRatio L w b ≤ nativeWindingRatio (L := L) w 0

theorem protection_axial_ratio_le_max (w : ℝ) :
    nativeWindingRatio (L := L) w 0 ≤ protectionMaxClassRatio L w := by
  have hb : (Pi.single (0 : Axis) (1 : Bit)) ∈ nonzeroProtectionClasses := by
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    intro h
    have h₀ := congrFun h (0 : Axis)
    simp at h₀
  exact Finset.le_sup' (protectionClassRatio L w) hb

theorem protection_max_ratio_eq_axial_of_dominance (w : ℝ) (hd : AxialClassDominance L w) :
    protectionMaxClassRatio L w = nativeWindingRatio (L := L) w 0 := by
  apply le_antisymm _ (protection_axial_ratio_le_max w)
  unfold protectionMaxClassRatio
  apply Finset.sup'_le _ _ _
  intro b hb
  exact hd b (Finset.mem_erase.mp hb).1

theorem protectionClassRatio_nonneg (w : ℝ) (b : Bits Axis) : 0 ≤ protectionClassRatio L w b := by
  unfold protectionClassRatio
  apply div_nonneg
  all_goals
    rw [classPartition_eq_evenHomologyClass_sum]
    exact Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_nonneg _) _

private theorem protectionMaxClassRatio_nonneg (w : ℝ) : 0 ≤ protectionMaxClassRatio L w := by
  obtain ⟨b,hb⟩ := nonzeroProtectionClasses_nonempty
  exact (protectionClassRatio_nonneg (L := L) w b).trans (Finset.le_sup' (protectionClassRatio L w) hb)

private theorem protection_ratio_square_sum_le (w : ℝ) :
    (∑ b ∈ nonzeroProtectionClasses, (protectionClassRatio L w b)^2) ≤ 15*(protectionMaxClassRatio L w)^2 := by
  calc
    _ ≤ ∑ _b ∈ nonzeroProtectionClasses, (protectionMaxClassRatio L w)^2 := by
      apply Finset.sum_le_sum
      intro b hb
      exact pow_le_pow_left₀ (protectionClassRatio_nonneg w b)
        (Finset.le_sup' (protectionClassRatio L w) hb) 2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,nonzeroClasses_card]; norm_num

private theorem marked_probability_le_protection_ratio (w : ℝ) (hw : 0 ≤ w) (r : ℕ)
    (P : Finset (Bond L) → Prop)
    (hBridge : ∀ S : EvenHomologyClass (graph L) h 0, P S.val → ∃ b : Bits Axis, b ≠ 0 ∧
      ∃ B : Finset (Bond L), B.card ≤ r ∧ chargedSubchain (graph L) h b (S.val ∪ B)) :
    zeroClassSupportProbability L w P ≤
      Real.exp (2*w*(r : ℝ))*(15*(protectionMaxClassRatio L w)^2) := by
  let x := Real.exp (-w)
  have hb := marked_bridge_union_probability_le_ratio_square_sum (graph L) w hw
    PaperA.FK.Torus.h r (fun S => P S.val) (by
      intro S hs
      obtain ⟨b,hb,B,hB,hC⟩ := hBridge S hs
      refine ⟨b,hb,B,hB,?_⟩
      convert hC using 2
      ext e
      simp only [Finset.mem_union])
  have h := hb.trans (protection_ratio_square_sum_le (L := L) w)
  change x^(2*r) * zeroClassSupportProbability L w P ≤ _ at h
  have hnum : zeroClassSupportProbability L w P * x^(2*r) ≤ 15*(protectionMaxClassRatio L w)^2 := by
    rw [mul_comm]
    exact h
  have ht := (le_div_iff₀ (pow_pos (Real.exp_pos (-w)) (2*r))).mpr
    hnum
  have hx : (x^(2*r))⁻¹ = Real.exp (2*w*(r : ℝ)) := by
    unfold x
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    push_cast
    ring
  rw [div_eq_mul_inv,hx,mul_comm (15*(protectionMaxClassRatio L w)^2)] at ht
  exact ht

def nativeProtectionClippedEnvelope (w C c : ℝ) (L : ℕ) : ℝ :=
  if h : 0 < L then
    letI : NeZero L := ⟨h.ne'⟩
    letI : NeZero (2*L) := ⟨by omega⟩
    min 1 (15*(1+Real.exp (2*w*(protectionRadius L : ℝ)))*(protectionMaxClassRatio L w)^2 +
      16*(L : ℝ)^4*Real.exp (protectionCavityCost C c L)*nonliftableEvenProbability (2*L) w)
  else 1

def nativeProtectionAxialEnvelope (w C c : ℝ) (L : ℕ) : ℝ :=
  if h : 0 < L then
    letI : NeZero L := ⟨h.ne'⟩
    letI : NeZero (2*L) := ⟨by omega⟩
    min 1 (15*(1+Real.exp (2*w*(protectionRadius L : ℝ)))*(nativeWindingRatio (L := L) w 0)^2 +
      16*(L : ℝ)^4*Real.exp (protectionCavityCost C c L)*nonliftableEvenProbability (2*L) w)
  else 1

theorem native_protection_axial_envelope_eq_of_dominance (w C c : ℝ) (hd : AxialClassDominance L w) :
    nativeProtectionClippedEnvelope w C c L = nativeProtectionAxialEnvelope w C c L := by
  have hp := NeZero.pos L
  rw [nativeProtectionClippedEnvelope,nativeProtectionAxialEnvelope,dif_pos hp,dif_pos hp,
    protection_max_ratio_eq_axial_of_dominance w hd]

theorem native_protection_axial_envelope_le_max (w C c : ℝ) (L : ℕ) :
    nativeProtectionAxialEnvelope w C c L ≤ nativeProtectionClippedEnvelope w C c L := by
  by_cases hp : 0 < L
  · letI : NeZero L := ⟨hp.ne'⟩
    rw [nativeProtectionAxialEnvelope,nativeProtectionClippedEnvelope,dif_pos hp,dif_pos hp]
    have hz : 0 ≤ nativeWindingRatio (L := L) w 0 :=
      protectionClassRatio_nonneg w (Pi.single (0 : Axis) 1)
    apply min_le_min le_rfl
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz (protection_axial_ratio_le_max (L := L) w) 2) (by positivity)) _
  · simp [nativeProtectionAxialEnvelope,nativeProtectionClippedEnvelope,hp]

theorem native_protection_le_clipped_envelope [NeZero (2*L)] (hL : 5 ≤ L)
    (hr : 1 ≤ protectionRadius L) {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (hLocal : FarCavityLocality hL (protectionRadius L) (Real.exp (-w))
      (C/4 * Real.exp (-(c*((protectionRadius L/4 : ℕ) : ℝ))))) :
    zeroClassSupportProbability L w NonliftableSupport ≤ nativeProtectionClippedEnvelope w C c L := by
  let r := protectionRadius L
  have hfar := far_probability_le_of_cavity_locality hL hr hw (by positivity) hLocal
  have hcost : 4*(C/4 * Real.exp (-(c*((r/4 : ℕ) : ℝ))))*(L : ℝ)^4 =
      protectionCavityCost C c L := by unfold r protectionCavityCost; ring
  rw [hcost] at hfar
  have hnear := marked_probability_le_protection_ratio w hw.le r (protectionNearEvent (L := L) r)
    (fun _ hS => protection_near_supplies_bridge hL hS)
  have hcharged := marked_probability_le_protection_ratio w hw.le 0 (hasNonzeroChargedSubchain (L := L))
    (by
      rintro S ⟨b,hb,hs⟩
      exact ⟨b,hb,∅,by simp,by simpa using hs⟩)
  simp only [Nat.cast_zero,mul_zero,Real.exp_zero,one_mul] at hcharged
  let μ := PaperA.Relay.sectorLaw L (Real.exp (-w))
  have hμ : ∀ X, 0 ≤ μ X := sectorLaw_nonneg L (Real.exp_nonneg _)
  have hsum : zeroClassSupportProbability L w NonliftableSupport ≤
      zeroClassSupportProbability L w hasNonzeroChargedSubchain +
        zeroClassSupportProbability L w (protectionNearEvent r) +
        zeroClassSupportProbability L w (protectionFarEvent r) := by
    simp only [← eventMass_sector_eq_zeroClassSupportProbability]
    change eventMass μ NonliftableSupport ≤ eventMass μ hasNonzeroChargedSubchain +
      eventMass μ (protectionNearEvent r) + eventMass μ (protectionFarEvent r)
    unfold eventMass
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S _
    by_cases hN : NonliftableSupport S
    · rcases protection_near_far_cover hL r hN with h | h | h <;>
        split_ifs <;> (first | contradiction | linarith only [hμ S])
    · split_ifs <;> (first | contradiction | linarith only [hμ S])
  rw [nativeProtectionClippedEnvelope,dif_pos (show 0 < L by omega)]
  apply le_min
  · rw [← eventMass_sector_eq_zeroClassSupportProbability]
    change eventMass μ NonliftableSupport ≤ 1
    have hone : eventMass μ (fun _ => True) = 1 := by
      simpa only [eventMass,ite_true,μ,PaperA.Relay.sectorLaw] using
        nullSubgraphLaw_sum (graph L) (fun _ => Real.exp (-w)) (fun _ => Real.exp_nonneg _) h
    rw [← hone]
    exact eventMass_mono hμ (fun _ _ => trivial)
  · refine hsum.trans ((add_le_add (add_le_add hcharged hnear) hfar).trans (le_of_eq ?_))
    ring

theorem native_clipped_envelope_le_static (hL : 5 ≤ L) {w C c : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    nativeProtectionClippedEnvelope w C c L ≤ staticProtectionEnvelope w m C c L := by
  intro m
  letI : NeZero (2*L) := ⟨by omega⟩
  have hMax : protectionMaxClassRatio L w ≤ windingProtectionEnvelope m L := by
    unfold protectionMaxClassRatio
    apply Finset.sup'_le _ _ _
    intro b hb
    exact native_nonzero_class_ratio_le_collision hL hw hDecay b (Finset.mem_erase.mp hb).1
  have h2 : nonliftableEvenProbability (2*L) w ≤ doubledProtectionEnvelope m L :=
    doubled_torus_nonliftable_even_probability_bound hL hw hDecay
  rw [nativeProtectionClippedEnvelope,dif_pos (show 0 < L by omega)]
  refine (min_le_right _ _).trans ?_
  unfold staticProtectionEnvelope
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (protectionMaxClassRatio_nonneg (L := L) w) hMax 2)
      (by positivity)
  · exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem native_protection_residual_le_axial_of_dominance [NeZero (2*L)] (hL : 5 ≤ L)
    (hr : 1 ≤ protectionRadius L) {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (hd : AxialClassDominance L w)
    (hLocal : FarCavityLocality hL (protectionRadius L) (Real.exp (-w))
      (C/4 * Real.exp (-(c*((protectionRadius L/4 : ℕ) : ℝ))))) :
    zeroClassSupportProbability L w NonliftableSupport ≤ nativeProtectionAxialEnvelope w C c L := by
  rw [← native_protection_axial_envelope_eq_of_dominance w C c hd]
  exact native_protection_le_clipped_envelope hL hr hw hC hLocal

theorem frame_protection_at_native_static_rate_of_finite_envelope (experiment : Experiment)
    (mismatch : ℕ → ℝ) {w C c γ ε : ℝ} (hw : 0 < w)
    (hC : 0 ≤ C) (hc : 0 < c) (hγ : 0 < γ) (hε : 0 < ε)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hMismatch : Tendsto mismatch atTop (𝓝 0))
    (hError : ∀ᶠ (L : ℕ) in atTop, ∀ t ≥ 0,
      experiment.error L 64 (experiment.frame L) (experiment.decoder L) t ≤
        min 2 (4*mismatch L + 48*γ*(L : ℝ)^4*t*nativeProtectionClippedEnvelope w C c L))
    (hRecovery : ∀ L t (D : experiment.Recovery L 64),
      0 ≤ experiment.error L 64 (experiment.frame L) D t) (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤ liminf
      (protectionLogRate fun L => ENNReal.ofReal γ * frameLife experiment L ε X) atTop := by
  apply frame_protection_at_native_static_rate_of_near_far experiment mismatch
    (nativeProtectionClippedEnvelope w C c) hw hC hc hγ hε hMismatch _ hError hRecovery X
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with L hL
  letI : NeZero L := ⟨by omega⟩
  exact native_clipped_envelope_le_static hL hw hDecay

theorem frame_protection_at_native_static_rate_of_axial_envelope (experiment : Experiment)
    (mismatch : ℕ → ℝ) {w C c γ ε : ℝ} (hw : 0 < w)
    (hC : 0 ≤ C) (hc : 0 < c) (hγ : 0 < γ) (hε : 0 < ε)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hMismatch : Tendsto mismatch atTop (𝓝 0))
    (hError : ∀ᶠ (L : ℕ) in atTop, ∀ t ≥ 0,
      experiment.error L 64 (experiment.frame L) (experiment.decoder L) t ≤
        min 2 (4*mismatch L + 48*γ*(L : ℝ)^4*t*nativeProtectionAxialEnvelope w C c L))
    (hRecovery : ∀ L t (D : experiment.Recovery L 64),
      0 ≤ experiment.error L 64 (experiment.frame L) D t) (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤ liminf
      (protectionLogRate fun L => ENNReal.ofReal γ * frameLife experiment L ε X) atTop := by
  refine frame_protection_at_native_static_rate_of_finite_envelope experiment mismatch
    hw hC hc hγ hε hDecay hMismatch ?_ hRecovery X
  filter_upwards [hError] with L hL
  intro t ht
  exact (hL t ht).trans (min_le_min le_rfl (add_le_add_right (mul_le_mul_of_nonneg_left
    (native_protection_axial_envelope_le_max w C c L) (by positivity)) _))

def ProtectionMatchedPlus (w C c : ℝ) : Prop :=
  ∀ (L : ℕ) (hL : 5 ≤ L),
    letI : NeZero L := ⟨by omega⟩
    letI : NeZero (2*L) := ⟨by omega⟩
    8 ≤ protectionRadius L → 4*protectionRadius L < L →
    MatchedBondPlusInput hL (protectionRadius L/4) w
      (C/4 * Real.exp (-(c*((protectionRadius L/4 : ℕ) : ℝ))))

theorem protectionBondLocality_of_matched_plus {w C c : ℝ} (hw : 0 < w)
    (hPlus : ProtectionMatchedPlus w C c) : ProtectionBondLocality w C c := by
  intro L hL hSmall hBig
  letI : NeZero L := ⟨by omega⟩
  letI : NeZero (2*L) := ⟨by omega⟩
  exact finiteBondLocality_of_matched_plus hL hw (hPlus L hL hSmall hBig)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticProtectionFiniteEnvelope

-- P1 SOURCE PaperA.NativeLowTemperatureCoordinateRange block
/-
module

public import PaperA.NativeLowTemperatureEmptyCuts

/-! Cut a coordinate circle at an empty layer. Connectivity forces every
intermediate layer of the resulting range to be occupied. For null
winding each such layer contains at least two occupied bonds. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Ising
open PaperA.Ising.StaticWinding PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def openedCoordinate (i : Axis) (cut : Fin L) (v : Vertex L) : ℕ :=
  (v i - (cut+1)).val

theorem opened_anchor_succ (hL : 5 ≤ L) (i : Axis) (cut : Fin L) (x : Vertex L)
    (miss : x i ≠ cut) :
    openedCoordinate i cut (PaperA.Ising.Torus.forwardVertex i x) =
      openedCoordinate i cut x + 1 := by
  let u := x i - (cut+1)
  have off : u ≠ -1 := by
    intro eq
    apply miss
    calc
      x i = u + (cut+1) := (sub_add_cancel _ _).symm
      _ = cut := by rw [eq]; abel
  have room : u.val + 1 < L := by
    by_contra hn
    have hu := u.isLt
    have hv : (u + 1).val = 0 := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < L),
        show u.val + 1 = L by omega,Nat.mod_self]
    exact off (eq_neg_of_add_eq_zero_left (Fin.ext hv))
  simp only [openedCoordinate,PaperA.Ising.Torus.forwardVertex,Function.update_self]
  change ((x i + 1) - (cut+1)).val = u.val+1
  rw [show (x i + 1) - (cut+1) = u+1 by dsimp [u]; abel]
  exact Fin.val_add_one_of_lt' room

theorem opened_bond_crossing (hL : 5 ≤ L) (i : Axis) (cut : Fin L)
    (e : Bond L) (empty : ¬ crossesLayer i cut e) (j : ℕ)
    (crossing :
      (openedCoordinate i cut ((graph L).src e) ≤ j ∧ j < openedCoordinate i cut ((graph L).dst e)) ∨
      (openedCoordinate i cut ((graph L).dst e) ≤ j ∧ j < openedCoordinate i cut ((graph L).src e))) :
    crossesLayer i (cut+1+(j : Fin L)) e := by
  by_cases dir : i = (bondAnchor e).1
  · have eq := bondOfAnchor_bondAnchor hL e
    let x := (bondAnchor e).2
    have xl : x i ≠ cut := fun h => empty ⟨dir.symm,h⟩
    have ends := anchoredBond_ends hL i x
    have bond : bondOfAnchor hL i x = e := by rw [dir]; exact eq
    rw [bond] at ends
    have pos := opened_anchor_succ hL i cut x xl
    have jEq : j = openedCoordinate i cut x := by
      rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;> rw [hs,hd,pos] at crossing <;> omega
    refine ⟨dir.symm,?_⟩
    change x i = cut+1+(j : Fin L)
    rw [jEq,openedCoordinate,Fin.cast_val_eq_self]
    abel
  · obtain ⟨hs,hd⟩ := transverse_endpoints_of_bond hL e dir
    simp only [openedCoordinate,hs,hd] at crossing
    omega

private theorem reach_crosses_height {V E : Type*} (G : Graph V E) {A : Finset E}
    (height : V → ℕ) {u v : V} (path : Reach G A u v) (j : ℕ)
    (low : height u ≤ j) (high : j < height v) :
    ∃ e ∈ A, (height (G.src e) ≤ j ∧ j < height (G.dst e)) ∨
      (height (G.dst e) ≤ j ∧ j < height (G.src e)) := by
  induction path with
  | refl => omega
  | @tail x y walk last ih =>
    by_cases crossed : j < height x
    · exact ih crossed
    · obtain ⟨e,he,ends⟩ := last
      have hx : height x ≤ j := by omega
      refine ⟨e,he,?_⟩
      rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · exact Or.inl ⟨hs.symm ▸ hx,hd.symm ▸ high⟩
      · exact Or.inr ⟨hd.symm ▸ hx,hs.symm ▸ high⟩

/-- The directional edge budget bounds twice the change in opened
coordinate along any path on a null occupied support. -/
theorem twice_opened_difference_le_parallel_card (hL : 5 ≤ L) (A : Finset (Bond L))
    (i : Axis) (cut : Fin L) (empty : ∀ e ∈ A, ¬ crossesLayer i cut e)
    (evenA : even (graph L) (edgeBits A)) (null : h (edgeBits A) i = 0)
    {u v : Vertex L} (path : Reach (graph L) A u v) :
    2 * (openedCoordinate i cut v - openedCoordinate i cut u) ≤ (parallelBonds A i).card := by
  let lo := openedCoordinate i cut u
  let hi := openedCoordinate i cut v
  let levels := Finset.Ico lo hi
  let into : ℕ → Fin L := fun j => cut + 1 + (j : Fin L)
  let layers := levels.image into
  have hi_lt : hi < L := (v i - (cut+1)).isLt
  have inj : Set.InjOn into ↑levels := by
    intro a ha b hb eq
    have alt : a < L := (Finset.mem_Ico.mp ha).2.trans hi_lt
    have blt : b < L := (Finset.mem_Ico.mp hb).2.trans hi_lt
    have cast : (a : Fin L) = (b : Fin L) := add_left_cancel eq
    simpa [Fin.val_natCast,Nat.mod_eq_of_lt alt,Nat.mod_eq_of_lt blt] using congrArg Fin.val cast
  have card : layers.card = hi-lo := by
    rw [Finset.card_image_of_injOn inj,Nat.card_Ico]
  have two (j : Fin L) (hj : j ∈ layers) : 2 ≤ (layerBonds A i j).card := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hk
    obtain ⟨e,he,hcross⟩ := reach_crosses_height (graph L) (openedCoordinate i cut) path k hlo hhi
    have on := opened_bond_crossing hL i cut e (empty e he) k hcross
    have positive : 0 < (layerBonds A i (into k)).card :=
      Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,on⟩⟩
    obtain ⟨m,hm⟩ := layer_bonds_even_of_null hL A i evenA null (into k)
    omega
  change 2 * (hi-lo) ≤ _
  rw [← card,← sum_layer_bonds_cards]
  calc
    _ = ∑ _j ∈ layers, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ layers, (layerBonds A i j).card := Finset.sum_le_sum two
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureCoordinateRange

-- P1 SOURCE PaperA.NativeLowTemperatureSweepBudget block
/-
module

public import PaperA.NativeLowTemperatureEndpointCone
public import PaperA.NativeLowTemperatureNullAreaReduction

/-! The shorter endpoint can be chosen independently in each coordinate.
The four-coordinate bound counts each pair of distinct directions once. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Relay.Scan PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

theorem endpoint_cone_bond_cost (hL : 5 ≤ L) (B : Axis → Arc L) (upper : Axis → Bool) (e : Bond L) :
    endpointConeCost B upper (edgeKey e.val) =
      ∑ i : Axis, if i < (bondAnchor e).1 then arcSweepLength (B i) (upper i) ((bondAnchor e).2 i)
        else 0 := by
  rw [edgeKey_bond_anchor hL]
  generalize (bondAnchor e).1 = j
  fin_cases j <;> simp [Fin.sum_univ_succ,native,four,endpointConeCost,Fin.tail]

private theorem parallel_card_sum (A : Finset (Bond L)) :
    (∑ i : Axis, (parallelBonds A i).card) = A.card := by
  exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm

private theorem later_card_sum (A : Finset (Bond L)) (i : Axis) :
    (A.filter (fun e => i < (bondAnchor e).1)).card =
      ∑ j : Axis, if i < j then (parallelBonds A j).card else 0 := by
  rw [← Finset.sum_filter]
  symm
  have count := Finset.sum_card_fiberwise_eq_card_filter A
    (Finset.univ.filter fun j : Axis => i < j) (fun e => (bondAnchor e).1)
  have filter_eq :
      (A.filter fun e => (bondAnchor e).1 ∈ (Finset.univ.filter fun j : Axis => i < j)) =
        A.filter fun e => i < (bondAnchor e).1 := by
    ext e
    simp
  rw [filter_eq] at count
  exact count

private theorem sweep_pair_bound (a b c d : ℕ) :
    8*(a*b+a*c+a*d+b*c+b*d+c*d) ≤ 3*(a+b+c+d)^2 := by
  zify
  nlinarith only [sq_nonneg ((a : ℤ)-b),sq_nonneg ((a : ℤ)-c),sq_nonneg ((a : ℤ)-d),
    sq_nonneg ((b : ℤ)-c),sq_nonneg ((b : ℤ)-d),sq_nonneg ((c : ℤ)-d)]

theorem exists_endpoint_choice_with_bond_cost (hL : 5 ≤ L)
    (A : Finset (Bond L)) (B : Axis → Arc L)
    (width : ∀ i, 2 * (B i).width ≤ (parallelBonds A i).card)
    (inside : ∀ e ∈ A, ∀ i, insideTile (B i) (tiles (edgeKey e.val) i)) :
    ∃ upper : Axis → Bool,
      32 * (∑ e ∈ A, endpointConeCost B upper (edgeKey e.val)) ≤ 3*A.card^2 := by
  let T (i : Axis) := A.filter fun e => i < (bondAnchor e).1
  let count (i : Axis) := (parallelBonds A i).card
  have choices (i : Axis) :
      ∃ upper : Bool, 2 * (∑ e ∈ T i, arcSweepLength (B i) upper ((bondAnchor e).2 i)) ≤
        (T i).card * (B i).width := by
    apply choose_shorter_endpoint
    intro e he
    obtain ⟨hA,hdir⟩ := Finset.mem_filter.mp he
    have loc := inside e hA i
    rw [edgeKey_bond_anchor hL] at loc
    simpa [native,tiles_four,ne_of_lt hdir,insideTile] using loc
  choose upper bounds using choices
  refine ⟨upper,?_⟩
  let cost (i : Axis) := ∑ e ∈ T i, arcSweepLength (B i) (upper i) ((bondAnchor e).2 i)
  have total : (∑ e ∈ A, endpointConeCost B upper (edgeKey e.val)) = ∑ i : Axis, cost i := by
    simp only [endpoint_cone_bond_cost hL]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_filter _ _).symm
  have scaled (i : Axis) : 4 * cost i ≤ (T i).card * count i := by
    calc
      _ = 2 * (2 * cost i) := by ring
      _ ≤ 2 * ((T i).card * (B i).width) := Nat.mul_le_mul_left 2 (bounds i)
      _ = (T i).card * (2 * (B i).width) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (width i)
  have sum_bound : 4 * (∑ i : Axis, cost i) ≤ ∑ i : Axis, (T i).card * count i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => scaled i
  have card_sum : A.card = count 0 + count 1 + count 2 + count 3 := by
    rw [← parallel_card_sum A]
    simp [Fin.sum_univ_succ,count]
    ring
  have products : (∑ i : Axis, (T i).card * count i) =
      count 0 * count 1 + count 0 * count 2 + count 0 * count 3 +
        count 1 * count 2 + count 1 * count 3 + count 2 * count 3 := by
    simp only [T,later_card_sum]
    norm_num [Fin.sum_univ_succ]
    ring
  have h := sweep_pair_bound (count 0) (count 1) (count 2) (count 3)
  rw [← products,← card_sum] at h
  rw [total]
  exact (show 32 * _ = 8 * (4 * ∑ i : Axis, cost i) by ring).le.trans
    ((Nat.mul_le_mul_left 8 sum_bound).trans h)

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureSweepBudget

-- P1 SOURCE PaperA.NativeOrderedThermalInterface block
/-
module

public import PaperA.NativeOrderedSingleFaceSafety
public import PaperA.NativeXiOrderedCertificate
public import PaperA.RelayPhysicalWarmDrift

/-! The ordered-phase syndrome event controls the actual physical and
decoded errors for inhomogeneous penalties and complete rate-capped baths. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section

open scoped Classical Matrix
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.CompletePauliLift PaperA.DiamondNorm PaperA.LowTemperature
open PaperA.LogicalFiber PaperA.Relay

variable {L : ℕ} [NeZero L]

def nativeOrderedPhysicalError (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (wX wZ : Edge (Fin L) → ℝ) (t : ℝ) : ℝ :=
  diamondNorm (encodedEvolution hL wX wZ F.rates.rate F.lambShift
    (canonicalR1BFullData hL) F.basis t -
      thermalEncoder hL (canonicalR1BFullData hL) wX wZ F.basis)

def nativeOrderedDecodedError (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (wX wZ : Edge (Fin L) → ℝ) (t : ℝ) : ℝ :=
  diamondNorm ((nativeLowTemperatureRecovery hL F).val.comp
    (encodedEvolution hL wX wZ F.rates.rate F.lambShift
      (canonicalR1BFullData hL) F.basis t) - LinearMap.id)

set_option maxHeartbeats 1300000 in
/-- The factor 24 comes from the two-unit error for a changed logical
class and the 12 L^4 physical labels across the two sectors. -/
theorem native_ordered_thermal_interface (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (wX wZ : Edge (Fin L) → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    max (nativeOrderedPhysicalError hL F wX wZ t) (nativeOrderedDecodedError hL F wX wZ t) ≤
      min 2 (24 * F.rates.gamma0 * t * (L : ℝ)^4 *
        Torus.nativeBadMass wX wZ (Torus.orderedCutoff L)) := by
  let R := canonicalR1BFullData hL
  let K := correctionRepresentative hL R
  let τ := Torus.orderedCutoff L
  let bad (s : Syndrome (L := L)) := ¬ (good s.val.1 τ ∧ good s.val.2 τ)
  have support (s : Syndrome (L := L)) (a : SingleFaceLabel L) (hs : ¬ bad s) :
      sectionIncrement hL K s a = 0 :=
    native_ordered_single_face_safe hL s a (not_not.mp hs)
  have mass : syndromeEventMass wX wZ bad = Torus.nativeBadMass wX wZ τ := by
    unfold syndromeEventMass Torus.nativeBadMass
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : bad s
    · have h' : ¬ (good s.val.1 τ ∧ good s.val.2 τ) := h
      rw [ite_eq_left h, ite_eq_left h', mul_one, syndromeGibbsLaw_weight]
    · have h' : ¬ ¬ (good s.val.1 τ ∧ good s.val.2 τ) := h
      rw [ite_eq_right h, ite_eq_right h', mul_zero]
  have activity := native_gaugeActivity_le_one_sided_bad_mass hL wX wZ F.rates K bad support
  have error := warm_original_logical_mass_le_endpoints_and_activity hL wX wZ F.rates R K t ht
  change _ ≤ 2 * syndromeEventMass wX wZ (sectionMismatch hL K K) +
    t * gaugeActivity hL wX wZ F.rates.rate K at error
  have noMismatch : syndromeEventMass wX wZ (sectionMismatch hL K K) = 0 := by
    simp [syndromeEventMass, sectionMismatch]
  rw [noMismatch, mul_zero, zero_add] at error
  have bound : 2 * warmLogicalErrorMass hL wX wZ F.rates.rate R t ≤
      24 * F.rates.gamma0 * t * (L : ℝ)^4 * Torus.nativeBadMass wX wZ τ := by
    calc
      _ ≤ 2 * (t * (12 * F.rates.gamma0 * (L : ℝ)^4 * syndromeEventMass wX wZ bad)) :=
        mul_le_mul_of_nonneg_left (error.trans (mul_le_mul_of_nonneg_left activity ht)) (by norm_num)
      _ = _ := by rw [mass]; ring
  apply (max_le ?_ ?_).trans (min_le_min_left 2 bound)
  · exact native_physical_error_le_twice_logical_mass hL wX wZ F.rates
      F.lambShift F.lambShift_allowed F.lambShift_selfAdjoint R F.basis
      F.basis_isometry F.basis_code t ht
  · exact native_prescribed_error_le_min_two_logical_mass hL wX wZ F.rates.rate
      F.rates.rate_nonneg F.lambShift F.lambShift_allowed F.lambShift_selfAdjoint R F.basis
      F.basis_isometry F.basis_code t ht

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeOrderedThermalInterface

-- P1 SOURCE PaperA.NativeProtectionCanonicalR1B block
/-
module

public import PaperA.NativeProtectionLifetime
public import PaperA.R1BComponentRemoval

/-! Instantiate the physical lifetime with the total canonical R1-B
correction, including the original shifted-dual face-order pullback. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped ENNReal Topology
open Filter PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.Targets PaperA.ThermalFrameBridge

def CanonicalR1BProtectionFamily (F : NativeProtectionFamily) : Prop :=
  ∀ (L : ℕ) [NeZero L] (hL : 5 ≤ L), (F L hL).correction = canonicalR1BFullData hL

theorem canonical_r1b_referenceLife_liminf (F : NativeProtectionFamily)
    {w γ ε : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hε : 0 < ε)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (hGHS : NonnegativeFieldMagnetizationConcavity)
    (hDecoder : CanonicalR1BProtectionFamily F)
    (hCompat : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L),
      NativeFillingCompatibility hL (F L hL).filling)
    (hMismatchGeometry : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L),
      NativeFillingMismatchSupport hL (canonicalR1BFullData hL) (F L hL).filling)
    (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤
      liminf (protectionLogRate (fun L => ENNReal.ofReal γ * nativeReferenceLife F w hγ ε X L)) atTop := by
  apply native_referenceLife_liminf_of_filling_geometry F hw hγ hε hDecay hGHS _ X
  filter_upwards [hCompat,hMismatchGeometry] with L hc hm
  intro _ hL
  exact ⟨hc hL, (hDecoder L hL).symm ▸ hm hL⟩

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionCanonicalR1B

-- P1 SOURCE PaperA.NativeProtectionError block
/-
module

public import PaperA.NativeProtectionDecoder

/-! The finite physical error on the prescribed recovery is controlled
by the probability that the original correction leaves a logical error. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Kronecker Matrix
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies
open PaperA.PauliQuotient PaperA.PauliBlockChannel PaperA.PauliDiamondNorm
open PaperA.DiamondNorm PaperA.TraceNorm PaperA.AllDecoderConverse

variable {L : ℕ} [NeZero L]

def originalLogicalError (hL : 5 ≤ L) (R : R1BData (L := L)) (x : PauliClass L) : Prop :=
  x ≠ correctionOrigin hL R (syndrome hL x)

def warmLogicalErrorMass (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (R : R1BData (L := L)) (t : ℝ) : ℝ :=
  ∑ x, if originalLogicalError hL R x then warmLaw hL wX wZ r (correctionOrigin hL R) t x else 0

def nativePrescribedRecovery (hL : 5 ≤ L) (R : R1BData (L := L))
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    Decoder (PhysicalConfig (L := L)) 64 :=
  ⟨thermalDecoderMap (nativeDecodingFrame hL R V hV hCode),
    thermalDecoderMap_isChannel (nativeDecodingFrame hL R V hV hCode)⟩

private theorem traceNorm_sub_bound {I : Type*} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℂ) : traceNorm (X-Y) ≤ traceNorm X + traceNorm Y := by
  rw [sub_eq_add_neg]
  have h := traceNorm_add_le X ((-1 : ℂ) • Y)
  rw [traceNorm_smul, norm_neg, norm_one, one_mul, neg_smul, one_smul] at h
  exact h

private theorem traceNorm_amplify_sandwich_sub_id {I R : Type*}
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    (U : Matrix I I ℂ) (hU : Uᴴ * U = 1) (Y : Matrix (I × R) (I × R) ℂ) :
    traceNorm (amplify R (sandwich U - LinearMap.id) Y) ≤ 2*traceNorm Y := by
  have hId : amplify R (LinearMap.id : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) Y = Y := by
    ext i j
    rfl
  rw [amplify_sub, LinearMap.sub_apply, hId, amplify_sandwich]
  let W := U ⊗ₖ (1 : Matrix R R ℂ)
  change traceNorm (W*Y*Wᴴ - Y) ≤ _
  exact (traceNorm_sub_bound _ _).trans
    ((add_le_add_left (traceNorm_isometry_conj_le W (reference_isometry U hU) Y) _).trans_eq
      (two_mul _).symm)

theorem warmLogicalErrorMass_le_one (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (R : R1BData (L := L)) (t : ℝ) (ht : 0 ≤ t) :
    warmLogicalErrorMass hL wX wZ r R t ≤ 1 := by
  have hμ := warmLaw_probability hL wX wZ r hr (correctionOrigin hL R) t ht
  refine (Finset.sum_le_sum (fun x _ => ?_)).trans_eq hμ.2
  split
  · exact le_rfl
  · exact hμ.1 x

/-- The probability upper bound holds in the unhalved diamond norm, over
all finite reference dimensions and arbitrary test matrices. -/
theorem native_prescribed_error_le_twice_logical_mass (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (hr : ∀ a ω, 0 ≤ r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ r HLS R V t) - LinearMap.id) ≤
      2*warmLogicalErrorMass hL wX wZ r R t := by
  let μ := warmLaw hL wX wZ r (correctionOrigin hL R) t
  let D := (nativePrescribedRecovery hL R V hV hCode).val
  let B (x : PauliClass L) := D.comp (blockChannel hL V x) - LinearMap.id
  have hμ := warmLaw_probability hL wX wZ r hr (correctionOrigin hL R) t ht
  have hμc : (∑ x, (warmLaw hL wX wZ r (correctionOrigin hL R) t x : ℂ)) = 1 := by rw [← Complex.ofReal_sum,hμ.2,Complex.ofReal_one]
  have hGood (x : PauliClass L) (hx : ¬ originalLogicalError hL R x) : B x = 0 := by
    have hc : x = correctionOrigin hL R (syndrome hL x) := not_ne_iff.mp hx
    unfold B
    conv_lhs => arg 1; arg 2; rw [hc]
    exact sub_eq_zero.mpr (nativeDecode_comp_correctionBlock hL R V hV hCode (syndrome hL x))
  have hsum : D.comp (encodedEvolution hL wX wZ r HLS R V t) - LinearMap.id =
      ∑ x, (μ x : ℂ) • B x := by
    apply LinearMap.ext
    intro X
    rw [encodedEvolution_eq_warmLaw hL wX wZ r HLS ha hs R V hCode]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, B, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul]
    dsimp only [μ]
    rw [hμc,one_smul]
  change diamondNorm (_ : Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] Matrix (Fin 64) (Fin 64) ℂ) ≤ _
  rw [hsum]
  apply diamondNorm_le
  intro d Y hY
  rw [amplify_sum_apply]
  simp_rw [amplify_smul_apply]
  unfold warmLogicalErrorMass
  rw [Finset.mul_sum]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  by_cases hx : originalLogicalError hL R x
  · obtain ⟨U,hU,hDx⟩ := nativeDecode_comp_block_isometry hL R V hV hCode x
    have hBx : B x = sandwich U - LinearMap.id := congrArg (· - LinearMap.id) hDx
    rw [hBx,traceNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hμ.1 x),ite_eq_left hx]
    calc
      _ ≤ μ x * (2*traceNorm Y) :=
        mul_le_mul_of_nonneg_left (traceNorm_amplify_sandwich_sub_id U hU Y) (hμ.1 x)
      _ ≤ 2*μ x := by nlinarith only [mul_nonneg (hμ.1 x) (sub_nonneg.mpr hY)]
  · rw [hGood _ hx, ite_eq_right hx]
    have hzero : amplify (Fin d) (0 : Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] Matrix (Fin 64) (Fin 64) ℂ) Y = 0 := by
      ext i j; rfl
    simp [hzero]

theorem native_prescribed_error_le_min_two_logical_mass (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (hr : ∀ a ω, 0 ≤ r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ r HLS R V t) - LinearMap.id) ≤
      min 2 (2*warmLogicalErrorMass hL wX wZ r R t) := by
  have h := native_prescribed_error_le_twice_logical_mass hL wX wZ r hr HLS ha hs R V hV hCode t ht
  exact le_min (h.trans (by linarith [warmLogicalErrorMass_le_one hL wX wZ r hr R t ht])) h

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionError

-- P1 SOURCE PaperA.NativeProtectionFiniteError block
/-
module

public import PaperA.NativeProtectionActivity
public import PaperA.NativeProtectionError

/-! The finite physical protection estimate from the average label
activity and the two endpoint mismatches. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.PauliQuotient
open PaperA.LogicalFiber PaperA.Relay PaperA.DiamondNorm

variable {L : ℕ} [NeZero L]

def sectionMismatch (hL : 5 ≤ L) (D K : SyndromeSection hL) (s : Syndrome (L := L)) : Prop :=
  (D s).val ≠ (K s).val

private theorem original_error_indicator_le (hL : 5 ≤ L) (R : R1BData (L := L))
    (K : SyndromeSection hL) (s : Syndrome (L := L)) (x : PauliClass L) :
    (if originalLogicalError hL R x then (1 : ℝ) else 0) ≤
      (if sectionMismatch hL (correctionRepresentative hL R) K s then 1 else 0) +
      (if sectionMismatch hL (correctionRepresentative hL R) K (syndrome hL x) then 1 else 0) +
      gaugeChangeIndicator hL (correctionRepresentative hL R) K s x := by
  let D := correctionRepresentative hL R
  let y := syndrome hL x
  let g := gaugeChangeIndicator hL D K s x
  have hg : 0 ≤ g := by unfold g gaugeChangeIndicator; split <;> norm_num
  have hf : (if originalLogicalError hL R x then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
  change _ ≤ (if sectionMismatch hL D K s then 1 else 0) +
    (if sectionMismatch hL D K y then 1 else 0) + g
  by_cases hs : sectionMismatch hL D K s
  · rw [ite_eq_left hs]
    apply hf.trans
    by_cases hy : sectionMismatch hL D K y <;> simp only [hy,ite_true,ite_false] <;> linarith
  · rw [ite_eq_right hs,zero_add]
    by_cases hy : sectionMismatch hL D K y
    · rw [ite_eq_left hy]
      exact hf.trans (by linarith)
    · rw [ite_eq_right hy,zero_add]
      by_cases hg' : gaugeCoordinate hL K x = gaugeCoordinate hL K (D s).val
      · have hs' : (D s).val = (K s).val := not_ne_iff.mp hs
        have hy' : (D y).val = (K y).val := not_ne_iff.mp hy
        have hx : x = (D y).val := by
          unfold gaugeCoordinate at hg'
          rw [(D s).property,hs',sub_self] at hg'
          exact (sub_eq_zero.mp hg').trans hy'.symm
        have hError : ¬ originalLogicalError hL R x := not_ne_iff.mpr hx
        rw [ite_eq_right hError]
        exact hg
      · have hg'' : g = 1 := ite_eq_right hg'
        exact hf.trans_eq hg''.symm

theorem warm_original_logical_mass_le_endpoints_and_activity (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (rates : SingleFaceKMSRates (L := L))
    (R : R1BData (L := L)) (K : SyndromeSection hL) (t : ℝ) (ht : 0 ≤ t) :
    warmLogicalErrorMass hL wX wZ rates.rate R t ≤
      2*syndromeEventMass wX wZ (sectionMismatch hL (correctionRepresentative hL R) K) +
        t*gaugeActivity hL wX wZ rates.rate K := by
  let D := correctionRepresentative hL R
  let orig (s : Syndrome (L := L)) := (D s).val
  let I (x : PauliClass L) : ℝ := if originalLogicalError hL R x then 1 else 0
  let M (s : Syndrome (L := L)) : ℝ := if sectionMismatch hL D K s then 1 else 0
  have h0 : warmLogicalErrorMass hL wX wZ rates.rate R t =
      warmPairExpectation hL wX wZ rates.rate orig t (fun _ x => I x) := by
    have horig : orig = correctionOrigin hL R := rfl
    rw [warmPairExpectation_final,warmLogicalErrorMass,horig]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : originalLogicalError hL R x <;> simp [hx,I]
  rw [h0]
  calc
    _ ≤ warmPairExpectation hL wX wZ rates.rate orig t
          (fun s x => (M s + M (syndrome hL x)) + gaugeChangeIndicator hL D K s x) :=
      warmPairExpectation_mono hL wX wZ rates.rate rates.rate_nonneg orig t ht
        (original_error_indicator_le hL R K)
    _ = 2*syndromeEventMass wX wZ (sectionMismatch hL D K) +
          warmPairExpectation hL wX wZ rates.rate orig t (gaugeChangeIndicator hL D K) := by
      rw [warmPairExpectation_add,warmPairExpectation_add,warmPairExpectation_initial,
        warmPairExpectation_final_syndrome hL wX wZ rates.rate rates.kms orig (fun s => (D s).property)]
      rw [two_mul]
      rfl
    _ ≤ _ := add_le_add_right
      (warm_gauge_change_le_time_activity hL wX wZ rates.rate rates.rate_nonneg rates.kms D K t ht) _

/-- Finite error bound at all nonnegative times for the native physical
channel and the prescribed decoder, conditional on the filling support
and the selected-sector event masses. -/
theorem native_prescribed_error_le_filling_envelope (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (K : SyndromeSection hL) (bad : SingleFaceLabel L → Syndrome (L := L) → Prop) (q : ℝ)
    (support : ∀ s a, ¬ bad a s → ¬ bad a (updateSyndrome hL a s) → sectionIncrement hL K s a = 0)
    (mass : ∀ a, syndromeEventMass wX wZ (bad a) ≤ q) (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ rates.rate HLS R V t) - LinearMap.id) ≤
      min 2 (4*syndromeEventMass wX wZ (sectionMismatch hL (correctionRepresentative hL R) K) +
        48*rates.gamma0*(L : ℝ)^4*t*q) := by
  have h1 := native_prescribed_error_le_min_two_logical_mass hL wX wZ rates.rate rates.rate_nonneg
    HLS ha hs R V hV hCode t ht
  have h2 := warm_original_logical_mass_le_endpoints_and_activity hL wX wZ rates R K t ht
  have h3 := native_gaugeActivity_le_uniform_bad_mass hL wX wZ rates K bad q support mass
  refine h1.trans (min_le_min le_rfl ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_))
  calc
    _ ≤ 2*(2*syndromeEventMass wX wZ (sectionMismatch hL (correctionRepresentative hL R) K) +
        t*(24*rates.gamma0*(L : ℝ)^4*q)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left h3 ht) _) (by norm_num)
    _ = _ := by ring

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionFiniteError

-- P1 SOURCE PaperA.NativeProtectionIntegerGauge block
/-
module

public import PaperA.NativeProtectionIntegerComponent
public import PaperA.NativeProtectionComponentGauge

/-! The auxiliary filling of Appendix L is defined on every physical
syndrome. It uses the original R1-B order in each sector. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.ThermalFrameBridge PaperA.Relay PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

@[instance_reducible] def r1bSectorFaceOrder (hL : 5 ≤ L) (kind : PauliKind) : LinearOrder (Face (Fin L)) :=
  match kind with
  | .z => physicalFaceOrder
  | .x => dualOrderWith physicalFaceOrder hL

def liftableRawComponents (s : EC L) : Finset (Finset (Edge (Fin L))) :=
  (allParts meet s.support).filter RawComponentLiftable

def nonliftableRawResidual (s : EC L) : EC L :=
  letI : DecidableEq (Edge (Fin L)) := @LinearOrder.toDecidableEq _ physicalEdgeOrder
  componentGroupChain (allParts meet s.support \ liftableRawComponents s)

theorem liftableRawComponents_zero (hL : 5 ≤ L) (s : EC L) (hs : FillableSector s) :
    liftableRawComponents s ⊆ (allParts meet s.support).filter componentZeroWinding := by
  intro C hC
  obtain ⟨hPart,hLift⟩ := Finset.mem_filter.mp hC
  exact Finset.mem_filter.mpr ⟨hPart,
    (raw_component_liftable_null_and_small_box hL s hs C hPart hLift.choose hLift.choose_spec).1⟩

theorem r1bSectorCorrection_split_integerLiftable (hL : 5 ≤ L) (kind : PauliKind)
    (s : EC L) (hs : FillableSector s) :
    ∃ hr : FillableSector (nonliftableRawResidual s),
      r1bFullSectorCorrection physicalEdgeOrder (r1bSectorFaceOrder hL kind) s hs =
        r1bFullSectorCorrection physicalEdgeOrder (r1bSectorFaceOrder hL kind) (nonliftableRawResidual s) hr +
          ∑ C ∈ liftableRawComponents s, r1bSingletonFill (r1bSectorFaceOrder hL kind) C := by
  simpa only [nonliftableRawResidual] using r1bFullCorrection_remove_zero_components hL
    physicalEdgeOrder (r1bSectorFaceOrder hL kind) s hs (liftableRawComponents s)
    (liftableRawComponents_zero hL s hs)

def IsLiftableDecoderComponent (C : Finset (Edge (Fin L))) : Prop :=
  ∃ s : EC L, FillableSector s ∧ C ∈ allParts meet s.support ∧ RawComponentLiftable C

private theorem componentWitness {s : EC L} (hs : FillableSector s) {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet s.support) (hLift : RawComponentLiftable C) :
    IsLiftableDecoderComponent C := ⟨s,hs,hC,hLift⟩

/-- The projected integer filling class depends on the component alone. -/
def r1bIntegerComponentClass (hL : 5 ≤ L) (C : Finset (Edge (Fin L))) : SectorClass L :=
  if h : IsLiftableDecoderComponent C then
    rawIntegerComponentClass hL h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2
  else 0

theorem r1bIntegerComponentClass_of_part (hL : 5 ≤ L) {s : EC L} (hs : FillableSector s)
    {C : Finset (Edge (Fin L))} (hC : C ∈ allParts meet s.support) (hLift : RawComponentLiftable C) :
    r1bIntegerComponentClass hL C = rawIntegerComponentClass hL hs hC hLift := by
  rw [r1bIntegerComponentClass,dite_eq_left (componentWitness hs hC hLift)]
  rfl

def r1bIntegerOffsetAux (hL : 5 ≤ L) (kind : PauliKind)
    (C : Finset (Edge (Fin L))) (h : IsLiftableDecoderComponent C) : SectorClass L := by
  have hZero := (raw_component_liftable_null_and_small_box hL h.choose h.choose_spec.1 _ h.choose_spec.2.1
    h.choose_spec.2.2.choose h.choose_spec.2.2.choose_spec).1
  let ord := r1bSectorFaceOrder hL kind
  exact r1bIntegerComponentClass hL C + legalFaceClass hL (r1bSingletonFill ord C)
    (r1bSingletonFill_fills hL ord h.choose h.choose_spec.1 h.choose_spec.2.1 hZero).1

theorem r1bIntegerOffsetAux_boundary (hL : 5 ≤ L) (kind : PauliKind)
    (C : Finset (Edge (Fin L))) (h : IsLiftableDecoderComponent C) :
    sectorBoundary hL (r1bIntegerOffsetAux hL kind C h) = 0 := by
  have hZero := (raw_component_liftable_null_and_small_box hL h.choose h.choose_spec.1 _ h.choose_spec.2.1
    h.choose_spec.2.2.choose h.choose_spec.2.2.choose_spec).1
  rw [r1bIntegerOffsetAux,map_add,r1bIntegerComponentClass_of_part hL h.choose_spec.1
    h.choose_spec.2.1 h.choose_spec.2.2,rawIntegerComponentClass_boundary,
    legalFaceClass_boundary,(r1bSingletonFill_fills hL (r1bSectorFaceOrder hL kind)
      h.choose h.choose_spec.1 h.choose_spec.2.1 hZero).2,ZModModule.add_self]

def r1bIntegerComponentOffset (hL : 5 ≤ L) (kind : PauliKind)
    (C : Finset (Edge (Fin L))) : logicalKernel hL := by
  let off := if h : IsLiftableDecoderComponent C then r1bIntegerOffsetAux hL kind C h else 0
  have zero : sectorBoundary hL off = 0 := by
    unfold off
    split
    · exact r1bIntegerOffsetAux_boundary _ _ _ _
    · exact map_zero _
  refine ⟨relaySector kind off,?_⟩
  change sectorBoundary hL (relaySector kind off).1 = 0 ∧
    sectorBoundary hL (relaySector kind off).2 = 0
  cases kind with
  | z => exact ⟨zero,map_zero _⟩
  | x => exact ⟨map_zero _,zero⟩

theorem r1bIntegerComponentOffset_of_part (hL : 5 ≤ L) (kind : PauliKind)
    {s : EC L} (hs : FillableSector s) {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet s.support) (hLift : RawComponentLiftable C) :
    let hZero := (raw_component_liftable_null_and_small_box hL s hs C hC
      hLift.choose hLift.choose_spec).1
    let fill := r1bSingletonFill (r1bSectorFaceOrder hL kind) C
    let hFill := r1bSingletonFill_fills hL _ s hs hC hZero
    (r1bIntegerComponentOffset hL kind C).val = relaySector kind
      (r1bIntegerComponentClass hL C + legalFaceClass hL fill hFill.1) := by
  change relaySector kind (if h : IsLiftableDecoderComponent C then
    r1bIntegerOffsetAux hL kind C h else 0) = _
  rw [dite_eq_left (componentWitness hs hC hLift)]
  rfl

theorem r1bIntegerComponentOffset_eq_zero_of_short (hL : 5 ≤ L) (kind : PauliKind)
    {s : EC L} (hs : FillableSector s) {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet s.support) (hLift : RawComponentLiftable C) (short : C.card < L) :
    r1bIntegerComponentOffset hL kind C = 0 := by
  apply Subtype.ext
  rw [r1bIntegerComponentOffset_of_part hL kind hs hC hLift,
    r1bIntegerComponentClass_of_part hL hs hC hLift,
    rawIntegerComponentClass_eq_short_singleton hL (r1bSectorFaceOrder hL kind) hs hC hLift short,
    ZModModule.add_self,map_zero]
  rfl

/-- The native section obtained by replacing every liftable singleton by
its integer-cover filling, with the original correction as reference. -/
def nativeIntegerFilling (hL : 5 ≤ L) : SyndromeSection hL :=
  shiftSection hL (correctionRepresentative hL (canonicalR1BFullData hL)) fun s =>
    (∑ C ∈ liftableRawComponents s.val.1, r1bIntegerComponentOffset hL .z C) +
      (∑ C ∈ liftableRawComponents s.val.2, r1bIntegerComponentOffset hL .x C)

theorem nativeIntegerFilling_eq_largeLiftableGauge (hL : 5 ≤ L) :
    nativeIntegerFilling hL = r1bLargeLiftableGauge hL
      (r1bIntegerComponentOffset hL .z) (r1bIntegerComponentOffset hL .x) := by
  have removeShort (kind : PauliKind) (s : EC L) (hs : FillableSector s) :
      (∑ C ∈ liftableRawComponents s, r1bIntegerComponentOffset hL kind C) =
        ∑ C ∈ largeLiftableRawComponents s, r1bIntegerComponentOffset hL kind C := by
    symm
    apply Finset.sum_subset
    · intro C hC
      obtain ⟨hPart,_,hLift⟩ := Finset.mem_filter.mp hC
      exact Finset.mem_filter.mpr ⟨hPart,hLift⟩
    · intro C hC hSmall
      obtain ⟨hPart,hLift⟩ := Finset.mem_filter.mp hC
      have short : C.card < L := Nat.lt_of_not_ge (fun h => hSmall (Finset.mem_filter.mpr ⟨hPart,h,hLift⟩))
      exact r1bIntegerComponentOffset_eq_zero_of_short hL kind hs hPart hLift short
  funext s
  unfold nativeIntegerFilling r1bLargeLiftableGauge shiftSection
  apply Subtype.ext
  dsimp only
  rw [removeShort _ _ s.property.1, removeShort _ _ s.property.2]

theorem nativeIntegerFilling_mismatch_support (hL : 5 ≤ L) :
    NativeFillingMismatchSupport hL (canonicalR1BFullData hL) (nativeIntegerFilling hL) := by
  rw [nativeIntegerFilling_eq_largeLiftableGauge hL]
  exact r1bLargeLiftableGauge_mismatch_support hL _ _

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIntegerGauge

-- P1 SOURCE PaperA.NativeProtectionIntegerGaugeFormula block
/-
module

public import PaperA.NativeProtectionIntegerGauge

/-! Equations le:eq:Kfield and le:eq:Ksplit for the canonical physical
correction and the projected component fillings. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.ThermalFrameBridge PaperA.Relay PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

private def legalFaceClassTotal (hL : 5 ≤ L) (c : FC L) : SectorClass L :=
  if h : ∀ p ∈ c.support, legalFace p then legalFaceClass hL c h else 0

private theorem legalFaceClassTotal_eq (hL : 5 ≤ L) (c : FC L)
    (legal : ∀ p ∈ c.support, legalFace p) :
    legalFaceClassTotal hL c = legalFaceClass hL c legal := dite_eq_left legal

private theorem legalFace_add {a b : FC L}
    (la : ∀ p ∈ a.support, legalFace p) (lb : ∀ p ∈ b.support, legalFace p) :
    ∀ p ∈ (a+b).support, legalFace p := by
  intro p hp
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
  · exact la p h
  · exact lb p h

private theorem legalFaceClassTotal_add (hL : 5 ≤ L) (a b : FC L)
    (la : ∀ p ∈ a.support, legalFace p) (lb : ∀ p ∈ b.support, legalFace p) :
    legalFaceClassTotal hL (a+b) = legalFaceClassTotal hL a + legalFaceClassTotal hL b := by
  rw [legalFaceClassTotal_eq hL _ (legalFace_add la lb),legalFaceClassTotal_eq hL _ la,
    legalFaceClassTotal_eq hL _ lb]
  unfold legalFaceClass sectorClass
  rw [← map_add]
  congr 1
  apply Subtype.ext
  exact map_add (recode faceKey) a b

private theorem legalFaceClassTotal_sum {I : Type*} (hL : 5 ≤ L) (T : Finset I) (f : I → FC L)
    (legal : ∀ i ∈ T, ∀ p ∈ (f i).support, legalFace p) :
    (∀ p ∈ (∑ i ∈ T, f i).support, legalFace p) ∧
      legalFaceClassTotal hL (∑ i ∈ T, f i) = ∑ i ∈ T, legalFaceClassTotal hL (f i) := by
  induction T using Finset.induction_on with
  | empty =>
    have zero : ∀ p ∈ (0 : FC L).support, legalFace p := by simp
    constructor
    · simpa only [Finset.sum_empty] using zero
    · rw [Finset.sum_empty,Finset.sum_empty,legalFaceClassTotal_eq hL _ zero]
      unfold legalFaceClass sectorClass
      convert map_zero (cubeBoundaries L).mkQ using 2
      apply Subtype.ext
      exact map_zero (recode faceKey)
  | @insert i T hi ih =>
    have hi' := legal i (Finset.mem_insert_self _ _)
    obtain ⟨hl,heq⟩ := ih (fun j hj => legal j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨legalFace_add hi' hl, (legalFaceClassTotal_add hL _ _ hi' hl).trans
      (congrArg (legalFaceClassTotal hL (f i) + ·) heq)⟩

private def r1bSingletonClass (hL : 5 ≤ L) (kind : PauliKind)
    (C : Finset (Edge (Fin L))) : SectorClass L :=
  legalFaceClassTotal hL (r1bSingletonFill (r1bSectorFaceOrder hL kind) C)

private theorem r1bSingletonClass_legal (hL : 5 ≤ L) (kind : PauliKind) {s : EC L}
    (hs : FillableSector s) {C : Finset (Edge (Fin L))} (hC : C ∈ liftableRawComponents s) :
    ∀ p ∈ (r1bSingletonFill (r1bSectorFaceOrder hL kind) C).support, legalFace p := by
  obtain ⟨hp,hLift⟩ := Finset.mem_filter.mp hC
  exact (r1bSingletonFill_fills hL _ s hs hp
    (raw_component_liftable_null_and_small_box hL s hs C hp hLift.choose hLift.choose_spec).1).1

def nativeIntegerResidualSyndrome (hL : 5 ≤ L) (s : Syndrome (L := L)) : Syndrome (L := L) :=
  ⟨(nonliftableRawResidual s.val.1,nonliftableRawResidual s.val.2),
    (r1bSectorCorrection_split_integerLiftable hL .z _ s.property.1).choose,
    (r1bSectorCorrection_split_integerLiftable hL .x _ s.property.2).choose⟩

private theorem r1bIntegerSector_split_class (hL : 5 ≤ L) (kind : PauliKind) (s : EC L)
    (hs : FillableSector s) (hr : FillableSector (nonliftableRawResidual s)) :
    legalFaceClassTotal hL
        (r1bFullSectorCorrection physicalEdgeOrder (r1bSectorFaceOrder hL kind) s hs) =
      legalFaceClassTotal hL
        (r1bFullSectorCorrection physicalEdgeOrder (r1bSectorFaceOrder hL kind) (nonliftableRawResidual s) hr) +
      ∑ C ∈ liftableRawComponents s, r1bSingletonClass hL kind C := by
  obtain ⟨hr',split⟩ := r1bSectorCorrection_split_integerLiftable hL kind s hs
  have residual := (r1bFullSectorCorrection_fills hL physicalEdgeOrder
    (r1bSectorFaceOrder hL kind) (nonliftableRawResidual s) hr).1
  obtain ⟨legalSum,sumClass⟩ := legalFaceClassTotal_sum hL (liftableRawComponents s)
    (r1bSingletonFill (r1bSectorFaceOrder hL kind)) (fun _ hc => r1bSingletonClass_legal hL kind hs hc)
  rw [split,legalFaceClassTotal_add hL _ _ residual legalSum,sumClass]
  rfl

private theorem nativeIntegerD_split_class (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    (correctionRepresentative hL (canonicalR1BFullData hL) s).val =
      (correctionRepresentative hL (canonicalR1BFullData hL) (nativeIntegerResidualSyndrome hL s)).val +
        (∑ C ∈ liftableRawComponents s.val.1, r1bSingletonClass hL .z C,
          ∑ C ∈ liftableRawComponents s.val.2, r1bSingletonClass hL .x C) := by
  let t := nativeIntegerResidualSyndrome hL s
  apply Prod.ext
  · change legalFaceClass hL ((canonicalR1BFullData hL).primalCorrection s)
      ((canonicalR1BFullData hL).primal_fills s).1 =
      legalFaceClass hL ((canonicalR1BFullData hL).primalCorrection t)
        ((canonicalR1BFullData hL).primal_fills t).1 + _
    rw [← legalFaceClassTotal_eq,← legalFaceClassTotal_eq]
    exact r1bIntegerSector_split_class hL .z _ s.property.1 t.property.1
  · change legalFaceClass hL ((canonicalR1BFullData hL).dualCorrection s)
      ((canonicalR1BFullData hL).dual_fills s).1 =
      legalFaceClass hL ((canonicalR1BFullData hL).dualCorrection t)
        ((canonicalR1BFullData hL).dual_fills t).1 + _
    rw [← legalFaceClassTotal_eq,← legalFaceClassTotal_eq]
    exact r1bIntegerSector_split_class hL .x _ s.property.2 t.property.2

private theorem integerOffset_sum_class (hL : 5 ≤ L) (kind : PauliKind) {s : EC L}
    (hs : FillableSector s) :
    (∑ C ∈ liftableRawComponents s, r1bIntegerComponentOffset hL kind C :
      logicalKernel hL).val =
      relaySector kind (∑ C ∈ liftableRawComponents s,
        (r1bIntegerComponentClass hL C + r1bSingletonClass hL kind C)) := by
  change (logicalKernel hL).subtype (∑ C ∈ liftableRawComponents s, _) = _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨hp,hLift⟩ := Finset.mem_filter.mp hC
  change (r1bIntegerComponentOffset hL kind C).val = _
  rw [r1bIntegerComponentOffset_of_part hL kind hs hp hLift]
  rw [r1bSingletonClass,legalFaceClassTotal_eq hL _ (r1bSingletonClass_legal hL kind hs hC)]

/-- The actual native auxiliary section has the residual-plus-component
formula in le:eq:Kfield, in the unshifted primal and shifted dual sectors. -/
theorem nativeIntegerFilling_residual_plus_components (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    (nativeIntegerFilling hL s).val =
      (correctionRepresentative hL (canonicalR1BFullData hL) (nativeIntegerResidualSyndrome hL s)).val +
        (∑ C ∈ liftableRawComponents s.val.1, r1bIntegerComponentClass hL C,
          ∑ C ∈ liftableRawComponents s.val.2, r1bIntegerComponentClass hL C) := by
  let t := nativeIntegerResidualSyndrome hL s
  let D := correctionRepresentative hL (canonicalR1BFullData hL)
  let Rz := liftableRawComponents s.val.1
  let Rx := liftableRawComponents s.val.2
  change (D s).val + ((∑ C ∈ Rz, r1bIntegerComponentOffset hL .z C :
      logicalKernel hL).val + (∑ C ∈ Rx, r1bIntegerComponentOffset hL .x C :
        logicalKernel hL).val) = (D t).val + _
  rw [nativeIntegerD_split_class hL s,integerOffset_sum_class hL .z s.property.1,
    integerOffset_sum_class hL .x s.property.2,Finset.sum_add_distrib,Finset.sum_add_distrib]
  apply Prod.ext
  · change ((D t).val.1 + (∑ C ∈ Rz, r1bSingletonClass hL .z C)) +
        (((∑ C ∈ Rz, r1bIntegerComponentClass hL C) +
          (∑ C ∈ Rz, r1bSingletonClass hL .z C)) + 0) = _
    rw [add_zero]
    conv_lhs =>
      rw [show ∀ a b c : SectorClass L, (a+b)+(c+b) = (a+c)+(b+b) from fun a b c => by ac_rfl]
    rw [ZModModule.add_self,add_zero]
    rfl
  · change ((D t).val.2 + (∑ C ∈ Rx, r1bSingletonClass hL .x C)) +
        (0 + ((∑ C ∈ Rx, r1bIntegerComponentClass hL C) +
          (∑ C ∈ Rx, r1bSingletonClass hL .x C))) = _
    rw [zero_add]
    conv_lhs =>
      rw [show ∀ a b c : SectorClass L, (a+b)+(c+b) = (a+c)+(b+b) from fun a b c => by ac_rfl]
    rw [ZModModule.add_self,add_zero]
    rfl

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIntegerGaugeFormula

-- P1 SOURCE PaperA.NativeProtectionLifetime block
/-
module

public import PaperA.NativeProtectionReadout
public import PaperA.NativeProtectionMismatch
public import PaperA.IsingStaticBallDecayDeepCold

/-! The static Appendix T envelope reaches the original physical channel
and both operational readouts. The remaining decoder conditions concern
the geometry of its auxiliary filling section. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped ENNReal Topology
open Filter PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.Targets PaperA.LogicalFiber

def NativeProtectionGeometry (F : NativeProtectionFamily) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L),
    NativeFillingCompatibility hL (F L hL).filling ∧
      NativeFillingMismatchSupport hL (F L hL).correction (F L hL).filling

theorem native_reference_error_eventually_of_filling_geometry (F : NativeProtectionFamily)
    {w γ : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hGeom : NativeProtectionGeometry F) :
    ∃ A > 0, ∃ a > 0, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L)
      (X : Readout) (t : ℝ), 0 ≤ t →
        nativeReferenceError hL (F L hL) w hγ X t ≤
          min 2 (4*nativeMismatchEnvelope A a L + 48*γ*(L : ℝ)^4*t*nativeProtectionResidual w L) := by
  obtain ⟨A,hA,a,ha,hTail⟩ := native_filling_mismatch_eventually_of_free_limit hw hDecay
  refine ⟨A,hA,a,ha,?_⟩
  filter_upwards [hGeom,hTail] with L hGeomL hTailL
  intro _ hL X t ht
  let f := F L hL
  obtain ⟨hCompat,hSupport⟩ := hGeomL hL
  have hp := native_prescribed_error_le_nativeResidual hL w
    (PaperA.Relay.referenceRelayRates γ hγ) f.lambShift f.lambShift_allowed f.lambShift_selfAdjoint
    f.correction f.basis f.basis_isometry f.basis_code f.filling hCompat t ht
  have hm := hTailL hL f.correction f.filling hSupport
  refine (native_reference_error_le_prescribed hL f w hγ X t).trans (hp.trans (min_le_min le_rfl ?_))
  exact add_le_add_left (mul_le_mul_of_nonneg_left hm (by norm_num)) _

theorem native_referenceLife_liminf_of_filling_geometry (F : NativeProtectionFamily)
    {w γ ε : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hε : 0 < ε)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (hGHS : NonnegativeFieldMagnetizationConcavity)
    (hGeom : NativeProtectionGeometry F) (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤
      liminf (protectionLogRate (fun L => ENNReal.ofReal γ * nativeReferenceLife F w hγ ε X L)) atTop := by
  let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
  obtain ⟨C,hC,c,hc,hPlus⟩ := protectionMatchedPlus_of_free_limit hw hDecay hGHS
  have hComparison := native_protection_residual_eventually_of_locality hw hC.le hDecay
    (protectionBondLocality_of_matched_plus hw hPlus)
  obtain ⟨A,_,a,ha,hError⟩ := native_reference_error_eventually_of_filling_geometry F hw hγ hDecay hGeom
  change ((2*m : ℝ) : EReal) ≤ _
  apply protection_liminf_of_exponential_prefix
  intro δ hδ
  let T (L : ℕ) := Real.exp ((2*m-δ)*(L : ℝ)) / γ
  have hδ₂ : 0 < δ/2 := by positivity
  have hRes := static_protection_envelope_rate w m hC.le hc (δ/2) hδ₂
  have hPoly : Tendsto (fun L : ℕ => (L : ℝ)^4*Real.exp (-(δ/2)*(L : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 : ℝ) (δ/2) hδ₂).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun L : ℕ => (L : ℝ)^((4 : ℕ) : ℝ)*Real.exp (-(δ/2)*(L : ℝ))) atTop (𝓝 0) at h
    simpa only [Real.rpow_natCast] using h
  have hSmall : Tendsto (fun L => 4*nativeMismatchEnvelope A a L +
      48*((L : ℝ)^4*Real.exp (-(δ/2)*(L : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      ((nativeMismatchEnvelope_tendsto (C := A) ha).const_mul 4).add (hPoly.const_mul 48)
  filter_upwards [eventually_ge_atTop (5 : ℕ),hComparison,hRes,hError,
    (tendsto_order.mp hSmall).2 ε hε] with L hL hN hrate hE hεL
  letI : NeZero L := ⟨by omega⟩
  have hT : 0 ≤ T L := (div_pos (Real.exp_pos _) hγ).le
  have hZ : ENNReal.ofReal (T L) ≤ nativeReferenceLife F w hγ ε X L := by
    rw [nativeReferenceLife,dite_eq_left hL]
    apply PaperA.GibbsRegional.lifetime_lower_of_interval_bound _ _ _ hT
    intro t ht
    refine ((hE hL X t ht.1).trans (min_le_right _ _)).trans ?_
    have hcoef : 0 ≤ 48*γ*(L : ℝ)^4 := by positivity
    have hBound : 48*γ*(L : ℝ)^4*t*nativeProtectionResidual w L ≤
        48*γ*(L : ℝ)^4*T L*Real.exp (-(2*m-δ/2)*(L : ℝ)) :=
      (mul_le_mul_of_nonneg_left (hN.trans hrate) (mul_nonneg hcoef ht.1)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hcoef) (Real.exp_nonneg _))
    have hCancel : 48*γ*(L : ℝ)^4*T L*Real.exp (-(2*m-δ/2)*(L : ℝ)) =
        48*((L : ℝ)^4*Real.exp (-(δ/2)*(L : ℝ))) := by
      calc
        _ = 48*((L : ℝ)^4*(Real.exp ((2*m-δ)*(L : ℝ))*Real.exp (-(2*m-δ/2)*(L : ℝ)))) := by
          unfold T
          field_simp
        _ = _ := by
          rw [← Real.exp_add,show (2*m-δ)*(L : ℝ)+ -(2*m-δ/2)*(L : ℝ) = -(δ/2)*(L : ℝ) by ring]
    rw [hCancel] at hBound
    exact (add_le_add_right hBound _).trans hεL.le
  have hm : ENNReal.ofReal γ * ENNReal.ofReal (T L) ≤
      ENNReal.ofReal γ * nativeReferenceLife F w hγ ε X L := by gcongr
  rw [← ENNReal.ofReal_mul hγ.le] at hm
  have hγT : γ*T L = Real.exp ((2*m-δ)*(L : ℝ)) := by unfold T; field_simp
  simpa only [hγT] using hm

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionLifetime

-- P1 SOURCE PaperA.NativeThermalFrameInterface block
/-
module

public import PaperA.NativeOrderedThermalInterface

/-! The physical and decoded thermal-frame errors for a general set of
good incoming syndromes (II.1). -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section

open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.CompletePauliLift PaperA.LowTemperature PaperA.LogicalFiber PaperA.Relay

variable {L : ℕ} [NeZero L]

theorem native_thermal_frame_interface (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (wX wZ : Edge (Fin L) → ℝ) (G : Set (Syndrome (L := L)))
    (good : ∀ s ∈ G, ∀ a,
      sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a = 0)
    {pBad : ℝ} (mass : syndromeEventMass wX wZ (fun s => s ∉ G) ≤ pBad)
    (t : ℝ) (ht : 0 ≤ t) :
    nativeOrderedPhysicalError hL F wX wZ t ≤ min 2 (24 * F.rates.gamma0 * t * (L : ℝ)^4 * pBad) ∧
      nativeOrderedDecodedError hL F wX wZ t ≤ min 2 (24 * F.rates.gamma0 * t * (L : ℝ)^4 * pBad) := by
  let R := canonicalR1BFullData hL
  let K := correctionRepresentative hL R
  let bad (s : Syndrome (L := L)) := s ∉ G
  have support : ∀ s a, ¬ bad s → sectionIncrement hL K s a = 0 :=
    fun s a hs => good s (not_not.mp hs) a
  have activity := native_gaugeActivity_le_one_sided_bad_mass hL wX wZ F.rates K bad support
  have error := warm_original_logical_mass_le_endpoints_and_activity hL wX wZ F.rates R K t ht
  change _ ≤ 2 * syndromeEventMass wX wZ (sectionMismatch hL K K) +
    t * gaugeActivity hL wX wZ F.rates.rate K at error
  have noMismatch : syndromeEventMass wX wZ (sectionMismatch hL K K) = 0 := by
    simp [syndromeEventMass, sectionMismatch]
  rw [noMismatch, mul_zero, zero_add] at error
  have hScale : 0 ≤ 24 * F.rates.gamma0 * t * (L : ℝ)^4 := by
    positivity [F.rates.gamma0_pos]
  have bound : 2 * warmLogicalErrorMass hL wX wZ F.rates.rate R t ≤
      24 * F.rates.gamma0 * t * (L : ℝ)^4 * pBad := by
    calc
      _ ≤ 2 * (t * (12 * F.rates.gamma0 * (L : ℝ)^4 * syndromeEventMass wX wZ bad)) :=
        mul_le_mul_of_nonneg_left (error.trans (mul_le_mul_of_nonneg_left activity ht)) (by norm_num)
      _ = 24 * F.rates.gamma0 * t * (L : ℝ)^4 * syndromeEventMass wX wZ bad := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left mass hScale
  exact ⟨(native_physical_error_le_twice_logical_mass hL wX wZ F.rates
      F.lambShift F.lambShift_allowed F.lambShift_selfAdjoint R F.basis
      F.basis_isometry F.basis_code t ht).trans (min_le_min_left 2 bound),
    (native_prescribed_error_le_min_two_logical_mass hL wX wZ F.rates.rate
      F.rates.rate_nonneg F.lambShift F.lambShift_allowed F.lambShift_selfAdjoint R F.basis
      F.basis_isometry F.basis_code t ht).trans (min_le_min_left 2 bound)⟩

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeThermalFrameInterface

-- P1 SOURCE PaperA.RelayLayerRecurrence block
/-
module

public import PaperA.RelayPrismBoundary

/-! The exact section-to-section boundary recurrence in Appendix U,
including the carried initial matching and its final cancellation. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L n : ℕ} [NeZero L]

def outgoingLayerEdges (x : Fin L) (transverse outgoing : Chain (Word L n)) :
    Chain (Word L (n + 1)) :=
  cons (vertex x) transverse + cons (edge x) outgoing

theorem relay_layer_prism_recurrence (o x : Fin L)
    (done : Chain (Word L (n + 1))) (initial current transverse outgoing : Chain (Word L n))
    (ends : d n (transverse + current) = outgoing) :
    (done + cons (vertex o) initial + cons (vertex x) current) +
        d (n + 1) (cons (edge x) (transverse + current)) =
      done + outgoingLayerEdges x transverse outgoing + cons (vertex o) initial +
        cons (vertex (x + 1)) (transverse + current) := by
  rw [d_edge (n := n),ends,outgoingLayerEdges,map_add]
  calc
    _ = (done + (cons (vertex x) transverse + cons (edge x) outgoing) +
        cons (vertex o) initial + cons (vertex (x + 1)) (transverse + current)) +
          (cons (vertex x) current + cons (vertex x) current) := by
      rw [show cons (vertex (x + 1)) (transverse + current) =
        cons (vertex (x + 1)) transverse + cons (vertex (x + 1)) current from map_add _ _ _]
      ac_rfl
    _ = _ := by simp only [ZModModule.add_self,add_zero]

theorem relay_layer_after_cleanup (o x : Fin L)
    (done cleanup : Chain (Word L (n + 1)))
    (initial current next transverse outgoing : Chain (Word L n))
    (ends : d n (transverse + current) = outgoing)
    (fills : d (n + 1) cleanup = cons (vertex (x + 1)) ((transverse + current) + next)) :
    (done + cons (vertex o) initial + cons (vertex x) current) +
        d (n + 1) (cons (edge x) (transverse + current) + cleanup) =
      done + outgoingLayerEdges x transverse outgoing + cons (vertex o) initial +
        cons (vertex (x + 1)) next := by
  rw [map_add,← add_assoc,relay_layer_prism_recurrence o x done initial current transverse outgoing ends,fills]
  rw [show cons (vertex (x + 1)) ((transverse + current) + next) =
      cons (vertex (x + 1)) (transverse + current) + cons (vertex (x + 1)) next from map_add _ _ _]
  generalize cons (vertex (x + 1)) (transverse + current) = p
  rw [← add_assoc,add_assoc (_ + cons (vertex o) initial) p p,ZModModule.add_self,add_zero]

omit [NeZero L] in
theorem carried_matching_cancels (o : Fin L) (E : Chain (Word L (n + 1))) (initial : Chain (Word L n)) :
    E + cons (vertex o) initial + cons (vertex o) initial = E := by
  rw [add_assoc,ZModModule.add_self,add_zero]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLayerRecurrence

-- P1 SOURCE PaperA.RelayLiftedComponentChain block
/-
module

public import PaperA.RelayIntegerLiftRoot
public import PaperA.RelayFillingCompatibility

/-! Map an occupied component through a chosen lift of its vertices.
The oriented bond step determines its lifted cubical boundary. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding

variable {L P : ℕ} [NeZero L] [NeZero P]

omit [NeZero L] [NeZero P] in
def chartVertexWord (v : Vertex P) : Grid.Word P 4 := four (fun j => vertex (v j))

omit [NeZero L] in
theorem native_single_axis_boundary (j : Axis) (v : Vertex P) :
    d 4 (atom (native {j} v)) = atom (chartVertexWord v) + atom (chartVertexWord (forwardVertex j v)) := by
  unfold native
  rw [d_four,Finset.sum_eq_single j]
  · simp only [endTerms,Finset.mem_singleton,ite_true]
    have old : (Function.update (fun k => if k = j then edge (v k) else vertex (v k)) j
        (vertex (v j))) = fun k => vertex (v k) := by
      funext k
      by_cases h : k = j
      · subst k; simp only [Function.update_self]
      · simp only [Function.update_of_ne h,ite_eq_right h]
    have new : (Function.update (fun k => if k = j then edge (v k) else vertex (v k)) j
        (vertex (v j+1))) = fun k => vertex (forwardVertex j v k) := by
      funext k
      by_cases h : k = j
      · subst k; simp only [Function.update_self,forwardVertex]
      · simp only [Function.update_of_ne h,ite_eq_right h,forwardVertex]
    rw [old,new]
    rfl
  · intro j' _ ne
    simp only [endTerms,Finset.mem_singleton,ite_eq_right ne]
  · exact fun none => (none (Finset.mem_univ _)).elim

omit [NeZero P] in
theorem bondMaskChain_sum (A : Finset (Bond L)) : bondMaskChain A = ∑ e ∈ A, atom (edgeKey e.val) := by
  rw [bondMaskChain,← support_edgeChain (edgeEncoding (edgeBits A)),edgeEncoding_support_map]
  unfold edgeChain
  rw [Finset.sum_map]
  simp only [map_sum,recode_atom,Function.Embedding.coeFn_mk]

def chartBondWord (chart : Vertex L → Vertex P) (e : Bond L) : Grid.Word P 4 :=
  native {(bondAnchor e).1} (chart (bondAnchor e).2)

def componentChartChain (chart : Vertex L → Vertex P) (A : Finset (Bond L)) : Chain (Grid.Word P 4) :=
  ∑ e ∈ A, atom (chartBondWord chart e)

theorem componentChartChain_boundary (hL : 5 ≤ L) (chart : Vertex L → Vertex P) (A : Finset (Bond L))
    (step : ∀ e ∈ A, chart (forwardVertex (bondAnchor e).1 (bondAnchor e).2) =
      forwardVertex (bondAnchor e).1 (chart (bondAnchor e).2)) :
    d 4 (componentChartChain chart A) =
      recode (fun w : Grid.Word L 4 => chartVertexWord (chart (baseOf w))) (d 4 (bondMaskChain A)) := by
  unfold componentChartChain
  rw [bondMaskChain_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [chartBondWord,native_single_axis_boundary,edgeKey_bond_anchor hL,native_single_axis_boundary,
    ← step e he,map_add,recode_atom,recode_atom]
  have root (x : Vertex L) : baseOf (chartVertexWord x) = x := by
    funext j
    simp only [baseOf,chartVertexWord,tiles_four,coord]
  rw [root,root]

omit [NeZero P] in
theorem reduceWord_native (I : Finset Axis) (v : Vertex P) :
    reduceWord (L := L) (native I v) = native I (fun i => reduceCoordinate (v i)) := by
  unfold reduceWord native
  rw [tiles_four]
  apply congrArg four
  funext i
  by_cases h : i ∈ I
  · simp only [ite_eq_left h,reduceTile]
  · simp only [ite_eq_right h,reduceTile]

theorem componentChartChain_projects (hL : 5 ≤ L) (chart : Vertex L → Vertex P) (A : Finset (Bond L))
    (projects : ∀ e ∈ A, ∀ i, reduceCoordinate (chart (bondAnchor e).2 i) = (bondAnchor e).2 i) :
    recode (reduceWord (L := L)) (componentChartChain chart A) = bondMaskChain A := by
  rw [componentChartChain,bondMaskChain_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [recode_atom,chartBondWord,reduceWord_native,edgeKey_bond_anchor hL]
  exact congrArg (fun x => atom (native {(bondAnchor e).1} x)) (funext (projects e he))

theorem componentChartChain_local (chart : Vertex L → Vertex P) (A : Finset (Bond L))
    (B : Axis → Arc P) (room : ∀ j, (B j).width+1 < P)
    (step : ∀ e ∈ A, chart (forwardVertex (bondAnchor e).1 (bondAnchor e).2) =
      forwardVertex (bondAnchor e).1 (chart (bondAnchor e).2))
    (left : ∀ e ∈ A, ∀ j, (B j).contains (chart (bondAnchor e).2 j))
    (right : ∀ e ∈ A, ∀ j, (B j).contains (chart (forwardVertex (bondAnchor e).1 (bondAnchor e).2) j)) :
    componentChartChain chart A ∈ localChains B 1 := by
  apply Submodule.sum_mem
  intro e he
  have deg : degree (chartBondWord chart e) = 1 := by rw [chartBondWord,degree_dirs,dirs_native,Finset.card_singleton]
  rw [← deg]
  apply atom_mem
  apply (insideWord_fin4_iff_tiles _ _).mpr
  intro j
  simp only [chartBondWord,native,tiles_four,Finset.mem_singleton]
  by_cases eq : j = (bondAnchor e).1
  · rw [ite_eq_left eq]
    apply inside_arc_edge_of_ends _ (room j) _ (left e he j)
    have h := right e he j
    rw [step e he,← eq,forwardVertex,Function.update_self] at h
    exact h
  · exact ite_eq_right eq ▸ left e he j

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLiftedComponentChain

-- P1 SOURCE PaperA.RelayPhysicalLayerSections block
/-
module

public import PaperA.RelayNativeMaskLift
public import PaperA.RelayLongitudinalSections
public import PaperA.RelayParallelCutLift
public import PaperA.RelayTransverseCleanup

/-! Relate the cubical incoming section to the finite graph cut used by
the canonical matching, in a frame with the longitudinal axis first. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay.Tube PaperA.Relay.Current PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

def frameVertexWord (f : Equiv.Perm Axis) (v : Vertex L) : Grid.Word L 4 :=
  four (fun i => vertex (v (f i)))

def frameBondWord (f : Equiv.Perm Axis) (e : Bond L) : Grid.Word L 4 :=
  axisWordEquiv f.symm (edgeKey e.val)

theorem edgeKey_bond_anchor (hL : 5 ≤ L) (e : Bond L) :
    edgeKey e.val = native {(bondAnchor e).1} (bondAnchor e).2 := by
  generalize he : bondAnchor e = a
  obtain ⟨i,v⟩ := a
  have inv := bondOfAnchor_bondAnchor hL e
  rw [he] at inv
  have ax : e.val.axis = i := congrArg Prod.fst he
  rw [ax] at inv
  calc
    _ = edgeKey (bondOfAnchor hL i v).val := congrArg (fun b : Bond L => edgeKey b.val) inv.symm
    _ = _ := by simpa only [edgeKey,bondOfAnchor,Finset.mem_singleton] using word_realize hL {i} v

theorem frameBondWord_tiles (hL : 5 ≤ L) (f : Equiv.Perm Axis) (e : Bond L) (i : Axis) :
    tiles (frameBondWord f e) i =
      if f i = (bondAnchor e).1 then edge ((bondAnchor e).2 (f i))
        else vertex ((bondAnchor e).2 (f i)) := by
  rw [frameBondWord, edgeKey_bond_anchor hL]
  simpa only [Equiv.symm_apply_apply,native,tiles_four,Finset.mem_singleton] using
    axisWordEquiv_tiles f.symm (native {(bondAnchor e).1} (bondAnchor e).2) (f i)

theorem frameBondWord_first (hL : 5 ≤ L) (f : Equiv.Perm Axis) (e : Bond L) :
    (frameBondWord f e).1 =
      if f 0 = (bondAnchor e).1 then edge ((bondAnchor e).2 (f 0))
        else vertex ((bondAnchor e).2 (f 0)) := frameBondWord_tiles hL f e 0

theorem frameVertexWord_forward_tail (f : Equiv.Perm Axis) (v : Vertex L) :
    (frameVertexWord f (forwardVertex (f 0) v)).2 = (frameVertexWord f v).2 := by
  have same (i : Axis) (ne : i ≠ 0) : forwardVertex (f 0) v (f i) = v (f i) := by
    simp [forwardVertex, f.injective.ne ne]
  change (vertex (forwardVertex (f 0) v (f 1)),vertex (forwardVertex (f 0) v (f 2)),
    vertex (forwardVertex (f 0) v (f 3)),()) = (vertex (v (f 1)),vertex (v (f 2)),vertex (v (f 3)),())
  rw [same 1 (by decide),same 2 (by decide),same 3 (by decide)]

theorem frameBondWord_long_tail (hL : 5 ≤ L) (f : Equiv.Perm Axis) (e : Bond L)
    (long : (bondAnchor e).1 = f 0) :
    (frameBondWord f e).2 = (frameVertexWord f ((bondAnchor e).2)).2 := by
  have atAxis (i : Axis) (ne : i ≠ 0) :
      tiles (frameBondWord f e) i = vertex ((bondAnchor e).2 (f i)) := by
    rw [frameBondWord_tiles hL, long, ite_eq_right (f.injective.ne ne)]
  have hw : (frameBondWord f e).2 =
      (tiles (frameBondWord f e) 1,tiles (frameBondWord f e) 2,tiles (frameBondWord f e) 3,()) := by
    obtain ⟨a,b,c,q,⟨⟩⟩ := frameBondWord f e
    rfl
  rw [hw,atAxis 1 (by decide),atAxis 2 (by decide),atAxis 3 (by decide)]
  rfl

theorem framedMaskChain_sum (f : Equiv.Perm Axis) (A : Finset (Bond L)) :
    framedMaskChain f A = ∑ e ∈ A, atom (frameBondWord f e) := by
  rw [framedMaskChain,bondMaskChain,← support_edgeChain (edgeEncoding (edgeBits A)),edgeEncoding_support_map]
  unfold edgeChain
  rw [Finset.sum_map]
  simp only [map_sum,recode_atom,frameBondWord,Function.Embedding.coeFn_mk]

omit [NeZero L] in
theorem sectionAt_atom_eq {n : ℕ} (a : Tile L) (w : Grid.Word L (n+1)) :
    sectionAt a (atom w) = if w.1 = a then atom w.2 else 0 := by
  obtain ⟨b,v⟩ := w
  rw [← cons_atom (n := n),sectionAt_cons]

theorem frameVertexWord_diagonal (f : Equiv.Perm Axis) (v : Vertex L) :
    axisWordEquiv f.symm (vertexKey (diagonal v)) = frameVertexWord f v := by
  have raw : vertexKey (diagonal v) = four (fun j => vertex (v j)) := by
    rw [vertexKey,word]
    congr 1
  rw [raw,axisWordEquiv_four,Equiv.symm_symm]
  rfl

theorem framedMaskChain_vertex_boundary (f : Equiv.Perm Axis) (A : Finset (Bond L))
    (V : Finset (Vertex L)) (boundary : (incident (graph L)).mulVecLin (edgeBits A) = edgeBits V) :
    d 4 (framedMaskChain f A) = ∑ v ∈ V, atom (frameVertexWord f v) := by
  rw [framedMaskChain,← axisWordEquiv_d,bondMaskChain,d_edges _ (encoding_legal _),boundary_encoding,boundary]
  simp only [vertexEncoding,map_sum,map_smul,recode_atom]
  simp_rw [frameVertexWord_diagonal f]
  symm
  calc
    _ = ∑ v : Vertex L, if v ∈ V then atom (frameVertexWord f v) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ V <;> simp [edgeBits,hv]

theorem outgoingSection_cutEndpoint_sum (hL : 5 ≤ L) (f : Equiv.Perm Axis)
    (A : Finset (Bond L)) (k : Fin L) :
    outgoingSection (framedMaskChain f A) k =
      ∑ v ∈ cutEndpointSet (f 0) k true A, atom (frameVertexWord f v).2 := by
  rw [outgoingSection,framedMaskChain_sum,map_sum]
  simp_rw [sectionAt_atom_eq (n := 3)]
  have test (e : Bond L) : (frameBondWord f e).1 = edge k ↔ crossesLayer (f 0) k e := by
    rw [frameBondWord_first hL]
    unfold crossesLayer
    by_cases same : (bondAnchor e).1 = f 0
    · simp [same]
    · simp [same, Ne.symm same]
  simp_rw [test]
  rw [← Finset.sum_filter]
  unfold cutEndpointSet
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro e he
    obtain ⟨_,cross⟩ := Finset.mem_filter.mp he
    rw [frameBondWord_long_tail hL f e cross.1]
    simp [cutEndpoint,frameVertexWord_forward_tail]
  · intro e he u hu eq
    exact cutEndpoint_eq_of_same_axis hL (f 0)
      ((Finset.mem_filter.mp he).2.1) ((Finset.mem_filter.mp hu).2.1) true eq

theorem matchingSection_boundary (hL : 5 ≤ L) (f : Equiv.Perm Axis)
    (E K : Finset (Bond L)) (x : Fin L)
    (onLayer : ∀ w ∈ (framedMaskChain f K).support, w.1 = vertex x)
    (boundary : (incident (graph L)).mulVecLin (edgeBits K) =
      edgeBits (cutEndpointSet (f 0) (x-1) true E)) :
    d 3 (sectionAt (vertex x) (framedMaskChain f K)) =
      outgoingSection (framedMaskChain f E) (x-1) := by
  let C := framedMaskChain f K
  let S := sectionAt (vertex x) C
  let V := cutEndpointSet (f 0) (x-1) true E
  have form : C = cons (vertex x) S := supported_on_vertex_section C onLayer
  have b := framedMaskChain_vertex_boundary f K V boundary
  change d 4 C = _ at b
  rw [form,d_vertex] at b
  have eq := congrArg (sectionAt (n := 3) (vertex x)) b
  change sectionAt (vertex x) (cons (vertex x) (d 3 S)) = _ at eq
  rw [sectionAt_cons,ite_eq_left rfl,map_sum] at eq
  rw [outgoingSection_cutEndpoint_sum hL]
  rw [eq]
  apply Finset.sum_congr rfl
  intro v hv
  have longitudinal : v (f 0) = x := by
    have h := cutEndpointSet_layer (f 0) (x-1) true E v hv
    simpa using h
  rw [sectionAt_atom_eq (n := 3)]
  exact ite_eq_left (congrArg vertex longitudinal)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayPhysicalLayerSections

-- P1 SOURCE PaperA.RelaySliceDecomposition block
/-
module

public import PaperA.RelayPrismBoundary

/-! Extract the upper slice and the longitudinal endpoint edges from an
actual closed cubical chain before a collapse move. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L n : ℕ} [NeZero L]

def sectionAt (a : Tile L) : Map (Word L (n + 1)) (Word L n) :=
  Finsupp.lcomapDomain (Prod.mk a) (Prod.mk_right_injective a)

omit [NeZero L] in
theorem sectionAt_apply (a : Tile L) (C : Chain (Word L (n + 1))) (u : Word L n) :
    sectionAt a C u = C (a,u) := rfl

omit [NeZero L] in
theorem sectionAt_cons (a b : Tile L) (P : Chain (Word L n)) :
    sectionAt b (cons a P) = if a = b then P else 0 := by
  ext p
  rw [sectionAt_apply,cons_coefficient]
  split <;> rfl

theorem vertex_section_boundary (x : Fin L) (C : Chain (Word L (n + 1))) :
    sectionAt (vertex x) (d (n + 1) C) =
      d n (sectionAt (vertex x) C) + sectionAt (edge x) C + sectionAt (edge (x - 1)) C := by
  let F : Map (Word L (n + 1)) (Word L n) := (sectionAt (vertex x)).comp (d (n + 1))
  let G : Map (Word L (n + 1)) (Word L n) :=
    (d n).comp (sectionAt (vertex x)) + sectionAt (edge x) + sectionAt (edge (x - 1))
  suffices eq : F = G from LinearMap.congr_fun eq C
  apply Finsupp.lhom_ext
  rintro ⟨t,P⟩ r
  have atom_eq : F (atom (t,P)) = G (atom (t,P)) := by
    change sectionAt (vertex x) (d (n + 1) (atom (t,P))) =
      d n (sectionAt (vertex x) (atom (t,P))) + sectionAt (edge x) (atom (t,P)) +
        sectionAt (edge (x - 1)) (atom (t,P))
    simp only [← cons_atom (n := n)]
    cases t with
    | vertex y =>
      rw [d_vertex]
      by_cases eq : y = x <;> simp [sectionAt_cons (n := n),eq]
    | edge y =>
      rw [d_edge (n := n),map_add,map_add]
      have pred : y + 1 = x ↔ y = x - 1 := eq_sub_iff_add_eq.symm
      simp [sectionAt_cons (n := n),pred]
  rw [show Finsupp.single (t,P) r = r • atom (t,P) by simp [atom]]
  simp only [map_smul,atom_eq]

def removeTopSlice (x : Fin L) (C : Chain (Word L (n + 1))) : Chain (Word L (n + 1)) :=
  C.filter fun w => w.1 ≠ vertex (x + 1) ∧ w.1 ≠ edge x

theorem split_top_slice (x : Fin L) (C : Chain (Word L (n + 1))) :
    C = removeTopSlice x C + (cons (vertex (x + 1)) (sectionAt (vertex (x + 1)) C) +
      cons (edge x) (sectionAt (edge x) C)) := by
  ext w
  obtain ⟨t,u⟩ := w
  simp only [Finsupp.add_apply,removeTopSlice,Finsupp.filter_apply,cons_coefficient (n := n),sectionAt_apply (n := n)]
  by_cases hv : t = vertex (x + 1)
  · subst t
    simp
  · by_cases he : t = edge x
    · subst t
      simp
    · have hvr := Ne.symm hv
      have her := Ne.symm he
      simp [hv,he,hvr,her]

theorem removeTopSlice_disjoint (x : Fin L) (C : Chain (Word L (n + 1)))
    (P Q : Chain (Word L n)) :
    Disjoint (removeTopSlice x C).support
      (cons (vertex (x + 1)) P + cons (edge x) Q).support := by
  apply Finset.disjoint_left.mpr
  rintro ⟨t,u⟩ left right
  have listed : (t,u) ∈ C.support.filter (fun w : Word L (n + 1) =>
    w.1 ≠ vertex (x + 1) ∧ w.1 ≠ edge x) := by
    simpa only [removeTopSlice,Finsupp.support_filter] using left
  have outside := (Finset.mem_filter.mp listed).2
  apply Finsupp.mem_support_iff.mp right
  simp only [Finsupp.add_apply,cons_coefficient (n := n),Ne.symm outside.1,Ne.symm outside.2,ite_false,add_zero]

omit [NeZero L] in
theorem sectionAt_degree_one (a : Tile L) (C : Chain (Word L (n + 1)))
    (hc : ∀ w ∈ C.support, degree w = 1) (x : Fin L) (eq : a = vertex x) :
    ∀ q ∈ (sectionAt a C).support, degree q = 1 := by
  subst a
  intro q hq
  exact hc _ (Finsupp.mem_support_iff.mpr (by
    have nonzero := Finsupp.mem_support_iff.mp hq
    rwa [sectionAt_apply] at nonzero))

theorem top_slice_longitudinal_eq (x : Fin L) (C : Chain (Word L (n + 1)))
    (closed : d (n + 1) C = 0) (noOut : sectionAt (edge (x + 1)) C = 0) :
    sectionAt (edge x) C = d n (sectionAt (vertex (x + 1)) C) := by
  have relation := vertex_section_boundary (x + 1) C
  simp only [closed,map_zero,noOut,add_zero,add_sub_cancel_right] at relation
  have h := congrArg (· + d n (sectionAt (vertex (x + 1)) C)) relation
  simpa only [zero_add,add_right_comm _ (sectionAt (edge x) C),ZModModule.add_self] using h.symm

theorem actual_slice_collapse_estimates (x : Fin L) (C : Chain (Word L (n + 1)))
    (closed : d (n + 1) C = 0) (noOut : sectionAt (edge (x + 1)) C = 0)
    (degreeOne : ∀ w ∈ C.support, degree w = 1) :
    let P := sectionAt (vertex (x + 1)) C
    let R := removeTopSlice x C
    (C + d (n + 1) (cons (edge x) P) = R + cons (vertex x) P) ∧
      (C + d (n + 1) (cons (edge x) P)).support.card ≤ C.support.card ∧
      ∀ Q : Chain (Word L n), Q.support ⊆ P.support →
        (C + d (n + 1) (cons (edge x) Q)).support.card ≤ C.support.card + 2 * Q.support.card ∧
          (C + d (n + 1) (cons (edge x) Q)).support.card ≤ 3 * C.support.card := by
  intro P R
  have eq : C = sliceCollapseStart x R P := by
    have split := split_top_slice x C
    rw [top_slice_longitudinal_eq x C closed noOut] at split
    exact split
  have disj := removeTopSlice_disjoint x C P (d n P)
  have deg : ∀ u ∈ P.support, degree u = 1 := sectionAt_degree_one _ _ degreeOne _ rfl
  refine ⟨?_,?_,?_⟩
  · rw [show C + d (n + 1) (cons (edge x) P) =
      sliceCollapseStart x R P + d (n + 1) (cons (edge x) P) from congrArg (· + _) eq]
    exact slice_collapse_complete x R P
  · exact (congrArg (fun A => (A + d (n + 1) (cons (edge x) P)).support.card) eq).le.trans
      ((slice_collapse_complete_support_nonincreasing x R P disj).trans (congrArg (fun A => A.support.card) eq.symm).le)
  · intro Q sub
    have cap := slice_collapse_prefix_support x R P Q disj sub (fun u hu => deg u (sub hu))
    change (C + d (n + 1) (cons (edge x) Q)).support.card ≤ C.support.card + 2 * Q.support.card ∧
        (C + d (n + 1) (cons (edge x) Q)).support.card ≤ 3 * C.support.card
    exact (congrArg (fun A =>
      (A + d (n + 1) (cons (edge x) Q)).support.card ≤ A.support.card + 2 * Q.support.card ∧
        (A + d (n + 1) (cons (edge x) Q)).support.card ≤ 3 * A.support.card) eq).mpr cap

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelaySliceDecomposition

-- P1 SOURCE PaperA.RelaySlicePlan block
/-
module

public import PaperA.RelaySliceDecomposition

/-! Sweep one transverse coordinate down its lifted arc. The slice count
is the arc width, including arcs that pass through the periodic seam. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L n : ℕ} [NeZero L]

def leadingArc (o : Fin L) (j : ℕ) (fits : j < L) (tail : Fin n → Arc L) :
    Fin (n + 1) → Arc L :=
  Fin.cons ⟨o,j,fits⟩ tail

def slicePrism (x : Fin L) (C : Chain (Word L (n + 1))) : Chain (Word L (n + 1)) :=
  cons (edge x) (sectionAt (vertex (x + 1)) C)

def afterSlice (x : Fin L) (C : Chain (Word L (n + 1))) : Chain (Word L (n + 1)) :=
  C + d (n + 1) (slicePrism x C)

private theorem level_of_anchor (o : Fin L) {j : ℕ} (hj : j < L) : ((o + (j : Fin L)) - o).val = j := by
  rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt hj]

set_option maxHeartbeats 650000 in
theorem collapse_leading_slice (o : Fin L) (j : ℕ) (fits : j + 1 < L) (tail : Fin n → Arc L)
    (C : Chain (Word L (n + 1)))
    (localC : C ∈ localChains (leadingArc o (j + 1) fits tail) 1) (closed : d (n + 1) C = 0) :
    let x := o + (j : Fin L)
    let next := afterSlice x C
    slicePrism x C ∈ localChains (leadingArc o (j + 1) fits tail) 2 ∧
      next ∈ localChains (leadingArc o j (by omega) tail) 1 ∧ d (n + 1) next = 0 ∧
        next.support.card ≤ C.support.card ∧
      ∀ Q : Chain (Word L n), Q.support ⊆ (sectionAt (vertex (x + 1)) C).support →
        (C + d (n + 1) (cons (edge x) Q)).support.card ≤ 3 * C.support.card := by
  intro x next
  let high := x + 1
  have xval : (x - o).val = j := level_of_anchor o (by omega)
  have topval : (high - o).val = j + 1 := by
    change (o + (j : Fin L) + 1 - o).val = j + 1
    rw [add_assoc,← Nat.cast_succ]
    exact level_of_anchor o fits
  have noOut : sectionAt (edge high) C = 0 := by
    ext u
    rw [sectionAt_apply (n := n)]
    change C (edge high,u) = 0
    by_contra active
    have h := (localC (Finsupp.mem_support_iff.mpr active)).1.1
    change (high - o).val + 1 ≤ j + 1 at h
    omega
  let P := sectionAt (vertex high) C
  let R := removeTopSlice x C
  have Pinside : P ∈ localChains tail 1 := by
    intro u hu
    have hit : (vertex high,u) ∈ C.support :=
      Finsupp.mem_support_iff.mpr (by
        have nonzero := Finsupp.mem_support_iff.mp hu
        rwa [sectionAt_apply (n := n)] at nonzero)
    exact ⟨(localC hit).1.2,(localC hit).2⟩
  have faces : slicePrism x C ∈ localChains (leadingArc o (j + 1) fits tail) 2 := by
    apply cons_mem (a := edge x) (q := 1) _ Pinside
    change (x - o).val + 1 ≤ j + 1
    omega
  have Rinside : R ∈ localChains (leadingArc o j (by omega) tail) 1 := by
    rintro ⟨t,u⟩ hu
    change (t,u) ∈ R.support at hu
    have listed : (t,u) ∈ C.support.filter (fun w : Word L (n + 1) =>
        w.1 ≠ vertex high ∧ w.1 ≠ edge x) := by
      simpa only [R,removeTopSlice,Finsupp.support_filter] using hu
    obtain ⟨old,neq⟩ := Finset.mem_filter.mp listed
    have prior := localC old
    refine ⟨⟨?_,prior.1.2⟩,prior.2⟩
    cases t with
    | vertex y =>
      have h := prior.1.1
      change (y - o).val ≤ j + 1 at h
      change (y - o).val ≤ j
      have different : (y - o).val ≠ j + 1 := by
        intro atTop
        apply neq.1
        have e : y - o = high - o := Fin.ext (atTop.trans topval.symm)
        exact congrArg vertex (by simpa only [sub_add_cancel] using congrArg (· + o) e)
      omega
    | edge y =>
      have h := prior.1.1
      change (y - o).val + 1 ≤ j + 1 at h
      change (y - o).val + 1 ≤ j
      have different : (y - o).val ≠ j := by
        intro atTop
        apply neq.2
        have e : y - o = x - o := Fin.ext (atTop.trans xval.symm)
        exact congrArg edge (by simpa only [sub_add_cancel] using congrArg (· + o) e)
      omega
  have shifted : cons (vertex x) P ∈ localChains (leadingArc o j (by omega) tail) 1 := by
    apply cons_mem (a := vertex x) (q := 1) _ Pinside
    change (x - o).val ≤ j
    omega
  obtain ⟨eq,newCard,preCards⟩ := actual_slice_collapse_estimates x C closed noOut (fun _ hw => (localC hw).2)
  have nextInside : next ∈ localChains (leadingArc o j (by omega) tail) 1 := by
    change C + d (n + 1) (cons (edge x) P) ∈ _
    rw [eq]
    exact Submodule.add_mem _ Rinside shifted
  have nextClosed : d (n + 1) next = 0 := by
    have sq : d (n + 1) (d (n + 1) (slicePrism x C)) = 0 :=
      LinearMap.congr_fun (d_squared (L := L) (n + 1)) _
    change d (n + 1) (C + d (n + 1) (slicePrism x C)) = 0
    rw [map_add,closed,sq,add_zero]
  exact ⟨faces,nextInside,nextClosed,newCard,fun Q sub => (preCards Q sub).2⟩

theorem slicePrism_card_le (x : Fin L) (C : Chain (Word L (n + 1))) :
    (slicePrism x C).support.card ≤ C.support.card := by
  apply Finset.card_le_card_of_injOn (fun (w : Word L (n + 1)) => (vertex (x + 1), w.2))
  · intro w hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    have nonzero := Finsupp.mem_support_iff.mp hp
    rw [sectionAt_apply (n := n)] at nonzero
    exact Finsupp.mem_support_iff.mpr nonzero
  · intro a ha b hb eq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
    exact congrArg (Prod.mk (edge x)) (congrArg Prod.snd eq)

omit [NeZero L] in
theorem leadingArc_local_mono (o : Fin L) {j k : ℕ} (hj : j < L) (hk : k < L)
    (tail : Fin n → Arc L) (le : j ≤ k) (s : ℕ) :
    localChains (leadingArc o j hj tail) s ≤ localChains (leadingArc o k hk tail) s := by
  intro C hc
  rintro ⟨t,u⟩ hit
  obtain ⟨⟨hs,ht⟩,hd⟩ := hc hit
  refine ⟨⟨?_,ht⟩,hd⟩
  cases t with
  | vertex y => exact hs.trans le
  | edge y => exact hs.trans le

def collapseAxis (o : Fin L) :
    ℕ → Chain (Word L (n + 1)) → List (Chain (Word L (n + 1))) × Chain (Word L (n + 1))
  | 0,C => ([],C)
  | j + 1,C =>
      let x := o + (j : Fin L)
      let below := collapseAxis o j (afterSlice x C)
      (slicePrism x C :: below.1,below.2)

set_option maxHeartbeats 750000 in
/-- Every complete slice lowers the height by one. The final chain is
flat in that coordinate, and each individual prism word costs at most
the number of edges in the starting cycle. -/
theorem collapseAxis_spec (o : Fin L) (j : ℕ) (fits : j < L) (tail : Fin n → Arc L)
    (C : Chain (Word L (n + 1))) (inside : C ∈ localChains (leadingArc o j fits tail) 1)
    (closed : d (n + 1) C = 0) :
    let plan := collapseAxis o j C
    plan.1.length = j ∧
      plan.2 ∈ localChains (leadingArc o 0 (Nat.pos_of_ne_zero (NeZero.ne L)) tail) 1 ∧
      d (n + 1) plan.2 = 0 ∧ plan.2.support.card ≤ C.support.card ∧
      C + d (n + 1) plan.1.sum = plan.2 ∧
      ∀ F ∈ plan.1, F ∈ localChains (leadingArc o j fits tail) 2 ∧ F.support.card ≤ C.support.card := by
  induction j generalizing C with
  | zero =>
    exact ⟨rfl,inside,closed,le_rfl,by simp [collapseAxis],by simp [collapseAxis]⟩
  | succ j ih =>
    let x := o + (j : Fin L)
    let C' := afterSlice x C
    have hj : j < L := by omega
    obtain ⟨localF,localC',closedC',cardC',_⟩ := collapse_leading_slice o j fits tail C inside closed
    obtain ⟨len,flattened,closedOut,cardOut,equation,all⟩ := ih hj C' localC' closedC'
    change (slicePrism x C :: (collapseAxis o j C').1).length = j + 1 ∧ _
    refine ⟨by rw [List.length_cons,len],flattened,closedOut,cardOut.trans cardC',?_,?_⟩
    · change C + d (n + 1) (slicePrism x C :: (collapseAxis o j C').1).sum = (collapseAxis o j C').2
      rw [List.sum_cons,map_add,← add_assoc]
      exact equation
    · intro F hF
      change F ∈ slicePrism x C :: (collapseAxis o j C').1 at hF
      rcases List.mem_cons.mp hF with rfl | old
      · exact ⟨localF,slicePrism_card_le x C⟩
      · obtain ⟨inBox,card⟩ := all F old
        exact ⟨leadingArc_local_mono o hj fits tail (by omega) _ inBox,card.trans cardC'⟩

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelaySlicePlan

-- P1 SOURCE PaperA.ThermalInitializationDistance block
/-
module

public import PaperA.GibbsRegionalKrausContraction
public import PaperA.PauliDiamondNorm
public import PaperA.NativeWarmSource

/-! The unhalved diamond distance between two thermal-frame encoders with the
same geometry is the ℓ¹ distance of their syndrome weights. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical Kronecker Matrix
open Matrix PaperA.TraceNorm PaperA.DiamondNorm PaperA.PauliBlockChannel
open PaperA.ThermalFrame PaperA.EntanglementWitness PaperA.PauliDiamondNorm

variable {S J : Type*} [Fintype S] [Fintype J] [DecidableEq J]

/-- A scalar multiple of a sandwiching matrix sandwiches with the squared modulus. -/
theorem sandwich_smul_self {I : Type*} [Fintype I] (a : ℂ) (U : Matrix J I ℂ) :
    sandwich (a • U) = (a * star a) • sandwich U := by
  apply LinearMap.ext
  intro Y
  change (a • U) * Y * (a • U)ᴴ = (a * star a) • (U * Y * Uᴴ)
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The thermal encoder is the Gibbs-weighted sum of the frame sandwiches. -/
theorem thermalEncoderKrausMap_eq_weighted {C I : Type*} [Fintype C] [Fintype I] [DecidableEq I]
    (F : FrameGeometry S C I J) (q : GibbsWeights S) :
    thermalEncoderKrausMap F q = ∑ s, ((q.weight s : ℝ) : ℂ) • sandwich (frameOperator F s) := by
  unfold thermalEncoderKrausMap
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [encoderKraus, sandwich_smul_self, mul_comm (q.amplitude s), q.amplitude_sq s]

/-- Upper bound with an arbitrary finite reference, before normalizing the input. -/
theorem traceNorm_amplify_signed_isometries_le {I R : Type*} [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] (W : S → Matrix J I ℂ) (hiso : ∀ s, (W s)ᴴ * W s = 1)
    (b : S → ℝ) (Y : Matrix (I × R) (I × R) ℂ) :
    traceNorm (amplify R (∑ s, (b s : ℂ) • sandwich (W s)) Y) ≤
      (∑ s, |b s|) * traceNorm Y := by
  rw [amplify_sum_apply]
  simp_rw [amplify_smul_apply]
  rw [Finset.sum_mul]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, amplify_sandwich]
  exact mul_le_mul_of_nonneg_left
    (traceNorm_isometry_conj_le _ (reference_isometry (W s) (hiso s)) Y) (abs_nonneg _)

/-- A signed sum of isometric sandwiches has diamond norm at most the
`ℓ¹` norm of its coefficients. -/
theorem diamondNorm_signed_isometries_le {I : Type*} [Fintype I] [DecidableEq I]
    (W : S → Matrix J I ℂ) (hiso : ∀ s, (W s)ᴴ * W s = 1) (b : S → ℝ) :
    diamondNorm (∑ s, (b s : ℂ) • sandwich (W s)) ≤ ∑ s, |b s| :=
  diamondNorm_le _ _ fun _ Y hY =>
    (traceNorm_amplify_signed_isometries_le W hiso b Y).trans
      (mul_le_of_le_one_right (Finset.sum_nonneg fun s _ => abs_nonneg (b s)) hY)

/-- With mutually orthogonal isometric ranges, the maximally entangled input
attains the `ℓ¹` norm of the coefficients. -/
theorem traceNorm_signed_isometries_bellState {m : ℕ} (hm : 0 < m)
    (W : S → Matrix J (Fin m) ℂ) (hiso : ∀ s, (W s)ᴴ * W s = 1)
    (horth : ∀ s t, s ≠ t → (W s)ᴴ * W t = 0) (b : S → ℝ) :
    (∑ s, |b s|) ≤
      traceNorm (amplify (Fin m) (∑ s, (b s : ℂ) • sandwich (W s)) (bellState m)) := by
  let U (s : S) := W s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let P (s : S) := U s * bellState m * (U s)ᴴ
  have hΦstar : (bellState m)ᴴ = bellState m := pureState_selfAdjoint (bellVector m)
  have hΦmul : bellState m * bellState m = bellState m :=
    pureState_idempotent (bellVector m) (bellVector_normalized m hm)
  have hΦtrace : Matrix.trace (bellState m) = 1 :=
    pureState_trace (bellVector m) (bellVector_normalized m hm)
  have hgram (s t : S) :
      (U s)ᴴ * U t = ((W s)ᴴ * W t) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hU (s : S) : (U s)ᴴ * U s = 1 := reference_isometry (W s) (hiso s)
  have hstar (s : S) : (P s)ᴴ = P s := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hΦstar,
      Matrix.mul_assoc]
  have htrace (s : S) : Matrix.trace (P s) = 1 := by
    change Matrix.trace (U s * bellState m * (U s)ᴴ) = 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU s, Matrix.one_mul, hΦtrace]
  have hprod (s t : S) :
      P s * P t = U s * (bellState m * ((U s)ᴴ * U t) * bellState m) * (U t)ᴴ := by
    simp only [P, Matrix.mul_assoc]
  have hdiag (s : S) : P s * P s = P s := by
    rw [hprod, hU, Matrix.mul_one, hΦmul]
  have hoff (s t : S) (h : s ≠ t) : P s * P t = 0 := by
    rw [hprod, hgram, horth s t h]
    simp
  rw [amplify_sum_apply]
  simp_rw [amplify_smul_apply]
  have hout (s : S) : amplify (Fin m) (sandwich (W s)) (bellState m) = P s := by
    rw [amplify_sandwich]
    rfl
  simp_rw [hout]
  apply sum_abs_le_traceNorm_of_orthogonal_projections P b hstar htrace
  intro s t
  by_cases h : s = t
  · subst t
    rw [if_pos rfl]
    exact hdiag s
  · rw [if_neg h]
    exact hoff s t h

/-- Signed sums of isometric sandwiches with orthogonal ranges have diamond
norm exactly equal to the `ℓ¹` norm of their coefficients. -/
theorem diamondNorm_signed_isometries_eq {m : ℕ} (hm : 0 < m)
    (W : S → Matrix J (Fin m) ℂ) (hiso : ∀ s, (W s)ᴴ * W s = 1)
    (horth : ∀ s t, s ≠ t → (W s)ᴴ * W t = 0) (b : S → ℝ) :
    diamondNorm (∑ s, (b s : ℂ) • sandwich (W s)) = ∑ s, |b s| := by
  apply le_antisymm (diamondNorm_signed_isometries_le W hiso b)
  refine (traceNorm_signed_isometries_bellState hm W hiso horth b).trans ?_
  apply le_csSup
  · refine ⟨∑ s, |b s|, ?_⟩
    rintro _ ⟨d, Y, hY, rfl⟩
    exact (traceNorm_amplify_signed_isometries_le W hiso b Y).trans
      (mul_le_of_le_one_right (Finset.sum_nonneg fun s _ => abs_nonneg (b s)) hY)
  · exact ⟨m, bellState m, (bellState_traceNorm m hm).le, rfl⟩

/-- Initialization distance: for the same frame geometry, two thermal-frame
encoders differ in diamond norm by exactly the `ℓ¹` distance of their Gibbs
weights. -/
theorem thermal_initialization_distance {C : Type*} [Fintype C] {m : ℕ} (hm : 0 < m)
    (F : FrameGeometry S C (Fin m) J) (μ π : GibbsWeights S) :
    diamondNorm (thermalEncoderKrausMap F μ - thermalEncoderKrausMap F π) =
      ∑ s, |μ.weight s - π.weight s| := by
  have hdiff : thermalEncoderKrausMap F μ - thermalEncoderKrausMap F π =
      ∑ s, ((μ.weight s - π.weight s : ℝ) : ℂ) • sandwich (frameOperator F s) := by
    rw [thermalEncoderKrausMap_eq_weighted, thermalEncoderKrausMap_eq_weighted,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.ofReal_sub]
    exact (sub_smul (μ.weight s : ℂ) (π.weight s : ℂ)
      (sandwich (frameOperator F s))).symm
  have hiso (s : S) : (frameOperator F s)ᴴ * frameOperator F s = 1 := by
    rw [← frameOperatorAdj_is_adjoint]
    exact frameOperator_isometry F s
  have horth (s t : S) (h : s ≠ t) : (frameOperator F s)ᴴ * frameOperator F t = 0 := by
    rw [← frameOperatorAdj_is_adjoint, frameOperatorAdj_mul_frameOperator, if_neg h]
  rw [hdiff]
  exact diamondNorm_signed_isometries_eq hm (frameOperator F) hiso horth
    (fun s => μ.weight s - π.weight s)

end
end PaperA.GibbsRegional

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Matrix
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeCorrection
open PaperA.NativeSyndromeResolution PaperA.DiamondNorm PaperA.GibbsRegional

/-- The initialization identity for the native Gibbs encoder of Sec. 7.1. -/
theorem native_thermal_initialization_distance {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (wX wZ : Edge (Fin L) → ℝ) (μ : GibbsWeights (Syndrome (L := L))) :
    let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
    diamondNorm (thermalEncoderKrausMap F μ - thermalEncoder hL R wX wZ V) =
      ∑ s, |μ.weight s - syndromeGibbsWeight wX wZ s| := by
  intro F
  have nativeMap : thermalEncoder hL R wX wZ V =
      thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ) := by
    apply LinearMap.ext
    intro X
    rw [thermalEncoderKrausMap_apply]
    exact thermalEncoder_eq_frame hL R wX wZ V hV hCode X
  rw [nativeMap]
  simpa only [syndromeGibbsLaw_weight] using
    thermal_initialization_distance (by decide : 0 < 64) F μ (syndromeGibbsLaw wX wZ)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.ThermalInitializationDistance

-- P1 SOURCE PaperA.ApproximateInitialization block
/-
module

public import PaperA.ThermalInitializationDistance
public import PaperA.NativeProtectionPaperFirstExit
public import PaperA.NativeKMSSectorPinching

/-! Storage starts after the preparation of a syndrome mixture using the
prescribed correction section. The preparation error is paid once. -/

@[expose] public section
namespace PaperA.LowTemperature

noncomputable section

open scoped ENNReal Topology Matrix
open Filter PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalFrameBridge
open PaperA.ThermalDynamics PaperA.NativePauli PaperA.NativeCorrection
open PaperA.NativeSyndromeResolution PaperA.CompletePauliLift PaperA.NativeDavies PaperA.NativeCheckAlgebra
open PaperA.PauliDiamondNorm PaperA.GibbsRegional PaperA.QuantumChannels
open PaperA.DiamondNorm PaperA.DiamondBounds PaperA.TraceNorm
open PaperA.Targets PaperA.AllDecoderConverse PaperA.Ising.Xi PaperA.Ising.StaticWinding

private theorem diamond_contraction {I J K : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (D : Matrix J J ℂ →ₗ[ℂ] Matrix K K ℂ) (hD : IsChannel D)
    (E : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) :
    diamondNorm (D.comp E) ≤ diamondNorm E := by
  apply diamondNorm_le
  intro d Y hY
  rw [amplify_comp, LinearMap.comp_apply]
  exact (traceNorm_amplify_of_isChannel D hD _).trans (test_le_diamondNorm E d Y hY)

private theorem diamond_nonnegative {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (E : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) : 0 ≤ diamondNorm E :=
  (traceNorm_nonneg _).trans (test_le_diamondNorm E 1 0 (by simp))

private theorem fixed_error_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A B : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    {δ : ℝ} (hdistance : diamondNorm (A - B) ≤ δ)
    (D : Matrix J J ℂ →ₗ[ℂ] Matrix I I ℂ) (hD : IsChannel D) :
    diamondNorm (D.comp A - LinearMap.id) ≤
      diamondNorm (D.comp B - LinearMap.id) + δ := by
  have split : D.comp A - LinearMap.id =
      (D.comp B - LinearMap.id) + D.comp (A - B) := by
    rw [LinearMap.comp_sub, add_comm, sub_add_sub_cancel]
  have hdecoder : diamondNorm (D.comp (A - B)) ≤ diamondNorm (A - B) :=
    diamond_contraction (I := I) (J := J) (K := I) D hD (A - B)
  have hperturbation : diamondNorm (D.comp (A - B)) ≤ δ := hdecoder.trans hdistance
  calc
    _ = diamondNorm ((D.comp B - LinearMap.id) + D.comp (A - B)) :=
      congrArg (fun E => diamondNorm E) split
    _ ≤ diamondNorm (D.comp B - LinearMap.id) + diamondNorm (D.comp (A - B)) :=
      diamondNorm_add_le (D.comp B - LinearMap.id) (D.comp (A - B))
    _ ≤ diamondNorm (D.comp B - LinearMap.id) + δ :=
      add_le_add (le_refl (diamondNorm (D.comp B - LinearMap.id))) hperturbation

private theorem optimal_error_le {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hm : 0 < m) (A B : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix I I ℂ)
    {δ : ℝ} (hdistance : diamondNorm (A - B) ≤ δ) :
    optimalDecoderError m A ≤ optimalDecoderError m B + δ := by
  let : Nonempty (Decoder I m) := decoder_nonempty m hm
  have bounded : BddBelow (Set.range fun D : Decoder I m =>
      diamondNorm (D.val.comp A - LinearMap.id)) :=
    ⟨0, by rintro _ ⟨D, rfl⟩; exact diamond_nonnegative _⟩
  apply sub_le_iff_le_add.mp
  exact le_ciInf fun D => sub_le_iff_le_add.mpr
    ((ciInf_le bounded D).trans (fixed_error_le A B hdistance D.val D.property))

variable {L : ℕ} [NeZero L]

def preparedEncoder (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (μ : GibbsWeights (Syndrome (L := L))) :
    Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] NativeOperator L :=
  thermalEncoderKrausMap
    (nativeFrameGeometryOfCodeSpace (canonicalR1BFullData hL) hL F.basis F.basis_isometry
      (code_isometry_mul_adjoint hL F.basis F.basis_isometry F.basis_code)
      (nativeSyndromeProjectors_complete hL)) μ

def preparedEvolution (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (w t : ℝ) (μ : GibbsWeights (Syndrome (L := L))) :
    Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] NativeOperator L :=
  (nativeEvolution hL (fun _ => w) (fun _ => w) F.rates.rate F.lambShift t).comp
    (preparedEncoder hL F μ)

def preparedError (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) (w : ℝ)
    (μ : GibbsWeights (Syndrome (L := L))) (X : Readout) (t : ℝ) : ℝ :=
  match X with
  | .prescribed => diamondNorm ((nativeLowTemperatureRecovery hL F).val.comp
        (preparedEvolution hL F w t μ) - LinearMap.id)
  | .optimal => optimalDecoderError 64 (preparedEvolution hL F w t μ)

def preparationDistance (w : ℝ) (μ : GibbsWeights (Syndrome (L := L))) : ℝ :=
  ∑ s, |μ.weight s - syndromeGibbsWeight (fun _ => w) (fun _ => w) s|

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
/-- The decoder and the storage semigroup together pay at most the initial
syndrome-weight distance. The bound also holds after optimizing the decoder. -/
theorem preparedError_le (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) (w : ℝ)
    (μ : GibbsWeights (Syndrome (L := L))) (X : Readout) (t : ℝ) (ht : 0 ≤ t) :
    preparedError hL F w μ X t ≤
      nativeLowTemperatureError hL F w X t + preparationDistance w μ := by
  let A := preparedEvolution hL F w t μ
  let B := nativeLowTemperatureEncoded hL F w t
  let π := preparationDistance w μ
  let T := nativeEvolution hL (fun _ => w) (fun _ => w) F.rates.rate F.lambShift t
  let E := thermalEncoder hL (canonicalR1BFullData hL) (fun _ => w) (fun _ => w) F.basis
  have hT : IsChannel T :=
    nativeEvolution_isChannel hL _ _ _ F.rates.rate_nonneg _ F.lambShift_selfAdjoint ht
  have hDist : diamondNorm (preparedEncoder hL F μ - E) = π :=
    native_thermal_initialization_distance hL (canonicalR1BFullData hL) F.basis
      F.basis_isometry (code_isometry_mul_adjoint hL F.basis F.basis_isometry F.basis_code)
      (fun _ => w) (fun _ => w) μ
  have hStorage : diamondNorm (A - B) ≤ π := by
    change diamondNorm (T.comp _ - T.comp _) ≤ π
    rw [← LinearMap.comp_sub, ← hDist]
    exact diamond_contraction T hT _
  cases X with
  | prescribed =>
    let D := nativeLowTemperatureRecovery hL F
    exact fixed_error_le A B hStorage D.val D.property
  | optimal => exact optimal_error_le (by decide) A B hStorage

abbrev SyndromePreparationFamily :=
  ∀ (L : ℕ) [NeZero L], GibbsWeights (Syndrome (L := L))

def preparedLife (F : NativeLowTemperatureFamily) (μ : SyndromePreparationFamily)
    (w ε : ℝ) (X : Readout) (L : ℕ) : ℝ≥0∞ :=
  if hL : 5 ≤ L then
    let : NeZero L := ⟨by omega⟩
    lifetime (preparedError hL (F w L hL) w (μ L) X) ε
  else 0

/-- Preparation within a fixed fraction of the tolerance preserves the
ideal initial-interval lifetime at the remaining tolerance. -/
theorem preparedLife_ge (F : NativeLowTemperatureFamily) (μ : SyndromePreparationFamily)
    {w ε θ : ℝ}
    (hμ : ∀ (L : ℕ) [NeZero L], 5 ≤ L → preparationDistance w (μ L) ≤ θ * ε)
    (X : Readout) (L : ℕ) :
    nativeLowTemperatureLife F w ((1 - θ) * ε) X L ≤ preparedLife F μ w ε X L := by
  by_cases hL : 5 ≤ L
  · rw [nativeLowTemperatureLife, preparedLife, dite_eq_left hL, dite_eq_left hL]
    let : NeZero L := ⟨by omega⟩
    change lifetime (nativeLowTemperatureError hL (F w L hL) w X) ((1 - θ) * ε) ≤
      lifetime (preparedError hL (F w L hL) w (μ L) X) ε
    unfold lifetime at ⊢
    refine iSup_le fun T => iSup_le fun hT => iSup_le fun ok => ?_
    apply lifetime_lower_of_interval_bound _ _ T hT
    intro t ht
    have h := (preparedError_le hL (F w L hL) w (μ L) X t ht.1).trans
      (add_le_add (ok t ht) (hμ L hL))
    linarith
  · simp [nativeLowTemperatureLife, preparedLife, hL]

/-- A fixed fraction of preparation error preserves the full cold
exponential lower rate for either terminal readout. -/
theorem native_approximate_initialization_storage (F : NativeLowTemperatureFamily)
    (μ : SyndromePreparationFamily) {w γ ε θ : ℝ} (cold : plusCriticalPenalty < w)
    (hγ : 0 < γ) (hε : admissible ε) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (cap : ∀ (L : ℕ) [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ)
    (hμ : ∀ (L : ℕ) [NeZero L], 5 ≤ L → preparationDistance w (μ L) ≤ θ * ε)
    (X : Readout) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    0 < 2 * ξ⁻¹ ∧
      (↑(2 * ξ⁻¹ : ℝ) : EReal) ≤ liminf
        (protectionLogRate (fun L => ENNReal.ofReal γ * preparedLife F μ w ε X L)) atTop := by
  intro hw decay ξ
  have tolerance : admissible ((1 - θ) * ε) :=
    ⟨mul_pos (sub_pos.mpr hθ₁) hε.1,
      (mul_le_of_le_one_left hε.1.le (by linarith)).trans_lt hε.2⟩
  have hmass := (native_static_winding_rate_ordered hw (paper_ordered_coupling cold).2).2
  have positive : 0 < ξ⁻¹ := by rw [← hmass.2.1]; exact hmass.1
  refine ⟨by positivity, (native_paper_static_rate_protection_capped F cold hγ tolerance cap X).trans ?_⟩
  exact Filter.liminf_le_liminf (Eventually.of_forall fun L => by
    unfold protectionLogRate
    apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr (by positivity))
    have h : ENNReal.ofReal γ * nativeLowTemperatureLife F w ((1 - θ) * ε) X L ≤
        ENNReal.ofReal γ * preparedLife F μ w ε X L :=
      mul_le_mul_of_nonneg_left (preparedLife_ge F μ hμ X L) (by positivity)
    exact ENNReal.log_monotone h)

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.ApproximateInitialization

-- P1 SOURCE PaperA.NativeSyndromePartitionVolume block
/-
module

public import PaperA.NativeSyndromeCount
public import PaperA.ThermalDynamics
public import PaperA.Incidence
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod

/-! The physical syndrome space is spanned by the four-edge plaquette
boundaries. A basis chosen from these generators bounds its partition
function from below by independent binary coordinates. -/

@[expose] public section
namespace PaperA.ThermalDynamics

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.NativePauli
open PaperA.NativeSyndromeCount PaperA.NativeChecks PaperA.Incidence

variable {L : ℕ} [NeZero L]

theorem native_empty_syndrome_density_comparison (wX wZ : Edge (Fin L) → ℝ) :
    let Z := partitionFunction (syndromeEnergy wX wZ)
    syndromeGibbsWeight wX wZ zeroSyndrome = Z⁻¹ ∧
      ∀ s : Syndrome (L := L), (if s = zeroSyndrome then (1 : ℝ) else 0) ≤
        Z * syndromeGibbsWeight wX wZ s := by
  intro Z
  have pos : 0 < Z := syndromePartitionFunction_pos wX wZ
  have zero : syndromeEnergy wX wZ zeroSyndrome = 0 := by
    simp [syndromeEnergy, zeroSyndrome]
  have atZero : syndromeGibbsWeight wX wZ zeroSyndrome = Z⁻¹ := by
    unfold syndromeGibbsWeight gibbsWeight
    rw [zero, neg_zero, Real.exp_zero, one_div]
  refine ⟨atZero, ?_⟩
  intro s
  by_cases hs : s = zeroSyndrome
  · subst s
    rw [ite_eq_left rfl, atZero, mul_inv_cancel₀ pos.ne']
  · rw [ite_eq_right hs]
    exact mul_nonneg pos.le (gibbsWeight_nonneg _ pos s)

private def fillableEdges : Submodule (ZMod 2) (EC L) where
  carrier := {s | FillableSector s}
  zero_mem' := (zeroSyndrome (L := L)).property.1
  add_mem' := by
    rintro a b ⟨c, hc, hbc⟩ ⟨d, hd, hbd⟩
    refine ⟨c + d, ?_, by rw [map_add, hbc, hbd]⟩
    intro p hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
    · exact hc p h
    · exact hd p h
  smul_mem' := by
    rintro r a ⟨c, hc, hbc⟩
    refine ⟨r • c, ?_, by rw [map_smul, hbc]⟩
    exact fun p hp => hc p (Finsupp.support_smul hp)

private def legalSyndromeSpace : Submodule (ZMod 2) (EC L × EC L) :=
  fillableEdges.prod fillableEdges

private def syndromeSpaceEquiv : (legalSyndromeSpace (L := L)) ≃ Syndrome (L := L) where
  toFun s := ⟨s.val, s.property⟩
  invFun s := ⟨s.val, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def boundaryGenerator (k : Bool) (p : PhysicalFace (L := L)) :
    legalSyndromeSpace (L := L) := by
  have empty : fills (0 : EC L) (0 : FC L) := by simp [fills]
  have b : FillableSector (boundaryFace p.val) :=
    ⟨atom p.val, by simpa only [zero_add] using fills_add_face empty p.val p.property⟩
  have z : FillableSector (0 : EC L) := (zeroSyndrome (L := L)).property.1
  cases k
  · exact ⟨(boundaryFace p.val, 0), b, z⟩
  · exact ⟨(0, boundaryFace p.val), z, b⟩

private def boundaryFamily (p : Bool × PhysicalFace (L := L)) : legalSyndromeSpace (L := L) :=
  boundaryGenerator p.1 p.2

omit [NeZero L] in
private theorem boundary_sum (c : FC L) :
    (∑ p ∈ c.support, c p • boundaryFace p) = boundary₂ c := by
  rw [boundary₂, Finsupp.linearCombination_apply, Finsupp.sum]

private theorem boundaryFamily_span :
    ⊤ ≤ Submodule.span (ZMod 2) (Set.range (boundaryFamily (L := L))) := by
  let M := Submodule.span (ZMod 2) (Set.range (boundaryFamily (L := L)))
  intro s _
  change s ∈ M
  have fill : FillableSector s.val.1 ∧ FillableSector s.val.2 := s.property
  obtain ⟨⟨c, hc, bc⟩, ⟨d, hd, bd⟩⟩ := fill
  let term (c : FC L) (hc : ∀ p ∈ c.support, legalFace p)
      (k : Bool) (p : ↥c.support) : legalSyndromeSpace (L := L) :=
    c p.val • boundaryFamily (k, ⟨p.val, hc p.val p.property⟩)
  let pair := (∑ p : ↥c.support, term c hc false p) +
    (∑ p : ↥d.support, term d hd true p)
  have member : pair ∈ M := by
    apply M.add_mem <;> apply Submodule.sum_mem
    · intro p _
      exact M.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
    · intro p _
      exact M.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  have pair_eq : pair = s := by
    apply Subtype.ext
    let f := (LinearMap.fst (ZMod 2) (EC L) (EC L)).comp (legalSyndromeSpace (L := L)).subtype
    let g := (LinearMap.snd (ZMod 2) (EC L) (EC L)).comp (legalSyndromeSpace (L := L)).subtype
    apply Prod.ext
    · change f pair = s.val.1
      simp only [pair, map_add, map_sum, map_smul, term, boundaryFamily, boundaryGenerator, f,
        LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.fst_apply, smul_zero,
        Finset.sum_const_zero, add_zero]
      change (∑ p ∈ c.support.attach, c p.val • boundaryFace p.val) = _
      exact (Finset.sum_attach c.support (fun p => c p • boundaryFace p)).trans
        ((boundary_sum c).trans bc)
    · change g pair = s.val.2
      simp only [pair, map_add, map_sum, map_smul, term, boundaryFamily, boundaryGenerator, g,
        LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.snd_apply, smul_zero,
        Finset.sum_const_zero, zero_add]
      change (∑ p ∈ d.support.attach, d p.val • boundaryFace p.val) = _
      exact (Finset.sum_attach d.support (fun p => d p • boundaryFace p)).trans
        ((boundary_sum d).trans bd)
  exact pair_eq ▸ member

private def defectWeight (s : legalSyndromeSpace (L := L)) : ℕ :=
  s.val.1.support.card + s.val.2.support.card

private theorem defectWeight_add (a b : legalSyndromeSpace (L := L)) :
    defectWeight (a + b) ≤ defectWeight a + defectWeight b := by
  have support (x y : EC L) : (x+y).support.card ≤ x.support.card + y.support.card :=
    (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)
  have first := support a.val.1 b.val.1
  have second := support a.val.2 b.val.2
  change (a.val.1+b.val.1).support.card + (a.val.2+b.val.2).support.card ≤ _
  unfold defectWeight
  omega

private theorem defectWeight_zero : defectWeight (0 : legalSyndromeSpace (L := L)) = 0 := by
  simp [defectWeight]

private theorem defectWeight_sum_le {ι : Type*} (s : Finset ι) (f : ι → legalSyndromeSpace (L := L)) :
    defectWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, defectWeight (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [defectWeight_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (defectWeight_add _ _).trans (Nat.add_le_add_left ih _)

private theorem defectWeight_generator (hL : 5 ≤ L) (g : Bool × PhysicalFace (L := L)) :
    defectWeight (boundaryFamily g) ≤ 4 := by
  rcases g with ⟨k, p⟩
  have card : (boundaryFace p.val).support.card = 4 := by
    rw [← faceBoundary_map_edgeEmbedding hL p.val p.property, Finset.card_map,
      faceBoundary_card (by omega : 3 ≤ L)]
  cases k <;> simp [defectWeight, boundaryFamily, boundaryGenerator, card]

private theorem energy_eq_defectWeight (w : ℝ) (s : legalSyndromeSpace (L := L)) :
    syndromeEnergy (fun _ => w) (fun _ => w) (syndromeSpaceEquiv s) =
      w * (defectWeight s : ℝ) := by
  simp [syndromeEnergy, syndromeSpaceEquiv, defectWeight, mul_add, mul_comm, Nat.cast_add]

set_option maxHeartbeats 1300000 in
/-- The finite partition function is bounded below by the binary
product with the full physical syndrome dimension. -/
theorem native_syndrome_partition_lower (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w) :
    (1 + Real.exp (-4*w)) ^ (6*L^4-6) ≤
      partitionFunction (syndromeEnergy (fun _ : Edge (Fin L) => w) (fun _ => w)) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨basisSet, selected, hspan, independent⟩ :=
    exists_linearIndependent (ZMod 2) (Set.range (boundaryFamily (L := L)))
  let I := ↥basisSet
  let B : Module.Basis I (ZMod 2) (legalSyndromeSpace (L := L)) :=
    Module.Basis.mk independent (by
      rw [Subtype.range_coe_subtype]
      change ⊤ ≤ Submodule.span (ZMod 2) basisSet
      rw [hspan]
      exact boundaryFamily_span)
  let _ : Fintype I := Fintype.ofFinite I
  have hB (i : I) : defectWeight (B i) ≤ 4 := by
    have eval : B i = i.val := Module.Basis.mk_apply _ _ i
    obtain ⟨p, hp⟩ := selected i.property
    rw [eval, ← hp]
    exact defectWeight_generator hL p
  let E : (I → ZMod 2) ≃ Syndrome (L := L) := B.equivFun.symm.toEquiv.trans syndromeSpaceEquiv
  have Icard : Fintype.card I = 6*L^4-6 := by
    have h := Fintype.card_congr E
    rw [Fintype.card_fun, ZMod.card, nativeSyndrome_card hL] at h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) h
  let cost (z : ZMod 2) : ℝ := if z = 0 then 0 else 4*w
  let factor (z : ZMod 2) : ℝ := Real.exp (-cost z)
  have sumFactor : (∑ z, factor z) = 1 + Real.exp (-4*w) := by
    have all : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [all, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp [factor, cost]
  have point (f : I → ZMod 2) :
      (∏ i, factor (f i)) ≤
        Real.exp (-syndromeEnergy (fun _ : Edge (Fin L) => w) (fun _ => w) (E f)) := by
    have energy : syndromeEnergy (fun _ : Edge (Fin L) => w) (fun _ => w) (E f) ≤
        ∑ i, cost (f i) := by
      change syndromeEnergy _ _ (syndromeSpaceEquiv (B.equivFun.symm f)) ≤ _
      rw [energy_eq_defectWeight, Module.Basis.equivFun_symm_apply]
      calc
        _ ≤ w * (↑(∑ i, defectWeight (f i • B i)) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast defectWeight_sum_le Finset.univ _) hw
        _ = ∑ i, w * (defectWeight (f i • B i) : ℝ) := by rw [Nat.cast_sum, Finset.mul_sum]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          by_cases h : f i = 0
          · simp [cost, h, defectWeight_zero]
          · have one := zmod_two_eq_one_of_ne_zero (f i) h
            rw [one, one_smul]
            simp only [cost, one_ne_zero, ite_false]
            have bnd : (defectWeight (B i) : ℝ) ≤ 4 := by exact_mod_cast hB i
            simpa [mul_comm] using mul_le_mul_of_nonneg_left bnd hw
    change (∏ i, Real.exp (-cost (f i))) ≤ _
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
    exact Real.exp_le_exp.mpr (neg_le_neg energy)
  calc
    _ = ∏ _i : I, ∑ z, factor z := by rw [sumFactor, Finset.prod_const, Finset.card_univ, Icard]
    _ = ∑ f : I → ZMod 2, ∏ i, factor (f i) := Fintype.prod_sum (fun _ z => factor z)
    _ ≤ ∑ f : I → ZMod 2, Real.exp (-syndromeEnergy
        (fun _ : Edge (Fin L) => w) (fun _ => w) (E f)) := Finset.sum_le_sum fun f _ => point f
    _ = _ := by
      unfold partitionFunction
      exact Equiv.sum_comp E (fun s =>
        Real.exp (-syndromeEnergy (fun _ : Edge (Fin L) => w) (fun _ => w) s))

theorem native_syndrome_log_partition_volume (w : ℝ) (hw : 0 < w) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (L : ℕ) [NeZero L], 5 ≤ L →
        let Z := partitionFunction (syndromeEnergy (fun _ : Edge (Fin L) => w) (fun _ => w))
        c * (L : ℝ)^4 ≤ Real.log Z ∧ Real.log Z ≤ C * (L : ℝ)^4 := by
  let B := 1 + Real.exp (-4*w)
  have Bgt : 1 < B := by dsimp [B]; linarith [Real.exp_pos (-4*w)]
  have Bpos : 0 < B := zero_lt_one.trans Bgt
  refine ⟨Real.log B, 6 * Real.log 2, Real.log_pos Bgt, by positivity, ?_⟩
  intro L hL0 hL Z
  let wF : Edge (Fin L) → ℝ := fun _ => w
  have upper : Z ≤ (2 : ℝ) ^ (6 * L^4 - 6) := by
    change (∑ s : Syndrome (L := L), Real.exp (-syndromeEnergy wF wF s)) ≤ _
    calc
      _ ≤ ∑ _s : Syndrome (L := L), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro s _
        apply Real.exp_le_one_iff.mpr
        apply neg_nonpos.mpr
        apply add_nonneg <;> exact Finset.sum_nonneg fun _ _ => hw.le
      _ = _ := by simp [nativeSyndrome_card hL]
  have lower : B^(6*L^4-6) ≤ Z := native_syndrome_partition_lower hL w hw.le
  have logLo := Real.log_le_log (pow_pos Bpos _) lower
  have logHi := Real.log_le_log (syndromePartitionFunction_pos wF wF) upper
  rw [Real.log_pow] at logLo logHi
  have d₂ : 2 ≤ L^4 := (by decide : 2 ≤ 2^4).trans (Nat.pow_le_pow_left (by omega) _)
  have dlo : L^4 ≤ 6*L^4-6 := by omega
  have dhi : 6*L^4-6 ≤ 6*L^4 := Nat.sub_le _ _
  have hlo : (L : ℝ)^4 ≤ ↑(6*L^4-6 : ℕ) := by exact_mod_cast dlo
  have hhi : ↑(6*L^4-6 : ℕ) ≤ 6*(L : ℝ)^4 := by exact_mod_cast dhi
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hlo (Real.log_pos Bgt).le).trans logLo
  · refine logHi.trans ?_
    calc
      _ ≤ (6 * (L : ℝ)^4) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hhi (Real.log_nonneg (by norm_num))
      _ = _ := by ring

end
end PaperA.ThermalDynamics
-/
-- P1 END PaperA.NativeSyndromePartitionVolume
