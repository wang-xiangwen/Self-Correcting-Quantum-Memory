module

public import PaperA.AllDecoderConverse
public import PaperA.NativeAllDecoder

/-!
# C.2 · Converse against every final decoder

Paper label: prop:all-decoder.

Checked Lean declarations:
- `PaperA.AllDecoderConverse.replacer_bell_overlap`
- `PaperA.AllDecoderConverse.recovery_error_ge_of_replacer`
- `PaperA.AllDecoderConverse.optimalDecoderError_ge_replacementThreshold`
- `PaperA.AllDecoderConverse.optimalLifetime_le_of_fiber_decay`
- `PaperA.CompletePauliLift.native_decoder_error_ge`
- `PaperA.CompletePauliLift.native_optimalLifetime_le_of_fiberGap`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.AllDecoderConverse block
/-
module

public import PaperA.QuantumChannels
public import PaperA.Targets
import Mathlib.Analysis.Matrix.Order

/-! Appendix C's sharp replacer comparison and the optimal initial-interval
lifetime. The comparison applies to channels with different input and output
dimensions and retains the reference system throughout. -/

@[expose] public section
namespace PaperA.AllDecoderConverse

noncomputable section
open scoped BigOperators Classical ComplexOrder Kronecker Matrix
open Matrix PaperA.DiamondNorm PaperA.DiamondBounds PaperA.EntanglementWitness
open PaperA.QuantumChannels PaperA.TraceNorm

variable {I J R : Type*} [Fintype I] [Fintype J]

/-- Replace the input by a fixed matrix, preserving the input trace as a scalar. -/
def replacer (ρ : Matrix J J ℂ) : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ :=
  (Matrix.traceLinearMap I ℂ ℂ).smulRight ρ

omit [Fintype J] in
@[simp] theorem replacer_apply (ρ : Matrix J J ℂ) (X : Matrix I I ℂ) :
    replacer ρ X = Matrix.trace X • ρ := rfl

omit [Fintype J] in
theorem comp_replacer {K : Type*} (D : Matrix J J ℂ →ₗ[ℂ] Matrix K K ℂ) (ρ : Matrix J J ℂ) :
    D.comp (replacer (I := I) ρ) = replacer (D ρ) := by
  ext X : 1
  simp

omit [Fintype J] in
theorem amplify_replacer (ρ : Matrix J J ℂ) (Y : Matrix (I × R) (I × R) ℂ) :
    amplify R (replacer ρ) Y = ρ ⊗ₖ (∑ i : I, Y.submatrix (Prod.mk i) (Prod.mk i)) := by
  ext i j
  change replacer ρ (referenceBlock Y i.2 j.2) i.1 j.1 = _
  simp [referenceBlock, Matrix.trace, Matrix.diag, Matrix.sum_apply, mul_comm]

/-- A trace-one positive semidefinite output defines a CPTP replacer. -/
theorem replacer_isChannel (ρ : Matrix J J ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1) :
    IsChannel (replacer (I := I) ρ) := by
  constructor
  · intro X
    rw [replacer_apply, Matrix.trace_smul, htρ, smul_eq_mul, mul_one]
  · intro d Y hY
    rw [amplify_replacer]
    exact hρ.kronecker (Matrix.posSemidef_sum _ fun i _ => hY.submatrix (Prod.mk i))

private theorem bellState_entry (m : ℕ) (i j r s : Fin m) :
    bellState m (i, r) (j, s) =
      if i = r ∧ j = s then (m : ℂ)⁻¹ else 0 := by
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hc : ((Real.sqrt (m : ℝ) : ℂ)⁻¹ * (Real.sqrt (m : ℝ) : ℂ)⁻¹) = (m : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt hm']
    simp
  change bellVector m (i, r) * star (bellVector m (j, s)) = _
  by_cases hir : i = r <;> by_cases hjs : j = s <;>
    simp [bellVector, hir, hjs, hc]

/-- The reference marginal of the normalized Bell state is maximally mixed. -/
theorem amplify_replacer_bellState (m : ℕ) (ρ : Matrix (Fin m) (Fin m) ℂ) :
    amplify (Fin m) (replacer ρ) (bellState m) =
      ρ ⊗ₖ ((m : ℂ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  rw [amplify_replacer]
  congr 1
  ext r s
  rw [Matrix.sum_apply]
  change (∑ i : Fin m, bellState m (i, r) (i, s)) = _
  rw [Finset.sum_eq_single r]
  · by_cases h : r = s <;> simp [bellState_entry m, Matrix.smul_apply, smul_eq_mul, h]
  · intro i _ hi
    simp [bellState_entry m, hi]
  · simp

/-- The Bell test overlap for a decoded replacer is exactly Tr(ρ)/m². -/
theorem replacer_bell_overlap (m : ℕ) (ρ : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.trace (bellState m * amplify (Fin m) (replacer ρ) (bellState m)) =
      ((m : ℂ)⁻¹)^2 * Matrix.trace ρ := by
  rw [amplify_replacer_bellState]
  let k := (m : ℂ)⁻¹
  let P := bellState m
  let X := ρ ⊗ₖ (k • (1 : Matrix (Fin m) (Fin m) ℂ))
  have hX (i j r s : Fin m) : X (i, r) (j, s) = ρ i j * (k * if r = s then 1 else 0) := by
    simp [X, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  have hrow (i r : Fin m) : (∑ a : Fin m × Fin m, P (i, r) a * X a (i, r)) =
      if i = r then k ^ 2 * ρ i i else 0 := by
    by_cases h : i = r
    · subst r
      rw [Finset.sum_eq_single (i, i)]
      · simp [P, bellState_entry m, hX, k]
        ring
      · rintro ⟨j, s⟩ _ hne
        by_cases hjs : j = s
        · by_cases hsi : s = i
          · exact (hne (Prod.ext (hjs.trans hsi) hsi)).elim
          · simp [P, bellState_entry m, hX, hsi]
        · simp [P, bellState_entry m, hjs]
      · simp
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun ⟨j, s⟩ _ => by simp [P, bellState_entry m, h]
  change (∑ a : Fin m × Fin m, ∑ b : Fin m × Fin m, P a b * X b a) = _
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  have hdiag (i : Fin m) : (∑ r : Fin m, if i = r then k ^ 2 * ρ i i else 0) = k ^ 2 * ρ i i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  simp_rw [hdiag, ← Finset.mul_sum]
  rfl

theorem replacer_bell_distance_ge (m : ℕ) (hm : 0 < m)
    (ρ : Matrix (Fin m) (Fin m) ℂ) (htρ : Matrix.trace ρ = 1) :
    2 * (1 - (m : ℝ)⁻¹ ^ 2) ≤
      traceNorm (bellState m - amplify (Fin m) (replacer ρ) (bellState m)) := by
  have hv := bellVector_normalized m hm
  have htr := pureState_trace _ hv
  have h := projection_test_lower_bound (bellState m) (amplify (Fin m) (replacer ρ) (bellState m))
    (pureState_selfAdjoint _) (pureState_idempotent _ hv) htr
    ((trace_amplify _ (fun X => by rw [replacer_apply, Matrix.trace_smul, htρ, smul_eq_mul, mul_one]) _).trans htr)
  rw [replacer_bell_overlap m ρ, htρ, mul_one] at h
  have hc : ((m : ℂ)⁻¹)^2 = (((m : ℝ)⁻¹)^2 : ℝ) := by
    rw [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
  simpa only [hc, Complex.ofReal_re] using h

omit [Fintype I] in
private theorem amplify_id (R : Type*) :
    amplify R (LinearMap.id : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) = LinearMap.id := by
  ext Y : 1
  ext i j
  rfl

variable [DecidableEq I]

/-- Appendix C's pointwise error bound for every CPTP final decoder. -/
theorem recovery_error_ge_of_replacer (m : ℕ) (hm : 0 < m)
    (Φ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix I I ℂ) (hΦ : IsChannel Φ)
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1)
    (D : Matrix I I ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) (hD : IsChannel D) :
    2 * (1 - (m : ℝ)⁻¹ ^ 2) - diamondNorm (Φ - replacer ρ) ≤
      diamondNorm (D.comp Φ - LinearMap.id) := by
  let Ψ := bellState m
  let A := amplify (Fin m) (D.comp Φ) Ψ
  let B := amplify (Fin m) (replacer (D ρ)) Ψ
  let X := amplify (Fin m) (Φ - replacer ρ) Ψ
  have hΨ := bellVector_normalized m hm
  have hΨpos : Ψ.PosSemidef := pureState_posSemidef _ hΨ
  have hX : X.IsHermitian := by
    dsimp only [X]
    rw [amplify_sub, LinearMap.sub_apply]
    exact (hΦ.2 m Ψ hΨpos).1.sub ((replacer_isChannel (I := Fin m) ρ hρ htρ).2 m Ψ hΨpos).1
  have hB := replacer_bell_distance_ge m hm (D ρ) ((hD.1 ρ).trans htρ)
  have hdiff : A - B = amplify (Fin m) D X := by
    have hcomp := comp_replacer (I := Fin m) D ρ
    change amplify (Fin m) (D.comp Φ) Ψ - amplify (Fin m) (replacer (D ρ)) Ψ = _
    rw [← hcomp, amplify_comp, amplify_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    simp only [X, amplify_sub, LinearMap.sub_apply, map_sub]
  have hperturb : traceNorm (A - B) ≤ diamondNorm (Φ - replacer ρ) := by
    rw [hdiff]
    exact (traceNorm_map_hermitian_le (amplify (Fin m) D) (hD.2 m) (trace_amplify D hD.1) hX).trans
      (test_le_diamondNorm (Φ - replacer ρ) m Ψ (bellState_traceNorm m hm).le)
  have hA : traceNorm (A - Ψ) ≤ diamondNorm (D.comp Φ - LinearMap.id) := by
    have h := test_le_diamondNorm (D.comp Φ - LinearMap.id) m Ψ (bellState_traceNorm m hm).le
    rw [amplify_sub, LinearMap.sub_apply, amplify_id, LinearMap.id_apply] at h
    exact h
  have hsplit : Ψ - B = (-1 : ℂ) • (A - Ψ) + (A - B) := by rw [neg_one_smul]; abel
  have htriangle : traceNorm (Ψ - B) ≤ traceNorm (A - Ψ) + traceNorm (A - B) := by
    rw [hsplit]
    simpa only [traceNorm_smul, norm_neg, norm_one, one_mul] using
      traceNorm_add_le ((-1 : ℂ) • (A - Ψ)) (A - B)
  exact sub_le_iff_le_add.mpr (hB.trans (htriangle.trans (add_le_add hA hperturb)))

/-- All terminal CPTP maps from the given physical space to the logical space. -/
def Decoder (I : Type*) [Fintype I] (m : ℕ) :=
  {D : Matrix I I ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ // IsChannel D}

omit [DecidableEq I] in
theorem decoder_nonempty (m : ℕ) (hm : 0 < m) : Nonempty (Decoder I m) := by
  let i : Fin m := ⟨0, hm⟩
  let v : Fin m → ℂ := Pi.single i 1
  have hv : Normalized v := by
    unfold Normalized
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro j _ hj
      simp [v, Pi.single_eq_of_ne hj]
    · simp
  exact ⟨⟨replacer (pureState v), replacer_isChannel _ (pureState_posSemidef _ hv) (pureState_trace _ hv)⟩⟩

def optimalDecoderError (m : ℕ)
    (Φ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix I I ℂ) : ℝ :=
  ⨅ D : Decoder I m, diamondNorm (D.val.comp Φ - LinearMap.id)

theorem optimalDecoderError_ge_of_replacer (m : ℕ) (hm : 0 < m)
    (Φ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix I I ℂ) (hΦ : IsChannel Φ)
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1) :
    2 * (1 - (m : ℝ)⁻¹ ^ 2) - diamondNorm (Φ - replacer ρ) ≤ optimalDecoderError m Φ := by
  let _ := decoder_nonempty (I := I) m hm
  unfold optimalDecoderError
  exact le_ciInf fun D => recovery_error_ge_of_replacer m hm Φ hΦ ρ hρ htρ D.val D.property

theorem optimalDecoderError_ge_replacementThreshold
    (Φ : Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] Matrix I I ℂ) (hΦ : IsChannel Φ)
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1) :
    Targets.replacementThreshold - diamondNorm (Φ - replacer ρ) ≤ optimalDecoderError 64 Φ := by
  have h := optimalDecoderError_ge_of_replacer 64 (by decide) Φ hΦ ρ hρ htρ
  convert h using 1
  norm_num [Targets.replacementThreshold]

/-- Once a gap yields the fiber-decay bound of Appendix C, its exact
logarithmic endpoint bounds the lifetime optimized over all final decoders. -/
theorem optimalLifetime_le_of_fiber_decay
    (Φ : ℝ → Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hΦ : ∀ t ≥ 0, IsChannel (Φ t)) (ρ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1)
    (gap ε : ℝ) (hgap : 0 < gap) (_hε : 0 < ε) (hcε : ε < Targets.replacementThreshold)
    (hdecay : ∀ t ≥ 0, diamondNorm (Φ t - replacer ρ) ≤ Real.sqrt 4095 * Real.exp (-gap * t)) :
    Targets.lifetime (fun t => optimalDecoderError 64 (Φ t)) ε ≤
      ENNReal.ofReal (Real.log (Real.sqrt 4095 / (Targets.replacementThreshold - ε)) / gap) := by
  let c := Targets.replacementThreshold - ε
  let A := Real.sqrt 4095
  let deadline := Real.log (A / c) / gap
  have hc : 0 < c := sub_pos.mpr hcε
  have hA : 0 < A := Real.sqrt_pos.2 (by norm_num)
  unfold Targets.lifetime
  refine iSup_le fun T => iSup_le fun hT => iSup_le fun hgood => ENNReal.ofReal_le_ofReal ?_
  by_contra! hT'
  have hlog : Real.log (A / c) < gap * T := by
    simpa only [mul_comm T gap] using (div_lt_iff₀ hgap).mp hT'
  have hexp : A * Real.exp (-gap * T) < c := by
    have he : A / c < Real.exp (gap * T) := by
      rw [← Real.exp_log (div_pos hA hc)]
      exact Real.exp_lt_exp.mpr hlog
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_iff₀ (Real.exp_pos _)).2 ((div_lt_iff₀ hc).1 he |>.trans_eq (mul_comm _ _))
  have hnorm := hdecay T hT
  have hlower := optimalDecoderError_ge_replacementThreshold (Φ T) (hΦ T hT) ρ hρ htρ
  have herror := hgood T ⟨hT, le_rfl⟩
  change A * Real.exp (-gap * T) < Targets.replacementThreshold - ε at hexp
  linarith

end
end PaperA.AllDecoderConverse
-/
-- P1 END PaperA.AllDecoderConverse

-- P1 SOURCE PaperA.DiagonalPauliComparison block
/-
module

public import PaperA.ExactPauliLift
public import PaperA.LogicalFiber
public import PaperA.PauliDiamondNorm
public import PaperA.PauliGibbs

/-! Logical twirling and the syndrome-diagonal Davies comparison. -/

@[expose] public section
namespace PaperA.DiagonalPauliComparison
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix Matrix.Norms.Operator
open Matrix PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.ThermalFrame
open PaperA.SyndromeSectors PaperA.SyndromePreparation PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.PauliBlockChannel PaperA.PauliDiamondNorm PaperA.ExactPauliLift PaperA.DiamondNorm
open PaperA.DaviesComparison PaperA.MeasurePrepare PaperA.SyndromeCoherence PaperA.SyndromeTraceNorm
open PaperA.TraceNorm PaperA.CoherenceTime PaperA.QuantumChannels
open PaperA.PauliGibbs PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

private def choiInput : Matrix (Fin 64 × Fin 64) (Fin 64 × Fin 64) ℂ :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1 else 0

private theorem referenceBlock_choiInput (a b : Fin 64) :
    referenceBlock choiInput a b = Matrix.single a b 1 := by
  ext i j
  simp only [referenceBlock, choiInput, Matrix.of_apply, Matrix.single_apply, eq_comm]

private theorem amplify_choiInput_apply {J : Type*} (F : Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] Matrix J J ℂ)
    (i j : J) (a b : Fin 64) :
    amplify (Fin 64) F choiInput (i, a) (j, b) = F (Matrix.single a b 1) i j := by
  change F (referenceBlock choiInput a b) i j = _
  rw [referenceBlock_choiInput]

private theorem blockChannel_single_apply (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (q : PauliClass L)
    (i j : PhysicalConfig (L := L)) (a b : Fin 64) :
    blockChannel hL V q (Matrix.single a b 1) i j =
      blockEmbedding hL V q i a * star (blockEmbedding hL V q j b) := by
  let U := blockEmbedding hL V q
  change ((U * Matrix.single a b (1 : ℂ)) * Uᴴ) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro c _ hc
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hc, zero_mul]
  · simp

private theorem sum_blockChoi (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    (∑ q : PauliClass L, amplify (Fin 64) (blockChannel hL V q) choiInput) = (64 : ℂ) • 1 := by
  let W : Matrix (PhysicalConfig (L := L) × Fin 64) (PauliClass L) ℂ :=
    Matrix.of fun i q => blockEmbedding hL V q i.1 i.2
  have hGram : Wᴴ * W = (64 : ℂ) • 1 := by
    ext q r
    have htrace : (Wᴴ * W) q r =
        Matrix.trace ((blockEmbedding hL V q)ᴴ * blockEmbedding hL V r) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply,
        Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [htrace, Matrix.smul_apply, smul_eq_mul]
    by_cases h : q = r
    · subst r
      rw [blockEmbedding_isometry hL V hV, Matrix.trace_one, Fintype.card_fin,
        Matrix.one_apply_eq, mul_one]
      norm_num
    · rw [blockEmbedding_trace_orthogonal hL V hV hcode q r h, Matrix.one_apply_ne h, mul_zero]
  let B := (1 / 64 : ℂ) • Wᴴ
  have hleft : B * W = 1 := by
    change ((1 / 64 : ℂ) • Wᴴ) * W = 1
    rw [Matrix.smul_mul, hGram, smul_smul]
    norm_num
  have hdim : Fintype.card (PhysicalConfig (L := L) × Fin 64) = Fintype.card (PauliClass L) := by
    rw [Fintype.card_prod, physicalConfig_card hL, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      pauliClass_card hL, pow_add]
    norm_num
  have hrank : W.rank = Fintype.card (PhysicalConfig (L := L) × Fin 64) := by
    refine le_antisymm (Matrix.rank_le_card_height W) ?_
    rw [hdim, ← Matrix.rank_one (R := ℂ) (n := PauliClass L), ← hleft]
    exact Matrix.rank_mul_le_right B W
  have hsurj := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank
  have hright : W * B = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := hsurj x
    change (W * B) *ᵥ (W *ᵥ y) = (1 : RefOperator L (Fin 64)) *ᵥ (W *ᵥ y)
    rw [← Matrix.mulVec_mulVec (W *ᵥ y) W B, Matrix.mulVec_mulVec y B W, hleft, Matrix.one_mulVec,
      Matrix.one_mulVec]
  have htotal : W * Wᴴ = (64 : ℂ) • 1 := calc
    _ = (64 : ℂ) • (W * B) := by
      change _ = (64 : ℂ) • (W * ((1 / 64 : ℂ) • Wᴴ))
      rw [Matrix.mul_smul, smul_smul]
      norm_num
    _ = _ := by rw [hright]
  rw [← htotal]
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sum_apply, amplify_choiInput_apply, blockChannel_single_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, W, Matrix.of_apply]

private theorem sum_blockChoi_syndrome (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (s : Syndrome (L := L)) :
    (∑ q ∈ Finset.univ.filter (fun q => syndrome hL q = s),
      amplify (Fin 64) (blockChannel hL V q) choiInput) =
        (64 : ℂ) • referenceProjector (Fin 64) hL s := by
  let P := referenceProjector (Fin 64) hL
  let K (q : PauliClass L) := amplify (Fin 64) (blockChannel hL V q) choiInput
  have hselect (q : PauliClass L) : P s * K q = if syndrome hL q = s then K q else 0 := by
    have hsupport : P (syndrome hL q) * K q = K q :=
      (amplify_blockChannel_supported hL V hcode q choiInput).1
    by_cases h : syndrome hL q = s
    · rw [ite_eq_left h]
      exact h ▸ hsupport
    · rw [ite_eq_right h, ← hsupport, ← Matrix.mul_assoc, referenceProjector_mul,
        ite_eq_right (Ne.symm h), Matrix.zero_mul]
  change (∑ q ∈ Finset.univ.filter (fun q => syndrome hL q = s), K q) = (64 : ℂ) • P s
  calc
    _ = ∑ q, P s * K q := by simp only [Finset.sum_filter, hselect]
    _ = _ := by
      rw [← Matrix.mul_sum, show (∑ q, K q) = (64 : ℂ) • 1 from sum_blockChoi hL V hV hcode,
        Matrix.mul_smul, Matrix.mul_one]

/-- Replace the logical input by the specified physical matrix, scaled by its trace. -/
def logicalReplacer (σ : NativeOperator L) : Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] NativeOperator L :=
  (Matrix.traceLinearMap (Fin 64) ℂ ℂ).smulRight σ

/-- Uniform averaging over the complete Pauli fiber gives the normalized
projector of its native syndrome, with the input trace preserved. -/
theorem twirl_blockChannel (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (s : Syndrome (L := L)) :
    (1 / 4096 : ℂ) • ∑ q ∈ Finset.univ.filter (fun q => syndrome hL q = s), blockChannel hL V q =
      logicalReplacer (syndromeState hL s) := by
  let F : Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] NativeOperator L :=
    (1 / 4096 : ℂ) • ∑ q ∈ Finset.univ.filter (fun q => syndrome hL q = s), blockChannel hL V q
  let G := logicalReplacer (syndromeState hL s)
  have hsingle (a b : Fin 64) : F (Matrix.single a b 1) = G (Matrix.single a b 1) := by
    have ht : Matrix.trace (Matrix.single a b (1 : ℂ)) = (1 : Matrix (Fin 64) (Fin 64) ℂ) a b := by
      by_cases h : a = b
      · subst b
        rw [Matrix.trace_single_eq_same, Matrix.one_apply_eq]
      · rw [Matrix.trace_single_eq_of_ne a b (1 : ℂ) h, Matrix.one_apply_ne h]
    ext i j
    have he := congrArg (fun M : RefOperator L (Fin 64) => M (i, a) (j, b))
      (sum_blockChoi_syndrome hL V hV hcode s)
    simp only [Matrix.sum_apply, amplify_choiInput_apply, Matrix.smul_apply, smul_eq_mul,
      referenceProjector, Matrix.kroneckerMap_apply] at he
    simp only [F, G, LinearMap.smul_apply, LinearMap.sum_apply, Matrix.sum_apply, logicalReplacer,
      LinearMap.smulRight_apply, Matrix.traceLinearMap_apply, syndromeState, Matrix.smul_apply, smul_eq_mul]
    rw [he, ht]
    ring
  change F = G
  apply LinearMap.ext
  intro Y
  rw [Matrix.matrix_eq_sum_single Y]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← show Y a b • Matrix.single a b (1 : ℂ) = Matrix.single a b (Y a b) by simp,
    map_smul, map_smul, hsingle]

/-- A syndrome law, lifted uniformly to the Pauli fibers, gives a replacer. -/
theorem sum_fiberUniform_blockChannel (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (a : Syndrome (L := L) → ℝ) :
    (∑ q : PauliClass L, ((a (syndrome hL q) / 4096 : ℝ) : ℂ) • blockChannel hL V q) =
      logicalReplacer (∑ s, (a s : ℂ) • syndromeState hL s) := by
  let F (q : PauliClass L) := ((a (syndrome hL q) / 4096 : ℝ) : ℂ) • blockChannel hL V q
  have hfiber (s : Syndrome (L := L)) :
      (∑ q ∈ Finset.univ.filter (fun q => syndrome hL q = s), F q) =
        (a s : ℂ) • logicalReplacer (syndromeState hL s) := by
    rw [← twirl_blockChannel hL V hV hcode s, Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    change (((a (syndrome hL q) / 4096 : ℝ) : ℂ) • blockChannel hL V q) = _
    rw [(Finset.mem_filter.mp hq).2]
    have hc : ((a s / 4096 : ℝ) : ℂ) = (a s : ℂ) * (1 / 4096 : ℂ) := by
      rw [Complex.ofReal_div]
      norm_num [div_eq_mul_inv]
    rw [hc, smul_smul]
  change (∑ q, F q) = _
  rw [← Finset.sum_fiberwise Finset.univ (syndrome hL) F]
  simp_rw [hfiber]
  apply LinearMap.ext
  intro Y
  simp only [logicalReplacer, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    Matrix.traceLinearMap_apply, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun s _ => by rw [mul_comm (a s : ℂ) (Matrix.trace Y)]

/-- The Pauli transition row minus the distribution uniform inside each
target syndrome fiber with the same syndrome marginal. -/
def centeredPauliRow (hL : 5 ≤ L) (w γ t : ℝ) (x y : PauliClass L) : ℝ :=
  NormedSpace.exp (t • generator hL w γ) x y -
    syndromeKernel hL w γ t (syndrome hL x) (syndrome hL y) / 4096

/-- The row difference is precisely the part removed by logical averaging. -/
theorem centeredPauliRow_eq_sub_logicalAverage (hL : 5 ≤ L) (w γ t : ℝ) (x y : PauliClass L) :
    centeredPauliRow hL w γ t x y = NormedSpace.exp (t • generator hL w γ) x y -
      logicalAverage hL (fun z => NormedSpace.exp (t • generator hL w γ) x z) y := by
  let p (z : PauliClass L) := NormedSpace.exp (t • generator hL w γ) x z
  have hsum : (∑ z : SyndromeFiber hL (syndrome hL y), p z.val) =
      ∑ z ∈ Finset.univ.filter (fun z => syndrome hL z = syndrome hL y), p z :=
    (Finset.sum_subtype (p := fun z => syndrome hL z = syndrome hL y) _ (by simp) p).symm
  have hmarg : (∑ z ∈ Finset.univ.filter (fun z => syndrome hL z = syndrome hL y), p z) =
      syndromeKernel hL w γ t (syndrome hL x) (syndrome hL y) :=
    syndrome_marginal hL w γ t x (syndrome hL y)
  change p y - syndromeKernel hL w γ t (syndrome hL x) (syndrome hL y) / 4096 =
    p y - logicalAverage hL p y
  rw [logicalAverage_eq_fiber_average, hsum, hmarg, div_eq_mul_inv,
    mul_comm ((4096 : ℝ)⁻¹)]

/-- Convert the classical centered density back to the signed Pauli row
used by the physical diagonal error. -/
theorem centeredPauliRow_eq_weight_mul_evolve (hL : 5 ≤ L) (w γ t : ℝ) (x y : PauliClass L) :
    centeredPauliRow hL w γ t x y = pauliGibbsWeight hL w y *
      evolve (generator hL w γ) t (centeredPointMassDensity hL w x) y := by
  rw [centeredPauliRow_eq_sub_logicalAverage, centeredPointMassDensity_evolve, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (pauliGibbsWeight_pos hL w y).ne']

/-- The single-block difference is the signed mixture with the centered row as coefficients. -/
theorem blockChannel_sub_prepared_eq_sum (hL : 5 ≤ L) (w γ t : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (x : PauliClass L) :
    (nativeEvolutionMap hL w γ HLS t).comp (blockChannel hL V x) -
        logicalReplacer (preparedState hL w γ t (syndrome hL x)) =
      ∑ y, (centeredPauliRow hL w γ t x y : ℂ) • blockChannel hL V y := by
  rw [nativeEvolutionMap_comp_blockChannel hL w γ HLS ha hs V hcode t x, preparedState,
    ← sum_fiberUniform_blockChannel hL V hV hcode, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [centeredPauliRow, Complex.ofReal_sub]
  exact (sub_smul _ _ (blockChannel hL V y)).symm

/-- The exact diagonal comparison error within one input Pauli block. -/
theorem diamondNorm_blockChannel_sub_prepared (hL : 5 ≤ L) (w γ t : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (x : PauliClass L) :
    diamondNorm ((nativeEvolutionMap hL w γ HLS t).comp (blockChannel hL V x) -
        logicalReplacer (preparedState hL w γ t (syndrome hL x))) =
      ∑ y, |centeredPauliRow hL w γ t x y| := by
  rw [blockChannel_sub_prepared_eq_sum hL w γ t HLS ha hs V hV hcode x,
    diamondNorm_signed_blockChannel hL V hV hcode]

/-- A physical Pauli embedding covers the entire image of its syndrome projector. -/
theorem blockEmbedding_mul_adjoint (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (q : PauliClass L) :
    blockEmbedding hL V q * (blockEmbedding hL V q)ᴴ = nativeSyndromeProjector hL (syndrome hL q) := by
  let F (x : PauliClass L) : Prop :=
    blockChannel hL V x (1 : Matrix (Fin 64) (Fin 64) ℂ) = nativeSyndromeProjector hL (syndrome hL x)
  have hF : F q := by
    apply pauliClass_induction hL F
    · have hzero : syndrome (L := L) hL 0 = zeroSyndrome := by
        apply Subtype.ext
        change (sectorBoundary hL 0, sectorBoundary hL 0) = (0, 0)
        simp
      change blockChannel hL V 0 (1 : Matrix (Fin 64) (Fin 64) ℂ) =
        nativeSyndromeProjector hL (syndrome hL 0)
      rw [hzero, blockChannel_zero hL V hcode]
      change (V * (1 : Matrix (Fin 64) (Fin 64) ℂ)) * Vᴴ = _
      rw [Matrix.mul_one, code_isometry_mul_adjoint hL V hV hcode]
    · intro a x hx
      unfold F at hx ⊢
      rw [blockChannel_move hL V hcode, LinearMap.comp_apply, hx, syndrome_move]
      change nativeCouplingPauli a * nativeSyndromeProjector hL (syndrome hL x) *
        (nativeCouplingPauli a)ᴴ = _
      rw [nativeCouplingPauli_selfAdjoint, nativeCoupling_conjugates_syndromeProjector]
  let U := blockEmbedding hL V q
  change (U * (1 : Matrix (Fin 64) (Fin 64) ℂ)) * Uᴴ = _ at hF
  rw [Matrix.mul_one] at hF
  exact hF

private theorem traceNorm_le_isometry_conj {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (U : Matrix m n ℂ) (hU : Uᴴ * U = 1) (A : Matrix n n ℂ) :
    traceNorm A ≤ traceNorm (U * A * Uᴴ) := by
  obtain ⟨W, hW, hpair⟩ := exists_contraction_tracePairing A
  let P := U * Uᴴ
  let T := U * W * Uᴴ
  have hPstar : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hPmul : P * P = P := by
    change (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have hPcomp : (1 - P).PosSemidef := by
    have he : (1 - P)ᴴ * (1 - P) = 1 - P := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPstar, hPmul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [← he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hgram : Tᴴ * T = U * (Wᴴ * W) * Uᴴ := by
    simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have hdefect : 1 - Tᴴ * T = (1 - P) + U * (1 - Wᴴ * W) * Uᴴ := by
    rw [hgram]
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  have hT : IsContraction T := by
    unfold IsContraction at hW ⊢
    rw [hdefect]
    exact hPcomp.add (hW.mul_mul_conjTranspose_same U)
  have htrace : tracePairing T (U * A * Uᴴ) = tracePairing W A := by
    unfold tracePairing
    congr 1
    have he : Tᴴ * (U * A * Uᴴ) = U * (Wᴴ * A) * Uᴴ := by
      simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    rw [he, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [← hpair, ← htrace]
  exact tracePairing_le_traceNorm _ _ hT

/-- A uniform centered-row bound controls the physical diagonal error,
without a factor for the number of syndromes. -/
theorem nativeDiagonal_error_le_of_row_bound (hL : 5 ≤ L) (w γ t : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (D : R1BData (L := L)) (C : ℝ)
    (hrow : ∀ s : Syndrome (L := L),
      (∑ y, |centeredPauliRow hL w γ t (correctionRepresentative hL D s).val y|) ≤ C) :
    diamondNorm (nativeDiagonalMap hL w γ HLS t - nativeComparisonMap hL w γ t) ≤ C := by
  let x (s : Syndrome (L := L)) := (correctionRepresentative hL D s).val
  let P := nativeSyndromeProjector hL
  let T := nativeEvolutionMap hL w γ HLS t
  let U (s : Syndrome (L := L)) := blockEmbedding hL V (x s)
  let B (s : Syndrome (L := L)) := sandwich (U s)ᴴ
  let G (s : Syndrome (L := L)) :=
    T.comp (blockChannel hL V (x s)) - logicalReplacer (preparedState hL w γ t (syndrome hL (x s)))
  have hx (s : Syndrome (L := L)) : syndrome hL (x s) = s := (correctionRepresentative hL D s).property
  have hImage (s : Syndrome (L := L)) : U s * (U s)ᴴ = P s := by
    change blockEmbedding hL V (x s) * (blockEmbedding hL V (x s))ᴴ =
      nativeSyndromeProjector hL s
    rw [blockEmbedding_mul_adjoint hL V hV hcode, hx]
  have hsplit :
      nativeDiagonalMap hL w γ HLS t - nativeComparisonMap hL w γ t =
        ∑ s, (G s).comp (B s) := by
    change T.comp (pinchingMap P) - measurePrepare P (preparedState hL w γ t) =
      ∑ s, (G s).comp (B s)
    apply LinearMap.ext
    intro Y
    rw [LinearMap.sub_apply, LinearMap.comp_apply, pinchingMap_apply, map_sum,
      measurePrepare_apply, ← Finset.sum_sub_distrib, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro s _
    have htrace : Matrix.trace (B s Y) = Matrix.trace (P s * Y) := by
      change Matrix.trace ((U s)ᴴ * Y * ((U s)ᴴ)ᴴ) = _
      rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hImage]
    have hblock : (blockChannel hL V (x s)).comp (B s) = sandwich (P s) := by
      change (sandwich (U s)).comp (sandwich (U s)ᴴ) = _
      rw [sandwich_comp, hImage]
    change T (P s * Y * P s) - Matrix.trace (P s * Y) • preparedState hL w γ t s =
      T ((blockChannel hL V (x s)) (B s Y)) -
        Matrix.trace (B s Y) • preparedState hL w γ t (syndrome hL (x s))
    have hev : (blockChannel hL V (x s)) (B s Y) = P s * Y * P s := by
      change ((blockChannel hL V (x s)).comp (B s)) Y = _
      rw [hblock]
      change P s * Y * (P s)ᴴ = _
      rw [show (P s)ᴴ = P s from nativeSyndromeProjector_selfAdjoint hL s]
    rw [hx, htrace, hev]
  have hC : 0 ≤ C :=
    (Finset.sum_nonneg fun y _ => abs_nonneg (centeredPauliRow hL w γ t (x zeroSyndrome) y)).trans
      (hrow zeroSyndrome)
  apply diamondNorm_le
  intro d Y hY
  let Q := referenceProjector (Fin d) hL
  have hcompress (s : Syndrome (L := L)) :
      traceNorm (amplify (Fin d) (B s) Y) ≤ traceNorm (Q s * Y * Q s) := by
    let W := U s ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
    let Z := amplify (Fin d) (B s) Y
    have hIso : Wᴴ * W = 1 := reference_isometry _ (blockEmbedding_isometry hL V hV (x s))
    have hWImage : W * Wᴴ = Q s := by
      simp only [W, Q, P, referenceProjector, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, hImage, Matrix.one_mul]
    have hZ : Z = sandwich Wᴴ Y := by
      change amplify (Fin d) (sandwich (U s)ᴴ) Y = _
      rw [amplify_sandwich]
      simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    have hZ' : Z = Wᴴ * Y * W := by
      rw [hZ]
      change Wᴴ * Y * (Wᴴ)ᴴ = _
      rw [Matrix.conjTranspose_conjTranspose]
    have hback : W * Z * Wᴴ = Q s * Y * Q s := calc
      _ = (W * Wᴴ) * Y * (W * Wᴴ) := by
        rw [hZ']
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWImage]
    rw [← hback]
    exact traceNorm_le_isometry_conj W hIso Z
  have hsum : (∑ s, traceNorm (Q s * Y * Q s)) ≤ traceNorm Y := by
    simpa only [addSyndromes_zero] using referenceSyndromeBlockTraceNorm_le hL zeroSyndrome Y
  rw [hsplit, amplify_sum_apply]
  calc
    _ ≤ ∑ s, traceNorm (amplify (Fin d) ((G s).comp (B s)) Y) := traceNorm_sum_le _ _
    _ ≤ ∑ s, C * traceNorm (Q s * Y * Q s) := by
      apply Finset.sum_le_sum
      intro s _
      rw [amplify_comp, LinearMap.comp_apply,
        show G s = ∑ y, (centeredPauliRow hL w γ t (x s) y : ℂ) • blockChannel hL V y from
          blockChannel_sub_prepared_eq_sum hL w γ t HLS ha hs V hV hcode (x s)]
      exact (traceNorm_amplify_signed_blockChannel_le hL V hV _ _).trans
        ((mul_le_mul_of_nonneg_right (hrow s) (traceNorm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hcompress s) hC))
    _ ≤ C := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right hC (hsum.trans hY)

/-- G.12's physical and recovery conclusions at any time satisfying
the coherence deadline and the Pauli row tolerance. -/
theorem native_deadline_of_pauli_row_bound (hL : 5 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (D : R1BData (L := L))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℝ) (ht : coherenceTime L w γ (δ / 2) ≤ t)
    (hrow : ∀ s : Syndrome (L := L),
      (∑ y, |centeredPauliRow hL w γ t (correctionRepresentative hL D s).val y|) ≤ δ / 2) :
    diamondNorm (nativeEvolutionMap hL w γ HLS t - nativeComparisonMap hL w γ t) ≤ δ ∧
      ∀ (m : ℕ), 0 < m → ∀ (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] NativeOperator L), IsChannel E →
        ∀ (F : NativeOperator L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ), IsChannel F →
          2 * (1 - (m : ℝ)⁻¹) - δ ≤
            diamondNorm (F.comp ((nativeEvolutionMap hL w γ HLS t).comp E) - LinearMap.id) := by
  have hη : 0 < δ / 2 := by positivity
  have hlog : 0 < Real.log (1 / (δ / 2)) := Real.log_pos ((lt_div_iff₀ hη).mpr (by linarith))
  have hq := (PaperA.PairChainSurvival.qw_bounds w γ hγ).1
  have htime : 0 < coherenceTime L w γ (δ / 2) := by
    unfold coherenceTime
    positivity
  have ht0 : 0 ≤ t := (htime.trans_le ht).le
  exact native_deadline_of_diagonal_bound hL w γ hw hγ HLS ha hs δ hδ0 hδ1 t ht
    (preparedState hL w γ t) (preparedState_posSemidef hL w γ t hγ.le ht0)
    (preparedState_trace hL w γ t)
    (nativeDiagonal_error_le_of_row_bound hL w γ t HLS ha hs V hV hcode D (δ / 2) hrow)

end
end PaperA.DiagonalPauliComparison
-/
-- P1 END PaperA.DiagonalPauliComparison

-- P1 SOURCE PaperA.NativeWarmSource block
/-
module

public import PaperA.CompletePauliLift
public import PaperA.NativeCorrection

/-! The fixed physical correction supplies the origin of each Pauli fiber.
The thermal encoder is the Gibbs mixture of precisely those block channels. -/

@[expose] public section
namespace PaperA.CompletePauliLift

noncomputable section
open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeDavies PaperA.PauliQuotient PaperA.PauliBlockChannel
open PaperA.NativeCSSChains PaperA.NativePauliProducts PaperA.NativeCorrection PaperA.NativeCheckAlgebra
open PaperA.NativeSyndromeResolution PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

private theorem recode_faceKey_coeff (hL : 5 ≤ L) (c : FC L)
    (hc : ∀ p ∈ c.support, legalFace p) (p : PhysicalFace (L := L)) :
    recode faceKey c (faceKey p.val) = c p.val := by
  change Finsupp.mapDomain faceKey c (faceKey p.val) = _
  rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single p.val, Finsupp.single_eq_same]
  · intro q hq hn
    exact Finsupp.single_eq_of_ne' (fun he => hn
      (faceKey_injective hL (hc q (Finsupp.mem_support_iff.mpr hq)) p.property he))
  · simp

private def correctionTwoChain (hL : 5 ≤ L) (c : FC L) (hc : ∀ p ∈ c.support, legalFace p) :
    TwoChain L :=
  ⟨recode faceKey c, recode_faces_grade hL c hc⟩

private def primalCorrectionChain (hL : 5 ≤ L) (R : R1BData (L := L)) (s : Syndrome (L := L)) :
    TwoChain L :=
  correctionTwoChain hL (R.primalCorrection s) (R.primal_fills s).1

private def dualCorrectionChain (hL : 5 ≤ L) (R : R1BData (L := L)) (s : Syndrome (L := L)) :
    TwoChain L :=
  correctionTwoChain hL (R.dualCorrection s) (R.dual_fills s).1

/-- The phase-free class of (D_s), in the native primal/shifted-dual quotient. -/
def correctionOrigin (hL : 5 ≤ L) (R : R1BData (L := L)) (s : Syndrome (L := L)) : PauliClass L :=
  (correctionRepresentative hL R s).val

theorem syndrome_correctionOrigin (hL : 5 ≤ L) (R : R1BData (L := L)) (s : Syndrome (L := L)) :
    syndrome hL (correctionOrigin hL R s) = s :=
  (correctionRepresentative hL R s).property

private theorem ordered_chain_product {M : Type*} [Monoid M]
    (U : PhysicalFace (L := L) → M) (hcomm : ∀ p q, Commute (U p) (U q))
    (S : Finset (Face (Fin L))) (hS : ∀ p ∈ S, legalFace p) :
    (S.toList.map (fun p => if h : legalFace p then U ⟨p, h⟩ else 1)).prod =
      ((Finset.univ.filter (fun p : PhysicalFace (L := L) => p.val ∈ S)).toList.map U).prod := by
  let F (A : Finset (Face (Fin L))) := Finset.univ.filter (fun p : PhysicalFace (L := L) => p.val ∈ A)
  let T (p : Face (Fin L)) := if h : legalFace p then U ⟨p, h⟩ else 1
  change (S.toList.map T).prod = ((F S).toList.map U).prod
  induction S using Finset.induction_on with
  | empty => simp [F]
  | @insert a S ha ih =>
    have hlegal := hS a (Finset.mem_insert_self _ _)
    let b : PhysicalFace (L := L) := ⟨a, hlegal⟩
    have hb : b ∉ F S := fun h => ha (Finset.mem_filter.mp h).2
    have he : F (insert a S) = insert b (F S) := by
      ext p
      simp [F, b, Subtype.ext_iff]
    have hT : ∀ p ∈ insert a S, ∀ q ∈ insert a S, Commute (T p) (T q) := by
      intro p hp q hq
      simpa only [T, dite_eq_left (hS p hp), dite_eq_left (hS q hq)] using
        hcomm ⟨p, hS p hp⟩ ⟨q, hS q hq⟩
    rw [finsetListProduct_insert T a S ha hT, he,
      finsetListProduct_insert U b (F S) hb (fun p _ q _ => hcomm p q),
      ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))]
    simp [T, b, hlegal]

private theorem zWord_correctionTwoChain (hL : 5 ≤ L) (c : FC L) (hc : ∀ p ∈ c.support, legalFace p) :
    zWord (correctionTwoChain hL c hc) = pauliZChain c := by
  unfold pauliZChain
  rw [ordered_chain_product pauliZ pauliZ_commute c.support hc]
  change zProduct (binarySupport (fun p => recode faceKey c (faceKey p.val))) =
    zProduct (Finset.univ.filter (fun p : PhysicalFace (L := L) => p.val ∈ c.support))
  congr 1
  ext p
  simp [binarySupport, recode_faceKey_coeff hL c hc, Finsupp.mem_support_iff]

private theorem xWord_correctionTwoChain (hL : 5 ≤ L) (c : FC L) (hc : ∀ p ∈ c.support, legalFace p) :
    xWord hL (correctionTwoChain hL c hc) = pauliXChain (physicalDualCorrection hL c) := by
  let d := physicalDualCorrection hL c
  have hd : ∀ p ∈ d.support, legalFace p := by
    intro p hp
    have he : p ∈ c.support.image (dualFace hL) := Finsupp.mapDomain_support hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    exact (dualFace_spec hL (hc q hq)).1
  change xWord hL (correctionTwoChain hL c hc) = pauliXChain d
  unfold pauliXChain
  rw [ordered_chain_product pauliX pauliX_commute d.support hd]
  change xProduct (binarySupport (fun p => recode faceKey c (dualFaceWord hL p))) =
    xProduct (Finset.univ.filter (fun p : PhysicalFace (L := L) => p.val ∈ d.support))
  congr 1
  ext p
  let q := (dualToPhysicalFace hL).symm p
  have hp : dualFace hL q.val = p.val :=
    congrArg Subtype.val ((dualToPhysicalFace hL).apply_symm_apply p)
  have hx : d p.val = c q.val := by
    rw [← hp]
    exact Finsupp.mapDomain_apply_of_injective (dualFace_injective hL) c q.val
  change (p ∈ binarySupport (fun p => recode faceKey c (dualFaceWord hL p))) ↔ _
  simp [binarySupport, dualFaceWord, recode_faceKey_coeff hL c hc, Finsupp.mem_support_iff, hx, q]

theorem correction_blockChannel (hL : 5 ≤ L) (R : R1BData (L := L))
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : nativeSyndromeProjector hL zeroSyndrome * V = V) (s : Syndrome (L := L)) :
    blockChannel hL V (correctionOrigin hL R s) = sandwich (r1bNativeCorrection R hL s * V) := by
  change blockChannel hL V
    (sectorClass (primalCorrectionChain hL R s), sectorClass (dualCorrectionChain hL R s)) =
    sandwich (r1bNativeCorrection R hL s * V)
  rw [blockChannel_of_representatives hL V hV]
  unfold r1bNativeCorrection nativeCorrectionPauli wordPauli
  rw [primalCorrectionChain, dualCorrectionChain, xWord_correctionTwoChain, zWord_correctionTwoChain]
  rfl

/-- The native thermal encoding as a linear map on the original six-qubit
logical input. -/
def thermalEncoder (hL : 5 ≤ L) (R : R1BData (L := L)) (wX wZ : Edge (Fin L) → ℝ)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) :
    Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] NativeOperator L :=
  ∑ s, (syndromeGibbsWeight wX wZ s : ℂ) • blockChannel hL V (correctionOrigin hL R s)

theorem thermalEncoder_eq_frame (hL : 5 ≤ L) (R : R1BData (L := L)) (wX wZ : Edge (Fin L) → ℝ)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (X : Matrix (Fin 64) (Fin 64) ℂ) :
    thermalEncoder hL R wX wZ V X = thermalEncode
      (nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL))
      (syndromeGibbsLaw wX wZ) X := by
  have hPV : nativeSyndromeProjector hL zeroSyndrome * V = V := by
    rw [← hCode, Matrix.mul_assoc, hV, Matrix.mul_one]
  unfold thermalEncoder thermalEncode
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, syndromeGibbsLaw_weight]
  apply Finset.sum_congr rfl
  intro s _
  rw [correction_blockChannel hL R V hPV]
  simp [sandwich, frameOperator, frameOperatorAdj_is_adjoint, nativeFrameGeometryOfCodeSpace,
    nativeFrameGeometryOfRange]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeWarmSource

-- P1 SOURCE PaperA.QuantumChannels block
/-
module

public import PaperA.EntanglementWitness

/-! Finite-dimensional quantum channels and trace-norm contraction on
Hermitian inputs. -/

@[expose] public section
namespace PaperA.QuantumChannels
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix
open Matrix PaperA.DiamondNorm PaperA.EntanglementWitness PaperA.TraceNorm

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
  [DecidableEq I] [DecidableEq J]

/-- Trace preservation and positivity with every finite reference. -/
def IsChannel (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) : Prop :=
  (∀ X, Matrix.trace (F X) = Matrix.trace X) ∧
    ∀ (d : ℕ) (Y : Matrix (I × Fin d) (I × Fin d) ℂ),
      Y.PosSemidef → (amplify (Fin d) F Y).PosSemidef

omit [DecidableEq I] [DecidableEq J] in
theorem trace_amplify (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (hF : ∀ X, Matrix.trace (F X) = Matrix.trace X) (Y : Matrix (I × R) (I × R) ℂ) :
    Matrix.trace (amplify R F Y) = Matrix.trace Y := by
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_comm (f := fun i r => Y (i, r) (i, r))]
  apply Finset.sum_congr rfl
  intro r _
  exact hF (referenceBlock Y r r)

omit [DecidableEq I] [DecidableEq J] in
theorem IsChannel.posSemidef {F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ}
    (hF : IsChannel F) {X : Matrix I I ℂ} (hX : X.PosSemidef) : (F X).PosSemidef := by
  have hX' : (X ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
    convert hX.submatrix (Prod.fst : I × Fin 1 → I) using 1
    ext i j
    have h : i.2 = j.2 := Subsingleton.elim _ _
    change X i.1 j.1 * (1 : Matrix (Fin 1) (Fin 1) ℂ) i.2 j.2 = X i.1 j.1
    rw [← h, Matrix.one_apply_eq, mul_one]
  have h := hF.2 1 _ hX'
  rw [amplify_kronecker] at h
  convert h.submatrix (fun j => (j, (0 : Fin 1))) using 1
  ext i j
  simp

variable {A : Matrix I I ℂ}

theorem eigenvector_normalized (hA : A.IsHermitian) (k : I) :
    Normalized (fun i => (hA.eigenvectorUnitary : Matrix I I ℂ) i k) := by
  let U : Matrix I I ℂ := hA.eigenvectorUnitary
  have h : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have he := congrArg (fun M : Matrix I I ℂ => M k k) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, U] at he
  unfold Normalized
  exact_mod_cast he

/-- The spectral expansion indexed by the columns of the diagonalizing unitary. -/
theorem hermitian_sum_pure (hA : A.IsHermitian) :
    A = ∑ k, (hA.eigenvalues k : ℂ) •
      pureState (fun i => (hA.eigenvectorUnitary : Matrix I I ℂ) i k) := by
  let U : Matrix I I ℂ := hA.eigenvectorUnitary
  calc
    A = U * Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem
    _ = _ := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
        Matrix.sum_apply, Matrix.smul_apply, pureState, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, U]
      exact Finset.sum_congr rfl fun k _ => by ring

theorem traceNorm_hermitian (hA : A.IsHermitian) : traceNorm A = ∑ k, |hA.eigenvalues k| := by
  let U : Matrix I I ℂ := hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ))
  let sign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
  let S := Matrix.diagonal (fun k => (sign (hA.eigenvalues k) : ℂ))
  let V := U * S * Uᴴ
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hD : A = U * D * Uᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem
  have hS : Sᴴ = S := by simp [S, Matrix.diagonal_conjTranspose]
  have hSS : S * S = 1 := by
    rw [show (1 : Matrix I I ℂ) = Matrix.diagonal (fun _ => 1) from Matrix.diagonal_one.symm]
    simp only [S, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases h : 0 ≤ hA.eigenvalues k <;> simp [sign, h]
  have hV : Vᴴ = V := by simp [V, hS, mul_assoc]
  have hVV (T : Matrix I I ℂ) : V * (U * T * Uᴴ) = U * (S * T) * Uᴴ := by
    calc
      _ = U * S * (Uᴴ * U) * T * Uᴴ := by simp only [V, mul_assoc]
      _ = _ := by simp [hU, mul_assoc]
  apply le_antisymm
  · conv_lhs => rw [hermitian_sum_pure hA]
    refine (traceNorm_sum_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun k _ => by
      rw [traceNorm_smul, traceNorm_pureState _ (eigenvector_normalized hA k), mul_one,
        Complex.norm_real, Real.norm_eq_abs]
  · have hc : IsContraction V := by
      rw [IsContraction, hV, show V * V = _ from hVV S, hSS, Matrix.mul_one, hU', sub_self]
      exact Matrix.PosSemidef.zero
    have hp := tracePairing_le_traceNorm V A hc
    unfold tracePairing at hp
    rw [hV, hD, hVV, Matrix.trace_mul_comm (U * (S * D)) Uᴴ, ← mul_assoc, hU, Matrix.one_mul] at hp
    rw [← hD] at hp
    simpa only [S, D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re,
      show ∀ x : ℝ, sign x * x = |x| from fun x => by
        by_cases hx : 0 ≤ x <;> simp [sign, hx, abs_of_nonneg, abs_of_neg, lt_of_not_ge]] using hp

theorem traceNorm_posSemidef (hA : A.PosSemidef) : traceNorm A = (Matrix.trace A).re := by
  rw [traceNorm_hermitian hA.1, hA.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_congr rfl fun k _ => abs_of_nonneg (hA.eigenvalues_nonneg k)

/-- Positive trace-preserving maps contract the trace norm on Hermitian inputs. -/
theorem traceNorm_map_hermitian_le (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (hpos : ∀ X, X.PosSemidef → (F X).PosSemidef)
    (htrace : ∀ X, Matrix.trace (F X) = Matrix.trace X) (hA : A.IsHermitian) :
    traceNorm (F A) ≤ traceNorm A := by
  conv_lhs => rw [hermitian_sum_pure hA]
  rw [map_sum, traceNorm_hermitian hA]
  refine (traceNorm_sum_le _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun k _ => by
    have hv := eigenvector_normalized hA k
    rw [map_smul, traceNorm_smul, traceNorm_posSemidef (hpos _ (pureState_posSemidef _ hv)),
      htrace, pureState_trace _ hv, Complex.one_re, mul_one, Complex.norm_real, Real.norm_eq_abs]

end
end PaperA.QuantumChannels
-/
-- P1 END PaperA.QuantumChannels

-- P1 SOURCE PaperA.Targets block
/-
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real

/-! Targets for the P1 manuscript. These definitions are propositions to prove.
The physical and Ising objects below are parameters. Instantiating them with the
paper's constructions is a separate obligation. The two full Gibbs replacement
targets are grouped under CompanionP4. No field asserts a paper result.

This package does not prove the `Prop`-valued targets below. Each numbered
result is checked through the declarations listed in `claims.tsv`, which state
the estimate directly for the native constructions. Other modules use only the
auxiliary definitions of this file, such as `lifetime`, `frameLife`,
`replacementThreshold`, `Experiment` and `Readout`. -/

@[expose] public section

namespace PaperA.Targets

open Filter
open scoped ENNReal Topology

noncomputable section

inductive Sector | X | Z
inductive Readout | prescribed | optimal

abbrev Profile := (L : ℕ) → Sector → Fin (4 * L ^ 4) → ℝ
abbrev Label (L : ℕ) := Fin (12 * L ^ 4)
abbrev Rates := (L : ℕ) → Label L → ℝ → ℝ

def sectorProfile (x z : ℕ → ℝ) : Profile
  | L, .X, _ => x L
  | L, .Z, _ => z L

def homogeneous (w : ℝ) : Profile := fun _ _ _ => w
def heatBath (γ : ℝ) : Rates := fun _ _ ω => γ / (1 + Real.exp (-ω))
def replacementThreshold : ℝ := 2 * (1 - 1 / 4096)
def admissible (ε : ℝ) : Prop := 0 < ε ∧ ε < replacementThreshold

/-- For one family of storage experiments. Maps range over all terminal CPTP
choices with physical dimension 2^(6 L^4) and logical dimension m.
All error fields denote unhalved diamond distances including reference systems. -/
structure Experiment where
  Encoding : ℕ → ℕ → Type
  Recovery : ℕ → ℕ → Type
  EBChannel : ℕ → Type
  frame : (L : ℕ) → Encoding L 64
  decoder : (L : ℕ) → Recovery L 64
  error : (L m : ℕ) → Encoding L m → Recovery L m → ℝ → ℝ
  frameDrift : ℕ → ℝ → ℝ
  frameGibbsDistance : ℕ → ℝ → ℝ
  gibbsDistance : ℕ → ℝ → ℝ
  ebDistance : (L : ℕ) → ℝ → EBChannel L → ℝ

/-- Extended nonnegative time retains an infinite supremum. -/
def lifetime (error : ℝ → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 ≤ T) (_ : ∀ t ∈ Set.Icc 0 T, error t ≤ ε), ENNReal.ofReal T

def optimalError (e : Experiment) (L m : ℕ) (E : e.Encoding L m) (t : ℝ) : ℝ :=
  ⨅ D : e.Recovery L m, e.error L m E D t

def frameLife (e : Experiment) (L : ℕ) (ε : ℝ) : Readout → ℝ≥0∞
  | .prescribed => lifetime (e.error L 64 (e.frame L) (e.decoder L)) ε
  | .optimal => lifetime (optimalError e L 64 (e.frame L)) ε

/-- Each candidate encoding is held fixed throughout [0,T]. -/
def bestLife (e : Experiment) (L k : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ E : e.Encoding L (2 ^ k), lifetime (optimalError e L (2 ^ k) E) ε

/-- To instantiate: periodic face code, fixed R1-B frame, frequency-aggregated
Davies generator, all allowed Hermitian stabilizer-algebra Lamb shifts, and
the infinite-volume zero-field nearest-neighbor ferromagnetic Ising model on ℤ⁴. -/
structure Model where
  isingCriticalCoupling : ℝ
  axialCorrelationLength : ℝ → ℝ
  realized : Profile → (L : ℕ) → Label L → ℝ → Prop
  Shift : ℕ → Type
  native : Profile → Rates → ((L : ℕ) → Shift L) → Experiment

def critical (M : Model) := -Real.log (Real.tanh M.isingCriticalCoupling)
def exactRate (M : Model) (w : ℝ) :=
  2 / M.axialCorrelationLength (Real.artanh (Real.exp (-w)))

def cappedKMS (M : Model) (p : Profile) (r : Rates) (cap : ℝ) : Prop :=
  0 < cap ∧ ∀ L ≥ 5, ∀ a ω, M.realized p L a ω →
    0 ≤ r L a ω ∧ r L a ω ≤ cap ∧ r L a (-ω) = Real.exp (-ω) * r L a ω

def floorBound (M : Model) (p : Profile) (r : Rates) (g : ℝ) : Prop :=
  0 < g ∧ ∀ L ≥ 5, ∀ a ω, M.realized p L a ω → g ≤ r L a ω

abbrev nn := ENNReal.ofReal

/-- sec00_main_results, core:thm:threshold, all three branches. -/
def threshold (M : Model) : Prop :=
  ∀ (w ε cap g : ℝ) (r : Rates) (h : (L : ℕ) → M.Shift L),
  0 < w → admissible ε → cappedKMS M (homogeneous w) r cap →
  floorBound M (homogeneous w) r g →
  let T := fun L => frameLife (M.native (homogeneous w) r h) L ε
  (critical M < w → ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
    nn (Real.exp (a * L)) ≤ nn cap * T L .prescribed ∧
    nn cap * T L .prescribed ≤ nn cap * T L .optimal ∧
    nn cap * T L .optimal ≤ nn (Real.exp (b * L))) ∧
  (w < critical M → ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
    nn (ε / (24 * (L : ℝ) ^ 4)) ≤ nn cap * T L .optimal ∧
    nn cap * T L .optimal ≤ nn (C * (L : ℝ) ^ p)) ∧
  (w = critical M → ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
    nn (ε / (C * cap * (L : ℝ) ^ 2 * Real.log L ^ 5)) ≤ T L .prescribed ∧
    T L .prescribed ≤ T L .optimal ∧
    T L .optimal ≤ nn (Real.exp (C * Real.sqrt (L * Real.log L)) / g)) ∧
  (w = critical M → ∀ X : Readout,
    Tendsto (fun L : ℕ => Real.log ((T L X).toReal) / L) atTop (𝓝 0))

/-- sec03_memory, thm:ising-memory. Constants are chosen before the entire
profile and bath, with individually finite coefficients and only a rate cap. -/
def coldCertificate (M : Model) : Prop :=
  ∀ w₀ > critical M, ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ L₀ : ℕ,
  ∀ (p : Profile) (r : Rates) (cap : ℝ) (h : (L : ℕ) → M.Shift L),
  (∀ L ≥ 5, ∀ s i, w₀ ≤ p L s i) → cappedKMS M p r cap →
  ∀ L ≥ L₀, ∀ t ≥ (0 : ℝ), let e := M.native p r h
  e.error L 64 (e.frame L) (e.decoder L) t ≤ min 2 (C * cap * t * L ^ 8 * Real.exp (-c * L))

/-- P1 Theorem III.2 (le:thm:exact-exponent), combined with Theorem J.1.
Finiteness is explicit before the conversion from extended time to real time. -/
def exactExponent (M : Model) : Prop :=
  ∀ w > critical M, ∀ (cap g ε : ℝ) (r : Rates), admissible ε →
  cappedKMS M (homogeneous w) r cap → floorBound M (homogeneous w) r g →
  ∀ (h : (L : ℕ) → M.Shift L) (X : Readout),
  let T := fun L => frameLife (M.native (homogeneous w) r h) L ε X
  (∀ᶠ L : ℕ in atTop, 0 < T L ∧ T L < ⊤) ∧
  Tendsto (fun L : ℕ => Real.log (cap * (T L).toReal) / L) atTop (𝓝 (exactRate M w))

/-- Two consequences after the size limit, in the order stated in the paper. -/
def coldRateShape (M : Model) : Prop :=
  (∀ w > critical M, 0 < exactRate M w ∧ exactRate M w < 2 * w) ∧
  Tendsto (fun w => Real.log (exactRate M w) / Real.log (w - critical M))
    (𝓝[>] (critical M)) (𝓝 (1 / 2 : ℝ))

/-- sec00_main_results, ae:cor:best. -/
def bestEncodingThreshold (M : Model) (hotPower : ℝ → ℝ) : Prop :=
  ∀ w > (0 : ℝ), ∀ γ > (0 : ℝ), ∀ (h : (L : ℕ) → M.Shift L) (k : ℕ),
  1 ≤ k → k ≤ 6 → ∀ ε > (0 : ℝ), ε < 2 * (1 - 1 / (2 : ℝ) ^ k) →
  let T := fun L => nn γ * bestLife (M.native (homogeneous w) (heatBath γ) h) L k ε
  (critical M < w → ∃ c > (0 : ℝ), ∀ᶠ L : ℕ in atTop, nn (Real.exp (c * L)) ≤ T L) ∧
  (w < critical M → ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop, T L ≤ nn (C * (L : ℝ) ^ hotPower w)) ∧
  (w = critical M → ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop, T L ≤ nn (Real.exp (C * Real.sqrt (L * Real.log L))))

inductive Destination | gibbs | eb

/-- The common deadline is independent of the input dimension and maps. -/
def afterDeadline (e : Experiment) (dest : Destination) (L : ℕ) (scale : ℝ) : Prop :=
  ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ scale * (1 + Real.log (1 / δ)),
  (match dest with
   | .gibbs => e.gibbsDistance L t ≤ δ
   | .eb => ∃ channel : e.EBChannel L, e.ebDistance L t channel ≤ δ) ∧
  ∀ m ≥ 2, ∀ (E : e.Encoding L m) (D : e.Recovery L m),
    (match dest with
     | .gibbs => 2 * (1 - 1 / (m : ℝ) ^ 2)
     | .eb => 2 * (1 - 1 / (m : ℝ))) - δ ≤ e.error L m E D t

/-- ae:thm:arbitrary-encoding and ae:cor:best use the same exponent p(w).
For the former, log(2/δ) can be replaced by log(1/δ) after rescaling C. -/
def heatBathEncodingClaims (M : Model) : Prop :=
  ∃ hotPower : ℝ → ℝ, bestEncodingThreshold M hotPower ∧
  ∀ w ∈ Set.Ioo (0 : ℝ) (critical M), ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop,
  ∀ γ > (0 : ℝ), ∀ h : (L : ℕ) → M.Shift L,
  afterDeadline (M.native (homogeneous w) (heatBath γ) h) .eb L
    (C / γ * (L : ℝ) ^ hotPower w)

def sectorDeadline (M : Model) (x z ratio : ℝ) (dest : Destination)
    (scale : ℕ → ℝ) : Prop :=
  let p := sectorProfile (fun _ => x) (fun _ => z)
  ∀ᶠ L : ℕ in atTop,
  ∀ (r : Rates) (h : (L : ℕ) → M.Shift L) (g : ℝ),
  cappedKMS M p r (ratio * g) → floorBound M p r g →
  afterDeadline (M.native p r h) dest L (scale L / g)

/-- P1 Theorem VI.5 (kms:thm:sector), for one hot or critical sector. -/
def sectorwiseLoss (M : Model) : Prop :=
  ∀ x > (0 : ℝ), ∀ z > (0 : ℝ), ∀ ratio ≥ (1 : ℝ),
  ((x < critical M ∨ z < critical M) → ∃ C > (0 : ℝ), ∃ a > (0 : ℝ),
    sectorDeadline M x z ratio .eb (fun L => C * (L : ℝ) ^ a)) ∧
  ((x = critical M ∨ z = critical M) → ∃ C > (0 : ℝ),
    sectorDeadline M x z ratio .eb (fun L => C * Real.exp (C * Real.sqrt (L * Real.log L))))

namespace CompanionP4

/-- Four-dimensional branch of P4 Theorem II.1 (fh:thm:replacement). -/
def strictHotEquilibration (M : Model) : Prop :=
  ∀ x ∈ Set.Ioo (0 : ℝ) (critical M), ∀ z ∈ Set.Ioo (0 : ℝ) (critical M),
  ∀ ratio ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∃ a > (0 : ℝ),
  sectorDeadline M x z ratio .gibbs (fun L => C * (L : ℝ) ^ a)

/-- P4 Theorem II.2 (qcg:thm:physical). The scale depends on the sequences
and the cap/floor ratio, uniformly over admissible rates and shifts. -/
def criticalEquilibration (M : Model) : Prop :=
  ∀ (x z : ℕ → ℝ), (∀ L ≥ 5, 0 < x L ∧ 0 < z L) →
  Tendsto x atTop (𝓝 (critical M)) → Tendsto z atTop (𝓝 (critical M)) →
  ∀ ratio ≥ (1 : ℝ), ∃ b : ℕ → ℝ, (∀ L, 1 ≤ b L) ∧
  Tendsto (fun L : ℕ => Real.log (b L) / L) atTop (𝓝 0) ∧
  ∀ᶠ L : ℕ in atTop,
  ∀ (r : Rates) (h : (L : ℕ) → M.Shift L) (g : ℝ),
  cappedKMS M (sectorProfile x z) r (ratio * g) → floorBound M (sectorProfile x z) r g →
  afterDeadline (M.native (sectorProfile x z) r h) .gibbs L (b L / g)

end CompanionP4

/-- app_critical_tubes: the arm event is in the embedded box of radius
floor(L/16) under the unconstrained even-graph law. Translation gives any root. -/
structure EvenGraph where
  armToSide : ℕ → ℝ → Fin 8 → ℝ
  torusAxialTwoPoint : ℕ → ℝ → ℕ → ℝ

def foldedCurrent (G : EvenGraph) : Prop :=
  ∀ L ≥ 5, ∀ K ≥ (0 : ℝ), ∀ side,
  G.armToSide L K side ≤ G.torusAxialTwoPoint L K (2 * (L / 16))

/-- crit:prop:protection. Applies also above the critical penalty. -/
def faceProtection (M : Model) : Prop :=
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ w ≥ critical M, ∀ (cap : ℝ) (r : Rates)
    (h : (L : ℕ) → M.Shift L), cappedKMS M (homogeneous w) r cap →
    ∀ L ≥ L₀, ∀ t ≥ (0 : ℝ), let e := M.native (homogeneous w) r h
    let u := min 2 (C * cap * t * L ^ 2 * Real.log L ^ 5)
    e.frameDrift L t ≤ u ∧ e.error L 64 (e.frame L) (e.decoder L) t ≤ u

/-- The two predicates refer to the generator and strength assumptions of
univ:generator/strength and univ:quasi-strength/tail, respectively. The model
must implement these predicates independently of the storage estimates. -/
structure GibbsDynamics where
  Family : Type
  experiment : Profile → Family → Experiment
  finiteCore : Profile → Family → ℕ → ℝ → Prop
  exponentialTail : Profile → Family → ℕ → ℝ → ℝ → ℝ → Prop

def driftEnvelope (e : Experiment) (C c J : ℝ) (L : ℕ) : Prop :=
  ∀ t ≥ (0 : ℝ), let u := min 2 (C * J * t * L ^ 8 * Real.exp (-c * L))
  e.frameDrift L t ≤ u ∧ e.error L 64 (e.frame L) (e.decoder L) t ≤ u

/-- sec_gibbs_stationary. The finite-core decay rate only depends on w₀. -/
def gibbsProtection (M : Model) (G : GibbsDynamics) : Prop :=
  (∀ w₀ > critical M, ∃ c > (0 : ℝ), ∀ r : ℕ, 1 ≤ r →
   ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ (p : Profile) (f : G.Family) (J : ℝ),
   (∀ L ≥ 5, ∀ s i, w₀ ≤ p L s i) → G.finiteCore p f r J →
   ∀ L ≥ L₀, driftEnvelope (G.experiment p f) C c J L) ∧
  (∀ w₀ > critical M, ∀ r : ℕ, 1 ≤ r → ∀ A > (0 : ℝ), ∀ α > (0 : ℝ),
   ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ (p : Profile) (f : G.Family) (J : ℝ),
   (∀ L ≥ 5, ∀ s i, w₀ ≤ p L s i) → G.exponentialTail p f r A α J →
   ∀ L ≥ L₀, driftEnvelope (G.experiment p f) C c J L)

/-- Finite-volume quantities computed from the physical code and the exact
syndrome/logical-label quotient (the fiber gap is its optimal Poincaré gap). -/
structure FiniteData (M : Model) where
  Syndrome : ℕ → Type
  badMass : (p : Profile) → (L : ℕ) → Set (Syndrome L) → ℝ
  trivialFrom : (L : ℕ) → Syndrome L → Label L → Prop
  fiberGap : Profile → Rates → ℕ → ℝ

/-- prop:thermal-interface. badMass takes the good set and returns the
stationary mass of its complement. No condition is placed on the destination. -/
def thermalInterface (M : Model) (F : FiniteData M) : Prop :=
  ∀ (p : Profile) (r : Rates) (cap : ℝ) (h : (L : ℕ) → M.Shift L),
  (∀ L ≥ 5, ∀ s i, 0 ≤ p L s i) → cappedKMS M p r cap →
  ∀ L ≥ 5, ∀ (good : Set (F.Syndrome L)) (b : ℝ),
  (∀ s ∈ good, ∀ a, F.trivialFrom L s a) → F.badMass p L good ≤ b → b ≤ 1 →
  ∀ t ≥ (0 : ℝ), let e := M.native p r h
  let u := min 2 (24 * cap * t * L ^ 4 * b)
  e.frameDrift L t ≤ u ∧ e.error L 64 (e.frame L) (e.decoder L) t ≤ u

/-- thm:upper-scale and the explicit upper time used in cor:two-sided. -/
def membraneConverse (M : Model) (F : FiniteData M) : Prop :=
  ∀ w > (0 : ℝ), ∀ (cap g : ℝ) (r : Rates) (h : (L : ℕ) → M.Shift L),
  let p := homogeneous w
  cappedKMS M p r cap → floorBound M p r g →
  ∀ (L : ℕ), 5 ≤ L →
  let gapLower := (2 * g / (L : ℝ) ^ 2) * Real.exp (-2 * w * (L + 1))
  let e := M.native p r h
  gapLower ≤ F.fiberGap p r L ∧
  (∀ t ≥ (0 : ℝ), e.frameGibbsDistance L t ≤ min 2 (Real.sqrt 4095 * Real.exp (-gapLower * t))) ∧
  ∀ ε, admissible ε → frameLife e L ε .optimal ≤
    nn (Real.log (Real.sqrt 4095 / (replacementThreshold - ε)) / gapLower)

/-- sharp:cor:inhomogeneous. The comparison scale can be any uniform
positive lower bound on r(ω)(1+exp(-ω)), including the infimum in the paper. -/
def hotProfiles (M : Model) : Prop :=
  ∀ w ∈ Set.Ioo (0 : ℝ) (critical M), ∃ power > (0 : ℝ), ∀ ε, admissible ε →
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ (p : Profile) (r : Rates) (h : (L : ℕ) → M.Shift L)
    (cap a₀ : ℝ), (∀ L ≥ 5, ∀ s i, p L s i ∈ Set.Icc 0 w) → cappedKMS M p r cap →
  0 < a₀ → (∀ L ≥ 5, ∀ a ω, M.realized p L a ω → a₀ ≤ r L a ω * (1 + Real.exp (-ω))) →
  ∀ L ≥ L₀, let T := frameLife (M.native p r h) L ε .optimal
  nn (ε / (24 * cap * (L : ℝ) ^ 4)) ≤ T ∧ T ≤ nn (C / a₀ * (L : ℝ) ^ power)

/-- ae:cor:fiber-gap. This gap acts only on the nontrivial logical fibers. -/
def hotFiber (M : Model) (F : FiniteData M) : Prop :=
  ∀ w ∈ Set.Ioo (0 : ℝ) (critical M), ∃ A > (0 : ℝ), ∃ power ≥ (0 : ℝ), ∃ L₀ : ℕ,
  ∀ γ > (0 : ℝ), ∀ (h : (L : ℕ) → M.Shift L), ∀ L ≥ L₀,
  let gapLower := γ / (2 * A) * (L : ℝ) ^ (-power)
  gapLower ≤ F.fiberGap (homogeneous w) (heatBath γ) L ∧ ∀ ε, admissible ε →
  frameLife (M.native (homogeneous w) (heatBath γ) h) L ε .optimal ≤
    nn (Real.log (Real.sqrt 4095 / (replacementThreshold - ε)) / gapLower)

end
end PaperA.Targets
-/
-- P1 END PaperA.Targets
