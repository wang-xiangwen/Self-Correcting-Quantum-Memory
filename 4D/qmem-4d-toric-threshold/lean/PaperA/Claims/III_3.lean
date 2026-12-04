module

public import PaperA.NativeBestEncodingThreshold

/-!
# III.3 · Threshold for the best encoding of up to six qubits

Paper label: ae:cor:best.

Checked Lean declarations:
- `PaperA.NativeBestEncoding.native_paper_best_encoding_threshold`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.LogicalSubcodeChannel block
/-
module

public import PaperA.GibbsRegionalChannelKraus
public import PaperA.AllDecoderConverse

/-! A smaller logical input can use an isometric subspace of the original
logical frame, with a trace-preserving recovery on the whole frame. -/

@[expose] public section
namespace PaperA.LogicalSubcode
noncomputable section

open scoped Classical ComplexOrder Kronecker Matrix
open PaperA.DiamondNorm PaperA.DiamondBounds PaperA.QuantumChannels PaperA.TraceNorm
open PaperA.PauliBlockChannel PaperA.AllDecoderConverse PaperA.GibbsRegional

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem channel_comp {F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ}
    {G : Matrix J J ℂ →ₗ[ℂ] Matrix K K ℂ} (hF : IsChannel F) (hG : IsChannel G) :
    IsChannel (G.comp F) := by
  refine ⟨fun X => (hG.1 (F X)).trans (hF.1 X), fun d Y hY => ?_⟩
  rw [amplify_comp]
  exact hG.2 d _ (hF.2 d Y hY)

theorem diamondNorm_restrict_logical
    (F : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)
    {E : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ} {D : Matrix J J ℂ →ₗ[ℂ] Matrix I I ℂ}
    (hE : IsChannel E) (hD : IsChannel D) (hDE : D.comp E = LinearMap.id) :
    diamondNorm (D.comp (F.comp E) - LinearMap.id) ≤ diamondNorm (F - LinearMap.id) := by
  have split : D.comp (F.comp E) - LinearMap.id = D.comp ((F - LinearMap.id).comp E) := by
    ext1 X
    have h := LinearMap.congr_fun hDE X
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h ⊢
    rw [map_sub, h]
  apply diamondNorm_le
  intro d Y hY
  rw [split, amplify_comp, amplify_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  have hInput := (traceNorm_amplify_of_isChannel E hE Y).trans hY
  exact (traceNorm_amplify_of_isChannel D hD _).trans (test_le_diamondNorm _ d _ hInput)

theorem exists_logical_retraction {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
      (D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ),
        IsChannel E ∧ IsChannel D ∧ D.comp E = LinearMap.id := by
  let f : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  let U : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun a b => if a = f b then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (f i)]
    · simp [U, Matrix.one_apply]
    · intro a _ ha
      simp [U, ha]
    · simp
  obtain ⟨R⟩ := decoder_nonempty (I := Fin n) m hm
  let Q : Matrix (Fin n) (Fin n) ℂ := 1 - U * Uᴴ
  have hQ : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_mul]
  have hQsq : Q * Q = Q := by
    have idem : (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    simp [Q, sub_mul, mul_sub, idem]
  have hQU : Q * U = 0 := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
  let D := sandwich Uᴴ + R.val.comp (sandwich Q)
  refine ⟨sandwich U, D, sandwich_isChannel U hU, ⟨fun X => ?_, fun d Y hY => ?_⟩, ?_⟩
  · have tr (V : Matrix (Fin m) (Fin n) ℂ) :
        Matrix.trace (sandwich V X) = Matrix.trace (Vᴴ * V * X) := by
      change Matrix.trace ((V * X) * Vᴴ) = _
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have trQ : Matrix.trace (sandwich Q X) = Matrix.trace (Q * X) := by
      change Matrix.trace ((Q * X) * Qᴴ) = _
      rw [hQ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQsq]
    change Matrix.trace (sandwich Uᴴ X + R.val (sandwich Q X)) = Matrix.trace X
    rw [Matrix.trace_add, R.property.1, tr, Matrix.conjTranspose_conjTranspose, trQ,
      ← Matrix.trace_add, ← Matrix.add_mul]
    simp [Q]
  · have hAdd :
        amplify (Fin d) D Y =
          amplify (Fin d) (sandwich Uᴴ) Y + amplify (Fin d) (R.val.comp (sandwich Q)) Y := by
      ext i j
      rfl
    rw [hAdd, amplify_comp, LinearMap.comp_apply, amplify_sandwich]
    exact (hY.mul_mul_conjTranspose_same _).add (R.property.2 d _
      (by rw [amplify_sandwich]; exact hY.mul_mul_conjTranspose_same _))
  · apply LinearMap.ext
    intro X
    have h₁ : (sandwich Uᴴ).comp (sandwich U) = LinearMap.id := by
      rw [sandwich_comp, hU]
      apply LinearMap.ext
      intro A
      change (1 : Matrix (Fin m) (Fin m) ℂ) * A * (1 : Matrix (Fin m) (Fin m) ℂ)ᴴ = A
      simp
    have h₂ : (sandwich Q).comp (sandwich U) = 0 := by
      rw [sandwich_comp, hQU]
      apply LinearMap.ext
      intro A
      change (0 : Matrix (Fin n) (Fin m) ℂ) * A * (0 : Matrix (Fin n) (Fin m) ℂ)ᴴ = 0
      simp
    have hi := LinearMap.congr_fun h₁ X
    have hz := LinearMap.congr_fun h₂ X
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at hi hz
    simp [D, hi, hz]

end
end PaperA.LogicalSubcode

-/
-- P1 END PaperA.LogicalSubcodeChannel

-- P1 SOURCE PaperA.NativeBestEncodingThreshold block
/-
module

public import PaperA.LogicalSubcodeChannel
public import PaperA.NativeOrderedPaper
public import PaperA.NativeStrictHotEncodingLoss
public import PaperA.NativeCriticalEncodingPaper

/-! The best-encoding lifetime uses the same fixed encoder over the whole
initial interval and optimizes the terminal decoder separately at each time. -/

@[expose] public section
namespace PaperA.NativeBestEncoding
noncomputable section

open scoped ComplexOrder ENNReal Matrix Topology
open Filter PaperA.Targets PaperA.Ising PaperA.Ising.Xi PaperA.NativePauli
open PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.DaviesComparison
open PaperA.CompletePauliLift PaperA.ThermalFrameBridge PaperA.LowTemperature
open PaperA.NativeCellGap PaperA.PauliSlabScan PaperA.FK.SlabEnlargement
open PaperA.NativeCriticalEncoding PaperA.Relay PaperA.LogicalSubcode
open PaperA.GibbsRegional PaperA.AllDecoderConverse PaperA.QuantumChannels PaperA.DiamondNorm

variable {L : ℕ} [NeZero L]

def nativeBestEncodingLife (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L)
    (k : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ E : {E : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ →ₗ[ℂ] NativeOperator L // IsChannel E},
    lifetime (fun t => optimalDecoderError (2 ^ k) ((nativeEvolutionMap hL w γ HLS t).comp E.val)) ε

private theorem nativeBestEncodingLife_le_of_failed_time
    (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (k : ℕ) (ε t : ℝ) (ht : 0 ≤ t)
    {b : ℝ} (hb : ε < b)
    (loss : ∀ (E : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ →ₗ[ℂ] NativeOperator L), IsChannel E →
      ∀ (D : NativeOperator L →ₗ[ℂ] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ), IsChannel D →
        b ≤ diamondNorm (D.comp ((nativeEvolutionMap hL w γ HLS t).comp E) - LinearMap.id)) :
    nativeBestEncodingLife hL w γ HLS k ε ≤ ENNReal.ofReal t := by
  let _ := decoder_nonempty (I := PhysicalConfig (L := L)) (2 ^ k) (by positivity)
  unfold nativeBestEncodingLife lifetime
  refine iSup_le fun E => iSup_le fun T => iSup_le fun hT => iSup_le fun good => ?_
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  have lower : b ≤ optimalDecoderError (2 ^ k) ((nativeEvolutionMap hL w γ HLS t).comp E.val) :=
    le_ciInf fun D => loss E.val E.property D.val D.property
  exact (not_le_of_gt hb) (lower.trans (good t ⟨ht, h.le⟩))

private theorem exists_loss_tolerance {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (hεb : ε < 2 * (1 - (m : ℝ)⁻¹)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ε < 2 * (1 - (m : ℝ)⁻¹) - δ := by
  let δ := (2 * (1 - (m : ℝ)⁻¹) - ε) / 2
  have hInv : 0 < (m : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hm)
  refine ⟨δ, ?_, ?_, ?_⟩ <;> dsimp only [δ] <;> linarith

omit [NeZero L] in
/-- The power is the one supplied by VI.3 using the same admissible triple. -/
theorem native_best_encoding_strict_hot {w : ℝ} (hw : 0 < w) (hot : w < plusCriticalPenalty) :
    ∃ (q rMin : ℕ) (c : ℝ),
      AdmissibleTriple (2 * Real.exp (-w) / (1 + Real.exp (-w))) q c rMin ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ ε > 0, ε < 2 * (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) →
        ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ hN : 5 ≤ n,
          ∀ γ > 0, ∀ (HLS : NativeOperator n), HLS ∈ nativeStabilizerAlgebra hN → HLSᴴ = HLS →
            ENNReal.ofReal γ * nativeBestEncodingLife hN w γ HLS k ε ≤
              ENNReal.ofReal (C * (n : ℝ) ^ (filmGammaExponent q w c + 4)) := by
  obtain ⟨q, ell, rMin, c, triple, L₀, hC, _, deadline⟩ :=
    native_strict_hot_encoder_independent_loss hw hot
  let A := 2 * filmGammaConstant q w / cellCoercivityConstant w (4 * (ell+1)^2 * q^2)
  let C₀ := PaperA.PauliCommonDeadline.commonDeadlineConstant w A
  let p := filmGammaExponent q w c + 4
  refine ⟨q, rMin, c, triple, ?_⟩
  intro k hk ε hε hεb
  have hm : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  obtain ⟨δ, hδ, hδ1, lossStrict⟩ := exists_loss_tolerance (by omega : 0 < 2 ^ k) hε hεb
  let u := 1 + Real.log (2 / δ)
  have hu : 0 < u := by
    have := Real.log_pos ((lt_div_iff₀ hδ).2 (by simpa using (by linarith : δ < 2)))
    dsimp [u]
    linarith
  refine ⟨C₀ * u, mul_pos hC hu, ?_⟩
  filter_upwards [eventually_ge_atTop L₀] with n hn nz hN γ hγ HLS ha hs
  obtain ⟨hSize, loss⟩ := deadline n hn
  let t := C₀ * γ⁻¹ * (n : ℝ)^p * u
  have hSizeR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have bound := nativeBestEncodingLife_le_of_failed_time hN w γ HLS k ε t ht lossStrict
    (fun E hE D hD => (loss γ hγ HLS ha hs δ hδ hδ1 t le_rfl).2 _ hm E hE D hD)
  have scale : ENNReal.ofReal γ * nativeBestEncodingLife hN w γ HLS k ε ≤
      ENNReal.ofReal γ * ENNReal.ofReal t := by gcongr
  rw [← ENNReal.ofReal_mul hγ.le] at scale
  have cancel : γ * t = C₀ * u * (n : ℝ)^p := by
    dsimp only [t]
    rw [show γ * (C₀ * γ⁻¹ * (n : ℝ)^p * u) =
      (γ * γ⁻¹) * (C₀ * u * (n : ℝ)^p) by ring, mul_inv_cancel₀ hγ.ne', one_mul]
  simpa only [cancel, p] using scale

omit [NeZero L] in
private theorem critical_deadline_scaled_le {C δ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ γ > 0,
      γ * criticalEncodingDeadline n γ C δ ≤ Real.exp (B * Real.sqrt ((n : ℝ) * Real.log n)) := by
  let u := Real.log (1 / δ)
  let A := C * (1 + u)
  have hu : 0 < u := Real.log_pos ((lt_div_iff₀ hδ).mpr (by simpa using hδ1))
  have hA : 0 < A := by dsimp [A]; positivity
  let B := C + 4 + max 0 (Real.log A)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  have castLarge : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [castLarge] with n hn γ hγ
  let S := Real.sqrt ((n : ℝ) * Real.log n)
  have hSize : 0 < (n : ℝ) := (Real.exp_pos 1).trans_le hn
  have hLog : 1 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hn
  have hLogSize : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hSize]
  have logLe : Real.log (n : ℝ) ≤ S := by
    rw [show S = Real.sqrt ((n : ℝ) * Real.log n) from rfl, Real.le_sqrt (by linarith)
      (by positivity)]
    simpa only [pow_two, mul_comm (n : ℝ)] using
      mul_le_mul_of_nonneg_left hLogSize (show 0 ≤ Real.log (n : ℝ) by linarith)
  have hPow : 1 ≤ (n : ℝ)^4 := one_le_pow₀ (hLog.trans hLogSize)
  have hSum : (n : ℝ)^4 + u ≤ (1 + u) * (n : ℝ)^4 := by
    rw [add_mul, one_mul]
    exact add_le_add_right (le_mul_of_one_le_right hu.le hPow) _
  have expEq : A * Real.exp (C*S) * (n : ℝ)^4 =
      Real.exp (Real.log A + C*S + 4*Real.log n) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hA,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hSize]
  have logConst : Real.log A ≤ max 0 (Real.log A) * S :=
    (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) (hLog.trans logLe))
  have cancel : γ * criticalEncodingDeadline n γ C δ = C * Real.exp (C*S) * ((n : ℝ)^4 + u) := by
    unfold criticalEncodingDeadline
    change γ * (C * γ⁻¹ * Real.exp (C*S) * ((n : ℝ)^4 + u)) = _
    rw [show γ * (C * γ⁻¹ * Real.exp (C*S) * ((n : ℝ)^4 + u)) =
      (γ * γ⁻¹) * (C * Real.exp (C*S) * ((n : ℝ)^4 + u)) by ring,
      mul_inv_cancel₀ hγ.ne', one_mul]
  calc
    _ = _ := cancel
    _ ≤ C * Real.exp (C*S) * ((1 + u) * (n : ℝ)^4) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = A * Real.exp (C*S) * (n : ℝ)^4 := by dsimp [A]; ring
    _ = _ := expEq
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [B]; nlinarith only [logLe, logConst])

omit [NeZero L] in
theorem native_best_encoding_critical (k : ℕ) (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) (hεb : ε < 2 * (1 - ((2 ^ k : ℕ) : ℝ)⁻¹)) :
    ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ hN : 5 ≤ n,
      ∀ γ > 0, ∀ (HLS : NativeOperator n), HLS ∈ nativeStabilizerAlgebra hN → HLSᴴ = HLS →
        ENNReal.ofReal γ * nativeBestEncodingLife hN plusCriticalPenalty γ HLS k ε ≤
          ENNReal.ofReal (Real.exp (B * Real.sqrt ((n : ℝ) * Real.log n))) := by
  have hm : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  obtain ⟨δ, hδ, hδ1, lossStrict⟩ := exists_loss_tolerance (by omega : 0 < 2 ^ k) hε hεb
  obtain ⟨C, hC, deadline⟩ := native_critical_encoding_loss_at_threshold
  obtain ⟨B, hB, scale⟩ := critical_deadline_scaled_le hC hδ hδ1
  refine ⟨B, hB, ?_⟩
  filter_upwards [deadline, scale] with n loss scaleAt nz hN γ hγ HLS ha hs
  let t := criticalEncodingDeadline n γ C δ
  have hu : 0 < Real.log (1 / δ) := Real.log_pos ((lt_div_iff₀ hδ).mpr (by simpa using hδ1))
  have ht : 0 ≤ t := by unfold t criticalEncodingDeadline; positivity
  have bound := nativeBestEncodingLife_le_of_failed_time hN plusCriticalPenalty γ HLS k ε t ht lossStrict
    (fun E hE D hD => (loss hN γ hγ HLS ha hs δ hδ hδ1 t le_rfl).2 _ hm E hE D hD)
  have scaled : ENNReal.ofReal γ * nativeBestEncodingLife hN plusCriticalPenalty γ HLS k ε ≤
      ENNReal.ofReal γ * ENNReal.ofReal t := by gcongr
  rw [← ENNReal.ofReal_mul hγ.le] at scaled
  exact scaled.trans (ENNReal.ofReal_le_ofReal (scaleAt γ hγ))

private theorem prescribedFrameLife_le_best (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    {w γ : ℝ} (hγ : 0 < γ) (rates : F.rates = referenceRelayRates γ hγ)
    (k : ℕ) (hk : k ≤ 6) (ε : ℝ) :
    lifetime (nativeLowTemperatureError hL F w .prescribed) ε ≤
      nativeBestEncodingLife hL w γ F.lambShift k ε := by
  have hm : 2 ^ k ≤ 64 := by
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  obtain ⟨pad, trim, hPad, hTrim, hRoundTrip⟩ :=
    exists_logical_retraction (by positivity : 0 < 2 ^ k) hm
  let E := thermalEncoder hL (canonicalR1BFullData hL) (fun _ => w) (fun _ => w) F.basis
  let D := nativeLowTemperatureRecovery hL F
  have hE : IsChannel E := by
    let μ := PaperA.ThermalDynamics.syndromeGibbsWeight (L := L) (fun _ => w) (fun _ => w)
    let b (s : PaperA.ThermalFrame.Syndrome (L := L)) :=
      PaperA.PauliBlockChannel.blockChannel hL F.basis (correctionOrigin hL (canonicalR1BFullData hL) s)
    have hBlock (s) := PaperA.PauliBlockChannel.blockChannel_isChannel hL F.basis F.basis_isometry
      (correctionOrigin hL (canonicalR1BFullData hL) s)
    change IsChannel (∑ s, (μ s : ℂ) • b s)
    refine ⟨fun X => ?_, fun d X hX => ?_⟩
    · have hSum : (∑ s, μ s) = 1 :=
        (PaperA.ThermalDynamics.syndromeGibbsLaw _ _).normalized
      have hTrace s : Matrix.trace (b s X) = Matrix.trace X := (hBlock s).1 X
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum, Matrix.trace_smul,
        hTrace, smul_eq_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, hSum, Complex.ofReal_one, one_mul]
    · simp only [amplify_sum_apply, amplify_smul_apply]
      exact Matrix.posSemidef_sum _ fun s _ => ((hBlock s).2 d X hX).smul
        (RCLike.ofReal_nonneg.mpr ((PaperA.ThermalDynamics.syndromeGibbsLaw _ _).weight_nonneg s))
  let Ebest : {E : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ →ₗ[ℂ] NativeOperator L // IsChannel E} :=
    ⟨E.comp pad, channel_comp hPad hE⟩
  let Dbest : Decoder (PhysicalConfig (L := L)) (2 ^ k) :=
    ⟨trim.comp D.val, channel_comp D.property hTrim⟩
  have dynamics (t : ℝ) :
      nativeLowTemperatureEncoded hL F w t = (nativeEvolutionMap hL w γ F.lambShift t).comp E := by
    unfold nativeLowTemperatureEncoded encodedEvolution
    rw [rates]
    rfl
  have comparison (t : ℝ) :
      optimalDecoderError (2 ^ k) ((nativeEvolutionMap hL w γ F.lambShift t).comp Ebest.val) ≤
        nativeLowTemperatureError hL F w .prescribed t := by
    unfold optimalDecoderError
    refine (ciInf_le ?_ Dbest).trans ?_
    · refine ⟨0, ?_⟩
      rintro _ ⟨D', rfl⟩
      exact protectionDiamond_nonneg _
    have h := diamondNorm_restrict_logical (D.val.comp (nativeLowTemperatureEncoded hL F w t))
      hPad hTrim hRoundTrip
    simpa [nativeLowTemperatureError, dynamics, Ebest, Dbest, D, LinearMap.comp_assoc] using h
  unfold nativeBestEncodingLife
  apply le_iSup_of_le Ebest
  unfold lifetime
  refine iSup_le fun T => iSup_le fun hT => iSup_le fun good => ?_
  exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le
    (fun t ht => (comparison t).trans (good t ht)) le_rfl))

omit [NeZero L] in
theorem native_best_encoding_strict_cold {w : ℝ} (cold : plusCriticalPenalty < w)
    (k : ℕ) (hk : k ≤ 6) {ε : ℝ} (hε : 0 < ε) :
    ∃ cMinus > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ hN : 5 ≤ n,
      ∀ γ > 0, ∀ (HLS : NativeOperator n), HLS ∈ nativeStabilizerAlgebra hN → HLSᴴ = HLS →
        ENNReal.ofReal (Real.exp (cMinus * (n : ℝ))) ≤
          ENNReal.ofReal γ * nativeBestEncodingLife hN w γ HLS k ε := by
  obtain ⟨L₀, A, c, _, hA, hc, memory⟩ := native_paper_ordered_phase_memory cold
  let a := ε / A
  have ha : 0 < a := div_pos hε hA
  have rate := log_poly_exp_rate a c ha 8
  have bigger : ∀ᶠ n : ℕ in atTop,
      c / 2 < Real.log (a * Real.exp (c * (n : ℝ)) / (n : ℝ)^8) / (n : ℝ) :=
    (tendsto_order.mp rate).1 _ (by linarith)
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₀, bigger] with n hn hRate nz hN γ hγ HLS hAlg hSelf
  obtain ⟨V, hV, hCode⟩ := exists_nativeCodeIsometry hN
  let F : NativeLowTemperatureData hN :=
    ⟨referenceRelayRates γ hγ, HLS, hAlg, hSelf, V, hV, hCode⟩
  let tMax := a * Real.exp (c * (n : ℝ)) / (n : ℝ)^8 / γ
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have htMax : 0 ≤ tMax := by dsimp [tMax]; positivity
  have hLife : ENNReal.ofReal tMax ≤ lifetime (nativeLowTemperatureError hN F w .prescribed) ε := by
    apply lifetime_lower_of_interval_bound _ _ _ htMax
    intro t ht
    have h := memory n hn hN F (fun _ => w) (fun _ => w)
      (fun _ => le_rfl) (fun _ => le_rfl) t ht.1
    have hDecoded : nativeLowTemperatureError hN F w .prescribed t ≤
        A * γ * t * (n : ℝ)^8 * Real.exp (-(c * (n : ℝ))) :=
      (le_max_right _ _).trans (h.trans (min_le_right _ _))
    calc
      _ ≤ _ := hDecoded
      _ ≤ A * γ * tMax * (n : ℝ)^8 * Real.exp (-(c * (n : ℝ))) := by gcongr; exact ht.2
      _ = ε := by
        dsimp only [tMax, a]
        rw [Real.exp_neg]
        field_simp [hA.ne', hγ.ne', hnR.ne', (Real.exp_pos (c * (n : ℝ))).ne']
  have best := hLife.trans (prescribedFrameLife_le_best hN F hγ rfl k hk ε)
  have hScaled : ENNReal.ofReal γ * ENNReal.ofReal tMax ≤
      ENNReal.ofReal γ * nativeBestEncodingLife hN w γ HLS k ε := by gcongr
  rw [← ENNReal.ofReal_mul hγ.le] at hScaled
  have cancel : γ * tMax = a * Real.exp (c * (n : ℝ)) / (n : ℝ)^8 := by
    dsimp only [tMax]
    field_simp [hγ.ne']
  rw [cancel] at hScaled
  have hArg : 0 < a * Real.exp (c * (n : ℝ)) / (n : ℝ)^8 := by positivity
  have hExp := Real.exp_le_exp.mpr ((lt_div_iff₀ hnR).mp hRate).le
  rw [Real.exp_log hArg] at hExp
  exact (ENNReal.ofReal_le_ofReal hExp).trans hScaled

omit [NeZero L] in
/-- III.3 for the homogeneous heat bath, for every allowed Lamb shift. -/
theorem native_paper_best_encoding_threshold {w : ℝ} (hw : 0 < w)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 6) {ε : ℝ}
    (hε : 0 < ε) (hεb : ε < 2 * (1 - 1 / (2 : ℝ)^k)) :
    (plusCriticalPenalty < w → ∃ cMinus > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∀ hN : 5 ≤ n, ∀ γ > 0, ∀ (HLS : NativeOperator n),
        HLS ∈ nativeStabilizerAlgebra hN → HLSᴴ = HLS →
          ENNReal.ofReal (Real.exp (cMinus * (n : ℝ))) ≤
            ENNReal.ofReal γ * nativeBestEncodingLife hN w γ HLS k ε) ∧
    (w < plusCriticalPenalty → ∃ (q rMin : ℕ) (c : ℝ),
      AdmissibleTriple (2 * Real.exp (-w) / (1 + Real.exp (-w))) q c rMin ∧
      ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ hN : 5 ≤ n, ∀ γ > 0,
        ∀ (HLS : NativeOperator n), HLS ∈ nativeStabilizerAlgebra hN → HLSᴴ = HLS →
          ENNReal.ofReal γ * nativeBestEncodingLife hN w γ HLS k ε ≤
            ENNReal.ofReal (C * (n : ℝ) ^ (filmGammaExponent q w c + 4))) ∧
    (w = plusCriticalPenalty → ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∀ hN : 5 ≤ n, ∀ γ > 0, ∀ (HLS : NativeOperator n),
        HLS ∈ nativeStabilizerAlgebra hN → HLSᴴ = HLS →
          ENNReal.ofReal γ * nativeBestEncodingLife hN w γ HLS k ε ≤
            ENNReal.ofReal (Real.exp (B * Real.sqrt ((n : ℝ) * Real.log n)))) := by
  have hb : ε < 2 * (1 - ((2 ^ k : ℕ) : ℝ)⁻¹) := by
    simpa only [one_div, Nat.cast_pow, Nat.cast_ofNat] using hεb
  refine ⟨fun cold => native_best_encoding_strict_cold cold k hk' hε, ?_, ?_⟩
  · intro hot
    obtain ⟨q, rMin, c, triple, bound⟩ := native_best_encoding_strict_hot hw hot
    exact ⟨q, rMin, c, triple, bound k hk ε hε hb⟩
  · rintro rfl
    exact native_best_encoding_critical k hk hε hb

end
end PaperA.NativeBestEncoding

-/
-- P1 END PaperA.NativeBestEncodingThreshold

-- P1 SOURCE PaperA.NativeCriticalEncodingDeadline block
/-
module

public import PaperA.PauliSlabSpectralReduction
import PaperA.R1BFullCorrection
import Mathlib.Analysis.Matrix.PosDef

/-! A stretched-exponential fiber-gap bound gives the corresponding
encoder-independent time for the native physical heat-bath channel. -/

@[expose] public section
namespace PaperA.NativeCriticalEncoding

noncomputable section
open scoped BigOperators Classical ComplexOrder Matrix
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.ThermalFrameBridge
open PaperA.NativeSyndromeResolution PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.QuantumChannels PaperA.DiamondNorm PaperA.EntanglementWitness
open PaperA.MeasurePrepare PaperA.SyndromePreparation PaperA.DaviesComparison
open PaperA.LocalAgreement PaperA.PairChainSurvival PaperA.PauliCommonDeadline
open PaperA.PauliSlabScan PaperA.PauliQuotient PaperA.PauliGibbs PaperA.LogicalFiber PaperA.PauliFiberDecay

variable {L : ℕ} [NeZero L]

private theorem pauliForm_nonneg (hL : 5 ≤ L) (w γ : ℝ) (hγ : 0 ≤ γ)
    (f : PauliClass L → ℝ) : 0 ≤ pauliDirichletForm hL w γ f := by
  unfold pauliDirichletForm
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (mul_nonneg (pauliGibbsWeight_pos hL w x).le
    (div_nonneg hγ (by positivity))) (sq_nonneg _)

private theorem fiberRayleigh_nonnegative (hL : 5 ≤ L) (w γ : ℝ) (hγ : 0 ≤ γ) :
    BddBelow (fiberRayleighSet hL w γ) := by
  refine ⟨0, ?_⟩
  rintro z ⟨f, rfl⟩
  have numerator : 0 ≤ pauliComplexDirichletForm hL w γ f.val := by
    rw [pauliComplexDirichletForm_eq]
    exact add_nonneg (pauliForm_nonneg hL w γ hγ _) (pauliForm_nonneg hL w γ hγ _)
  have denominator : 0 ≤ pauliComplexWeightedNormSq hL w f.val := by
    unfold pauliComplexWeightedNormSq
    exact Finset.sum_nonneg fun x _ => mul_nonneg (pauliGibbsWeight_pos hL w x).le (sq_nonneg _)
  exact div_nonneg numerator denominator

/-- A lower bound on the complex native fiber infimum controls the real
centered observables used in the heat-bath row estimate. -/
theorem native_fiber_lower_mul_normSq_le (hL : 5 ≤ L) (w γ lower : ℝ) (hγ : 0 ≤ γ)
    (gap : lower ≤ nativeLogicalFiberGap hL w γ) (f : PauliClass L → ℝ)
    (centered : logicalAverage hL f = 0) :
    lower * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f := by
  by_cases zero : f = 0
  · subst f
    simp [pauliWeightedNormSq, pauliDirichletForm]
  let g : PauliClass L → ℂ := fun x => (f x : ℂ)
  have re : (fun x => (g x).re) = f := by ext x; simp [g]
  have im : (fun x => (g x).im) = 0 := by ext x; simp [g]
  have gz : g ≠ 0 := by
    intro eq
    apply zero
    rw [← re, eq]
    rfl
  have gc : IsComplexLogicalCentered hL g := by
    constructor
    · rw [re]; exact centered
    · rw [im, map_zero]
  have member : pauliComplexDirichletForm hL w γ g / pauliComplexWeightedNormSq hL w g ∈
      fiberRayleighSet hL w γ := ⟨⟨g,gz,gc⟩,rfl⟩
  have leRatio := gap.trans (csInf_le (fiberRayleigh_nonnegative hL w γ hγ) member)
  have normZero : pauliWeightedNormSq hL w (0 : PauliClass L → ℝ) = 0 := by
    simp [pauliWeightedNormSq]
  have formZero : pauliDirichletForm hL w γ (0 : PauliClass L → ℝ) = 0 := by
    simp [pauliDirichletForm]
  rw [pauliComplexWeightedNormSq_eq, pauliComplexDirichletForm_eq, re, im, normZero,
    formZero, add_zero, add_zero] at leRatio
  have nonzero : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact zero (funext h)
  obtain ⟨x,hx⟩ := nonzero
  have positive : 0 < pauliWeightedNormSq hL w f := by
    unfold pauliWeightedNormSq
    exact Finset.sum_pos' (fun y _ => mul_nonneg (pauliGibbsWeight_pos hL w y).le (sq_nonneg _))
      ⟨x,Finset.mem_univ _,mul_pos (pauliGibbsWeight_pos hL w x) (sq_pos_of_ne_zero hx)⟩
  exact (le_div_iff₀ positive).mp leRatio

private theorem pauliForm_scale (hL : 5 ≤ L) (w γ : ℝ) (f : PauliClass L → ℝ) :
    pauliDirichletForm hL w γ f = γ * pauliDirichletForm hL w 1 f := by
  unfold pauliDirichletForm
  symm
  conv_lhs => rw [← mul_assoc, mul_comm γ (1 / 2), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [rate, div_eq_mul_inv, one_mul]
  ring

private theorem qw_one_antitone : Antitone (fun w : ℝ => qw w 1) := by
  intro w W hw
  change qw W 1 ≤ qw w 1
  have gwle : gw W ≤ gw w := by
    unfold gw
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (Real.exp_le_exp.mpr (by linarith)) 1)
  have bath (j : ℕ) (hj : (j : ℝ) ≤ 2) : heatBathRate W 1 j ≤ heatBathRate w 1 j := by
    unfold heatBathRate
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw (by linarith))) 1)
  have kwle : kw W 1 ≤ kw w 1 := by
    unfold kw
    exact div_le_div_of_nonneg_right (add_le_add (bath 0 (by norm_num)) (bath 1 (by norm_num)))
      (by norm_num)
  have factor : 1 - Real.exp (-kw W 1 / 40) ≤ 1 - Real.exp (-kw w 1 / 40) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
  have factor0 : 0 ≤ 1 - Real.exp (-kw W 1 / 40) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    linarith only [kw_pos W 1 zero_lt_one]
  unfold qw
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right gwle (by norm_num)) (Real.exp_nonneg _))
    factor factor0 (by positivity [(gw_bounds w).1])

private theorem commonConstant_le_scaled {w W A scale : ℝ}
    (hw : w ≤ W) (hA : 0 < A) (hs : 1 ≤ scale) :
    commonDeadlineConstant w (A * scale) ≤ commonDeadlineConstant W A * scale := by
  have qW := (qw_bounds W 1 zero_lt_one).1
  have qw' := (qw_bounds w 1 zero_lt_one).1
  have c0 : 0 ≤ 6 * Real.log (2 : ℝ) + 1 := by positivity
  have logle : Real.log (1 + Real.exp w) ≤ Real.log (1 + Real.exp W) :=
    Real.log_le_log (by positivity) (add_le_add_right (Real.exp_le_exp.mpr hw) 1)
  have coeff : Real.log 4095 / 2 + 4 * Real.log (1 + Real.exp w) + 1 ≤
      Real.log 4095 / 2 + 4 * Real.log (1 + Real.exp W) + 1 := by linarith
  have right : (1 + (6 * Real.log 2 + 1) / qw w 1) / 20 ≤
      (1 + (6 * Real.log 2 + 1) / qw W 1) / 20 :=
    div_le_div_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_left c0 qW (qw_one_antitone hw)) 1) (by norm_num)
  unfold commonDeadlineConstant
  apply max_le
  · calc
      _ ≤ 2 * (A * scale) * (Real.log 4095 / 2 + 4 * Real.log (1 + Real.exp W) + 1) :=
        mul_le_mul_of_nonneg_left coeff (by positivity)
      _ = (2 * A * (Real.log 4095 / 2 + 4 * Real.log (1 + Real.exp W) + 1)) * scale := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact right.trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right (le_trans (by positivity) (le_max_right _ _)) hs))

private theorem channel_of_entanglementBreaking {I J : Type*} [Fintype I] [Fintype J]
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (tracePreserving : ∀ X, Matrix.trace (F X) = Matrix.trace X)
    (breaksEntanglement : IsEntanglementBreaking F) : IsChannel F := by
  refine ⟨tracePreserving, ?_⟩
  intro d Y hY
  by_cases hZero : Y = 0
  · rw [hZero,map_zero]
    exact .zero
  obtain ⟨mass, hm, hMass⟩ := (RCLike.nonneg_iff_exists_ofReal (K := ℂ)).mp hY.trace_nonneg
  change (mass : ℂ) = Matrix.trace Y at hMass
  have hMassNZ : mass ≠ 0 := by
    intro hz
    exact hZero (hY.trace_eq_zero_iff.mp (by simpa only [hz,Complex.ofReal_zero] using hMass.symm))
  let Z := ((mass⁻¹ : ℝ) : ℂ) • Y
  have hZ : Z.PosSemidef := hY.smul (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hm))
  have hZTrace : Matrix.trace Z = 1 := by
    dsimp only [Z]
    rw [Matrix.trace_smul, smul_eq_mul, ← hMass, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hMassNZ, Complex.ofReal_one]
  have hBack : (mass : ℂ) • Z = Y := by
    dsimp only [Z]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hMassNZ, Complex.ofReal_one, one_smul]
  rw [← hBack,map_smul]
  exact (separable_posSemidef (breaksEntanglement d Z hZ hZTrace)).smul
    (RCLike.ofReal_nonneg.mpr hm)

/-- Physical diamond approximation and the lower bound for every CPTP
encoding and recovery, with the native syndrome measure-and-prepare map. -/
def nativeEncodingLossAt (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (t δ : ℝ) : Prop :=
  (IsChannel (nativeComparisonMap hL w γ t) ∧
    IsEntanglementBreaking (nativeComparisonMap hL w γ t) ∧
    diamondNorm (nativeEvolutionMap hL w γ HLS t - nativeComparisonMap hL w γ t) ≤ δ) ∧
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] NativeOperator L), IsChannel E →
      ∀ (D : NativeOperator L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ), IsChannel D →
        2 * (1 - (m : ℝ)⁻¹) - δ ≤
          diamondNorm (D.comp ((nativeEvolutionMap hL w γ HLS t).comp E) - LinearMap.id)

/-- The time in Appendix O.2, with a common constant in front and in the exponent. -/
def criticalEncodingDeadline (L : ℕ) (γ C δ : ℝ) : ℝ :=
  C * γ⁻¹ * Real.exp (C * Real.sqrt ((L : ℝ) * Real.log L)) *
    ((L : ℝ)^4 + Real.log (1 / δ))

/-- The gap at unit attempt rate suffices because the full Pauli form
scales linearly with the attempt rate. The resulting time is uniform
over the compact penalty range and over the CPTP encoders and decoders. -/
theorem native_critical_encoding_loss_of_unit_gap {a B W : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∀ {L : ℕ} [NeZero L], ∀ (hL : 5 ≤ L), ∀ {w : ℝ},
      0 < w → w ≤ W →
      a * Real.exp (-(B * Real.sqrt ((L : ℝ) * Real.log L))) ≤ nativeLogicalFiberGap hL w 1 →
      ∀ γ > 0, ∀ (HLS : NativeOperator L), HLS ∈ nativeStabilizerAlgebra hL → HLSᴴ = HLS →
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ t ≥ criticalEncodingDeadline L γ C δ,
        nativeEncodingLossAt hL w γ HLS t δ := by
  let A := (2*a)⁻¹
  let D := commonDeadlineConstant W A
  let C := max (2*D) B
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by
    apply lt_of_lt_of_le _ (le_max_right _ _)
    positivity [(qw_bounds W 1 zero_lt_one).1]
  have hC : 0 < C := (by positivity : 0 < 2*D).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro L nz hL w hw hW gap γ hγ HLS hAlg hSelf δ hd0 hd1 t ht
  let S := Real.sqrt ((L : ℝ)*Real.log L)
  let scale := Real.exp (B*S)
  let A' := A * scale
  let P := (L : ℝ)^4
  let U := Real.log (1/δ)
  have hs : 1 ≤ scale := Real.one_le_exp_iff.mpr (mul_nonneg hB (Real.sqrt_nonneg _))
  have hA' : 0 < A' := mul_pos hA (Real.exp_pos _)
  have htolerance : 0 < U := Real.log_pos ((lt_div_iff₀ hd0).mpr (by linarith))
  have hP : 1 ≤ P := one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))
  have logs : Real.log (2 / δ) = Real.log 2 + U := by
    rw [Real.log_div (by norm_num) hd0.ne', show U = Real.log (1 / δ) from rfl,
      Real.log_div one_ne_zero hd0.ne', Real.log_one, zero_sub, sub_eq_add_neg]
  have logBound : P + Real.log (2 / δ) ≤ 2*(P+U) := by
    rw [logs]
    have hlog : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [h]
    linarith
  have deadline : commonDeadline L w γ A' 0 δ ≤ t := by
    calc
      _ ≤ commonDeadlineConstant w A' * γ⁻¹ * (P + Real.log (2 / δ)) := by
        simpa only [Real.rpow_zero, mul_one, P] using
          commonDeadline_le_polynomial L (by omega) w γ A' 0 δ hγ hA' le_rfl hd0 hd1
      _ ≤ (D * scale) * γ⁻¹ * (2*(P+U)) := by
        have logNonneg : 0 ≤ Real.log (2/δ) :=
          Real.log_nonneg ((le_div_iff₀ hd0).mpr (by linarith))
        have bound := commonConstant_le_scaled hW hA hs
        exact mul_le_mul (mul_le_mul_of_nonneg_right bound (inv_nonneg.mpr hγ.le))
          logBound (add_nonneg (by positivity) logNonneg) (by positivity)
      _ = (2*D) * γ⁻¹ * scale * (P+U) := by ring
      _ ≤ criticalEncodingDeadline L γ C δ := by
        have expBound : scale ≤ Real.exp (C*S) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hγ.le))
            expBound (Real.exp_nonneg _) (by positivity)) (by positivity)
      _ ≤ t := ht
  have ht0 : 0 ≤ t := (show 0 ≤ criticalEncodingDeadline L γ C δ by
    change 0 ≤ C * γ⁻¹ * Real.exp (C*S) * (P+U)
    positivity).trans ht
  have gapEq : polynomialFiberGap L γ A' 0 = γ * (a * Real.exp (-(B*S))) := by
    rw [polynomialFiberGap, Real.rpow_zero,mul_one,Real.exp_neg]
    dsimp only [A',A,scale]
    field_simp [ha.ne', (Real.exp_pos (B*S)).ne']
  have centeredGap (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) :
      polynomialFiberGap L γ A' 0 * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f := by
    have unit := native_fiber_lower_mul_normSq_le hL w 1 _ zero_le_one gap f hf
    rw [gapEq,pauliForm_scale hL w γ,mul_assoc]
    exact mul_le_mul_of_nonneg_left unit hγ.le
  obtain ⟨V,hV,hCode⟩ := exists_nativeCodeIsometry hL
  obtain ⟨physical,recover⟩ := native_common_deadline_of_polynomial_gap hL w γ A' 0 hw hγ hA'
    centeredGap HLS hAlg hSelf V hV hCode (canonicalR1BFullData hL) δ hd0 hd1 t deadline
  have ebreak := nativeComparisonMap_entanglementBreaking hL w γ t hγ.le ht0
  have channel := channel_of_entanglementBreaking _ (measurePrepare_trace _ _
    (nativeSyndromeProjectors_complete hL) (preparedState_trace hL w γ t)) ebreak
  exact ⟨⟨channel,ebreak,physical⟩,fun m hm => recover m (by omega)⟩

end
end PaperA.NativeCriticalEncoding
-/
-- P1 END PaperA.NativeCriticalEncodingDeadline

-- P1 SOURCE PaperA.NativeCriticalEncodingPaper block
/-
module

public import PaperA.NativeCriticalEncodingDeadline
public import PaperA.RelayChamberCriticalInfraredGap

/-! Appendix O.2 for the native four-dimensional bath. The critical
endpoint uses the unconditional native gap. The cold window uses
the pointwise critical infrared estimate. -/

@[expose] public section
namespace PaperA.NativeCriticalEncoding

noncomputable section
open scoped Matrix Topology
open Filter PaperA.Ising PaperA.Ising.Xi PaperA.Relay.Tube PaperA.PauliSlabScan
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.PairChainSurvival PaperA.Relay

/-- Appendix O.2 at the exact critical penalty. The size threshold and
time constant work simultaneously for all positive attempt rates. -/
theorem native_critical_encoding_loss_at_threshold :
    ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ hL : 5 ≤ L,
      ∀ γ > 0, ∀ (HLS : NativeOperator L), HLS ∈ nativeStabilizerAlgebra hL → HLSᴴ = HLS →
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ t ≥ criticalEncodingDeadline L γ C δ,
        nativeEncodingLossAt hL plusCriticalPenalty γ HLS t δ := by
  let a := gw plusCriticalPenalty
  let B := 6*(20790+639*plusCriticalPenalty)
  have wPos : 0 < plusCriticalPenalty := nativeXiPaperPenalty_pos plusCriticalCoupling_pos
  have aPos : 0 < a := (gw_bounds _).1
  have Bnonneg : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨C,hC,time⟩ := native_critical_encoding_loss_of_unit_gap (W := plusCriticalPenalty) aPos Bnonneg
  refine ⟨C,hC,?_⟩
  filter_upwards [nativeLogicalFiberGap_ge_through_plusCriticalPenalty_eventually] with L gap nz hL
  have unit : a * Real.exp (-(B * Real.sqrt ((L : ℝ)*Real.log L))) ≤
      nativeLogicalFiberGap hL plusCriticalPenalty 1 := by
    simpa only [a,B,referenceRateFloor,one_mul] using gap hL wPos le_rfl zero_lt_one
  exact time hL wPos le_rfl unit

/-- Appendix O.2 on the paper's entire cold window, conditional on the
pointwise four-dimensional critical infrared bound. -/
theorem native_critical_encoding_loss_in_cold_window {I : ℝ}
    (hI : 0 ≤ I) (infrared : CriticalInfraredAtOrigin4 I) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ hL : 5 ≤ L,
      ∀ w ∈ Set.Icc plusCriticalPenalty (plusCriticalPenalty+c/((L : ℝ)*Real.log L)),
      ∀ γ > 0, ∀ (HLS : NativeOperator L), HLS ∈ nativeStabilizerAlgebra hL → HLSᴴ = HLS →
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ t ≥ criticalEncodingDeadline L γ C δ,
        nativeEncodingLossAt hL w γ HLS t δ := by
  obtain ⟨c,hc,a,ha,B,hB,gap⟩ := nativeLogicalFiberGap_ge_coldWindow_of_criticalInfraredAtOrigin
    hI zero_lt_one infrared
  obtain ⟨C,hC,time⟩ := native_critical_encoding_loss_of_unit_gap
    (W := plusCriticalPenalty+c) ha hB.le
  have logReady : ∀ᶠ L : ℕ in atTop, Real.exp 1 ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [gap,logReady] with L unit large nz hL w hw
  have hL₁ : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hLog₁ : 1 ≤ Real.log (L : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) large
  have size : 1 ≤ (L : ℝ)*Real.log L := one_le_mul_of_one_le_of_one_le hL₁ hLog₁
  have compact : w ≤ plusCriticalPenalty+c :=
    hw.2.trans (add_le_add_right (div_le_self hc.le size) _)
  have wPos : 0 < w := (nativeXiPaperPenalty_pos plusCriticalCoupling_pos).trans_le hw.1
  exact time hL wPos compact (unit hL w hw)

end
end PaperA.NativeCriticalEncoding
-/
-- P1 END PaperA.NativeCriticalEncodingPaper

-- P1 SOURCE PaperA.RelayChamberBridgeScaling block
/-
module

public import PaperA.RelayChamberGlobalSlot

/-! The exact finite record bound has the volume and width dependence
used by the analytic comparison. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open PaperA.Cubical

private theorem chamberRecord_succ_le_two_pow (K : ℕ) : K+1≤2^K := by
  induction K with
  | zero => decide
  | succ K ih =>
    rw [pow_succ]
    omega

theorem chamberBridgeRecordBound_width (L R K : ℕ) (hR : 0 < R) (size : K≤80*R+18) :
    chamberNativeRecordBound L K 14 ≤ L^56 * 2^(20636*R) := by
  have binary : (8 : ℕ)^(2*K)=2^(6*K) := by
    rw [show (8 : ℕ)=2^3 by decide,← pow_mul]
    congr 1
    omega
  have perSet : (K+1)*(8^(2*K)*2^(4*(2*K+1)))≤2^(15*K+4) := by
    calc
      _ ≤ 2^K*(8^(2*K)*2^(4*(2*K+1))) :=
        Nat.mul_le_mul_right _ (chamberRecord_succ_le_two_pow K)
      _ = _ := by rw [binary,← pow_add,← pow_add]; congr 1; omega
  calc
    chamberNativeRecordBound L K 14 ≤ (L^4*2^(15*K+4))^14 := by
      unfold chamberNativeRecordBound
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ perSet) _
    _ = L^56 * 2^(210*K+56) := by
      rw [mul_pow,← pow_mul,← pow_mul]
      congr 2
      omega
    _ ≤ L^56 * 2^(20636*R) := by
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

theorem chamberBridge_record_and_weight_scaling {L R : ℕ} (hR : 0 < R)
    (d : Axis) (B : Axis → Arc L) (width : ∀ i ≠ d, (B i).width≤10*R+1)
    {H w : ℝ} (hH : 0 ≤ H) (hw : 0 ≤ w) :
    let r := 10*R+1
    let S := chamberSliceLengthBound d B
    (chamberNativeRecordBound L (max (8*r+10) (S+1)) 14 : ℝ) *
        (H/(Real.exp (-w))^(24*r+11*S)) ≤
      ((L : ℝ)^56 * (2 : ℝ)^(20636*R)) * (H * Real.exp (627*(R : ℝ)*w)) := by
  intro r S
  have slim : S≤3*r := chamberSliceLengthBound_le d B r width
  have K : max (8*r+10) (S+1)≤80*R+18 := by
    dsimp only [r] at slim ⊢
    exact max_le (by omega) (by omega)
  have edges : 24*r+11*S≤627*R := by dsimp only [r] at slim ⊢; omega
  have records : (chamberNativeRecordBound L (max (8*r+10) (S+1)) 14 : ℝ) ≤
      (L : ℝ)^56 * (2 : ℝ)^(20636*R) := by
    exact_mod_cast chamberBridgeRecordBound_width L R _ hR K
  let k := 24*r+11*S
  have ratio : H/(Real.exp (-w))^k=H*Real.exp ((k : ℝ)*w) := by
    rw [← Real.exp_nat_mul,div_eq_mul_inv,← Real.exp_neg]
    congr 2
    ring
  have wk : (k : ℝ) ≤ 627*(R : ℝ) := by exact_mod_cast edges
  have rate := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right wk hw)
  rw [ratio]
  exact mul_le_mul records (mul_le_mul_of_nonneg_left rate hH)
    (mul_nonneg hH (Real.exp_pos _).le) (by positivity)

theorem chamberBridge_energy_coefficient_scaling {L R : ℕ} (hR : 0 < R)
    (d : Axis) (B : Axis → Arc L) (width : ∀ i ≠ d, (B i).width≤10*R+1)
    {H w g : ℝ} (hH : 0 ≤ H) (hw : 0 ≤ w) (hg : 0 < g) :
    let N : ℕ := 448*L^10
    let r := 10*R+1
    let S := chamberSliceLengthBound d B
    let cap := (chamberNativeRecordBound L (max (8*r+10) (S+1)) 14 : ℝ) *
      (H/(Real.exp (-w))^(24*r+11*S))
    2*(N : ℝ)^2*cap/g ≤
      (401408*(L : ℝ)^76*(2 : ℝ)^(20636*R)*Real.exp (627*(R : ℝ)*w))*(H/g) := by
  intro N r S cap
  have compare := chamberBridge_record_and_weight_scaling hR d B width hH hw
  calc
    _ ≤ 2*(N : ℝ)^2*(((L : ℝ)^56*(2 : ℝ)^(20636*R))*(H*Real.exp (627*(R : ℝ)*w)))/g :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left compare (by positivity)) hg.le
    _ = _ := by
      dsimp only [N]
      push_cast
      ring

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberBridgeScaling

-- P1 SOURCE PaperA.RelayChamberConnectedSets block
/-
module

public import PaperA.RelayChamberTrackBoundary
public import PaperA.RelayChamberWalkRecords

/-! Small connected vertex sets can be assembled into one record cover.
Each declared set retains its actual native paths. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising.StaticWinding

variable {L : ℕ} [NeZero L]

structure ChamberConnectedSet (L : ℕ) [NeZero L] (K : ℕ) where
  vertices : Finset (Vertex L)
  root : Vertex L
  root_mem : root ∈ vertices
  small : vertices.card ≤ K
  connected : ∀ v ∈ vertices, Relation.ReflTransGen
    (fun a b => a ∈ vertices ∧ b ∈ vertices ∧ chamberNativeRecordStar a b) root v

def ChamberConnectedSet.widen {K W : ℕ} (C : ChamberConnectedSet L K) (le : K ≤ W) : ChamberConnectedSet L W :=
  ⟨C.vertices,C.root,C.root_mem,C.small.trans le,C.connected⟩

def ChamberConnectedSet.singleton (K : ℕ) (size : 1 ≤ K) (v : Vertex L) : ChamberConnectedSet L K :=
  ⟨{v},v,by simp,by simpa using size,fun u hu => (Finset.mem_singleton.mp hu).symm ▸ Relation.ReflTransGen.refl⟩

def ChamberConnectedSet.join {K W : ℕ} (P : ChamberConnectedSet L K) (Q : ChamberConnectedSet L W)
    (near : chamberNativeRecordStar P.root Q.root) : ChamberConnectedSet L (K+W) := by
  let U := P.vertices ∪ Q.vertices
  have onP : P.vertices ⊆ U := Finset.subset_union_left
  have onQ : Q.vertices ⊆ U := Finset.subset_union_right
  let connected (a b : Vertex L) := a ∈ U ∧ b ∈ U ∧ chamberNativeRecordStar a b
  have pl (a b : Vertex L) (h : a ∈ P.vertices ∧ b ∈ P.vertices ∧ chamberNativeRecordStar a b) : connected a b :=
    ⟨onP h.1,onP h.2.1,h.2.2⟩
  have qr (a b : Vertex L) (h : a ∈ Q.vertices ∧ b ∈ Q.vertices ∧ chamberNativeRecordStar a b) : connected a b :=
    ⟨onQ h.1,onQ h.2.1,h.2.2⟩
  have cross : Relation.ReflTransGen connected P.root Q.root := .single ⟨onP P.root_mem,onQ Q.root_mem,near⟩
  refine ⟨U,P.root,onP P.root_mem,(Finset.card_union_le _ _).trans (Nat.add_le_add P.small Q.small),?_⟩
  intro v hv
  rcases Finset.mem_union.mp hv with left | right
  · exact Relation.ReflTransGen.mono pl _ _ (P.connected v left)
  · exact cross.trans (Relation.ReflTransGen.mono qr _ _ (Q.connected v right))

def chamberTrackConnectedSet (hL : 5 ≤ L) (B : Axis → Arc L) (x : Vertex L) (R : ℕ)
    (inside : ∀ i, (B i).contains (x i)) (width : ∀ i, (B i).width ≤ R) : ChamberConnectedSet L (4*(R+1)+1) :=
  ⟨chamberConeTrack B x,x,chamberConeTrack_self B x,
    chamberConeTrack_card_le B x R (fun i => (inside i).trans (width i)),chamberConeTrack_native_connected hL B x⟩

theorem chamberConnectedSet_bond_mem {V E : Type*} [Fintype E] {G : Graph V E} {U : Finset V} {e : E}
    (u : G.src e ∈ U) (v : G.dst e ∈ U) : e ∈ chamberContainerBonds G U := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,v⟩

theorem chamberNativeRecordCover_of_connectedSets {K n : ℕ} (D : Finset (Bond L))
    (C : Fin n → ChamberConnectedSet L K)
    (cover : ∀ e ∈ D, ∃ j, e ∈ chamberContainerBonds (graph L) (C j).vertices) :
    chamberNativeRecordCover K n D :=
  ⟨fun j => (C j).vertices,fun j => (C j).root,fun j => (C j).root_mem,fun j => (C j).small,
    fun j => (C j).connected,cover⟩

theorem chamberNativeRecordCover_mono {K n : ℕ} {D E : Finset (Bond L)}
    (cover : chamberNativeRecordCover K n E) (sub : D ⊆ E) : chamberNativeRecordCover K n D := by
  obtain ⟨boxes,roots,hr,hsmall,paths,edges⟩ := cover
  exact ⟨boxes,roots,hr,hsmall,paths,fun e he => edges e (sub he)⟩

theorem chamberNativeRecordCover_union {K W n m : ℕ} {D E : Finset (Bond L)}
    (first : chamberNativeRecordCover K n D) (last : chamberNativeRecordCover W m E) :
    chamberNativeRecordCover (max K W) (n+m) (D ∪ E) := by
  obtain ⟨A,a,ar,asize,apath,aedge⟩ := first
  obtain ⟨B,b,br,bsize,bpath,bedge⟩ := last
  let front (i : Fin n) : ChamberConnectedSet L (max K W) :=
    ⟨A i,a i,ar i,(asize i).trans (le_max_left _ _),apath i⟩
  let back (i : Fin m) : ChamberConnectedSet L (max K W) :=
    ⟨B i,b i,br i,(bsize i).trans (le_max_right _ _),bpath i⟩
  apply chamberNativeRecordCover_of_connectedSets _ (Fin.addCases front back)
  intro e he
  rcases Finset.mem_union.mp he with le | ri
  · obtain ⟨i,hi⟩ := aedge e le
    exact ⟨i.castAdd m,by simpa [front] using hi⟩
  · obtain ⟨i,hi⟩ := bedge e ri
    exact ⟨i.natAdd n,by simpa [back] using hi⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberConnectedSets

-- P1 SOURCE PaperA.RelayChamberCorrelationRows block
/-
module

public import PaperA.RelayChamberCorrelationResponse
public import Mathlib.Topology.Order.Lattice

/-! Propagate the critical row estimates to the short reflected window.
The hypotheses are only row estimates at the central parameter. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

private def graphResponseMajorant (G : Graph V E) (t : ℝ) (s z : V) : ℝ :=
  ∑ e, (graphNaturalCorrelation G t s (G.src e)*graphNaturalCorrelation G t (G.dst e) z +
    graphNaturalCorrelation G t s (G.dst e)*graphNaturalCorrelation G t (G.src e) z)

private theorem graphNaturalCorrelation_increment (G : Graph V E) {h t : ℝ} (ht : h ≤ t) (s z : V) :
    graphNaturalCorrelation G t s z-graphNaturalCorrelation G h s z ≤
      (t-h)*graphResponseMajorant G t s z := by
  rcases ht.eq_or_lt with same | order
  · subst t
    simp
  have diff : Differentiable ℝ (fun u => graphNaturalCorrelation G u s z) :=
    fun u => (graphNaturalCorrelation_response G u s z).choose_spec.1.differentiableAt
  obtain ⟨u,hu,slope⟩ := exists_deriv_eq_slope (f := fun u => graphNaturalCorrelation G u s z) order
    diff.continuous.continuousOn diff.differentiableOn
  obtain ⟨d,hd,cap⟩ := graphNaturalCorrelation_response G u s z
  have growth : graphResponseMajorant G u s z ≤ graphResponseMajorant G t s z := by
    unfold graphResponseMajorant
    apply Finset.sum_le_sum
    intro e _
    have product (a b : V) :
        graphNaturalCorrelation G u s a*graphNaturalCorrelation G u b z ≤
          graphNaturalCorrelation G t s a*graphNaturalCorrelation G t b z :=
      mul_le_mul (graphNaturalCorrelation_mono G s a hu.2.le) (graphNaturalCorrelation_mono G b z hu.2.le)
        (graphNaturalCorrelation_nonneg G u _ _) (graphNaturalCorrelation_nonneg G t _ _)
    exact add_le_add (product _ _) (product _ _)
  rw [hd.deriv] at slope
  exact ((div_le_iff₀ (sub_pos.mpr order)).mp (slope ▸ cap.trans growth)).trans_eq (mul_comm _ _)

private theorem sum_endpoint_values (G : Graph V E) (f : V → ℝ) :
    (∑ e, (f (G.src e)+f (G.dst e))) = ∑ s, (chamberIncidentDegree G s : ℝ)*f s := by
  rw [Finset.sum_add_distrib,← Fintype.sum_fiberwise' G.src f,← Fintype.sum_fiberwise' G.dst f,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,chamberIncidentDegree,Nat.cast_add]
  ring

private theorem weightedResponse_le (G : Graph V E) (t : ℝ) (s : V) (w : V → ℝ)
    {D A Q : ℝ} (degree : ∀ v, (chamberIncidentDegree G v : ℝ) ≤ D)
    (row : (∑ z, graphNaturalCorrelation G t s z) ≤ A) (hnD : 0 ≤ D) (hnQ : 0 ≤ Q)
    (cross : ∀ u, ∑ z, w z*graphNaturalCorrelation G t u z ≤ Q) :
    (∑ z, w z*graphResponseMajorant G t s z) ≤ Q*(D*A) := by
  let C := graphNaturalCorrelation G t
  have collected :
      (∑ z, w z*graphResponseMajorant G t s z) =
        ∑ e, (C s (G.src e)*(∑ z, w z*C (G.dst e) z) + C s (G.dst e)*(∑ z, w z*C (G.src e) z)) := by
    simp only [graphResponseMajorant,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    unfold C
    ring
  rw [collected]
  calc
    _ ≤ Q*(∑ e, (C s (G.src e)+C s (G.dst e))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      have first := mul_le_mul_of_nonneg_left (cross (G.dst e)) (graphNaturalCorrelation_nonneg G t s (G.src e))
      have second := mul_le_mul_of_nonneg_left (cross (G.src e)) (graphNaturalCorrelation_nonneg G t s (G.dst e))
      exact (add_le_add first second).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_endpoint_values]
      apply mul_le_mul_of_nonneg_left _ hnQ
      calc
        _ ≤ D*∑ z, C s z := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (degree z) (graphNaturalCorrelation_nonneg G t s z)
        _ ≤ _ := mul_le_mul_of_nonneg_left row hnD

/-- Finite graph row comparison from a single reference parameter. The
window size is inversely proportional to the reference maximal row sum. -/
theorem graphNaturalCorrelation_squaredRows_of_center [Nonempty V] (G : Graph V E)
    {h δ D A B : ℝ} (hD : 0 ≤ D) (hA : 0 < A) (hB : 0 ≤ B)
    (degree : ∀ v, (chamberIncidentDegree G v : ℝ) ≤ D) (narrow : 8*δ*D*A ≤ 1)
    (centerRows : ∀ s, ∑ z, graphNaturalCorrelation G h s z ≤ A)
    (centerSquares : ∀ s, ∑ z, graphNaturalCorrelation G h s z ^ 2 ≤ B) :
    ∀ t ∈ Set.Icc (h-δ) (h+δ), ∀ s, ∑ z, graphNaturalCorrelation G t s z ^ 2 ≤ 2*B := by
  let C := graphNaturalCorrelation G
  let a (t : ℝ) := (Finset.univ : Finset V).sup' Finset.univ_nonempty (fun s => ∑ z, C t s z)
  have row (t : ℝ) (s : V) : (∑ z, C t s z) ≤ a t :=
    Finset.le_sup' (fun v : V => ∑ z, C t v z) (Finset.mem_univ s)
  have witness (t : ℝ) : ∃ s, a t = ∑ z, C t s z := by
    obtain ⟨s,_,hs⟩ := (Finset.univ : Finset V).exists_mem_eq_sup' Finset.univ_nonempty (fun s => ∑ z, C t s z)
    exact ⟨s,hs⟩
  have a_nonneg (t : ℝ) : 0 ≤ a t := by
    obtain ⟨s,hs⟩ := witness t
    exact hs ▸ Finset.sum_nonneg fun z _ => graphNaturalCorrelation_nonneg G t s z
  have a_cont : Continuous a := by
    apply Continuous.finset_sup'_apply
    intro s _
    exact continuous_finsetSum _ (fun z _ =>
      continuous_iff_continuousAt.mpr fun t =>
        (graphNaturalCorrelation_response G t s z).choose_spec.1.continuousAt)
  have a_h : a h ≤ A := by
    obtain ⟨s,hs⟩ := witness h
    exact hs ▸ centerRows s
  have a_bound (t : ℝ) (ht : h ≤ t) (cap : t ≤ h+δ) : a t < 2*A := by
    by_contra! reached
    obtain ⟨u,hu,hit⟩ := intermediate_value_Icc ht a_cont.continuousOn
      (show 2*A ∈ Set.Icc (a h) (a t) from ⟨a_h.trans (by linarith),reached⟩)
    obtain ⟨s,hs⟩ := witness u
    have d := Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (fun z _ => graphNaturalCorrelation_increment G hu.1 s z)
    change (∑ z, (C u s z-C h s z)) ≤ (∑ z, (u-h)*graphResponseMajorant G u s z) at d
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← hs] at d
    have major := weightedResponse_le G u s (fun _ => 1) degree (row u s) hD (a_nonneg u)
      (fun y => by simpa only [one_mul] using row u y)
    simp only [one_mul,hit] at major
    have incr := d.trans (mul_le_mul_of_nonneg_left major (sub_nonneg.mpr hu.1))
    have width : u-h ≤ δ := by linarith only [hu.2,cap]
    have prod := mul_le_mul_of_nonneg_right width (show 0 ≤ (2*A)*(D*(2*A)) by positivity)
    have small := mul_le_mul_of_nonneg_right narrow hA.le
    rw [hit] at incr
    nlinarith only [incr,prod,small,centerRows s,hA]
  intro t ht s
  by_cases left : t ≤ h
  · exact (Finset.sum_le_sum fun z _ =>
      pow_le_pow_left₀ (graphNaturalCorrelation_nonneg G t s z) (graphNaturalCorrelation_mono G s z left) 2).trans
      ((centerSquares s).trans (by linarith))
  have right : h ≤ t := le_of_lt (lt_of_not_ge left)
  let q := (Finset.univ : Finset V).sup' Finset.univ_nonempty (fun s => ∑ z, C t s z ^ 2)
  have q_rows (v : V) : (∑ z, C t v z ^ 2) ≤ q :=
    Finset.le_sup' (fun u : V => ∑ z, C t u z ^ 2) (Finset.mem_univ v)
  obtain ⟨v,_,hq⟩ := (Finset.univ : Finset V).exists_mem_eq_sup' Finset.univ_nonempty
    (fun s => ∑ z, C t s z ^ 2)
  change q = _ at hq
  have qn : 0 ≤ q := by rw [hq]; exact Finset.sum_nonneg fun z _ => sq_nonneg _
  have row_v := (row t v).trans (a_bound t right ht.2).le
  have wResponse := weightedResponse_le G t v (C t v) degree row_v hD qn (by
    intro u
    have entry (z : V) : C t v z*C t u z ≤ ((C t v z)^2+(C t u z)^2)/2 := by
      nlinarith only [sq_nonneg (C t v z-C t u z)]
    calc
      _ ≤ ∑ z, ((C t v z)^2+(C t u z)^2)/2 := Finset.sum_le_sum fun z _ => entry z
      _ ≤ q := by
        rw [← Finset.sum_div,Finset.sum_add_distrib]
        linarith only [q_rows v,q_rows u])
  have entry (z : V) :
      C t v z ^ 2-C h v z ^ 2 ≤ (2*(t-h))*(C t v z*graphResponseMajorant G t v z) := by
    have incr := graphNaturalCorrelation_increment G right v z
    have mono := graphNaturalCorrelation_mono G v z right
    have neg := mul_nonneg (sub_nonneg.mpr mono) (sub_nonneg.mpr mono)
    have upper := mul_le_mul_of_nonneg_right incr
      (show 0 ≤ 2*C t v z from mul_nonneg (by norm_num) (graphNaturalCorrelation_nonneg G t v z))
    change 0 ≤ (C t v z-C h v z)*(C t v z-C h v z) at neg
    change (C t v z-C h v z)*(2*C t v z) ≤ _ at upper
    nlinarith only [neg,upper]
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun z _ => entry z)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← hq] at sum
  have big := sum.trans (mul_le_mul_of_nonneg_left wResponse (by linarith only [right] : 0 ≤ 2*(t-h)))
  have width : t-h ≤ δ := by linarith only [ht.2]
  have replace := mul_le_mul_of_nonneg_right width (show 0 ≤ 2*(q*(D*(2*A))) by positivity)
  have small := mul_le_mul_of_nonneg_right narrow qn
  exact (q_rows s).trans (by nlinarith only [big,replace,small,centerSquares v])

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.RelayChamberCorrelationRows

-- P1 SOURCE PaperA.RelayChamberCriticalInfraredGap block
/-
module

public import PaperA.RelayChamberCriticalFiberGap
public import PaperA.RelayChamberCriticalInfraredRows

/-! Spectral readout for Appendix O.1 with the pointwise critical
infrared upper bound as the external analytic input. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open Filter PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Relay PaperA.PauliSlabScan
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber

/-- The mass-free signed bound at every admissible radius on the cold
side. The radius range supplies the room needed by the chamber layout. -/
theorem nativePinched_signed_gap_coldWindow_of_criticalInfraredAtOrigin
    {L R : ℕ} [NeZero L] (hL : 5 ≤ L) (hR : 0 < R) (radius : 20*R ≤ L)
    {K₀ K C c₁ g : ℝ} (h₀ : 0 < K₀) (low : K₀ ≤ K) (high : K ≤ plusCriticalCoupling)
    (hC : 0 ≤ C) (infrared : CriticalInfraredAtOrigin4 C)
    (width : 64*(720*(1+4*C))*(chamberPhysicalWindowFactor K₀*c₁) ≤ 1)
    (window : (plusCriticalCoupling-K)*(R : ℝ)^2 ≤ c₁) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => nativeXiPaperPenalty K)
      (fun _ => nativeXiPaperPenalty K) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let w := nativeXiPaperPenalty K
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    let W := nativeXiPaperPenalty K₀
    let B := 320*(1+4*C)^2
    let C₀ := 20850+639*W+6*(162+648*(2*B))*(chamberPhysicalWindowFactor K₀*c₁)^2
    (g*Real.exp (-(C₀*criticalChamberCost L R))) * (∑ s, sys.π s * (f s)^2) ≤ sys.energy f := by
  have room : 10*R+2<L := by omega
  have hK := h₀.trans_le low
  have activity : Real.tanh K₀ ≤ Real.tanh K := by
    simpa only [nativeXiPaperPenalty_activity hK] using native_xi_paper_activity_lower h₀ low
  have hW : nativeXiPaperPenalty K ≤ nativeXiPaperPenalty K₀ :=
    neg_le_neg (Real.log_le_log (native_xi_positive_tanh h₀) activity)
  have rows := plusCriticalCube_rows_of_infrared (by positivity : 0 < 1+4*C)
    (criticalInfraredUpper4_of_atOrigin hC infrared) R hR
  exact nativePinched_signed_gap_cold_plusCriticalPhysicalWindow_of_centerRows hL hR room h₀ low high
    (by positivity : 0 < 720*(1+4*C)) (by positivity : 0 ≤ 320*(1+4*C)^2) width window
    (fun s => (rows s).1) (fun s => (rows s).2) hW hg base χ nonzero rates floor f

theorem nativeLogicalFiberGap_ge_coldWindow_of_criticalInfrared_eventually
    {K₀ C c γ : ℝ} (h₀ : 0 < K₀) (h₀c : K₀ < plusCriticalCoupling)
    (hC : 0 < C) (hγ : 0 < γ) (infrared : CriticalInfraredUpper4 C)
    (width : 64*(720*C)*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh plusCriticalCoupling))) ≤ 1) :
    let W := nativeXiPaperPenalty K₀
    let B := 320*C^2
    let C₀ := 20850+639*W+6*(162+648*(2*B))*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh plusCriticalCoupling)))^2
    ∀ᶠ n : ℕ in atTop, ∀ hN : 5 ≤ n, ∀ [NeZero n],
      ∀ w ∈ Set.Icc plusCriticalPenalty (plusCriticalPenalty+c/((n : ℝ)*Real.log n)),
        referenceRateFloor w γ * Real.exp (-(6*C₀*Real.sqrt ((n : ℝ)*Real.log n))) ≤
          nativeLogicalFiberGap hN w γ :=
  nativeLogicalFiberGap_ge_coldWindow_of_uniform_centerRows_eventually h₀ h₀c
    (by positivity : 0 < 720*C) (by positivity : 0 ≤ 320*C^2) hγ width
    (fun R hR s => (plusCriticalCube_rows_of_infrared hC infrared R hR s).1)
    (fun R hR s => (plusCriticalCube_rows_of_infrared hC infrared R hR s).2)

theorem nativeLogicalFiberGap_ge_coldWindow_of_criticalInfraredAtOrigin_eventually
    {K₀ C c γ : ℝ} (h₀ : 0 < K₀) (h₀c : K₀ < plusCriticalCoupling)
    (hC : 0 ≤ C) (hγ : 0 < γ) (infrared : CriticalInfraredAtOrigin4 C)
    (width : 64*(720*(1+4*C))*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh plusCriticalCoupling))) ≤ 1) :
    let W := nativeXiPaperPenalty K₀
    let B := 320*(1+4*C)^2
    let C₀ := 20850+639*W+6*(162+648*(2*B))*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh plusCriticalCoupling)))^2
    ∀ᶠ n : ℕ in atTop, ∀ hN : 5 ≤ n, ∀ [NeZero n],
      ∀ w ∈ Set.Icc plusCriticalPenalty (plusCriticalPenalty+c/((n : ℝ)*Real.log n)),
        referenceRateFloor w γ * Real.exp (-(6*C₀*Real.sqrt ((n : ℝ)*Real.log n))) ≤
          nativeLogicalFiberGap hN w γ :=
  nativeLogicalFiberGap_ge_coldWindow_of_criticalInfrared_eventually h₀ h₀c
    (by positivity : 0 < 1+4*C) hγ (criticalInfraredUpper4_of_atOrigin hC infrared) width

/-- The gap conclusion of Appendix O.1, with positive constants common
to the whole cold penalty interval. -/
theorem nativeLogicalFiberGap_ge_coldWindow_of_criticalInfraredAtOrigin
    {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) (infrared : CriticalInfraredAtOrigin4 C) :
    ∃ c > (0 : ℝ), ∃ g > (0 : ℝ), ∃ exponent > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ hN : 5 ≤ n, ∀ [NeZero n],
        ∀ w ∈ Set.Icc plusCriticalPenalty (plusCriticalPenalty+c/((n : ℝ)*Real.log n)),
          g*Real.exp (-(exponent*Real.sqrt ((n : ℝ)*Real.log n))) ≤ nativeLogicalFiberGap hN w γ := by
  let K₀ := plusCriticalCoupling/2
  let W := nativeXiPaperPenalty K₀
  let D := 1-Real.tanh plusCriticalCoupling
  let A := 720*(1+4*C)
  let B := 320*(1+4*C)^2
  let M := chamberPhysicalWindowFactor K₀
  let c := D/(128*A*M)
  let g := referenceRateFloor (plusCriticalPenalty+c) γ
  let exponent := 6*(20850+639*W+6*(162+648*(2*B))*(M*(c/D))^2)
  have h₀ : 0 < K₀ := div_pos plusCriticalCoupling_pos (by norm_num)
  have h₀c : K₀ < plusCriticalCoupling := by
    unfold K₀
    linarith only [plusCriticalCoupling_pos]
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hW : 0 < W := nativeXiPaperPenalty_pos h₀
  have hD : 0 < D := sub_pos.mpr (Real.tanh_lt_one _)
  have hM : 0 < M := by
    have e : 0 < Real.exp (2*K₀)-1 := sub_pos.mpr
      (by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show 0 < 2*K₀ by positivity))
    unfold M chamberPhysicalWindowFactor
    positivity
  have hc : 0 < c := div_pos hD (by positivity)
  have hg : 0 < g := mul_pos hγ (PaperA.PairChainSurvival.gw_bounds _).1
  have hExponent : 0 < exponent := by unfold exponent; positivity
  have width : 64*A*(M*(c/D)) ≤ 1 := by
    have half : 64*A*(M*(c/D)) = (1 : ℝ)/2 := by
      unfold c
      field_simp [hA.ne',hM.ne',hD.ne']
      ring
    rw [half]
    norm_num
  have gap := nativeLogicalFiberGap_ge_coldWindow_of_criticalInfraredAtOrigin_eventually h₀ h₀c hC hγ infrared width
  have large : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine ⟨c,hc,g,hg,exponent,hExponent,?_⟩
  filter_upwards [large,gap] with n big bound hN nz w hw
  have nOne : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have logLarge : 1 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) big
  have ell : 1 ≤ (n : ℝ)*Real.log n := one_le_mul_of_one_le_of_one_le nOne logLarge
  have wCap : w ≤ plusCriticalPenalty+c :=
    hw.2.trans (add_le_add le_rfl (div_le_self hc.le ell))
  have floor : g ≤ referenceRateFloor w γ := by
    unfold g referenceRateFloor PaperA.PairChainSurvival.gw
    apply mul_le_mul_of_nonneg_left _ hγ.le
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith only [wCap]))
  have actual := bound hN w hw
  exact (mul_le_mul_of_nonneg_right floor (Real.exp_pos _).le).trans actual

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberCriticalInfraredGap

-- P1 SOURCE PaperA.RelayChamberCriticalInfraredRows block
/-
module

public import PaperA.RelayChamberCanonicalCriticalGap
public import PaperA.IsingOrderedMemory

/-! Derive the two critical free-cube row estimates from the
pointwise four-dimensional critical infrared bound. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.Ising.FreeLatticeBox
open PaperA.Ising.Torus

def latticeSupSeparation (u v : LatticeVertex) : ℕ :=
  Finset.univ.sup fun i : Axis => (u i-v i).natAbs

/-- External input corresponding to the critical upper bound (1.6)
cited in the manuscript. The addition of one includes the diagonal. -/
def CriticalInfraredUpper4 (C : ℝ) : Prop :=
  ∀ u v : LatticeVertex,
    freeLimitPair (Real.tanh plusCriticalCoupling) u v ≤ C/((latticeSupSeparation u v : ℝ)+1)^2

/-- The nonzero-displacement, origin-based statement of (1.6) at the
actual four-dimensional critical coupling. -/
def CriticalInfraredAtOrigin4 (C : ℝ) : Prop :=
  ∀ z : LatticeVertex, z ≠ 0 →
    freeLimitCorrelation (Real.tanh plusCriticalCoupling) z ≤ C/(latticeSupSeparation z 0 : ℝ)^2

theorem criticalInfraredUpper4_of_atOrigin {C : ℝ} (hC : 0 ≤ C)
    (infrared : CriticalInfraredAtOrigin4 C) : CriticalInfraredUpper4 (1+4*C) := by
  intro u v
  let x := Real.tanh plusCriticalCoupling
  have xPos : 0 ≤ x := (native_xi_positive_tanh plusCriticalCoupling_pos).le
  have xCap : x ≤ 1 := (Real.tanh_lt_one _).le
  by_cases same : u = v
  · subst v
    have d : latticeSupSeparation u u = 0 := by simp [latticeSupSeparation]
    rw [d]
    simp only [Nat.cast_zero,zero_add,one_pow,div_one]
    exact (freeLimitPair_le_one xPos xCap u u).trans (by linarith only [hC])
  have dPos : 0 < latticeSupSeparation u v := by
    by_contra! h
    apply same
    funext j
    have term := (Finset.le_sup (f := fun i : Axis => (u i-v i).natAbs)
      (Finset.mem_univ j)).trans h
    omega
  have dist : latticeSupSeparation (u-v) 0 = latticeSupSeparation u v := by
    simp only [latticeSupSeparation,Pi.sub_apply,Pi.zero_apply,sub_zero]
  have read : freeLimitPair x u v = freeLimitCorrelation x (u-v) := by
    rw [freeLimitPair_symm x u v]
    simpa only [freeLimitCorrelation,add_neg_cancel,sub_eq_add_neg] using
      (freeLimitPair_translate xPos xCap v u (-v)).symm
  have native := infrared (u-v) (sub_ne_zero.mpr same)
  rw [dist] at native
  change freeLimitCorrelation x (u-v) ≤ _ at native
  rw [← read] at native
  refine native.trans ?_
  let d := (latticeSupSeparation u v : ℝ)
  have dn : 1 ≤ d := by
    change (1 : ℝ) ≤ (latticeSupSeparation u v : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt dPos)
  change C/d^2 ≤ (1+4*C)/(d+1)^2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have order : (d+1)^2 ≤ (2*d)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [dn]) 2
  have mul := mul_le_mul_of_nonneg_left order hC
  nlinarith only [mul,sq_nonneg d]

private def cubeTorusPoint {R : ℕ} (u : BoxVertex R) : Vertex (4*R+1) :=
  fun i => ⟨(u i).val,by have := (u i).isLt; omega⟩

private theorem cubeTorusPoint_injective {R : ℕ} : Function.Injective (cubeTorusPoint (R := R)) := by
  intro u v eq
  funext i
  exact Fin.ext (congrArg (fun a : Fin (4*R+1) => a.val) (congrFun eq i))

private theorem torus_coordDistance_of_short_order {L : ℕ} [NeZero L]
    (a b : Fin L) (hab : a ≤ b) (hshort : 2*(b.val-a.val)<L) :
    coordDistance a b = b.val-a.val := by
  by_cases same : a=b
  · subst b
    simp
  · have hlt : a.val < b.val := lt_of_le_of_ne hab (fun h => same (Fin.ext h))
    unfold coordDistance cycleNorm
    rw [neg_sub,Fin.sub_val_of_le hab,Fin.val_sub]
    rw [Nat.mod_eq_of_lt (by omega : L-b.val+a.val<L),min_eq_left (by omega)]

private theorem natAbs_sub_of_le {a b : ℕ} (h : a ≤ b) : Int.natAbs ((a : ℤ)-b) = b-a := by
  omega

private theorem natAbs_sub_of_ge {a b : ℕ} (h : b ≤ a) : Int.natAbs ((a : ℤ)-b) = a-b := by
  omega

private theorem cubeTorusCoordDistance {R : ℕ} (u v : BoxVertex R) (i : Axis) :
    coordDistance (cubeTorusPoint u i) (cubeTorusPoint v i) =
      (cubeLatticePoint R u i-cubeLatticePoint R v i).natAbs := by
  have up := (u i).isLt
  have vp := (v i).isLt
  have diff : cubeLatticePoint R u i-cubeLatticePoint R v i = ((u i).val : ℤ)-(v i).val := by
    change ((u i).val : ℤ)-R-(((v i).val : ℤ)-R) = _
    ring
  rw [diff]
  rcases le_total (u i).val (v i).val with ord | ord
  · rw [natAbs_sub_of_le ord]
    exact torus_coordDistance_of_short_order _ _ ord (by
      change 2*((v i).val-(u i).val)<4*R+1
      omega)
  · rw [natAbs_sub_of_ge ord,coordDistance_symm]
    exact torus_coordDistance_of_short_order _ _ ord (by
      change 2*((u i).val-(v i).val)<4*R+1
      omega)

private theorem cubeSeparation_le {R : ℕ} (s z : BoxVertex R) :
    latticeSupSeparation (cubeLatticePoint R s) (cubeLatticePoint R z) ≤ 2*R := by
  unfold latticeSupSeparation
  apply Finset.sup_le
  intro i _
  have sr := (s i).isLt
  have zr := (z i).isLt
  have diff : cubeLatticePoint R s i-cubeLatticePoint R z i = ((s i).val : ℤ)-(z i).val := by
    change ((s i).val : ℤ)-R-(((z i).val : ℤ)-R) = _
    ring
  rw [diff]
  rcases le_total (s i).val (z i).val with ord | ord
  · rw [natAbs_sub_of_le ord]
    omega
  · rw [natAbs_sub_of_ge ord]
    omega

private theorem cubeShell_card_le {R k : ℕ} (s : BoxVertex R) (hk : k ≤ 2*R) :
    ((Finset.univ.filter fun z : BoxVertex R =>
      latticeSupSeparation (cubeLatticePoint R s) (cubeLatticePoint R z) = k).card : ℝ) ≤
        80*((k : ℝ)+1)^3 := by
  let S := Finset.univ.filter fun z : BoxVertex R =>
    latticeSupSeparation (cubeLatticePoint R s) (cubeLatticePoint R z) = k
  let u := cubeTorusPoint s
  have ball (z : BoxVertex R) (j : ℕ) :
      cubeTorusPoint z ∈ supBall u j ↔ latticeSupSeparation (cubeLatticePoint R s) (cubeLatticePoint R z) ≤ j := by
    rw [mem_supBall]
    unfold latticeSupSeparation
    simp only [u,cubeTorusCoordDistance,Finset.sup_le_iff,Finset.mem_univ,true_implies]
  by_cases zero : k=0
  · subst k
    have card : S.card ≤ (supBall u 0).card :=
      Finset.card_le_card_of_injOn cubeTorusPoint
        (fun z hz => (ball z 0).mpr ((Finset.mem_filter.mp hz).2.le))
        cubeTorusPoint_injective.injOn
    rw [supBall_card u (by omega : 2*0<4*R+1)] at card
    have real : (S.card : ℝ) ≤ 1 := by exact_mod_cast card
    simpa only [Nat.cast_zero,zero_add,one_pow,mul_one] using real.trans (by norm_num : (1 : ℝ) ≤ 80)
  have card : S.card ≤ (supShell u k).card := by
    apply Finset.card_le_card_of_injOn cubeTorusPoint _ cubeTorusPoint_injective.injOn
    intro z hz
    have dist := (Finset.mem_filter.mp hz).2
    exact Finset.mem_sdiff.mpr ⟨(ball z k).mpr dist.le,fun h => by
      have near := (ball z (k-1)).mp h
      rw [dist] at near
      omega⟩
  have real : (S.card : ℝ) ≤ ((supShell u k).card : ℝ) := by exact_mod_cast card
  rw [supShell_card_real u (by omega) (by omega)] at real
  apply real.trans
  unfold GibbsRegional.shell
  have kn : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  nlinarith only [kn,pow_nonneg kn 2,pow_nonneg kn 3]

private theorem weightedCubeShell_sum {R : ℕ} (s : BoxVertex R) (w : ℕ → ℝ)
    (wn : ∀ k, 0 ≤ w k) :
    (∑ z : BoxVertex R, w (latticeSupSeparation (cubeLatticePoint R s) (cubeLatticePoint R z))) ≤
      ∑ k ∈ Finset.range (2*R+1), (80*((k : ℝ)+1)^3)*w k := by
  let dist (z : BoxVertex R) := latticeSupSeparation (cubeLatticePoint R s) (cubeLatticePoint R z)
  have range (z : BoxVertex R) (_ : z ∈ Finset.univ) : dist z ∈ Finset.range (2*R+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (cubeSeparation_le s z))
  change (∑ z : BoxVertex R, w (dist z)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to range]
  apply Finset.sum_le_sum
  intro k hk
  let S := Finset.univ.filter fun z : BoxVertex R => dist z = k
  change (∑ z ∈ S, w (dist z)) ≤ _
  have sum : (∑ z ∈ S, w (dist z)) = (S.card : ℝ)*w k := by
    calc
      _ = ∑ _z ∈ S, w k := Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
      _ = _ := by simp
  rw [sum]
  exact mul_le_mul_of_nonneg_right (cubeShell_card_le s (by simpa using hk)) (wn k)

private theorem sum_inv_succ_le_log (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), (1 : ℝ)/((k : ℝ)+1)) ≤ 1+Real.log ((N : ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have p : 0 < (n : ℝ)+1 := by positivity
    have q : 0 < (n : ℝ)+1+1 := by positivity
    have bound := Real.log_le_sub_one_of_pos (div_pos p q)
    rw [Real.log_div p.ne' q.ne'] at bound
    push_cast
    have step : 1/((n : ℝ)+1+1) ≤ Real.log ((n : ℝ)+1+1)-Real.log ((n : ℝ)+1) := by
      have eq : ((n : ℝ)+1)/((n : ℝ)+1+1)-1 = -(1/((n : ℝ)+1+1)) := by
        field_simp [q.ne']
        ring
      rw [eq] at bound
      linarith only [bound]
    linarith only [ih,step]

theorem plusCriticalCube_rows_of_infrared {C : ℝ} (hC : 0 < C) (infrared : CriticalInfraredUpper4 C)
    (R : ℕ) (hR : 0 < R) (s : BoxVertex R) :
    (∑ z : BoxVertex R, cubeCorrelation (Real.tanh plusCriticalCoupling) R s z) ≤ 720*C*(R : ℝ)^2 ∧
    (∑ z : BoxVertex R, cubeCorrelation (Real.tanh plusCriticalCoupling) R s z ^ 2) ≤
      320*C^2*Real.log ((R : ℝ)+1) := by
  let x := Real.tanh plusCriticalCoupling
  let dist (z : BoxVertex R) := latticeSupSeparation (cubeLatticePoint R s) (cubeLatticePoint R z)
  have rn : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have xPos : 0 < x := native_xi_positive_tanh plusCriticalCoupling_pos
  have xn : x ≤ 1 := (Real.tanh_lt_one _).le
  have point (z : BoxVertex R) : cubeCorrelation x R s z ≤ C / ((dist z : ℝ)+1)^2 :=
    (cubeCorrelation_le_freeLimitPair xPos.le xn R s z).trans (infrared _ _)
  have pointSq (z : BoxVertex R) : cubeCorrelation x R s z ^ 2 ≤ C^2 / ((dist z : ℝ)+1)^4 := by
    have nn : 0 ≤ cubeCorrelation x R s z := sourceCorrelation_nonneg _ _ (fun _ => xPos.le) _ _
    exact (pow_le_pow_left₀ nn (point z) 2).trans_eq (by rw [div_pow,← pow_mul])
  constructor
  · have bound := weightedCubeShell_sum s (fun k => C/((k : ℝ)+1)^2) (fun k => by positivity)
    have reduced : (∑ k ∈ Finset.range (2*R+1), (80*((k : ℝ)+1)^3)*(C/((k : ℝ)+1)^2)) =
        ∑ k ∈ Finset.range (2*R+1), (80*C)*((k : ℝ)+1) := by
      exact Finset.sum_congr rfl fun k _ => by field_simp
    rw [reduced] at bound
    refine (Finset.sum_le_sum fun z _ => point z).trans (bound.trans ?_)
    calc
      _ ≤ ∑ _k ∈ Finset.range (2*R+1), (80*C)*(2*(R : ℝ)+1) := by
        apply Finset.sum_le_sum
        intro k hk
        have cap : (k : ℝ) ≤ 2*(R : ℝ) := by exact_mod_cast (show k ≤ 2*R by simpa using hk)
        exact mul_le_mul_of_nonneg_left (by linarith only [cap]) (by positivity)
      _ = (80*C)*(2*(R : ℝ)+1)^2 := by simp; ring
      _ ≤ _ := by
        have cap : (2*(R : ℝ)+1)^2 ≤ (3*(R : ℝ))^2 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [rn]) 2
        nlinarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ 80*C by positivity)]
  · have bound := weightedCubeShell_sum s (fun k => C^2/((k : ℝ)+1)^4) (fun k => by positivity)
    have reduced : (∑ k ∈ Finset.range (2*R+1), (80*((k : ℝ)+1)^3)*(C^2/((k : ℝ)+1)^4)) =
        (80*C^2)*∑ k ∈ Finset.range (2*R+1), 1/((k : ℝ)+1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by field_simp
    rw [reduced] at bound
    have harmonic := sum_inv_succ_le_log (2*R)
    have logCap : 1+Real.log (2*(R : ℝ)+1) ≤ 4*Real.log ((R : ℝ)+1) := by
      have twice := Real.log_le_log (show 0 < 2*(R : ℝ)+1 by positivity)
        (show 2*(R : ℝ)+1 ≤ ((R : ℝ)+1)^2 by nlinarith only [sq_nonneg (R : ℝ)])
      rw [Real.log_pow] at twice
      push_cast at twice
      have half := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity)
      rw [Real.log_inv] at half
      norm_num at half
      have logLow := Real.log_le_log (by norm_num : (0 : ℝ)<2) (show (2 : ℝ) ≤ (R : ℝ)+1 by linarith only [rn])
      linarith only [twice,half,logLow]
    push_cast at harmonic
    refine (Finset.sum_le_sum fun z _ => pointSq z).trans (bound.trans ?_)
    exact (mul_le_mul_of_nonneg_left (harmonic.trans logCap) (show 0 ≤ 80*C^2 by positivity)).trans_eq (by ring)

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.RelayChamberCriticalInfraredRows

-- P1 SOURCE PaperA.RelayChamberCylinderJobs block
/-
module

public import PaperA.RelayChamberPairedPieces
public import PaperA.RelayEndpointFillingClass
public import PaperA.PauliSlabFilling

/-! The transverse arcs of the pair cylinder provide integer coordinates
for every chord and attachment supported there. Thus zero axial winding
of a rooted job implies zero winding in all four directions. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.Relay.Scan PaperA.Relay PaperA.PauliSlabFilling

variable {L : ℕ} [NeZero L]

theorem chamberCylinder_transverse_sheet_step (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (A : Finset (Bond L)) (inside : bondMaskChain A ∈ productChains (fun k => if k=d then none else some (B k)) 1)
    (i : Axis) (hi : i ≠ d) (e : Bond L) (he : e ∈ A) {u v : Vertex L}
    (ends : OrientedEnds (graph L) e u v) : bondSheetJump e u i = boxLiftSheets B v i-boxLiftSheets B u i := by
  let j := (bondAnchor e).1
  let a := (bondAnchor e).2
  let b := forwardVertex j a
  have localBond : edgeKey e.val ∈ (bondMaskChain A).support := by
    rw [bondMaskChain_support hL]
    exact Finset.mem_map.mpr ⟨e,he,rfl⟩
  have tilesLocal := (insideProduct_four_iff _ (tiles (edgeKey e.val))).mp
    (by simpa only [four_tiles] using (inside localBond).1) i
  simp only [hi,ite_false,insideAxis] at tilesLocal
  have coord : liftCoordinate (boxLiftSheets B) b i-liftCoordinate (boxLiftSheets B) a i =
      if i = j then 1 else 0 := by
    by_cases same : i = j
    · have move : insideTile (B i) (edge (a i)) := by
        simpa only [edgeKey_bond_anchor hL,native,tiles_four,Finset.mem_singleton,show i = (bondAnchor e).1 from same,
          ite_true] using tilesLocal
      subst i
      simp only [b,boxLift_coordinate,forwardVertex,Function.update_self,ite_true]
      rw [arc_offset_succ_of_inside_edge _ _ move]
      push_cast
      ring
    · simp only [b,boxLift_coordinate,forwardVertex,Function.update_of_ne same,ite_eq_right same,sub_self]
  have positive : positiveSheetJump e i = boxLiftSheets B b i-boxLiftSheets B a i := by
    have native := positiveSheetJump_signed_step hL e i
    change (↑(b i).val : ℤ) - (a i).val + (L : ℤ)*positiveSheetJump e i = _ at native
    have zero : (L : ℤ)*(positiveSheetJump e i-(boxLiftSheets B b i-boxLiftSheets B a i)) = 0 := by
      simp only [liftCoordinate] at coord
      simp only [mul_sub]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (by exact_mod_cast NeZero.ne L))
  have orient : OrientedEnds (graph L) e a b := by
    have h := anchoredBond_ends hL j a
    rwa [show bondOfAnchor hL j a = e from bondOfAnchor_bondAnchor hL e] at h
  have casesEnds : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    rcases orient with ⟨s,t⟩ | ⟨s,t⟩ <;> rcases ends with ⟨p,q⟩ | ⟨p,q⟩
    · exact Or.inl ⟨p.symm.trans s,q.symm.trans t⟩
    · exact Or.inr ⟨q.symm.trans t,p.symm.trans s⟩
    · exact Or.inr ⟨p.symm.trans s,q.symm.trans t⟩
    · exact Or.inl ⟨q.symm.trans t,p.symm.trans s⟩
  have forward : bondSheetJump e a i = boxLiftSheets B b i-boxLiftSheets B a i := by
    simpa [bondSheetJump,a] using positive
  rcases casesEnds with ⟨start,finish⟩ | ⟨start,finish⟩
  · simpa only [start,finish] using forward
  · rw [start,finish,bondSheetJump_symm hL orient,Pi.neg_apply,forward]
    ring

theorem chamberCylinder_job_zeroWinding (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (A : Finset (Bond L)) (inside : bondMaskChain A ∈ productChains (fun k => if k=d then none else some (B k)) 1)
    {root : Vertex L} (job : ChamberZeroAxialPiece A d root) : job.val.wind = 0 :=
  chamberZeroAxialPiece_zeroWinding job (fun i v => boxLiftSheets B v i)
    (fun i hi e he _ _ ends => chamberCylinder_transverse_sheet_step hL d B A inside i hi e he ends)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberCylinderJobs

-- P1 SOURCE PaperA.RelayChamberCylinderSupport block
/-
module

public import PaperA.RelayChamberSliceRootPaths
public import PaperA.RelayChamberCylinderJobs

/-! Relate the graph of the physical pair cylinder to its cubical chains.
The transverse gap excludes the missing edge of a full-width arc. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.Relay PaperA.Relay.Marked PaperA.Relay.Scan PaperA.PauliSlabFilling

variable {L : ℕ} [NeZero L]

theorem chamberPairCylinder_bond_endpoints (d : Axis) (B : Axis → Arc L)
    (e : Bond L) (he : e ∈ chamberPairCylinderBonds d B) :
    (graph L).src e ∈ chamberPairCylinder d B ∧ (graph L).dst e ∈ chamberPairCylinder d B :=
  (chamberPairCylinderBonds_iff d B e).mp he

theorem chamberPairCylinder_bondMask_local (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) (A : Finset (Bond L)) (sub : A ⊆ chamberPairCylinderBonds d B) :
    bondMaskChain A ∈ productChains (fun k => if k=d then none else some (B k)) 1 := by
  intro w hw
  rw [bondMaskChain_support hL] at hw
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hw
  change insideProduct (fun k => if k=d then none else some (B k)) (edgeKey e.val) ∧ degree (edgeKey e.val) = 1
  let j := (bondAnchor e).1
  let a := (bondAnchor e).2
  have fits := physical_anchor_endpoints hL e ((chamberPairCylinderBonds_iff d B e).mp (sub he))
  constructor
  · rw [← four_tiles (edgeKey e.val),insideProduct_four_iff]
    intro i
    by_cases free : i = d
    · simp [free,insideAxis]
    · have low := fits.1 i free
      have high := fits.2 i free
      rw [edgeKey_bond_anchor hL]
      simp only [free,ite_false,insideAxis,native,tiles_four,Finset.mem_singleton]
      by_cases eq : i = j
      · rw [ite_eq_left eq]
        apply inside_arc_edge_of_ends _ (room i free) _ low
        simpa [forwardVertex,eq,j,a] using high
      · rw [ite_eq_right eq]
        exact low
  · rw [edgeKey_bond_anchor hL,degree_dirs,dirs_native,Finset.card_singleton]

theorem chamberPairCylinder_rooted_jobs (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) {A : Finset (Bond L)} (sub : A ⊆ chamberPairCylinderBonds d B)
    {u : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u u word δ)
    (start : u d = 0 ∧ u ∈ chamberPairCylinder d B) (evenWind : (δ d : Bit) = 0) :
    let C := chamberPairCylinderBonds d B
    let root := chamberPairSliceRoot d B
    ∃ (pieces : List (ChamberRootedPiece C d root)) (jobs : List (ChamberZeroAxialPiece C d root)),
      ChamberPairSchedule hL none pieces jobs ∧ (jobs.map (fun p => walkBits p.val.word)).sum = walkBits word ∧
      (∀ j ∈ jobs, j.val.wind = 0) ∧
      (jobs.map (fun p => p.val.word.length)).sum ≤ word.length + pieces.length*(2*chamberSliceLengthBound d B) := by
  intro C root
  have split := chamberSlice_cut d (chamberSheetBondWalk_mono sub walk) start.1 start.1
  obtain ⟨pieces,jobs,order,bits,len⟩ := chamberSliceCut_zeroAxialJobs hL (chamberPairCylinder_rootPaths hL d B)
    (chamberPairCylinder_bond_endpoints d B) split start evenWind
  refine ⟨pieces,jobs,order,bits,?_,len⟩
  intro j _
  exact chamberCylinder_job_zeroWinding hL d B C (chamberPairCylinder_bondMask_local hL d B room C (fun _ h => h)) j

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberCylinderSupport

-- P1 SOURCE PaperA.RelayChamberCylinderTrailJobs block
/-
module

public import PaperA.RelayChamberCylinderSupport
public import PaperA.RelayChamberTrailSlice
public import PaperA.RelayChamberTrailOrder
public import PaperA.RelayChamberIntegerWalk

/-! Process the closed trails of the whole even bridge mask. Pair across
trail boundaries so only the total winding parity is needed. Trails
that avoid the slice are already closed in the integer cover. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

structure ChamberClosedJob (A : Finset (Bond L)) where
  start : Vertex L
  word : List (Bond L)
  walk : SheetBondWalk A start start word 0

theorem ChamberClosedJob.lifts {A : Finset (Bond L)} (hL : 5 ≤ L) (job : ChamberClosedJob A)
    (sheet : ChamberIntegerVertex) :
    ChamberIntegerWalk L (chamberLiftSheet job.start sheet) (chamberLiftSheet job.start sheet) job.word :=
  chamberSheetBondWalk_closed_integer_lift hL job.walk sheet

theorem chamberPairCylinder_sheet_transverse (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) {u v : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ}
    (p : SheetBondWalk (chamberPairCylinderBonds d B) u v word δ) (i : Axis) (hi : i ≠ d) :
    δ i = PaperA.Relay.Scan.boxLiftSheets B v i-PaperA.Relay.Scan.boxLiftSheets B u i := by
  let C := chamberPairCylinderBonds d B
  have localC := chamberPairCylinder_bondMask_local hL d B room C (fun _ h => h)
  induction p with
  | nil u => simp
  | cons mem ends _ ih =>
    rw [Pi.add_apply, chamberCylinder_transverse_sheet_step hL d B C localC i hi _ mem ends,ih]
    ring

theorem chamberPairCylinder_trail_start (d : Axis) (B : Axis → Arc L) {u v : Vertex L}
    {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk (chamberPairCylinderBonds d B) u v word δ)
    (nonempty : word ≠ []) : u ∈ chamberPairCylinder d B := by
  cases walk with
  | nil => exact (nonempty rfl).elim
  | cons mem ends _ =>
    have atEnds := chamberPairCylinder_bond_endpoints d B _ mem
    rcases ends with ⟨eq,_⟩ | ⟨_,eq⟩
    · exact eq ▸ atEnds.1
    · exact eq ▸ atEnds.2

private theorem chamberPairCylinder_prepare_trail (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) {u : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ}
    (walk : SheetBondWalk (chamberPairCylinderBonds d B) u u word δ) :
    let C := chamberPairCylinderBonds d B
    let root := chamberPairSliceRoot d B
    ∃ (parts : List (ChamberRootedPiece C d root)) (localJobs : List (ChamberClosedJob C)),
      (parts.map (fun p => walkBits p.word)).sum + (localJobs.map (fun p => walkBits p.word)).sum = walkBits word := by
  intro C root
  by_cases empty : word = []
  · subst word
    exact ⟨[],[],by simp [walkBits]⟩
  by_cases hit : chamberWalkVisits (fun p => p d = 0) u u word
  · obtain ⟨v,rotated,atSlice,closed,unchanged,length⟩ :=
      chamberSheetBondWalk_rotate_to_visit walk (fun p => p d = 0) hit
    have start : v d = 0 ∧ v ∈ chamberPairCylinder d B :=
      ⟨atSlice,chamberPairCylinder_trail_start d B closed (by
        intro he; apply empty; exact List.length_eq_zero_iff.mp (by simpa [he] using length.symm))⟩
    obtain ⟨parts,bits,_,_⟩ := chamberSliceCut_rooted hL (chamberPairCylinder_rootPaths hL d B)
      (chamberPairCylinder_bond_endpoints d B) (chamberSlice_cut d closed atSlice atSlice) start start
    refine ⟨parts,[],?_⟩
    rw [List.map_nil,List.sum_nil,add_zero,bits,unchanged,add_comm (walkBits (chamberPairCylinder_rootPaths hL d B |>.word ⟨v,start⟩)),
      add_assoc,ZModModule.add_self,add_zero]
  · have wind : δ = 0 := by
      funext i
      by_cases axial : i = d
      · subst i
        exact chamberSheetBondWalk_axial_zero_away_from_slice hL walk d hit
      · simpa only [sub_self,Pi.zero_apply] using chamberPairCylinder_sheet_transverse hL d B room walk i axial
    exact ⟨[],[⟨u,word,wind ▸ walk⟩],by simp⟩

private theorem chamberPairCylinder_prepare_trails (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) (lists : List (List (Bond L)))
    (closed : ∀ l ∈ lists, ∃ (u : Vertex L) (δ : Axis → ℤ), SheetBondWalk (chamberPairCylinderBonds d B) u u l δ) :
    let C := chamberPairCylinderBonds d B
    let root := chamberPairSliceRoot d B
    ∃ (parts : List (ChamberRootedPiece C d root)) (localJobs : List (ChamberClosedJob C)),
      (parts.map (fun p => walkBits p.word)).sum + (localJobs.map (fun p => walkBits p.word)).sum =
        walkBits lists.flatten := by
  intro C root
  induction lists with
  | nil => exact ⟨[],[],by simp [walkBits]⟩
  | cons l lists ih =>
    obtain ⟨u,δ,p⟩ := closed l List.mem_cons_self
    obtain ⟨front,local₁,one⟩ := chamberPairCylinder_prepare_trail hL d B room p
    obtain ⟨tail,local₂,rest⟩ := ih (fun l hl => closed l (List.mem_cons_of_mem _ hl))
    refine ⟨front++tail,local₁++local₂,?_⟩
    simp only [List.map_append,List.sum_append,List.flatten_cons,walkBits_append]
    rw [← one,← rest]
    abel

theorem chamberPairCylinder_rooted_parity (hL : 5 ≤ L) {C : Finset (Bond L)} {d : Axis} {root : Vertex L}
    (parts : List (ChamberRootedPiece C d root)) :
    ((parts.countP (fun p => p.wind d ≠ 0) : ℕ) : Bit) = h (parts.map (fun p => walkBits p.word)).sum d := by
  induction parts with
  | nil => simp
  | cons p parts ih =>
    have head : (((if decide (p.wind d ≠ 0) = true then 1 else 0 : ℕ) : Bit)) = h (walkBits p.word) d := by
      rw [chamberSheetBondWalk_winding_bits hL p.walk]
      rcases p.axial with neg | zero | pos
      · have arg : decide (p.wind d ≠ 0) = true := by simp [neg]
        rw [arg]
        change (1 : Bit) = (p.wind d : Bit)
        rw [neg,Int.cast_neg,Int.cast_one,ZModModule.neg_eq_self]
      · simp [zero]
      · norm_num [pos]
    rw [List.countP_cons,Nat.cast_add,ih,head,List.map_cons,List.sum_cons,map_add,Pi.add_apply,add_comm]

theorem chamberPairCylinder_localJobs_parity (hL : 5 ≤ L) {C : Finset (Bond L)}
    (jobs : List (ChamberClosedJob C)) (d : Axis) : h (jobs.map (fun p => walkBits p.word)).sum d = 0 := by
  induction jobs with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,map_add,Pi.add_apply,chamberSheetBondWalk_winding_bits hL p.walk,ih]
    simp

theorem chamberCylinder_nodup_walkBits {word : List (Bond L)} (unique : word.Nodup) :
    walkBits word = edgeBits word.toFinset := by
  induction word with
  | nil => funext e; simp [walkBits,edgeBits]
  | cons e word ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rw [walkBits_cons,ih tail,List.toFinset_cons]
    funext a
    by_cases h : a = e
    · subst a
      simp [edgeBits,fresh]
    · simp [edgeBits,h]

/-- The cylinder jobs are actual closed integer walks after lifting. A
single pairing schedule acts across all trails meeting the slice. -/
theorem chamberPairCylinder_even_mask_jobs (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) (E : Finset (Bond L)) (inside : E ⊆ chamberPairCylinderBonds d B)
    (evenE : even (graph L) (edgeBits E)) (axialZero : h (edgeBits E) d = 0) :
    ∃ jobs : List (ChamberClosedJob (chamberPairCylinderBonds d B)),
      (jobs.map (fun p => walkBits p.word)).sum = edgeBits E := by
  let C := chamberPairCylinderBonds d B
  let root := chamberPairSliceRoot d B
  let lists := chamberEvenTrailLists (graph L) E evenE
  have info := chamberEvenTrailLists_spec (graph L) E evenE
  have trail (word : List (Bond L)) (mem : word ∈ lists) : ∃ (u : Vertex L) (δ : Axis → ℤ), SheetBondWalk C u u word δ := by
    obtain ⟨u,p⟩ := info.1 word mem
    obtain ⟨δ,p'⟩ := SheetBondWalk.of_bondWalk p (fun e he => inside
      ((chamberEvenTrailLists_mem (graph L) E evenE e).mp (List.mem_flatten.mpr ⟨word,mem,he⟩)))
    exact ⟨u,δ,p'⟩
  obtain ⟨parts,localJobs,bits⟩ := chamberPairCylinder_prepare_trails hL d B room lists trail
  have mask : lists.flatten.toFinset = E := by
    ext e
    exact List.mem_toFinset.trans (chamberEvenTrailLists_mem (graph L) E evenE e)
  have decomposition : (parts.map (fun p => walkBits p.word)).sum + (localJobs.map (fun p => walkBits p.word)).sum = edgeBits E := by
    rw [bits,chamberCylinder_nodup_walkBits info.2.1,mask]
  have parity : Even (parts.countP (fun p => p.wind d ≠ 0)) := by
    have eq := congrFun (congrArg (fun s => h s) decomposition) d
    rw [map_add,Pi.add_apply,chamberPairCylinder_localJobs_parity hL localJobs d,add_zero,axialZero] at eq
    rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff,chamberPairCylinder_rooted_parity hL parts,eq]
  obtain ⟨paired,order⟩ := chamberPairSchedule_exists hL none parts (by simp) (by simpa using parity)
  have region := chamberPairCylinder_bondMask_local hL d B room C (fun _ h => h)
  let finish (p : ChamberZeroAxialPiece C d root) : ChamberClosedJob C :=
    ⟨root,p.val.word,by simpa only [chamberCylinder_job_zeroWinding hL d B C region p] using p.val.walk⟩
  refine ⟨paired.map finish ++ localJobs,?_⟩
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,finish]
  have eq := order.bits
  rw [Option.map_none,Option.getD_none,zero_add] at eq
  rw [eq,decomposition]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberCylinderTrailJobs

-- P1 SOURCE PaperA.RelayChamberFiberLaw block
/-
module

public import PaperA.RelayChamberPhysicalFiber
public import PaperA.RelayChamberJointBlocks

/-! The global physical FK joint law conditioned on the exterior
syndrome and the two tags is a product over the two active tubes. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

abbrev ChamberTubeAugmentation (A : Finset (Bond L)) :=
  ChamberTubeIncrement A × Finset ↥A

abbrev ChamberTwoTubeCoordinates (A C : Finset (Bond L)) :=
  ChamberTubeAugmentation A × ChamberTubeAugmentation C × Finset ↥(chamberExteriorEdges A C)

def chamberPairJointEquiv (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box)) (base : PhysicalSector L) :
    (ChamberTubeFiber d T.edges U.edges base × Finset (Bond L)) ≃ ChamberTwoTubeCoordinates T.edges U.edges :=
  ((chamberTubeFiberEquiv hL apart base).prodCongr
    (chamberSupportBlocks T.edges U.edges (ChamberTubeRegion.disjoint_edges apart))).trans
      { toFun := fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2.1),p.2.2.2)
        invFun := fun p => ((p.1.1,p.2.1.1),p.1.2,p.2.1.2,p.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

def chamberTubeRow (x : ℝ) (base : PhysicalSector L) {A : Finset (Bond L)}
    (z : ChamberTubeAugmentation A) : ℝ :=
  coveringWeight x (chamberBlockRestrict A (edgeSupport (base.val+z.1.val.val))) z.2

theorem chamberAssemble_leftRestriction (hL : 5 ≤ L) {A C : Finset (Bond L)} (apart : Disjoint A C)
    (base : PhysicalSector L) (q : ChamberTubeIncrement A) (r : ChamberTubeIncrement C) :
    chamberBlockRestrict A (chamberPhysicalSupport (chamberTubeAssemble hL base q r)) =
      chamberBlockRestrict A (edgeSupport (base.val+q.val.val)) := by
  ext e
  simp only [chamberBlockRestrict_mem,chamberPhysicalSupport,mem_edgeSupport]
  change ((base.val+q.val.val+r.val.val) e.val ≠ 0) ↔ _
  simp [r.property e.val (Finset.disjoint_left.mp apart e.property)]

theorem chamberAssemble_rightRestriction (hL : 5 ≤ L) {A C : Finset (Bond L)} (apart : Disjoint A C)
    (base : PhysicalSector L) (q : ChamberTubeIncrement A) (r : ChamberTubeIncrement C) :
    chamberBlockRestrict C (chamberPhysicalSupport (chamberTubeAssemble hL base q r)) =
      chamberBlockRestrict C (edgeSupport (base.val+r.val.val)) := by
  ext e
  simp only [chamberBlockRestrict_mem,chamberPhysicalSupport,mem_edgeSupport]
  change ((base.val+q.val.val+r.val.val) e.val ≠ 0) ↔ _
  simp [q.property e.val (Finset.disjoint_left.mp apart.symm e.property)]

theorem chamberAssemble_exteriorRestriction (hL : 5 ≤ L) {A C : Finset (Bond L)}
    (base : PhysicalSector L) (q : ChamberTubeIncrement A) (r : ChamberTubeIncrement C) :
    chamberBlockRestrict (chamberExteriorEdges A C) (chamberPhysicalSupport (chamberTubeAssemble hL base q r)) =
      chamberBlockRestrict (chamberExteriorEdges A C) (chamberPhysicalSupport base) := by
  ext e
  obtain ⟨outsideA,outsideC⟩ := (chamberExteriorEdges_mem A C e.val).mp e.property
  simp only [chamberBlockRestrict_mem,chamberPhysicalSupport,mem_edgeSupport]
  change ((base.val+q.val.val+r.val.val) e.val ≠ 0) ↔ _
  simp [q.property e.val outsideA,r.property e.val outsideC]

theorem chamberPhysicalJoint_onCoordinates (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box))
    (x : ℝ) (base : PhysicalSector L) (p : ChamberTwoTubeCoordinates T.edges U.edges) :
    let s := (chamberPairJointEquiv hL apart base).symm p
    let exterior := chamberExteriorEdges T.edges U.edges
    chamberPhysicalJoint x s.1.val s.2 =
      (chamberTubeRow x base p.1 * chamberTubeRow x base p.2.1 *
        coveringWeight x (chamberBlockRestrict exterior (chamberPhysicalSupport base)) p.2.2) /
        affinePartition x (chamberPhysicalSupport (L := L)) := by
  intro s exterior
  have state : s.1.val = chamberTubeAssemble hL base p.1.1 p.2.1.1 := rfl
  have blocks := (chamberSupportBlocks T.edges U.edges (ChamberTubeRegion.disjoint_edges apart)).apply_symm_apply
    (p.1.2,p.2.1.2,p.2.2)
  have first : chamberBlockRestrict T.edges s.2 = p.1.2 := congrArg Prod.fst blocks
  have last : chamberBlockRestrict U.edges s.2 = p.2.1.2 := congrArg (fun a => a.2.1) blocks
  have extra : chamberBlockRestrict exterior s.2 = p.2.2 := congrArg (fun a => a.2.2) blocks
  unfold chamberPhysicalJoint affineJoint
  rw [chamberCoveringWeight_split x T.edges U.edges (ChamberTubeRegion.disjoint_edges apart),
    state,chamberAssemble_leftRestriction hL (ChamberTubeRegion.disjoint_edges apart),
    chamberAssemble_rightRestriction hL (ChamberTubeRegion.disjoint_edges apart),chamberAssemble_exteriorRestriction,
    first,last]
  rw [show chamberBlockRestrict (chamberExteriorEdges T.edges U.edges) s.2=p.2.2 from extra]
  rfl

def chamberTubeFiberMass (x : ℝ) (d : Axis) (A C : Finset (Bond L)) (base : PhysicalSector L) : ℝ :=
  ∑ p : ChamberTubeFiber d A C base × Finset (Bond L), chamberPhysicalJoint x p.1.val p.2

def chamberNormalizedWeight {A : Type*} [Fintype A] (weight : A → ℝ) (a : A) : ℝ :=
  weight a / ∑ b, weight b

theorem chamberTriple_product_sum {A D K : Type*} [Fintype A] [Fintype D] [Fintype K]
    (f : A → ℝ) (g : D → ℝ) (r : K → ℝ) :
    (∑ p : A × D × K, f p.1*g p.2.1*r p.2.2) =
      (∑ a, f a)*(∑ b, g b)*(∑ c, r c) := by
  calc
    _ = ∑ a, f a*((∑ b, g b)*(∑ c, r c)) := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem chamberPhysicalJoint_conditioned_factor (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box))
    (x : ℝ) (hx : 0 < x) (base : PhysicalSector L) (p : ChamberTwoTubeCoordinates T.edges U.edges) :
    let s := (chamberPairJointEquiv hL apart base).symm p
    let outside := chamberBlockRestrict (chamberExteriorEdges T.edges U.edges) (chamberPhysicalSupport base)
    chamberPhysicalJoint x s.1.val s.2 / chamberTubeFiberMass x d T.edges U.edges base =
      chamberNormalizedWeight (chamberTubeRow x base) p.1 *
      chamberNormalizedWeight (chamberTubeRow x base) p.2.1 * bernoulliUnionMass x outside p.2.2 := by
  intro s outside
  let Z := affinePartition x (chamberPhysicalSupport (L := L))
  let f := chamberTubeRow x base (A := T.edges)
  let g := chamberTubeRow x base (A := U.edges)
  let r := coveringWeight x outside
  have sum : chamberTubeFiberMass x d T.edges U.edges base =
      ((∑ a, f a)*(∑ b,g b)*(∑ c,r c))/Z := by
    unfold chamberTubeFiberMass
    rw [← Equiv.sum_comp (chamberPairJointEquiv hL apart base).symm,← chamberTriple_product_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    exact chamberPhysicalJoint_onCoordinates hL apart x base p
  have : Nonempty (PhysicalSector L) := ⟨base⟩
  have Zpos : 0 < Z := affinePartition_pos _ hx _
  rw [chamberPhysicalJoint_onCoordinates hL apart x base p,sum]
  change (f p.1*g p.2.1*r p.2.2/Z)/(((∑ a,f a)*(∑ b,g b)*(∑ c,r c))/Z) = _
  rw [div_div_div_cancel_right₀ Zpos.ne']
  rw [← chamberOutsideSupportLaw x hx outside p.2.2]
  unfold chamberNormalizedWeight
  change _ = (f p.1 / ∑ a, f a) * (g p.2.1 / ∑ b, g b) * (r p.2.2 / ∑ c, r c)
  rw [div_mul_div_comm,div_mul_div_comm]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFiberLaw

-- P1 SOURCE PaperA.RelayChamberFiberWitness block
/-
module

public import PaperA.RelayChamberFiberLaw
public import PaperA.RelayChamberWitnessReweight

/-! On a fixed exterior and tag fiber, sample the witness-conditioned
rows and the exterior Bernoulli completion independently. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

def chamberWitnessProbability {A : Type*} [Fintype A] (weight : A → ℝ) (W : A → Prop) : ℝ :=
  ∑ a, if W a then chamberNormalizedWeight weight a else 0

def chamberConditionalDraw {A : Type*} [Fintype A] (weight : A → ℝ) (W : A → Prop) (a : A) : ℝ :=
  chamberNormalizedWeight (fun k => if W k then weight k else 0) a

theorem chamberWitnessProbability_eq_ratio {A : Type*} [Fintype A] (weight : A → ℝ) (W : A → Prop) :
    chamberWitnessProbability weight W = (∑ a, if W a then weight a else 0) / ∑ a, weight a := by
  unfold chamberWitnessProbability
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  by_cases event : W a <;> simp [event,chamberNormalizedWeight]

theorem chamberConditionalDraw_sum {A : Type*} [Fintype A] (weight : A → ℝ) (W : A → Prop)
    (positive : 0 < chamberWitnessProbability weight W) :
    ∑ a, chamberConditionalDraw weight W a=1 := by
  have nz : (∑ a, if W a then weight a else 0) ≠ 0 := by
    intro zero
    rw [chamberWitnessProbability_eq_ratio,zero,zero_div] at positive
    exact (lt_irrefl 0 positive)
  unfold chamberConditionalDraw chamberNormalizedWeight
  rw [← Finset.sum_div,div_self nz]

theorem chamberConditionalDraw_eq_reweight {A : Type*} [Fintype A] (weight : A → ℝ) (W : A → Prop) (a : A)
    (positive : 0 < chamberWitnessProbability weight W) :
    chamberConditionalDraw weight W a =
      chamberNormalizedWeight weight a * chamberWitnessReweight (W a) (chamberWitnessProbability weight W) := by
  rw [chamberWitnessProbability_eq_ratio] at positive ⊢
  have old : (∑ k, weight k) ≠ 0 := by
    intro zero
    rw [zero,div_zero] at positive
    exact lt_irrefl 0 positive
  have new : (∑ k, if W k then weight k else 0) ≠ 0 := by
    intro zero
    rw [zero,zero_div] at positive
    exact lt_irrefl 0 positive
  by_cases event : W a
  · simp only [chamberConditionalDraw,chamberNormalizedWeight,chamberWitnessReweight,event,ite_true]
    field_simp [old,new]
  · simp [chamberConditionalDraw,chamberNormalizedWeight,chamberWitnessReweight,event]

theorem chamberTubeFiberMass_pos {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (d : Axis)
    (A C : Finset (Bond L)) (base : PhysicalSector L) : 0 < chamberTubeFiberMass x d A C base := by
  have : Nonempty (PhysicalSector L) := ⟨base⟩
  let baseFiber : ChamberTubeFiber d A C base := ⟨base,fun _ _ => rfl, rfl,rfl⟩
  have atom : 0 < chamberPhysicalJoint x base Finset.univ := by
    unfold chamberPhysicalJoint
    rw [affineJoint_eq_pow]
    simp only [Finset.subset_univ,ite_true,Finset.card_univ,Nat.sub_self,pow_zero,mul_one]
    exact div_pos (pow_pos hx _) (affinePartition_pos _ hx _)
  unfold chamberTubeFiberMass
  exact Finset.sum_pos' (fun p _ => affineJoint_nonneg x hx hx₁ chamberPhysicalSupport p.1.val p.2)
    ⟨(baseFiber,Finset.univ),Finset.mem_univ _,atom⟩

def chamberTwoTubeDraw (x : ℝ) (d : Axis) {A C : Finset (Bond L)} (base : PhysicalSector L)
    (left : Finset ↥A → Prop) (right : Finset ↥C → Prop) (p : ChamberTwoTubeCoordinates A C) : ℝ :=
  let outside := chamberBlockRestrict (chamberExteriorEdges A C) (chamberPhysicalSupport base)
  chamberTubeFiberMass x d A C base *
    (chamberConditionalDraw (chamberTubeRow x base) (fun z => left z.2) p.1 *
      chamberConditionalDraw (chamberTubeRow x base) (fun z => right z.2) p.2.1 *
      bernoulliUnionMass x outside p.2.2)

theorem chamberTwoTubeDraw_reweight (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box))
    {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (base : PhysicalSector L)
    (left : Finset ↥T.edges → Prop) (right : Finset ↥U.edges → Prop)
    (p : ChamberTwoTubeCoordinates T.edges U.edges) :
    let a := chamberWitnessProbability (chamberTubeRow x base (A := T.edges)) (fun z => left z.2)
    let b := chamberWitnessProbability (chamberTubeRow x base (A := U.edges)) (fun z => right z.2)
    let z := (chamberPairJointEquiv hL apart base).symm p
    0 < a → 0 < b →
      chamberTwoTubeDraw x d base left right p =
        chamberPhysicalJoint_twoWitness x z.1.val z.2 (left p.1.2) (right p.2.1.2) a b := by
  intro a b z ha hb
  have total := chamberTubeFiberMass_pos hx hx₁ d T.edges U.edges base
  have raw := (div_eq_iff total.ne').mp (chamberPhysicalJoint_conditioned_factor hL apart x hx base p)
  unfold chamberTwoTubeDraw chamberPhysicalJoint_twoWitness
  rw [chamberConditionalDraw_eq_reweight _ _ _ ha,chamberConditionalDraw_eq_reweight _ _ _ hb]
  change _ = chamberPhysicalJoint x z.1.val z.2 * _ * _
  rw [show chamberPhysicalJoint x z.1.val z.2 = _ from raw]
  ring

theorem chamberTwoTubeDraw_density (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box))
    {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (base : PhysicalSector L)
    (left : Finset ↥T.edges → Prop) (right : Finset ↥U.edges → Prop) {B : ℝ} (hB : 0 < B)
    (leftBound : B⁻¹ ≤ chamberWitnessProbability (chamberTubeRow x base (A := T.edges)) (fun z => left z.2))
    (rightBound : B⁻¹ ≤ chamberWitnessProbability (chamberTubeRow x base (A := U.edges)) (fun z => right z.2))
    (p : ChamberTwoTubeCoordinates T.edges U.edges) :
    let z := (chamberPairJointEquiv hL apart base).symm p
    chamberTwoTubeDraw x d base left right p ≤ B^2 * chamberPhysicalJoint x z.1.val z.2 := by
  intro z
  rw [chamberTwoTubeDraw_reweight hL apart hx hx₁ base left right p
    ((inv_pos.mpr hB).trans_le leftBound) ((inv_pos.mpr hB).trans_le rightBound)]
  exact chamberPhysicalJoint_twoWitness_density hx hx₁ _ _ _ _ hB leftBound rightBound

theorem chamberTwoTubeDraw_sum (d : Axis) {A C : Finset (Bond L)} {x : ℝ} (hx : 0 < x) (base : PhysicalSector L)
    (left : Finset ↥A → Prop) (right : Finset ↥C → Prop)
    (leftPos : 0 < chamberWitnessProbability (chamberTubeRow x base (A := A)) (fun z => left z.2))
    (rightPos : 0 < chamberWitnessProbability (chamberTubeRow x base (A := C)) (fun z => right z.2)) :
    (∑ p : ChamberTwoTubeCoordinates A C, chamberTwoTubeDraw x d base left right p) = chamberTubeFiberMass x d A C base := by
  unfold chamberTwoTubeDraw
  rw [← Finset.mul_sum,chamberTriple_product_sum,chamberConditionalDraw_sum _ _ leftPos,
    chamberConditionalDraw_sum _ _ rightPos,bernoulliUnionMass_sum _ hx]
  simp

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFiberWitness

-- P1 SOURCE PaperA.RelayChamberFixedCutCoordinateUpdate block
/-
module

public import PaperA.RelayChamberFixedCutFiberEnergy
public import PaperA.RelayChamberGaugeWordTranslation

/-! Changing one chamber coordinate gives exactly the translated
native face mask on the physical torus. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding PaperA.Relay.Current PaperA.Relay.Scan PaperA.Relay.Exchange

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

def pinchedLocalIncrement (j : PinchedIndex L R) (q : Bits (RectBond (pinchedChamberTop axis j))) :
    Bits (PinchedBond (L := L) (R := R) axis) :=
  chamberChain 0 (Function.update 0 j q)

omit [NeZero L] in
theorem pinchedLocalIncrement_support (u v : BoxVertex R) (j : PinchedIndex L R)
    (q : Bits (RectBond (pinchedChamberTop axis j))) :
    affineSyndromeSupport (pinchedLocalIncrement j q) =
      (affineSyndromeSupport q).map (pinchedLocal axis u v j).edge := by
  ext e
  simp only [affineSyndromeSupport,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases e with k | ⟨k,e⟩
  · change ((0 : Bit) ≠ 0) ↔ _
    constructor
    · intro neq
      exact (neq rfl).elim
    · intro hit
      obtain ⟨f,_,eq⟩ := Finset.mem_map.mp hit
      cases eq
  · by_cases eq : k=j
    · subst k
      change (Function.update (0 : ∀ k : PinchedIndex L R, Bits (RectBond (pinchedChamberTop axis k))) j q j e ≠ 0) ↔ _
      rw [Function.update_self]
      constructor
      · intro nonzero
        exact Finset.mem_map.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonzero⟩,rfl⟩
      · intro hit
        obtain ⟨f,inSupport,eq⟩ := Finset.mem_map.mp hit
        have same : f=e := (pinchedLocal axis u v j).edge.injective eq
        subst f
        exact (Finset.mem_filter.mp inSupport).2
    · change (Function.update (0 : ∀ k : PinchedIndex L R, Bits (RectBond (pinchedChamberTop axis k))) j q k e ≠ 0) ↔ _
      rw [Function.update_of_ne eq]
      change ((0 : Bit) ≠ 0) ↔ _
      constructor
      · intro neq
        exact (neq rfl).elim
      · intro hit
        obtain ⟨f,_,same⟩ := Finset.mem_map.mp hit
        change Sum.inr ⟨j,f⟩ = (Sum.inr ⟨k,e⟩ : PinchedBond axis) at same
        exact (eq (congrArg Sigma.fst (Sum.inr.inj same)).symm).elim

omit [NeZero L] in
theorem pinchedAssembleCycles_update (u v : BoxVertex R)
    (x : ∀ j : PinchedIndex L R, PinchedLocalCycle axis j) (j : PinchedIndex L R) (q : PinchedLocalCycle axis j) :
    (pinchedAssembleCycles axis u v (Function.update x j q)).val -
      (pinchedAssembleCycles axis u v x).val = pinchedLocalIncrement j (q.val-(x j).val) := by
  funext e
  rcases e with k | ⟨k,e⟩
  · simp [pinchedAssembleCycles,pinchedLocalIncrement,chamberChain]
  · by_cases eq : k=j
    · subst k
      simp [pinchedAssembleCycles,pinchedLocalIncrement,chamberChain]
    · simp [pinchedAssembleCycles,pinchedLocalIncrement,chamberChain,Function.update_of_ne eq]

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)
variable (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
variable (parity : ∑ i, tags i = 0) (ref : (P.tubes hL).TagFiber base tags)

theorem chamberCoordinates_bitDecode (x : ChamberCoordinates L R M axis) :
    ((P.chamberCoordinatesEquiv hL base tags parity ref).symm x).val.val.val =
      ((P.tubes hL).anchor base).val + ∑ i : Fin M,
        (P.template.chart hL (P.offset i)).extend
          ((P.tagRepresentative hL base tags parity ref i).val.val +
            (pinchedAssembleCycles axis P.template.left P.template.right (fun j => x (i,j))).val) := by
  let T := P.tubes hL
  let S (i : Fin M) := P.template.chart hL (P.offset i)
  let q (i : Fin M) := (pinchedTaggedEquiv (P.tagRepresentative hL base tags parity ref i)).symm (fun j => x (i,j))
  let p (i : Fin M) := (P.chartTagEquiv hL i (tags i)).symm (q i)
  have recover (i : Fin M) : (p i).val.val = (S i).extend (q i).val.val := rfl
  change (T.anchor base).val + (∑ i, (p i).val.val) = _
  simp only [recover]
  rfl

theorem chamberLocalIncrement_shift (j : ChamberIndex L R M) (q : Bits (RectBond (pinchedChamberTop axis j.2))) :
    edgeSupport ((P.template.chart hL (P.offset j.1)).extend (pinchedLocalIncrement j.2 q)) =
      translated hL (P.offset j.1) (edgeSupport ((P.template.chamberChart hL j.2).extend q)) := by
  rw [ChamberSourceChart.extend_edgeSupport,ChamberSourceChart.extend_edgeSupport,
    pinchedLocalIncrement_support P.template.left P.template.right,translated,Finset.map_map,Finset.map_map]
  rfl

theorem chamberCoordinates_replace_bits [DecidableEq (ChamberIndex L R M)]
    (x : ChamberCoordinates L R M axis) (j : ChamberIndex L R M)
    (q : PinchedLocalCycle axis j.2) :
    ((P.chamberCoordinatesEquiv hL base tags parity ref).symm (Function.update x j q)).val.val.val =
      ((P.chamberCoordinatesEquiv hL base tags parity ref).symm x).val.val.val +
        (P.template.chart hL (P.offset j.1)).extend (pinchedLocalIncrement j.2 (q.val-(x j).val)) := by
  let y := Function.update x j q
  let C (i : Fin M) := P.template.chart hL (P.offset i)
  let K (i : Fin M) := (P.tagRepresentative hL base tags parity ref i).val.val
  let val (a : ChamberCoordinates L R M axis) (i : Fin M) := (C i).extendLinear
    (K i + (pinchedAssembleCycles axis P.template.left P.template.right (fun k => a (i,k))).val)
  have agree (i : Fin M) (off : i ≠ j.1) : val y i = val x i := by
    have same : (fun k => y (i,k)) = (fun k => x (i,k)) := by
      funext k
      exact Function.update_of_ne (fun (eq : (i,k) = j) => off (congrArg Prod.fst eq)) q x
    unfold val
    rw [same]
  have active : (fun k => y (j.1,k)) = Function.update (fun k => x (j.1,k)) j.2 q := by
    rcases j with ⟨i,j⟩
    funext k
    by_cases same : k=j
    · subst k
      simp [y]
    · change Function.update x (i,j) q (i,k) = Function.update (fun k => x (i,k)) j q k
      rw [Function.update_of_ne (fun (eq : (i,k)=(i,j)) => same (congrArg Prod.snd eq)),Function.update_of_ne same]
  have delta : val y j.1 - val x j.1 = (C j.1).extend (pinchedLocalIncrement j.2 (q.val-(x j).val)) := by
    unfold val
    rw [active,← map_sub,add_sub_add_left_eq_sub,pinchedAssembleCycles_update]
    rfl
  have collect : (∑ i, val y i) - (∑ i, val x i) = val y j.1 - val x j.1 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single j.1 (fun i _ off => sub_eq_zero.mpr (agree i off)) (by simp)
  rw [P.chamberCoordinates_bitDecode hL base tags parity ref,
    P.chamberCoordinates_bitDecode hL base tags parity ref]
  change ((P.tubes hL).anchor base).val + (∑ i, val y i) =
    ((P.tubes hL).anchor base).val + (∑ i, val x i) + (C j.1).extend (pinchedLocalIncrement j.2 (q.val-(x j).val))
  rw [← delta,← collect]
  abel

theorem chamberCycleJump_native_mask (j : ChamberIndex L R M) (q : PinchedLocalCycle axis j.2)
    (a : ChamberLocalFace (P.template.chamberBox j.2)) :
    edgeSupport ((P.template.chamberChart hL j.2).extend
      ((P.chamberCycleJump hL base tags parity ref j q a).val-q.val)) = faceWordMask [some a.val] := by
  let C := P.template.chamberChart hL j.2
  let A := P.chamberAnchorOnChart hL base tags parity ref j
  let E := P.chamberLocalStateEquiv hL base tags parity ref j
  let q' := P.chamberCycleJump hL base tags parity ref j q a
  have move : E q' = P.template.chamberJump hL j.2 (E q) a :=
    E.apply_symm_apply _
  have on := congrArg (fun s => edgeBits s.val) move
  change edgeBits (edgeSupport (C.extend (A+q'.val))) =
    edgeBits (edgeSupport (C.extend (A+q.val)) ∆ faceWordMask [some a.val]) at on
  rw [edgeBits_xor,edgeBits_edgeSupport,edgeBits_edgeSupport] at on
  change C.extendLinear (A+q'.val) = C.extendLinear (A+q.val) + edgeBits (faceWordMask [some a.val]) at on
  simp only [map_add] at on
  have delta : C.extendLinear (q'.val-q.val) = edgeBits (faceWordMask [some a.val]) := by
    rw [map_sub]
    have step := add_left_cancel (on.trans (add_assoc _ _ _))
    rw [step]
    abel
  change edgeSupport (C.extendLinear (q'.val-q.val)) = _
  rw [delta,edgeSupport_edgeBits]

theorem chamberCycleJump_physical [DecidableEq (ChamberIndex L R M)]
    (x : ChamberCoordinates L R M axis) (j : ChamberIndex L R M)
    (a : ChamberLocalFace (P.template.chamberBox j.2)) :
    let e := P.chamberCoordinatesEquiv hL base tags parity ref
    let w := chamberTranslateFaceWord (P.offset j.1) [some a.val]
    (e.symm (Function.update x j (P.chamberCycleJump hL base tags parity ref j (x j) a))).val.val.val =
      (e.symm x).val.val.val + edgeBits (faceWordMask w) := by
  intro e w
  rw [P.chamberCoordinates_replace_bits hL base tags parity ref,
    show faceWordMask w = translated hL (P.offset j.1) (faceWordMask [some a.val]) from
      chamberTranslateFaceWord_mask hL _ _]
  congr 1
  rw [← P.chamberCycleJump_native_mask hL base tags parity ref j (x j) a,
    ← P.chamberLocalIncrement_shift hL,edgeBits_edgeSupport]

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutCoordinateUpdate

-- P1 SOURCE PaperA.RelayChamberFixedCutLabels block
/-
module

public import PaperA.RelayChamberFixedCutCoordinateUpdate
public import PaperA.RelayChamberGaugeSigns
public import PaperA.RelayChamberGaugePairSupport
public import PaperA.PauliSlabPotential

/-! Native face labels of distinct chambers are distinct after station
translation. Each such face lies in its own tube cylinder. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Relay.Current PaperA.Relay.Scan PaperA.PauliQuotient PaperA.PauliSlabFilling
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ContractibleCell PaperA.PauliSlabPotential

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

theorem chamberShiftedFace_exists (hL : 5 ≤ L) (z : Vertex L)
    (f : {p : Face (Fin L) // legalFace p}) :
    ∃ p, legalFace p ∧ faceKey p = shiftWordEquiv z (faceKey f.val) := by
  apply every_face hL
  rw [shiftWordEquiv_degree]
  exact (faceChain hL f).property (by
    change faceKey f.val ∈ (atom (faceKey f.val)).support
    exact Finsupp.mem_support_iff.mpr (by simp [atom]))

def chamberShiftedFace (hL : 5 ≤ L) (z : Vertex L)
    (f : {p : Face (Fin L) // legalFace p}) : {p : Face (Fin L) // legalFace p} :=
  ⟨(chamberShiftedFace_exists hL z f).choose,(chamberShiftedFace_exists hL z f).choose_spec.1⟩

theorem chamberShiftedFace_key (hL : 5 ≤ L) (z : Vertex L)
    (f : {p : Face (Fin L) // legalFace p}) :
    faceKey (chamberShiftedFace hL z f).val = shiftWordEquiv z (faceKey f.val) :=
  (chamberShiftedFace_exists hL z f).choose_spec.2

theorem chamberTranslateFaceWord_single (hL : 5 ≤ L) (z : Vertex L)
    (f : {p : Face (Fin L) // legalFace p}) :
    chamberTranslateFaceWord z [some f] = [some (chamberShiftedFace hL z f)] := by
  change [decodeBatchFace (shiftWordEquiv z (faceKey f.val))] = _
  rw [decodeBatchFace,dite_eq_left (chamberShiftedFace_exists hL z f)]
  rfl

theorem chamberLabelInSector_read (hL : 5 ≤ L) (kind : PauliKind)
    (f : {p : Face (Fin L) // legalFace p}) :
    labelSectorFace hL (labelInSector hL kind f) = f.val := by
  cases kind with
  | z => rfl
  | x =>
    change ((dualToPhysicalFace hL).symm ((dualToPhysicalFace hL) f)).val = f.val
    rw [Equiv.symm_apply_apply]

omit [NeZero L] in
theorem chamberInsideWord_boxProduct (B : Axis → Arc L) (w : Grid.Word L 4) (inside : insideWord B w) :
    insideProduct (boxProduct B) w := by
  rw [← four_tiles w,insideProduct_four_iff]
  exact (insideWord_fin4_iff_tiles B w).mp inside

omit [NeZero L] in
private theorem chamberArc_ext {A B : Arc L} (start : A.start = B.start) (width : A.width = B.width) :
    A = B := by
  cases A
  cases B
  cases start
  cases width
  rfl

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

def chamberLabel (hL : 5 ≤ L) (kind : PauliKind) (j : ChamberIndex L R M)
    (a : ChamberLocalFace (P.template.chamberBox j.2)) : SingleFaceLabel L :=
  labelInSector hL kind (chamberShiftedFace hL (P.offset j.1) a.val)

theorem chamberLabel_word (hL : 5 ≤ L) (kind : PauliKind) (j : ChamberIndex L R M)
    (a : ChamberLocalFace (P.template.chamberBox j.2)) :
    nativeFaceWord hL kind (chamberTranslateFaceWord (P.offset j.1) [some a.val]) = [some (P.chamberLabel hL kind j a)] := by
  rw [chamberTranslateFaceWord_single hL]
  rfl

theorem chamberLabel_tube_word (hL : 5 ≤ L) (j : ChamberIndex L R M)
    (a : ChamberLocalFace (P.template.chamberBox j.2)) :
    insideProduct (chamberPairCylinderRegion axis (P.region hL j.1).box)
      (shiftWordEquiv (P.offset j.1) (faceKey a.val.val)) := by
  let B := P.template.chamberBox j.2
  have localBox := (insideProduct_shift_iff (P.offset j.1) (boxProduct B) (faceKey a.val.val)).2
    (chamberInsideWord_boxProduct B _ a.property)
  let w := shiftWordEquiv (P.offset j.1) (faceKey a.val.val)
  change insideProduct (chamberPairCylinderRegion axis (P.region hL j.1).box) w
  change insideProduct (shiftProduct (P.offset j.1) (boxProduct B)) w at localBox
  rw [← four_tiles w,insideProduct_four_iff] at localBox ⊢
  intro i
  by_cases ne : i=axis
  · simp [chamberPairCylinderRegion,insideAxis,ne]
  · have same : shiftArc (P.offset j.1 i) (B i) = (P.region hL j.1).box i := by
      apply chamberArc_ext
      · simp [B,ChamberPinchedPair.chamberBox,pinchedNativeChamberBox,shiftArc,P.region_start,pinchedOffset,ne]
      · simp [B,ChamberPinchedPair.chamberBox,pinchedNativeChamberBox,shiftArc,P.region_width,pinchedChamberTop,ne]
    simpa [chamberPairCylinderRegion,shiftProduct,boxProduct,insideAxis,ne,same] using localBox i

theorem chamberLabel_tube_chain (hL : 5 ≤ L) (j : ChamberIndex L R M)
    (a : ChamberLocalFace (P.template.chamberBox j.2)) :
    (faceWordTwoChain hL (chamberTranslateFaceWord (P.offset j.1) [some a.val])).val ∈
      productChains (chamberPairCylinderRegion axis (P.region hL j.1).box) 2 := by
  rw [chamberTranslateFaceWord_single hL,faceWordTwoChain_cons,faceWordTwoChain_nil,add_zero]
  let f := chamberShiftedFace hL (P.offset j.1) a.val
  refine (PaperA.ContractibleCell.atom_mem_product ?_ ?_)
  · change insideProduct _ (faceKey f.val)
    rw [chamberShiftedFace_key]
    exact P.chamberLabel_tube_word hL j a
  · exact (faceChain hL f).property (by
      change faceKey f.val ∈ (atom (faceKey f.val)).support
      exact Finsupp.mem_support_iff.mpr (by simp [atom]))

theorem chamberLabel_injective (hL : 5 ≤ L) (kind : PauliKind) :
    Function.Injective (fun a : Σ j : ChamberIndex L R M, ChamberLocalFace (P.template.chamberBox j.2) =>
      P.chamberLabel hL kind a.1 a.2) := by
  rintro ⟨⟨i,j⟩,a⟩ ⟨⟨k,l⟩,b⟩ eq
  have faces := congrArg (labelSectorFace hL) eq
  change labelSectorFace hL (labelInSector hL kind (chamberShiftedFace hL (P.offset i) a.val)) =
    labelSectorFace hL (labelInSector hL kind (chamberShiftedFace hL (P.offset k) b.val)) at faces
  rw [chamberLabelInSector_read,chamberLabelInSector_read] at faces
  have words := congrArg faceKey faces
  rw [chamberShiftedFace_key,chamberShiftedFace_key] at words
  by_cases sameTube : i=k
  · subst k
    have sameWord := (shiftWordEquiv (P.offset i)).injective words
    by_cases sameChamber : j=l
    · subst l
      have sameFace : a = b := Subtype.ext (Subtype.ext (faceKey_injective hL a.val.property b.val.property sameWord))
      rw [sameFace]
    · exact (pinchedNativeChamberBoxes_disjoint axis P.template.chamberRoom sameChamber (faceKey a.val.val)
        ⟨a.property,sameWord.symm ▸ b.property⟩).elim
  · let w := shiftWordEquiv (P.offset i) (faceKey a.val.val)
    have left := P.chamberLabel_tube_word hL (i,j) a
    have right := P.chamberLabel_tube_word hL (k,l) b
    change insideProduct (chamberPairCylinderRegion axis (P.region hL i).box) w at left
    change insideProduct (chamberPairCylinderRegion axis (P.region hL k).box)
      (shiftWordEquiv (P.offset k) (faceKey b.val.val)) at right
    rw [← words] at right
    have belongs {T : Axis → Arc L} (inside : insideProduct (chamberPairCylinderRegion axis T) w) :
        baseOf w ∈ chamberPairCylinder axis T := by
      rw [← four_tiles w,insideProduct_four_iff] at inside
      intro r transverse
      have hr := inside r
      simp only [chamberPairCylinderRegion,ite_eq_right transverse,insideAxis] at hr
      change (T r).contains (coord (tiles w r))
      cases ht : tiles w r with
      | vertex y => simpa [ht,coord,insideTile] using hr
      | edge y =>
        simp only [ht,coord,Arc.contains,insideTile] at hr ⊢
        omega
    exact (Set.disjoint_left.mp (P.apart hL i k sameTube) (belongs left) (belongs right)).elim

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutLabels

-- P1 SOURCE PaperA.RelayChamberFixedCutLaw block
/-
module

public import PaperA.RelayChamberFixedCuts
public import PaperA.FiniteProductVariance

/-! Fixed-tag graph coordinates and the product law of the actual
rectangular chamber Gibbs measures. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox
open PaperA.FiniteProductVariance

variable {L R : ℕ} {d : Axis} {u v : BoxVertex R}

abbrev PinchedTaggedCycle (d : Axis) (u v : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) (tag : Bit) :=
  {q : cycles (pinchedGraph (L := L) d u v) Finset.univ // pinchedWind d u v hn q = tag}

instance pinchedTaggedCycleFintype (d : Axis) (u v : BoxVertex R)
    (hn : 0 < pinchedChamberCount L R) (tag : Bit) : Fintype (PinchedTaggedCycle d u v hn tag) :=
  Fintype.ofFinite _

def pinchedTaggedTranslate {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle d u v hn tag) :
    PinchedTaggedCycle d u v hn tag ≃ PinchedTaggedCycle d u v hn 0 where
  toFun q := ⟨q.val-ref.val,by rw [map_sub,q.property,ref.property,sub_self]⟩
  invFun q := ⟨ref.val+q.val,by rw [map_add,ref.property,q.property,add_zero]⟩
  left_inv q := Subtype.ext (by change ref.val + (q.val-ref.val) = q.val; abel)
  right_inv q := Subtype.ext (by change ref.val + q.val - ref.val = q.val; abel)

def pinchedTaggedEquiv {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle d u v hn tag) :
    PinchedTaggedCycle d u v hn tag ≃ ∀ j : PinchedIndex L R, PinchedLocalCycle d j :=
  (pinchedTaggedTranslate ref).trans (pinchedZeroTagEquiv d u v hn)

theorem pinchedTaggedEquiv_affine_decode {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle d u v hn tag) (b : Bits (PinchedBond (L := L) (R := R) d))
    (p : ∀ j : PinchedIndex L R, PinchedLocalCycle d j) :
    b + ((pinchedTaggedEquiv ref).symm p).val.val =
      chamberChain (fun j => (b+ref.val.val) (.inl j))
        (fun j e => (b+ref.val.val) (.inr ⟨j,e⟩) + (p j).val e) := by
  funext e
  change b e + (ref.val.val e + chamberChain 0 (fun j => (p j).val) e) = _
  cases e with
  | inl j => simp [chamberChain]
  | inr e => rcases e with ⟨j,e⟩; simp [chamberChain,add_assoc]

def pinchedLocalGibbsWeight {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle d u v hn tag) (b : Bits (PinchedBond (L := L) (R := R) d))
    (w : ℝ) (j : PinchedIndex L R) (q : PinchedLocalCycle d j) : ℝ :=
  gibbsWeight (fun _ => w) (fun e => (b+ref.val.val) (.inr ⟨j,e⟩) + q.val e)

theorem chamberGibbsWeight_pos {E : Type*} [Fintype E] (w : ℝ) (q : Bits E) :
    0 < gibbsWeight (fun _ => w) q := by
  unfold gibbsWeight
  apply Finset.prod_pos
  intro e _
  split <;> positivity

theorem pinchedLocalGibbsWeight_pos {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle d u v hn tag) (b : Bits (PinchedBond (L := L) (R := R) d))
    (w : ℝ) (j : PinchedIndex L R) (q : PinchedLocalCycle d j) :
    0 < pinchedLocalGibbsWeight ref b w j q :=
  chamberGibbsWeight_pos w _

def pinchedLocalLaw {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle d u v hn tag) (b : Bits (PinchedBond (L := L) (R := R) d))
    (w : ℝ) (j : PinchedIndex L R) (q : PinchedLocalCycle d j) : ℝ :=
  pinchedLocalGibbsWeight ref b w j q / ∑ t, pinchedLocalGibbsWeight ref b w j t

theorem pinchedLocalLaw_sum {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle d u v hn tag) (b : Bits (PinchedBond (L := L) (R := R) d))
    (w : ℝ) (j : PinchedIndex L R) :
    ∑ q, pinchedLocalLaw ref b w j q = 1 := by
  have pos : 0 < ∑ t, pinchedLocalGibbsWeight ref b w j t :=
    Finset.sum_pos' (fun t _ => (pinchedLocalGibbsWeight_pos ref b w j t).le)
      ⟨0,Finset.mem_univ _,pinchedLocalGibbsWeight_pos ref b w j 0⟩
  unfold pinchedLocalLaw
  rw [← Finset.sum_div,div_self pos.ne']

theorem pinchedLocalLaw_nonneg {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle d u v hn tag) (b : Bits (PinchedBond (L := L) (R := R) d))
    (w : ℝ) (j : PinchedIndex L R) (q : PinchedLocalCycle d j) :
    0 ≤ pinchedLocalLaw ref b w j q :=
  div_nonneg (pinchedLocalGibbsWeight_pos ref b w j q).le
    (Finset.sum_nonneg fun t _ => (pinchedLocalGibbsWeight_pos ref b w j t).le)

private theorem chamberWeight_product_partition {I : Type*} {X : I → Type*}
    [Fintype I] [∀ i, Fintype (X i)] (K : ℝ) (v : ∀ i, X i → ℝ) :
    (∑ p : ∀ i, X i, K * ∏ j, v j (p j)) = K * ∏ j, ∑ q, v j q := by
  rw [← Finset.mul_sum,← Fintype.prod_sum]

theorem pinchedTaggedLaw_eq_product {hn : 0 < pinchedChamberCount L R} {tag : Bit}
    (ref : PinchedTaggedCycle d u v hn tag) (b : Bits (PinchedBond (L := L) (R := R) d))
    (w : ℝ) (q : PinchedTaggedCycle d u v hn tag) :
    gibbsWeight (fun _ => w) (b+q.val.val) /
        (∑ s : PinchedTaggedCycle d u v hn tag, gibbsWeight (fun _ => w) (b+s.val.val)) =
      ∏ j, pinchedLocalLaw ref b w j (pinchedTaggedEquiv ref q j) := by
  let _ : DecidableEq (PinchedIndex L R) := Classical.decEq _
  let e := pinchedTaggedEquiv ref
  let K := gibbsWeight (fun _ => w) (fun j : PinchedIndex L R => (b+ref.val.val) (.inl j))
  let W := pinchedLocalGibbsWeight ref b w
  have split (p : ∀ j : PinchedIndex L R, PinchedLocalCycle d j) :
      gibbsWeight (fun _ => w) (b+(e.symm p).val.val) = K * ∏ j, W j (p j) := by
    rw [pinchedTaggedEquiv_affine_decode ref b p,chamber_assembly_gibbsWeight]
    rfl
  have all : (∑ s : PinchedTaggedCycle d u v hn tag, gibbsWeight (fun _ => w) (b+s.val.val)) =
      K * ∏ j, ∑ p, W j p := by
    calc
      _ = ∑ p : ∀ j : PinchedIndex L R, PinchedLocalCycle d j,
          gibbsWeight (fun _ => w) (b+(e.symm p).val.val) :=
        (Equiv.sum_comp e.symm (fun s : PinchedTaggedCycle d u v hn tag =>
          gibbsWeight (fun _ => w) (b+s.val.val))).symm
      _ = ∑ p : ∀ j : PinchedIndex L R, PinchedLocalCycle d j, K * ∏ j, W j (p j) :=
        Finset.sum_congr rfl fun p _ => split p
      _ = _ := chamberWeight_product_partition K W
  have num : gibbsWeight (fun _ => w) (b+q.val.val) = K * ∏ j, W j (e q j) := by
    simpa only [Equiv.symm_apply_apply] using split (e q)
  rw [num,all]
  unfold pinchedLocalLaw
  rw [Finset.prod_div_distrib]
  exact mul_div_mul_left _ _ (chamberGibbsWeight_pos w _).ne'

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutLaw

-- P1 SOURCE PaperA.RelayChamberFixedCutPaths block
/-
module

public import PaperA.RelayChamberFixedCutScanSupport
public import PaperA.RelayChamberPinchedDraw

/-! Fixed-source chamber paths. At each slot the original two-copy
involution restricts to the same chamber and source. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Relay.Current PaperA.Relay.Scan PaperA.Relay.Exchange

variable {L R : ℕ} [NeZero L] {axis station : Axis}

theorem chamberFaceWordMask_append (a b : FaceWord L) :
    faceWordMask (a++b) = faceWordMask a ∆ faceWordMask b := by
  apply edgeBitsEquiv.injective
  change edgeBits (faceWordMask (a++b)) = edgeBits (faceWordMask a ∆ faceWordMask b)
  apply edgeEncoding_injective
  rw [faceWordMask_encoding,faceWordChain_append,map_add,edgeBits_xor,map_add,
    faceWordMask_encoding,faceWordMask_encoding]

abbrev ChamberLocalState (A : Finset (Bond L)) (b : Bits (Vertex L)) :=
  {X : Finset (Bond L) // X ⊆ A ∧ (incident (graph L)).mulVecLin (edgeBits X) = b}

abbrev ChamberLocalFace (B : Axis → Arc L) :=
  {f : {p : Face (Fin L) // legalFace p} // insideWord B (faceKey f.val)}

theorem chamberLocalMask_xor_subset {A X Y : Finset (Bond L)} (left : X ⊆ A) (right : Y ⊆ A) :
    X ∆ Y ⊆ A := by
  intro e he
  exact (Finset.mem_symmDiff.mp he).elim (fun p => left p.1) (fun p => right p.1)

def chamberLocalStateToggle {A : Finset (Bond L)} {b : Bits (Vertex L)}
    (s : ChamberLocalState A b) (D : Finset (Bond L)) (inside : D ⊆ A)
    (closed : even (graph L) (edgeBits D)) : ChamberLocalState A b :=
  ⟨s.val ∆ D,chamberLocalMask_xor_subset s.property.1 inside,by
    rw [edgeBits_xor,map_add,s.property.2,show (incident (graph L)).mulVecLin (edgeBits D) = 0 from closed,add_zero]⟩

namespace ChamberPinchedPair

variable (P : ChamberPinchedPair L R axis station)

include P in
theorem chamberRoom : 4*R+1 < L := by
  have fit := P.room
  omega

def chamberEdges (hL : 5 ≤ L) (j : PinchedIndex L R) : Finset (Bond L) :=
  pinchedNativeChamberEdges hL axis P.chamberRoom P.left P.right P.right_axial j

def chamberBox (j : PinchedIndex L R) : Axis → Arc L :=
  pinchedNativeChamberBox axis P.chamberRoom j

theorem chamberFaceMask_subset (hL : 5 ≤ L) (j : PinchedIndex L R)
    (a : ChamberLocalFace (P.chamberBox j)) :
    faceWordMask [some a.val] ⊆ P.chamberEdges hL j := by
  intro e he
  have localBond := chamberFaceWordMask_inside_box hL (P.chamberBox j) [some a.val] (by
    intro f hf
    have same : f = a.val := by simpa using hf
    rw [same]
    exact a.property) he
  exact pinchedNativeChamberEdge_of_insideWord hL axis P.chamberRoom P.left P.right P.right_axial j e
    (chamber_cells_of_bond_local hL (P.chamberBox j) (pinchedNativeChamberBox_room axis P.chamberRoom j) e localBond).1

def chamberJump (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (s : ChamberLocalState (P.chamberEdges hL j) b) (a : ChamberLocalFace (P.chamberBox j)) :
    ChamberLocalState (P.chamberEdges hL j) b :=
  chamberLocalStateToggle s (faceWordMask [some a.val]) (P.chamberFaceMask_subset hL j a)
    ((physical_iff hL _).mp (faceWordMask_physical _)).1

def chamberWord (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (s t : ChamberLocalState (P.chamberEdges hL j) b) : FaceWord L :=
  chamberLocalNativeWord (P.chamberBox j) (s.val ∆ t.val)
    (chamberPair_same_boundary_even_xor _ _ (s.property.2.trans t.property.2.symm))

theorem chamberWord_face (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (s t : ChamberLocalState (P.chamberEdges hL j) b)
    {a : {f : Face (Fin L) // legalFace f}} (mem : some a ∈ P.chamberWord hL j s t) :
    insideWord (P.chamberBox j) (faceKey a.val) := by
  apply chamberLocalNativeWord_face_inside hL (P.chamberBox j) (s.val ∆ t.val)
    (chamberPair_same_boundary_even_xor _ _ (s.property.2.trans t.property.2.symm))
    (pinchedNativeChamberBox_room axis P.chamberRoom j) _ mem
  intro e he
  exact pinchedNativeChamberEdges_inside hL axis P.chamberRoom P.left P.right P.left_axial
    P.right_axial P.ports_agree j e (chamberLocalMask_xor_subset s.property.1 t.property.1 he)

theorem chamberWord_spec (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (s t : ChamberLocalState (P.chamberEdges hL j) b) :
    faceWordMask (P.chamberWord hL j s t) = s.val ∆ t.val ∧ (P.chamberWord hL j s t).length ≤ 64*L^4*R := by
  obtain ⟨exit,len,_,_⟩ := pinchedChamberNativeWord_spec hL axis P.chamberRoom P.left P.right P.left_axial
    P.right_axial P.ports_agree j (s.val ∆ t.val)
    (chamberPair_same_boundary_even_xor _ _ (s.property.2.trans t.property.2.symm))
    (chamberLocalMask_xor_subset s.property.1 t.property.1)
  exact ⟨exit,len⟩

theorem chamberPrefixMask_eq (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (s t : ChamberLocalState (P.chamberEdges hL j) b) (k : ℕ) :
    chamberLocalPrefixMask (P.chamberBox j) k (s.val ∆ t.val) = faceWordMask ((P.chamberWord hL j s t).take k) := by
  rw [chamberLocalPrefixMask,dite_eq_left (chamberPair_same_boundary_even_xor _ _ (s.property.2.trans t.property.2.symm))]
  rfl

def chamberSlot (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (k : ℕ) (p : ChamberLocalState (P.chamberEdges hL j) b × ChamberLocalState (P.chamberEdges hL j) b) :
    ChamberLocalState (P.chamberEdges hL j) b × ChamberLocalState (P.chamberEdges hL j) b :=
  let E := p.1.val ∆ p.2.val
  let D := chamberLocalPrefixMask (P.chamberBox j) k E
  let sub := pinchedChamberPrefixMask_subset hL axis P.chamberRoom P.left P.right P.left_axial P.right_axial
    P.ports_agree j E (chamberLocalMask_xor_subset p.1.property.1 p.2.property.1) k
  let evenD := chamberLocalPrefixMask_even hL (P.chamberBox j) k E
  (chamberLocalStateToggle p.1 D sub evenD,chamberLocalStateToggle p.2 D sub evenD)

theorem chamberSlot_values (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (k : ℕ) (p : ChamberLocalState (P.chamberEdges hL j) b × ChamberLocalState (P.chamberEdges hL j) b) :
    ((P.chamberSlot hL j k p).1.val,(P.chamberSlot hL j k p).2.val) =
      toggle (chamberLocalPrefixMask (P.chamberBox j) k) (p.1.val,p.2.val) := by
  unfold chamberSlot chamberLocalStateToggle toggle
  congr!

def chamberSlotPerm (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (k : ℕ) : Equiv.Perm (ChamberLocalState (P.chamberEdges hL j) b × ChamberLocalState (P.chamberEdges hL j) b) :=
  Function.Involutive.toPerm (f := P.chamberSlot hL j k) (by
    intro p
    have twice := (P.chamberSlot_values hL j k (P.chamberSlot hL j k p)).trans
      ((congrArg (toggle (chamberLocalPrefixMask (P.chamberBox j) k)) (P.chamberSlot_values hL j k p)).trans
        (toggle_involutive _ (p.1.val,p.2.val)))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst twice)) (Subtype.ext (congrArg Prod.snd twice)))

theorem chamberSlot_first (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (p : ChamberLocalState (P.chamberEdges hL j) b × ChamberLocalState (P.chamberEdges hL j) b) (k : ℕ) :
    (P.chamberSlotPerm hL j k p).1.val = p.1.val ∆ faceWordMask ((P.chamberWord hL j p.1 p.2).take k) := by
  change p.1.val ∆ chamberLocalPrefixMask (P.chamberBox j) k (p.1.val ∆ p.2.val) = _
  rw [P.chamberPrefixMask_eq hL j p.1 p.2]

theorem chamberSlot_start (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (p : ChamberLocalState (P.chamberEdges hL j) b × ChamberLocalState (P.chamberEdges hL j) b) :
    (P.chamberSlotPerm hL j 0 p).1 = p.1 := by
  apply Subtype.ext
  rw [P.chamberSlot_first hL j p 0]
  simp [faceWordMask,faceWordChain,edgeSupport]

theorem chamberSlot_finish (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (p : ChamberLocalState (P.chamberEdges hL j) b × ChamberLocalState (P.chamberEdges hL j) b) :
    (P.chamberSlotPerm hL j (64*L^4*R) p).1 = p.2 := by
  apply Subtype.ext
  have word := P.chamberWord_spec hL j p.1 p.2
  rw [P.chamberSlot_first hL j p _,List.take_of_length_le word.2,word.1,← symmDiff_assoc,symmDiff_self]
  simp

theorem chamberSlot_step (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    (p : ChamberLocalState (P.chamberEdges hL j) b × ChamberLocalState (P.chamberEdges hL j) b) (k : ℕ) :
    (P.chamberSlotPerm hL j (k+1) p).1 = (P.chamberSlotPerm hL j k p).1 ∨
      ∃ a : ChamberLocalFace (P.chamberBox j),
        (P.chamberSlotPerm hL j (k+1) p).1 = P.chamberJump hL j (P.chamberSlotPerm hL j k p).1 a := by
  let w := P.chamberWord hL j p.1 p.2
  by_cases step : k < w.length
  · have takes : w.take (k+1) = w.take k ++ [w[k]] := List.take_succ_eq_append_getElem step
    cases next : w[k] with
    | none =>
      left
      apply Subtype.ext
      rw [P.chamberSlot_first hL j p _,P.chamberSlot_first hL j p _,takes,next,chamberFaceWordMask_append]
      have idle : faceWordMask ([none] : FaceWord L) = ∅ := by simp [faceWordMask,faceWordChain,edgeSupport]
      rw [idle]
      change p.1.val ∆ (faceWordMask (w.take k) ∆ ∅) = p.1.val ∆ faceWordMask (w.take k)
      simp
    | some f =>
      have mem : some f ∈ w := next ▸ List.getElem_mem (l := w) step
      let a : ChamberLocalFace (P.chamberBox j) := ⟨f,P.chamberWord_face hL j p.1 p.2 mem⟩
      right
      refine ⟨a,Subtype.ext ?_⟩
      change (P.chamberSlotPerm hL j (k+1) p).1.val =
        (P.chamberSlotPerm hL j k p).1.val ∆ faceWordMask [some f]
      rw [P.chamberSlot_first hL j p _,P.chamberSlot_first hL j p _,takes,next,chamberFaceWordMask_append,symmDiff_assoc]
  · left
    apply Subtype.ext
    rw [P.chamberSlot_first hL j p _,P.chamberSlot_first hL j p _]
    have length : w.length ≤ k := Nat.le_of_not_gt step
    rw [List.take_of_length_le (length.trans (Nat.le_succ k)),List.take_of_length_le length]

end ChamberPinchedPair
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutPaths

-- P1 SOURCE PaperA.RelayChamberFixedCutTensorization block
/-
module

public import PaperA.RelayChamberFixedCutLaw
public import PaperA.RelayChamberGaugeTagMass
public import PaperA.RelayChamberGaugePinchedLayout

/-! On a feasible physical fiber of the pinched ring, fixing the
exterior and the tags gives a product over individual chambers. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding PaperA.FiniteProductVariance PaperA.FiniteCayleyGap

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

def chartTagEquiv (hL : 5 ≤ L) (i : Fin M) (tag : Bit) :
    (P.tubes hL).TaggedCycle i tag ≃
      PinchedTaggedCycle (L := L) axis P.template.left P.template.right P.template.count tag := by
  let C := P.template.chart hL (P.offset i)
  let e := (P.tubes hL).chartCycles i C
  refine e.subtypeEquiv (fun p => ?_)
  have chartWind : C.wind axis (e p) = h p.val axis := by
    change h (C.extend (C.restrict p.val)) axis = _
    rw [C.extend_restrict p.property.1]
  have nativeWind : C.wind axis (e p) =
      pinchedWind axis P.template.left P.template.right P.template.count (e p) :=
    chamberPinchedChart_wind hL axis P.template.shortRoom P.template.left_axial
      P.template.right_axial P.template.ports_agree P.template.count (P.offset i) (e p)
  exact Iff.of_eq (congrArg (fun b : Bit => b = tag) (chartWind.symm.trans nativeWind))

def referenceOnChart (hL : 5 ≤ L) (base : PhysicalSector L) : Fin M → Bits (PinchedBond (L := L) (R := R) axis) :=
  fun i => (P.template.chart hL (P.offset i)).restrict ((P.tubes hL).anchor base).val

theorem chartTagEquiv_weight (hL : 5 ≤ L) (w : ℝ) (base : PhysicalSector L) (i : Fin M) (tag : Bit)
    (p : (P.tubes hL).TaggedCycle i tag) :
    (P.tubes hL).localWeight (fun _ => w) base i p.val =
      gibbsWeight (fun _ => w) (P.referenceOnChart hL base i + (P.chartTagEquiv hL i tag p).val.val) := by
  let C := P.template.chart hL (P.offset i)
  let e := (P.tubes hL).chartCycles i C
  have recover := (P.tubes hL).localWeight_on_chart i C w base (e p.val)
  change (P.tubes hL).localWeight (fun _ => w) base i (e.symm (e p.val)) = _ at recover
  rw [Equiv.symm_apply_apply] at recover
  rw [gibbsWeight_const_pow]
  change _ = Real.exp (-w) ^ (affineSyndromeSupport (C.restrict ((P.tubes hL).anchor base).val + (e p.val).val)).card
  exact recover

theorem chartTagEquiv_partition (hL : 5 ≤ L) (w : ℝ) (base : PhysicalSector L) (i : Fin M) (tag : Bit) :
    (P.tubes hL).tagWeight (fun _ => w) base i tag =
      ∑ p : PinchedTaggedCycle (L := L) axis P.template.left P.template.right P.template.count tag,
        gibbsWeight (fun _ => w) (P.referenceOnChart hL base i + p.val.val) := by
  unfold ChamberGaugeTubes.tagWeight
  let e := P.chartTagEquiv hL i tag
  calc
    _ = ∑ p, gibbsWeight (fun _ => w) (P.referenceOnChart hL base i + (e p).val.val) :=
      Finset.sum_congr rfl fun p _ => P.chartTagEquiv_weight hL w base i tag p
    _ = _ := Equiv.sum_comp e (fun p => gibbsWeight (fun _ => w) (P.referenceOnChart hL base i + p.val.val))

def tagRepresentative (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
    (parity : ∑ i, tags i = 0) (ref : (P.tubes hL).TagFiber base tags) (i : Fin M) :
    PinchedTaggedCycle (L := L) axis P.template.left P.template.right P.template.count (tags i) :=
  P.chartTagEquiv hL i (tags i) ((P.tubes hL).tagFiberEquiv hL base tags parity ref i)

abbrev ChamberIndex (L R M : ℕ) := Fin M × PinchedIndex L R

abbrev ChamberCoordinates (L R M : ℕ) (axis : Axis) :=
  ∀ j : ChamberIndex L R M, PinchedLocalCycle axis j.2

def chamberCoordinatesEquiv (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
    (parity : ∑ i, tags i = 0) (ref : (P.tubes hL).TagFiber base tags) :
    (P.tubes hL).TagFiber base tags ≃ ChamberCoordinates L R M axis :=
  let e := (P.tubes hL).tagFiberEquiv hL base tags parity
  let f (i : Fin M) := (P.chartTagEquiv hL i (tags i)).trans
    (pinchedTaggedEquiv (P.tagRepresentative hL base tags parity ref i))
  { toFun := fun s j => f j.1 (e s j.1) j.2
    invFun := fun q => e.symm (fun i => (f i).symm (fun j => q (i,j)))
    left_inv := by
      intro s
      apply e.injective
      rw [Equiv.apply_symm_apply]
      funext i
      exact (f i).symm_apply_apply (e s i)
    right_inv := by
      intro q
      funext j
      change (f j.1) (e (e.symm (fun i => (f i).symm (fun k => q (i,k)))) j.1) j.2 = q j
      rw [Equiv.apply_symm_apply]
      exact congrFun ((f j.1).apply_symm_apply (fun k => q (j.1,k))) j.2 }

def localChamberLaw (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
    (parity : ∑ i, tags i = 0) (ref : (P.tubes hL).TagFiber base tags) (w : ℝ)
    (j : ChamberIndex L R M) : PinchedLocalCycle axis j.2 → ℝ :=
  pinchedLocalLaw (P.tagRepresentative hL base tags parity ref j.1)
    (P.referenceOnChart hL base j.1) w j.2

def conditionedChamberFiberLaw (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
    (w : ℝ) (s : (P.tubes hL).TagFiber base tags) : ℝ :=
  Ising.Torus.sectorLaw (fun _ => w) s.val.val / (P.tubes hL).tagMass (fun _ => w) base tags

theorem conditionedChamberFiberLaw_eq_product (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
    (parity : ∑ i, tags i = 0) (ref : (P.tubes hL).TagFiber base tags)
    (w : ℝ) (s : (P.tubes hL).TagFiber base tags) :
    P.conditionedChamberFiberLaw hL base tags w s =
      productWeight (P.localChamberLaw hL base tags parity ref w) (P.chamberCoordinatesEquiv hL base tags parity ref s) := by
  unfold conditionedChamberFiberLaw productWeight
  rw [(P.tubes hL).conditioned_tagFiber_product hL (fun _ => w) base tags parity s,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [P.chartTagEquiv_weight hL w base i (tags i),P.chartTagEquiv_partition hL w base i (tags i)]
  exact pinchedTaggedLaw_eq_product (P.tagRepresentative hL base tags parity ref i)
    (P.referenceOnChart hL base i) w (P.chartTagEquiv hL i (tags i) ((P.tubes hL).tagFiberEquiv hL base tags parity s i))

theorem chamberVariance_transport {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (μ : A → ℝ) (ν : B → ℝ) (f : A → ℝ) (weight : ∀ a, μ a = ν (e a)) :
    finiteVariance μ f = finiteVariance ν (fun b => f (e.symm b)) := by
  have mean : finiteMean μ f = finiteMean ν (fun b => f (e.symm b)) := by
    unfold finiteMean
    rw [← Equiv.sum_comp e (fun b => ν b * f (e.symm b))]
    exact Finset.sum_congr rfl fun a _ => by rw [weight,Equiv.symm_apply_apply]
  unfold finiteVariance
  rw [mean,← Equiv.sum_comp e (fun b => ν b * (f (e.symm b) - finiteMean ν (fun t => f (e.symm t))) ^ 2)]
  exact Finset.sum_congr rfl fun a _ => by rw [weight,Equiv.symm_apply_apply]

private theorem chamberVariance_product {A I : Type*} {X : I → Type*}
    [Fintype A] [Fintype I] [∀ i, Fintype (X i)]
    (e : A ≃ ∀ i, X i) (law : A → ℝ) (μ : ∀ i, X i → ℝ) (f : A → ℝ)
    (same : ∀ s, law s = productWeight μ (e s))
    (normalized : ∀ i, ∑ z, μ i z = 1) (positive : ∀ i z, 0 ≤ μ i z) :
    finiteVariance law f ≤
      ∑ i, finiteMean (productWeight μ)
        (fun x => finiteVariance (μ i) (fun z => f (e.symm (Function.update x i z)))) :=
  (chamberVariance_transport e law _ f same).le.trans
    (finiteVariance_le_sum_coordinateVariance μ normalized positive (fun x => f (e.symm x)))

theorem conditionedChamberVariance_le (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
    (parity : ∑ i, tags i = 0) (ref : (P.tubes hL).TagFiber base tags)
    (w : ℝ) (f : (P.tubes hL).TagFiber base tags → ℝ) :
    letI : DecidableEq (ChamberIndex L R M) := Classical.decEq _
    let e := P.chamberCoordinatesEquiv hL base tags parity ref
    let μ := P.localChamberLaw hL base tags parity ref w
    finiteVariance (P.conditionedChamberFiberLaw hL base tags w) f ≤
      ∑ i, finiteMean (productWeight μ)
        (fun x => finiteVariance (μ i) (fun z => f (e.symm (Function.update x i z)))) := by
  intro e μ
  exact chamberVariance_product e (P.conditionedChamberFiberLaw hL base tags w) μ f
    (P.conditionedChamberFiberLaw_eq_product hL base tags parity ref w)
    (fun j => pinchedLocalLaw_sum (P.tagRepresentative hL base tags parity ref j.1)
      (P.referenceOnChart hL base j.1) w j.2)
    (fun j z => pinchedLocalLaw_nonneg (P.tagRepresentative hL base tags parity ref j.1)
      (P.referenceOnChart hL base j.1) w j.2 z)

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutTensorization

-- P1 SOURCE PaperA.RelayChamberFixedCutVariance block
/-
module

public import PaperA.RelayChamberFixedCutPaths
public import PaperA.RelayChamberPositivePaths
public import PaperA.FiniteCayleyGap

/-! Conditional variance of one native chamber with fixed boundary.
The path uses the original deterministic XOR word and its two-copy cost. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.FiniteCayleyGap
open PaperA.Relay.Density

variable {L R : ℕ} [NeZero L] {axis station : Axis}

instance chamberLocalStateFintype (A : Finset (Bond L)) (b : Bits (Vertex L)) :
    Fintype (ChamberLocalState A b) := Fintype.ofFinite _

instance chamberLocalFaceFintype (B : Axis → Arc L) :
    Fintype (ChamberLocalFace B) := Fintype.ofFinite _

def chamberLocalBoltzmann {A : Finset (Bond L)} {b : Bits (Vertex L)}
    (w : ℝ) (s : ChamberLocalState A b) : ℝ :=
  Real.exp (-w * (s.val.card : ℝ))

def chamberLocalPartition (A : Finset (Bond L)) (b : Bits (Vertex L)) (w : ℝ) : ℝ :=
  ∑ s : ChamberLocalState A b, chamberLocalBoltzmann w s

def chamberLocalSyndromeLaw {A : Finset (Bond L)} {b : Bits (Vertex L)}
    (w : ℝ) (s : ChamberLocalState A b) : ℝ :=
  chamberLocalBoltzmann w s / chamberLocalPartition A b w

theorem chamberLocalSyndromeLaw_nonneg {A : Finset (Bond L)} {b : Bits (Vertex L)}
    (w : ℝ) (s : ChamberLocalState A b) : 0 ≤ chamberLocalSyndromeLaw w s :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem chamberLocalPartition_pos {A : Finset (Bond L)} {b : Bits (Vertex L)}
    (w : ℝ) (ref : ChamberLocalState A b) : 0 < chamberLocalPartition A b w :=
  Finset.sum_pos' (fun _ _ => (Real.exp_pos _).le) ⟨ref,Finset.mem_univ _,Real.exp_pos _⟩

theorem chamberLocalSyndromeLaw_sum {A : Finset (Bond L)} {b : Bits (Vertex L)}
    (w : ℝ) (ref : ChamberLocalState A b) :
    ∑ s : ChamberLocalState A b, chamberLocalSyndromeLaw w s = 1 := by
  unfold chamberLocalSyndromeLaw
  rw [← Finset.sum_div]
  exact div_self (chamberLocalPartition_pos w ref).ne'

theorem chamberLocalSyndromeLaw_pair {A : Finset (Bond L)} {b : Bits (Vertex L)}
    (w : ℝ) (s t : ChamberLocalState A b) :
    chamberLocalSyndromeLaw w s * chamberLocalSyndromeLaw w t =
      pairWeight w (s.val,t.val) / (chamberLocalPartition A b w)^2 := by
  unfold chamberLocalSyndromeLaw chamberLocalBoltzmann pairWeight
  rw [div_mul_div_comm,← Real.exp_add,← mul_add,pow_two]

private theorem chamberFiniteVariance_eq_raw {X : Type*} [Fintype X] (μ f : X → ℝ)
    (normalized : ∑ x, μ x = 1) :
    finiteVariance μ f = (∑ x, μ x*f x^2) - (∑ x, μ x*f x)^2 := by
  let m := finiteMean μ f
  change (∑ x, μ x*(f x-m)^2) = _
  calc
    _ = (∑ x, μ x*f x^2) - (2*m)*(∑ x, μ x*f x) + (m^2)*(∑ x, μ x) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [normalized]; unfold m finiteMean; ring

namespace ChamberPinchedPair

variable (P : ChamberPinchedPair L R axis station)

theorem chamberSlot_density (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    {w : ℝ} (hw : 0 ≤ w) (k : ℕ)
    (p : ChamberLocalState (P.chamberEdges hL j) b × ChamberLocalState (P.chamberEdges hL j) b) :
    chamberLocalSyndromeLaw w p.1 * chamberLocalSyndromeLaw w p.2 ≤
      Real.exp (192*w*(R : ℝ)) *
        (chamberLocalSyndromeLaw w (P.chamberSlotPerm hL j k p).1 *
         chamberLocalSyndromeLaw w (P.chamberSlotPerm hL j k p).2) := by
  rw [chamberLocalSyndromeLaw_pair,chamberLocalSyndromeLaw_pair,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have values := P.chamberSlot_values hL j k p
  change ((P.chamberSlotPerm hL j k p).1.val,(P.chamberSlotPerm hL j k p).2.val) = _ at values
  rw [values]
  have lower := pinchedChamberPairLocalSlot_weight_lower hL axis P.chamberRoom P.left P.right
    P.left_axial P.right_axial P.ports_agree j hw p.1.val p.2.val
    (p.1.property.2.trans p.2.property.2.symm) (chamberLocalMask_xor_subset p.1.property.1 p.2.property.1) k
  have h := mul_le_mul_of_nonneg_left lower (Real.exp_pos (192*w*(R : ℝ))).le
  rw [← mul_assoc,← Real.exp_add,show 192*w*(R : ℝ) + -192*w*(R : ℝ) = 0 by ring,Real.exp_zero,one_mul] at h
  exact h

theorem chamberLocalVariance_le (hL : 5 ≤ L) (j : PinchedIndex L R) {b : Bits (Vertex L)}
    {w : ℝ} (hw : 0 ≤ w) (ref : ChamberLocalState (P.chamberEdges hL j) b)
    (f : ChamberLocalState (P.chamberEdges hL j) b → ℝ) :
    finiteVariance (chamberLocalSyndromeLaw w) f ≤
      (((64*L^4*R : ℕ) : ℝ)^2*Real.exp (192*w*(R : ℝ))/2) *
        ∑ s, chamberLocalSyndromeLaw w s *
          ∑ a : ChamberLocalFace (P.chamberBox j), (f (P.chamberJump hL j s a)-f s)^2 := by
  have normalized := chamberLocalSyndromeLaw_sum w ref
  rw [chamberFiniteVariance_eq_raw _ _ normalized]
  exact chamberPositivePairVariance _ (chamberLocalSyndromeLaw_nonneg w) normalized
    (P.chamberJump hL j) (P.chamberSlotPerm hL j) _ _
    (fun p _ => P.chamberSlot_start hL j p) (fun p _ => P.chamberSlot_finish hL j p)
    (fun k _ p _ => P.chamberSlot_step hL j p k) (fun k _ p => P.chamberSlot_density hL j hw k p) f

end ChamberPinchedPair
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutVariance

-- P1 SOURCE PaperA.RelayChamberGaugeAveragedRing block
/-
module

public import PaperA.RelayChamberGaugeMeanLaw
public import PaperA.RelayChamberGaugePhysicalTagRing

/-! Average the conditional signed ring inequality over realized
exteriors and the spectator sector with their physical Gibbs weights. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient
open PaperA.Relay.Current PaperA.Relay.Scan

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

namespace ChamberGaugeTubes

variable (T : ChamberGaugeTubes L M axis)

abbrev ExteriorKey := Set.range T.exterior

instance exteriorKeyFintype : Fintype T.ExteriorKey := Fintype.ofFinite _

def exteriorKey (s : PhysicalSector L) : T.ExteriorKey := ⟨T.exterior s,⟨s,rfl⟩⟩

theorem anchorOn_exterior (b : T.ExteriorKey) : T.exterior (T.anchorOn b) = b.val :=
  b.property.choose_spec

private def exteriorKeyEquiv : (Σ b : T.ExteriorKey, T.ExteriorFiber (T.anchorOn b)) ≃ PhysicalSector L :=
  (Equiv.sigmaCongrRight fun b =>
    { toFun := fun s => ⟨s.val,Subtype.ext (s.property.trans (T.anchorOn_exterior b))⟩
      invFun := fun s => ⟨s.val,(congrArg Subtype.val s.property).trans (T.anchorOn_exterior b).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (Equiv.sigmaFiberEquiv T.exteriorKey)

theorem sum_exteriorTag (hL : 5 ≤ L) (w : ℝ)
    (F : Bits (Bond L) → ChamberTags (I := Fin M) 0 → ℝ) :
    (∑ s : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) s * F (T.exterior s) (T.tagState hL s)) =
      ∑ b : T.ExteriorKey, ∑ t : ChamberTags (I := Fin M) 0,
        T.tagMass (fun _ => w) (T.anchorOn b) t.val * F b.val t := by
  let π := Ising.Torus.sectorLaw (L := L) (fun _ => w)
  let G (s : PhysicalSector L) := π s * F (T.exterior s) (T.tagState hL s)
  change (∑ s, G s) = _
  rw [← Equiv.sum_comp T.exteriorKeyEquiv G,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  change (∑ s : T.ExteriorFiber (T.anchorOn b), G s.val) = _
  rw [← Equiv.sum_comp (T.exteriorTagsEquiv hL (T.anchorOn b))
    (fun s : T.ExteriorFiber (T.anchorOn b) => G s.val),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  change (∑ s : T.TagFiber (T.anchorOn b) t.val, G s.val.val) =
    T.tagMass (fun _ => w) (T.anchorOn b) t.val * F b.val t
  unfold tagMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  have ext : T.exterior s.val.val = b.val := s.val.property.trans (T.anchorOn_exterior b)
  have tag : T.tagState hL s.val.val = t := Subtype.ext s.property
  unfold G
  rw [ext,tag]

end ChamberGaugeTubes

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)
variable [NeZero M]

def tagMeanStepSquare (hL : 5 ≤ L) (w : ℝ) (kind : PauliKind) (f : Syndrome (L := L) → ℝ)
    (other : PhysicalSector L) (b : Bits (Bond L)) (t : ChamberTags (I := Fin M) 0) (k : ℕ) : ℝ :=
  (P.tagMeanAt hL w kind f other b t.val - chamberGaugeStepSign M k *
    P.tagMeanAt hL w kind f other b (chamberTagRingMove 0 (chamberGaugeStation M) k t).val)^2

def averagedTagDifference (hL : 5 ≤ L) (w : ℝ) (kind : PauliKind) (f : Syndrome (L := L) → ℝ)
    (k : ℕ) : ℝ :=
  let T := P.tubes hL
  ∑ other : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) other *
    ∑ s : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) s *
      P.tagMeanStepSquare hL w kind f other (T.exterior s) (T.tagState hL s) k

set_option maxHeartbeats 800000 in
private theorem tagMass_ring (hL : 5 ≤ L) {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness) (base : PhysicalSector L)
    (F : ChamberTags (I := Fin M) 0 → ℝ) :
    let T := P.tubes hL
    let W := T.tagMass (fun _ => w) base
    4 * (∑ t, W t.val * F t^2) ≤ (M : ℝ)*(2/pStar)^2 * ∑ k ∈ Finset.range M,
      ∑ t, W t.val *
        (F t - chamberGaugeStepSign M k * F (chamberTagRingMove 0 (chamberGaugeStation M) k t))^2 := by
  intro T W
  let π := Ising.Torus.sectorLaw (L := L) (fun _ => w)
  let mass := ∑ s : T.ExteriorFiber base, π s.val
  let μ := T.conditionalTagMass (fun _ => w) base
  have massPos : 0 < mass := by
    have atom : ∀ s, 0 < π s := fun s =>
      div_pos (chamberGibbsWeight_pos w s.val) (physical_partition_pos (fun _ => w))
    exact Finset.sum_pos' (fun s _ => (atom s.val).le) ⟨⟨base,rfl⟩,Finset.mem_univ _,atom base⟩
  have scale (G : ChamberTags (I := Fin M) 0 → ℝ) :
      mass * (∑ t, μ t * G t) = ∑ t, W t.val * G t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change mass * ((W t.val / mass) * G t) = _
    rw [← mul_assoc,mul_comm mass,div_mul_cancel₀ _ massPos.ne']
  let step (k : ℕ) (t : ChamberTags (I := Fin M) 0) :=
    (F t - chamberGaugeStepSign M k * F (chamberTagRingMove 0 (chamberGaugeStation M) k t))^2
  let C := (M : ℝ)*(2/pStar)^2
  have ringIneq : 4*(∑ t, μ t * F t^2) ≤ C*∑ k ∈ Finset.range M, ∑ t, μ t * step k t := by
    have raw := P.conditional_tagRing hL hw positive free base F
    dsimp only at raw
    have same : Classical.decEq (Fin M) = (inferInstance : DecidableEq (Fin M)) := Subsingleton.elim _ _
    rw [same] at raw
    exact raw
  calc
    _ = mass * (4*(∑ t, μ t * F t^2)) := by
      rw [mul_left_comm mass 4,scale (fun t => F t^2)]
    _ ≤ mass * (C*∑ k ∈ Finset.range M, ∑ t, μ t * step k t) :=
      mul_le_mul_of_nonneg_left ringIneq massPos.le
    _ = C*(∑ k ∈ Finset.range M, ∑ t, W t.val * step k t) := by
      rw [mul_left_comm mass C,Finset.mul_sum]
      exact congrArg (C * ·) (Finset.sum_congr rfl fun k _ => scale (step k))

theorem averaged_tagRing (hL : 5 ≤ L) {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness) (kind : PauliKind) (f : Syndrome (L := L) → ℝ) :
    4 * P.averagedTagMeanSquare hL w kind f ≤ ((M : ℝ)*(2/pStar)^2) *
      ∑ k ∈ Finset.range M, P.averagedTagDifference hL w kind f k := by
  let T := P.tubes hL
  let π := Ising.Torus.sectorLaw (L := L) (fun _ => w)
  let C := (M : ℝ)*(2/pStar)^2
  let A (other : PhysicalSector L) := ∑ s : PhysicalSector L, π s * (P.stateTagMean hL w kind f other s)^2
  let D (other : PhysicalSector L) (k : ℕ) :=
    ∑ s : PhysicalSector L, π s * P.tagMeanStepSquare hL w kind f other (T.exterior s) (T.tagState hL s) k
  have each (other : PhysicalSector L) : 4*A other ≤ C*∑ k ∈ Finset.range M, D other k := by
    have Aeq : A other = ∑ b : T.ExteriorKey, ∑ t : ChamberTags (I := Fin M) 0,
        T.tagMass (fun _ => w) (T.anchorOn b) t.val * (P.tagMeanAt hL w kind f other b.val t.val)^2 :=
      T.sum_exteriorTag hL w (fun b t => (P.tagMeanAt hL w kind f other b t.val)^2)
    have Deq (k : ℕ) : D other k = ∑ b : T.ExteriorKey, ∑ t : ChamberTags (I := Fin M) 0,
        T.tagMass (fun _ => w) (T.anchorOn b) t.val * P.tagMeanStepSquare hL w kind f other b.val t k :=
      T.sum_exteriorTag hL w (fun b t => P.tagMeanStepSquare hL w kind f other b t k)
    rw [Aeq]
    simp_rw [Deq]
    rw [Finset.sum_comm (s := Finset.range M),Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    have bound := P.tagMass_ring hL hw positive free (T.anchorOn b)
      (fun t => P.tagMeanAt hL w kind f other b.val t.val)
    exact bound
  change 4*(∑ other, π other*A other) ≤ C*∑ k ∈ Finset.range M, ∑ other, π other*D other k
  calc
    _ = ∑ other, π other*(4*A other) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ∑ other, π other*(C*∑ k ∈ Finset.range M, D other k) :=
      Finset.sum_le_sum fun other _ => mul_le_mul_of_nonneg_left (each other) (Ising.Torus.sectorLaw_nonneg _ _)
    _ = _ := by
      simp only [mul_left_comm (π _) C,← Finset.mul_sum]
      congr 1
      simp only [Finset.mul_sum]
      exact Finset.sum_comm

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeAveragedRing

-- P1 SOURCE PaperA.RelayChamberGaugeBridgeEnergy block
/-
module

public import PaperA.RelayChamberGaugeBridgeSlots
public import PaperA.RelayChamberNativeBridgeEnergy

/-! Appendix O's signed bridge difference at each station of the common
gauge. Its energy bound uses the global slot law and the native rate floor. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay PaperA.Relay.Current PaperA.Relay.Scan

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

def bridgeWeightAt (hL : 5 ≤ L) (w : ℝ) (i : Fin M) (p : ChamberBridgeSample L) : ℝ :=
  Ising.Torus.sectorLaw (fun _ => w) p.1 * P.drawAt hL (Real.exp (-w)) i p.2.1 p.2.2

def bridgeDifferenceAt (hL : 5 ≤ L) (hR : 0 < R) (kind : PauliKind)
    (w : ℝ) (i : Fin M) (f : Syndrome (L := L) → ℝ) : ℝ :=
  ∑ p : ChamberBridgeSample L, P.bridgeWeightAt hL w i p *
    (f (syndromeWithActiveMask kind p.2.1 p.1) - chamberGaugeStepSign M i.val *
      f (syndromeWithActiveMask kind (P.endAt hL hR i p.2).1 p.1))^2

theorem wordAt_stepSign [NeZero M] (hL : 5 ≤ L) (hR : 0 < R) (kind : PauliKind)
    (χ : logicalKernel hL →ₗ[Bit] Bit)
    (detected : χ (chamberRingLogicalSheet hL kind P.frame P.refShift) = 1)
    (i : Fin M) (s other : PhysicalSector L) (ω : Finset (Bond L)) (active : P.activeAt hL i ω) :
    signProduct hL ((P.reference hL).gaugeSection hL kind) χ (syndromeWithActiveMask kind s other)
      (nativeFaceWord hL kind (P.wordAt hL hR i ω)) = chamberGaugeStepSign M i.val := by
  rw [P.wordAt_eq hL hR i ω active]
  exact P.bridgeWord_sign hL hR kind χ detected i s other _ active

private theorem chamberGauge_syndrome_eq_iff (kind : PauliKind) {s u a b : PhysicalSector L} :
    syndromeWithActiveMask kind s a = syndromeWithActiveMask kind u b ↔ s=u ∧ a=b := by
  cases kind <;> simp [syndromeWithActiveMask, and_comm]

theorem bridgeDifferenceAt_le_energy [NeZero M] (hL : 5 ≤ L) (hR : 0 < R)
    {w g pStar : ℝ} (hw : 0 < w) (hg : 0 < g) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness)
    (kind : PauliKind) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (detected : χ (chamberRingLogicalSheet hL kind P.frame P.refShift) = 1)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s a, g ≤ (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w)
      ((P.reference hL).gaugeSection hL kind) χ rates).rate s a)
    (i : Fin M) (f : Syndrome (L := L) → ℝ) :
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w)
      ((P.reference hL).gaugeSection hL kind) χ rates
    P.bridgeDifferenceAt hL hR kind w i f ≤
      ((401408*(L : ℝ)^76*(2 : ℝ)^(20636*R)*Real.exp (627*(R : ℝ)*w))*((2/pStar)^2/g))*sys.energy f := by
  intro sys
  let base := (P.reference hL).gaugeSection hL kind
  let start (p : ChamberBridgeSample L) := syndromeWithActiveMask kind p.2.1 p.1
  let word (p : ChamberBridgeSample L) := nativeFaceWord hL kind (P.wordAt hL hR i p.2.2)
  let weight := P.bridgeWeightAt hL w i
  let N := 448*L^10
  let r := 10*R+1
  let S := chamberSliceLengthBound axis (P.pair i).pairBox
  let cap := (chamberNativeRecordBound L (max (8*r+10) (S+1)) 14 : ℝ) *
    ((2/pStar)^2/(Real.exp (-w))^(24*r+11*S))
  let paths (p : ChamberBridgeSample L) : NativePath sys N :=
    nativePathOfWord hL (fun _ => w) (fun _ => w) base χ rates N (start p) (word p)
  let law := Ising.Torus.sectorLaw (L := L) (fun _ => w)
  have length (p : ChamberBridgeSample L) : (word p).length ≤ N := by
    simpa [word, nativeFaceWord, N] using P.wordAt_length hL hR i p.2.2
  have nonneg (p : ChamberBridgeSample L) : 0 ≤ weight p :=
    mul_nonneg (Ising.Torus.sectorLaw_nonneg _ _) (P.drawAt_nonneg hL hw positive free i p.2.1 p.2.2)
  have state (t : ℕ) (p : ChamberBridgeSample L) :
      (paths p).state t = syndromeWithActiveMask kind (P.slotAt hL hR i t p.2).1 p.1 := by
    change endState hL (start p) ((word p).take t) = _
    change endState hL (syndromeWithActiveMask kind p.2.1 p.1)
      ((nativeFaceWord hL kind (P.wordAt hL hR i p.2.2)).take t) = _
    rw [nativeFaceWord, ← List.map_take, ← nativeFaceWord, chamberBridge_nativeEndState]
    rfl
  have density (t : ℕ) (s other : PhysicalSector L) :
      timeMarginal weight paths t (syndromeWithActiveMask kind s other) ≤
        cap * sys.π (syndromeWithActiveMask kind s other) := by
    have projection :
        timeMarginal weight paths t (syndromeWithActiveMask kind s other) =
          law other * ∑ p : PhysicalSector L × Finset (Bond L), if (P.slotAt hL hR i t p).1 = s
            then P.drawAt hL (Real.exp (-w)) i p.1 p.2 else 0 := by
      rw [timeMarginal, Fintype.sum_prod_type, Finset.sum_eq_single other]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hit : (P.slotAt hL hR i t p).1 = s <;>
          simp [state, chamberGauge_syndrome_eq_iff, weight, bridgeWeightAt, law, hit]
      · intro b _ different
        exact Finset.sum_eq_zero fun p _ => by simp [state, chamberGauge_syndrome_eq_iff, different]
      · simp
    have systemLaw : sys.π (syndromeWithActiveMask kind s other) = law s * law other := by
      change (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight (syndromeWithActiveMask kind s other) = _
      cases kind
      · exact (syndromeLaw_eq_twoSector (fun _ => w) (fun _ => w) other s).trans (mul_comm _ _)
      · exact syndromeLaw_eq_twoSector (fun _ => w) (fun _ => w) s other
    calc
      _ = _ := projection
      _ ≤ law other * (cap * law s) :=
        mul_le_mul_of_nonneg_left (P.drawAt_slot_marginal hL hR hw positive free i t s)
          (Ising.Torus.sectorLaw_nonneg _ _)
      _ = _ := by rw [systemLaw]; ring
  have capNonneg : 0 ≤ cap :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (pow_nonneg (Real.exp_pos _).le _))
  have energy := chamberSigned_paths_le_energy weight nonneg paths capNonneg hg floor
    (fun t _ s => by
      obtain ⟨⟨a,b⟩,eq⟩ := physicalSectorsEquiv.surjective s
      cases kind
      · exact eq ▸ density t b a
      · exact eq ▸ density t a b) f
  have first (p : ChamberBridgeSample L) : (paths p).state 0 = start p := rfl
  have last (p : ChamberBridgeSample L) :
      (paths p).state N = syndromeWithActiveMask kind (P.endAt hL hR i p.2).1 p.1 := by
    change endState hL (start p) ((word p).take N) = _
    rw [List.take_of_length_le (length p)]
    exact P.endAt_native hL hR kind i p.2 p.1
  have inactive (p : ChamberBridgeSample L) (notActive : ¬ P.activeAt hL i p.2.2) : weight p = 0 := by
    have zero := (P.pair i).draw_zero_of_inactive hL hw positive free
      (chamberTranslateSector hL (-P.offset i) p.2.1) notActive
    change law p.1 * P.drawAt hL (Real.exp (-w)) i p.2.1 p.2.2 = 0
    rw [drawAt, zero, mul_zero]
  have sign (p : ChamberBridgeSample L) (active : P.activeAt hL i p.2.2) :
      (paths p).transportSign N = chamberGaugeStepSign M i.val := by
    change (nativePathOfWord hL (fun _ => w) (fun _ => w) base χ rates N (start p) (word p)).transportSign N = _
    rw [nativePathOfWord_transportSign, List.take_of_length_le (length p)]
    exact P.wordAt_stepSign hL hR kind χ detected i p.2.1 p.1 p.2.2 active
  have identify : P.bridgeDifferenceAt hL hR kind w i f =
      ∑ p, weight p * (f ((paths p).state 0) - (paths p).transportSign N * f ((paths p).state N))^2 := by
    unfold bridgeDifferenceAt
    apply Finset.sum_congr rfl
    intro p _
    change weight p * _ = weight p * _
    by_cases active : P.activeAt hL i p.2.2
    · rw [first, last, sign p active]
    · rw [inactive p active, zero_mul, zero_mul]
  have width : ∀ j ≠ axis, ((P.pair i).pairBox j).width ≤ 10*R+1 :=
    fun j _ => chamberPinchedPairBox_width axis station (P.pair i).gap _ (P.pair i).neighboring j
  have scaling := chamberBridge_energy_coefficient_scaling hR axis (P.pair i).pairBox width
    (H := (2/pStar)^2) (sq_nonneg _) hw.le hg
  rw [identify]
  exact energy.trans (mul_le_mul_of_nonneg_right scaling (sys.energy_nonneg f))

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeBridgeEnergy

-- P1 SOURCE PaperA.RelayChamberGaugeFilling block
/-
module

public import PaperA.RelayChamberBridgeFilling
public import PaperA.RelayChamberPhysicalFiber
public import PaperA.RelayBoxedEndpointGauge

/-! Tube-supported, zero-tag increments admit local cubical representatives. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus
open PaperA.PauliQuotient PaperA.Relay.Scan PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def chamberBondChain : Bits (Bond L) →ₗ[Bit] Chain (Grid.Word L 4) :=
  (recode edgeKey).comp edgeEncoding

theorem chamberBondChain_edgeSupport (q : Bits (Bond L)) :
    chamberBondChain q = bondMaskChain (edgeSupport q) := by
  change recode edgeKey (edgeEncoding q) =
    recode edgeKey (edgeEncoding (edgeBits (edgeSupport q)))
  rw [edgeBits_edgeSupport]

def ChamberTubeRegion.full {axis : Axis} (T : ChamberTubeRegion L axis) : ChamberTubeRegion L axis where
  box := T.box
  room := T.room
  edges := chamberPairCylinderBonds axis T.box
  inside := Finset.Subset.rfl

theorem chamberTubeCorrection_exists (hL : 5 ≤ L) {axis : Axis}
    (T : ChamberTubeRegion L axis) {q : Bits (Bond L)} (supported : q ∈ openSpace T.full.edges)
    (closed : even (graph L) q) (tagZero : h q axis = 0) :
    ∃ C : TwoChain L, C.val ∈ productChains (chamberPairCylinderRegion axis T.box) 2 ∧
      d 4 C.val = chamberBondChain q := by
  obtain ⟨c,legal,fill⟩ := T.full.physical_of_tag_zero hL supported closed tagZero
  have localBond : bondMaskChain (edgeSupport q) ∈
      productChains (chamberPairCylinderRegion axis T.box) 1 :=
    chamberPairCylinder_bondMask_local hL axis T.box T.room _ (by
      intro e he
      by_contra absent
      exact (mem_edgeSupport.mp he) (supported e absent))
  rw [← chamberBondChain_edgeSupport] at localBond
  have boundary : d 4 (recode faceKey c) = chamberBondChain q := by
    change d 4 (recode faceKey c) = recode edgeKey (edgeEncoding q)
    rw [d_faces c legal,fill]
  obtain ⟨C,localC,hC⟩ := exists_product_filling _ localBond (recode_faces_grade hL c legal) boundary
  exact ⟨⟨C,fun _ hz => (localC hz).2⟩,localC,hC⟩

theorem chamberSectorBoundary_of_bondChain (hL : 5 ≤ L) (C : TwoChain L) (q : Bits (Bond L))
    (boundary : d 4 C.val = chamberBondChain q) :
    sectorBoundary hL (sectorClass C) = edgeEncoding q := by
  rw [chamberBondChain_edgeSupport] at boundary
  rw [sectorBoundary_of_bondMask_boundary hL C _ boundary,edgeBits_edgeSupport]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeFilling

-- P1 SOURCE PaperA.RelayChamberGaugeGlobalLaw block
/-
module

public import PaperA.RelayChamberGaugeGlobalFiber

/-! The physical Gibbs law at fixed exterior has the parity-conditioned
product law of the tags. At fixed tags it factors over the tube cycles. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay PaperA.Relay.Current

variable {L M : ℕ} [NeZero L] {axis : Axis}

namespace ChamberGaugeTubes

variable (T : ChamberGaugeTubes L M axis)

def gaugeBondWeight (w : Bond L → ℝ) (q : Bits (Bond L)) (e : Bond L) : ℝ :=
  if q e = 0 then 1 else Real.exp (-w e)

def localWeight (w : Bond L → ℝ) (base : PhysicalSector L) (i : Fin M) (p : T.Cycle i) : ℝ :=
  ∏ e ∈ (T.tube i).edges, gaugeBondWeight w ((T.anchor base).val + p.val) e

def outsideWeight (w : Bond L → ℝ) (base : PhysicalSector L) : ℝ :=
  ∏ e ∈ Finset.univ \ T.allEdges, gaugeBondWeight w (T.anchor base).val e

theorem outsideWeight_pos (w : Bond L → ℝ) (base : PhysicalSector L) :
    0 < T.outsideWeight w base := by
  apply Finset.prod_pos
  intro e _
  unfold gaugeBondWeight
  split <;> positivity

def tagWeight (w : Bond L → ℝ) (base : PhysicalSector L) (i : Fin M) (b : Bit) : ℝ :=
  ∑ p : T.TaggedCycle i b, T.localWeight w base i p.val

def tagMass (w : Bond L → ℝ) (base : PhysicalSector L) (tags : Bits (Fin M)) : ℝ :=
  ∑ s : T.TagFiber base tags, Ising.Torus.sectorLaw w s.val.val

theorem gibbsWeight_assemble (hL : 5 ≤ L) (w : Bond L → ℝ)
    (base : PhysicalSector L) (p : T.ParityParts) :
    gibbsWeight w (T.assemble hL base p).val.val =
      T.outsideWeight w base * ∏ i, T.localWeight w base i (p.val i) := by
  let state := (T.assemble hL base p).val.val
  have whole : gibbsWeight w state = ∏ e, gaugeBondWeight w state e := rfl
  have rest : (∏ e ∈ Finset.univ \ T.allEdges, gaugeBondWeight w state e) =
      T.outsideWeight w base := by
    apply Finset.prod_congr rfl
    intro e he
    have off := (Finset.mem_sdiff.mp he).2
    have eq : state e = (T.anchor base).val e := by
      change ((T.anchor base).val + ∑ j, (p.val j).val) e = _
      rw [Pi.add_apply,T.sum_cycles_outside _ off,add_zero]
    simp only [gaugeBondWeight,eq]
  have inside : (∏ e ∈ T.allEdges, gaugeBondWeight w state e) =
      ∏ i, T.localWeight w base i (p.val i) := by
    rw [allEdges,Finset.prod_biUnion (by
      intro i _ j _ diff
      exact ChamberTubeRegion.disjoint_edges (T.apart i j diff))]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro e hit
    have eq : state e = ((T.anchor base).val + (p.val i).val) e := by
      change ((T.anchor base).val + ∑ j, (p.val j).val) e = _
      rw [Pi.add_apply,Pi.add_apply,T.sum_cycles_value _ hit]
    simp only [gaugeBondWeight,eq]
  rw [← rest,← inside,Finset.prod_sdiff (Finset.subset_univ _)]
  exact whole

theorem sectorLaw_tagFiber (hL : 5 ≤ L) (w : Bond L → ℝ)
    (base : PhysicalSector L) (tags : Bits (Fin M)) (parity : ∑ i, tags i = 0)
    (s : T.TagFiber base tags) :
    Ising.Torus.sectorLaw w s.val.val =
      (T.outsideWeight w base / physicalMass w (fun _ => True)) *
        ∏ i, T.localWeight w base i ((T.tagFiberEquiv hL base tags parity s) i).val := by
  have rebuild := T.assemble_splitParts hL base s.val
  have value : (T.assemble hL base (T.splitParts hL s.val.val)).val.val = s.val.val.val :=
    congrArg (fun t : T.ExteriorFiber base => t.val.val) rebuild
  unfold Ising.Torus.sectorLaw
  rw [← value,T.gibbsWeight_assemble hL]
  simp only [tagFiberEquiv,Equiv.coe_fn_mk]
  ring

private theorem chamberWeight_sum_product {S I : Type*} {P : I → Type*}
    [Fintype S] [Fintype I] [∀ i, Fintype (P i)]
    (e : S ≃ ∀ i, P i) (W : ∀ i, P i → ℝ) (K : ℝ) (v : S → ℝ)
    (factor : ∀ s, v s = K * ∏ i, W i (e s i)) :
    (∑ s, v s) = K * ∏ i, ∑ q, W i q := by
  calc
    _ = ∑ s, K * ∏ i, W i (e s i) := Finset.sum_congr rfl fun s _ => factor s
    _ = K * ∑ s, ∏ i, W i (e s i) := (Finset.mul_sum _ _ _).symm
    _ = K * ∑ p : ∀ i, P i, ∏ i, W i (p i) :=
      congrArg (K * ·) (Equiv.sum_comp e (fun p : ∀ i, P i => ∏ i, W i (p i)))
    _ = _ := congrArg (K * ·) (Fintype.prod_sum W).symm

theorem tagMass_product (hL : 5 ≤ L) (w : Bond L → ℝ)
    (base : PhysicalSector L) (tags : Bits (Fin M)) (parity : ∑ i, tags i = 0) :
    T.tagMass w base tags =
      (T.outsideWeight w base / physicalMass w (fun _ => True)) *
        ∏ i, T.tagWeight w base i (tags i) := by
  exact chamberWeight_sum_product (T.tagFiberEquiv hL base tags parity)
    (fun i (p : T.TaggedCycle i (tags i)) => T.localWeight w base i p.val)
    (T.outsideWeight w base / physicalMass w (fun _ => True))
    (fun s : T.TagFiber base tags => Ising.Torus.sectorLaw w s.val.val)
    (T.sectorLaw_tagFiber hL w base tags parity)

theorem conditioned_tagFiber_product (hL : 5 ≤ L) (w : Bond L → ℝ)
    (base : PhysicalSector L) (tags : Bits (Fin M)) (parity : ∑ i, tags i = 0)
    (s : T.TagFiber base tags) :
    Ising.Torus.sectorLaw w s.val.val / T.tagMass w base tags =
      ∏ i, (T.localWeight w base i ((T.tagFiberEquiv hL base tags parity s) i).val /
        T.tagWeight w base i (tags i)) := by
  rw [T.sectorLaw_tagFiber hL w base tags parity,T.tagMass_product hL w base tags parity,
    Finset.prod_div_distrib]
  exact mul_div_mul_left _ _ (div_pos (T.outsideWeight_pos w base) (physical_partition_pos w)).ne'

def exteriorTagsEquiv (hL : 5 ≤ L) (base : PhysicalSector L) :
    (Σ t : ChamberTags (I := Fin M) 0, T.TagFiber base t.val) ≃ T.ExteriorFiber base where
  toFun p := p.2.val
  invFun s := ⟨T.tagState hL s.val,⟨s,rfl⟩⟩
  left_inv := by
    rintro ⟨t,s,decode⟩
    have same : T.tagState hL s.val = t := Subtype.ext decode
    cases same
    rfl
  right_inv _ := rfl

theorem exteriorMass_sum_tags (hL : 5 ≤ L) (w : Bond L → ℝ) (base : PhysicalSector L) :
    letI : DecidableEq (Fin M) := Classical.decEq _
    (∑ s : T.ExteriorFiber base, Ising.Torus.sectorLaw w s.val) =
      ∑ t : ChamberTags (I := Fin M) 0, T.tagMass w base t.val := by
  let _ : DecidableEq (Fin M) := Classical.decEq _
  exact (Equiv.sum_comp (T.exteriorTagsEquiv hL base)
    (fun s : T.ExteriorFiber base => Ising.Torus.sectorLaw w s.val)).symm.trans
      (Fintype.sum_sigma (fun p : Σ t : ChamberTags (I := Fin M) 0, T.TagFiber base t.val =>
        Ising.Torus.sectorLaw w p.2.val.val))

theorem exterior_tagLaw (hL : 5 ≤ L) (w : Bond L → ℝ)
    (base : PhysicalSector L) (t : ChamberTags (I := Fin M) 0) :
    T.tagMass w base t.val / (∑ s : T.ExteriorFiber base, Ising.Torus.sectorLaw w s.val) =
      chamberTagLaw 0 (T.tagWeight w base) t := by
  let _ : DecidableEq (Fin M) := Classical.decEq _
  rw [T.exteriorMass_sum_tags hL]
  let K := T.outsideWeight w base / physicalMass w (fun _ => True)
  have factor (r : ChamberTags (I := Fin M) 0) :
      T.tagMass w base r.val = K * chamberTagProduct (T.tagWeight w base) r.val :=
    T.tagMass_product hL w base r.val r.property
  have all : (∑ r : ChamberTags (I := Fin M) 0, T.tagMass w base r.val) =
      K * ∑ r : ChamberTags (I := Fin M) 0, chamberTagProduct (T.tagWeight w base) r.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => factor r
  rw [factor t,all]
  unfold chamberTagLaw
  exact mul_div_mul_left _ _ (div_pos (T.outsideWeight_pos w base) (physical_partition_pos w)).ne'

end ChamberGaugeTubes
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeGlobalLaw

-- P1 SOURCE PaperA.RelayChamberGaugeMeanLaw block
/-
module

public import PaperA.RelayChamberFixedCutAveraging
public import PaperA.RelayChamberPinchedConditionalMeans

/-! Conditional means on the complete exterior and tag label. The residual
in the physical Gibbs norm is exactly the averaged chamber variance. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.FiniteCayleyGap PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient
open PaperA.Relay.Current PaperA.Relay.Scan

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

namespace ChamberGaugeTubes

variable (T : ChamberGaugeTubes L M axis)

theorem sum_tagFiber_eq_filter (base : PhysicalSector L) (tags : Bits (Fin M)) (F : PhysicalSector L → ℝ) :
    (∑ s : T.TagFiber base tags, F s.val.val) =
      ∑ s ∈ @Finset.filter (PhysicalSector L)
        (fun s => (T.exterior s,T.tag s) = (T.exterior base,tags))
        (fun _ => Classical.propDecidable _) Finset.univ, F s := by
  let e : T.TagFiber base tags ≃ {s : PhysicalSector L // (T.exterior s,T.tag s) = (T.exterior base,tags)} :=
    { toFun := fun s => ⟨s.val.val,Prod.ext s.val.property s.property⟩
      invFun := fun s => ⟨⟨s.val,congrArg Prod.fst s.property⟩,congrArg Prod.snd s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sum_comp e (fun s => F s.val)).trans
    (Finset.sum_subtype _ (by simp) _).symm

end ChamberGaugeTubes

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)
variable (hL : 5 ≤ L)

def tagMeanAt (w : ℝ) (kind : PauliKind) (f : Syndrome (L := L) → ℝ)
    (other : PhysicalSector L) (b : Bits (Bond L)) (tags : Bits (Fin M)) : ℝ :=
  let T := P.tubes hL
  chamberFiniteLabelMean (Ising.Torus.sectorLaw (fun _ => w))
    (fun s => (T.exterior s,T.tag s)) (fun s => f (syndromeWithActiveMask kind s other)) (b,tags)

theorem tagMeanAt_eq_fiberMean (w : ℝ) (kind : PauliKind) (f : Syndrome (L := L) → ℝ)
    (other base : PhysicalSector L) (tags : Bits (Fin M)) :
    P.tagMeanAt hL w kind f other ((P.tubes hL).exterior base) tags =
      finiteMean (P.conditionedChamberFiberLaw hL base tags w) (fun s =>
        f (syndromeWithActiveMask kind s.val.val other)) := by
  unfold tagMeanAt chamberFiniteLabelMean
  dsimp only
  rw [← (P.tubes hL).sum_tagFiber_eq_filter base tags
    (fun s => Ising.Torus.sectorLaw (fun _ => w) s * f (syndromeWithActiveMask kind s other)),
    ← (P.tubes hL).sum_tagFiber_eq_filter base tags (Ising.Torus.sectorLaw (fun _ => w))]
  unfold finiteMean conditionedChamberFiberLaw ChamberGaugeTubes.tagMass
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by ring

def stateTagMean (w : ℝ) (kind : PauliKind) (f : Syndrome (L := L) → ℝ)
    (other s : PhysicalSector L) : ℝ :=
  P.tagMeanAt hL w kind f other ((P.tubes hL).exterior s) ((P.tubes hL).tag s)

def averagedTagMeanSquare (w : ℝ) (kind : PauliKind) (f : Syndrome (L := L) → ℝ) : ℝ :=
  ∑ other : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) other *
    ∑ s : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) s *
      (P.stateTagMean hL w kind f other s)^2

theorem averagedChamberVariance_eq_residual (w : ℝ) (kind : PauliKind) (f : Syndrome (L := L) → ℝ) :
    P.averagedChamberVariance hL w kind f =
    ∑ other : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) other *
      ∑ s : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) s *
        (f (syndromeWithActiveMask kind s other) - P.stateTagMean hL w kind f other s)^2 := by
  let T := P.tubes hL
  let π := Ising.Torus.sectorLaw (L := L) (fun _ => w)
  unfold averagedChamberVariance
  apply Finset.sum_congr rfl
  intro other _
  apply congrArg (π other * ·)
  let F (s : PhysicalSector L) :=
    π s * (f (syndromeWithActiveMask kind s other) - P.stateTagMean hL w kind f other s)^2
  change _ = ∑ s, F s
  rw [← T.sum_conditionFibers F]
  apply Finset.sum_congr rfl
  intro b _
  let a := T.conditionRepresentative b
  let m := T.tagMass (fun _ => w) a (T.tag a)
  have positive : 0 < m := P.chamberConditionMass_pos hL w b
  let f' (s : T.ConditionFiber b) := f (syndromeWithActiveMask kind s.val.val other)
  let ν := P.conditionedChamberFiberLaw hL a (T.tag a) w
  have read (s : T.ConditionFiber b) : P.stateTagMean hL w kind f other s.val.val = finiteMean ν f' := by
    unfold stateTagMean
    rw [s.val.property,s.property,P.tagMeanAt_eq_fiberMean]
  change m * finiteVariance ν f' = ∑ s : T.ConditionFiber b, F s.val.val
  rw [finiteVariance,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [show F s.val.val = π s.val.val * (f' s - P.stateTagMean hL w kind f other s.val.val)^2 from rfl, read]
  change m * ((π s.val.val / m) * _) = _
  rw [← mul_assoc,mul_comm m,div_mul_cancel₀ _ positive.ne']

theorem chamberNorm_decomposition (w : ℝ) (kind : PauliKind) (f : Syndrome (L := L) → ℝ) :
    (∑ s, syndromeGibbsWeight (fun _ => w) (fun _ => w) s * (f s)^2) =
      P.averagedChamberVariance hL w kind f + P.averagedTagMeanSquare hL w kind f := by
  let T := P.tubes hL
  let π := Ising.Torus.sectorLaw (L := L) (fun _ => w)
  rw [← chamberSyndrome_expectation w kind (fun s => (f s)^2),
    P.averagedChamberVariance_eq_residual hL w kind f,averagedTagMeanSquare,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro other _
  rw [← mul_add]
  apply congrArg (π other * ·)
  have split := chamberFiniteLabelMean_norm_split π (Ising.Torus.sectorLaw_nonneg _)
    (fun s => (T.exterior s,T.tag s)) (fun s => f (syndromeWithActiveMask kind s other))
  exact split.trans (add_comm _ _)

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeMeanLaw

-- P1 SOURCE PaperA.RelayChamberGaugeReference block
/-
module

public import PaperA.RelayChamberGaugeTubes
public import PaperA.RelayChamberReferenceStrips

/-! Prefixes of one full reference strip give a single choice of
reference chain for every even tag vector. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.PauliQuotient
open PaperA.Relay.Scan

variable {L M : ℕ} [NeZero L] {axis : Axis}

def chamberTwoBoundary : TwoChain L →ₗ[Bit] Chain (Grid.Word L 4) :=
  (d 4).comp (grade 2).subtype

def chamberGaugeNext [NeZero M] (i : Fin M) : Fin M :=
  if bound : i.val + 1 < M then ⟨i.val + 1,bound⟩ else 0

theorem chamberGaugeNext_ne [NeZero M] (multiple : 2 ≤ M) (i : Fin M) :
    chamberGaugeNext i ≠ i := by
  intro eq
  have val := congrArg Fin.val eq
  unfold chamberGaugeNext at val
  split at val
  · simp only at val
    omega
  · simp only [Fin.val_zero] at val
    omega

structure ChamberGaugeReference (T : ChamberGaugeTubes L M axis) where
  frame : Equiv.Perm Axis
  shift : Vertex L
  origin : Fin L
  span : ℕ → ℕ
  period : chamberStationOffset span M = L
  circle_eq : ∀ i : Fin M, chamberPhysicalCircle frame shift
    (origin + (chamberStationOffset span i.val : Fin L)) = chamberBondChain (T.circle i)

namespace ChamberGaugeReference

variable {T : ChamberGaugeTubes L M axis} (R : ChamberGaugeReference T)

def prefixStrip (i : Fin M) : TwoChain L :=
  chamberPhysicalStrip R.frame R.shift R.origin (chamberStationOffset R.span i.val)

def strip (i : Fin M) : TwoChain L :=
  chamberRingStrip R.frame R.shift R.origin R.span i.val

def membrane : TwoChain L := physicalTravelMembrane R.frame R.shift

def tagChain (tags : Bits (Fin M)) : TwoChain L :=
  ∑ i, tags i • R.prefixStrip i

theorem prefix_boundary [NeZero M] (i : Fin M) :
    chamberTwoBoundary (R.prefixStrip i) =
      chamberBondChain (T.circle 0) + chamberBondChain (T.circle i) := by
  change d 4 (R.prefixStrip i).val = _
  have first := R.circle_eq 0
  simp only [Fin.val_zero,chamberStationOffset,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,add_zero] at first
  rw [prefixStrip,chamberPhysicalStrip_boundary,first,R.circle_eq]

theorem tagChain_boundary [NeZero M] {tags : Bits (Fin M)} (evenTags : ∑ i, tags i = 0) :
    chamberTwoBoundary (R.tagChain tags) = chamberBondChain (∑ i, tags i • T.circle i) := by
  simp only [tagChain,map_sum,map_smul,R.prefix_boundary,smul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_smul,evenTags,zero_smul,zero_add]

theorem prefix_zero [NeZero M] : R.prefixStrip 0 = 0 := by
  rw [prefixStrip,Fin.val_zero,← chamberRingStrip_sum]
  simp

theorem prefix_succ [NeZero M] (i : Fin M) :
    R.prefixStrip i + R.strip i =
      chamberPhysicalStrip R.frame R.shift R.origin (chamberStationOffset R.span (i.val+1)) := by
  rw [← chamberRingStrip_sum,Finset.sum_range_succ,chamberRingStrip_sum]
  rfl

theorem prefix_pair_strip [NeZero M] (i : Fin M) :
    R.prefixStrip i + R.prefixStrip (chamberGaugeNext i) + R.strip i =
      if i.val+1=M then R.membrane else 0 := by
  by_cases bound : i.val+1 < M
  · have noSeam : i.val+1 ≠ M := by omega
    simp only [chamberGaugeNext,dite_eq_left bound,ite_eq_right noSeam]
    rw [add_right_comm,R.prefix_succ]
    exact ZModModule.add_self _
  · have seam : i.val+1=M := by omega
    simp only [chamberGaugeNext,dite_eq_right bound,ite_eq_left seam,R.prefix_zero,add_zero]
    rw [R.prefix_succ,seam,← chamberRingStrip_sum,chamberRingStrip_sum_full_membrane _ _ _ _ _ R.period]
    rfl

theorem tagChain_pair [NeZero M] {tags nextTags : Bits (Fin M)} (i : Fin M)
    (distinct : chamberGaugeNext i ≠ i)
    (first : nextTags i = tags i + 1)
    (last : nextTags (chamberGaugeNext i) = tags (chamberGaugeNext i) + 1)
    (elsewhere : ∀ j, j ≠ i → j ≠ chamberGaugeNext i → nextTags j = tags j) :
    R.tagChain tags + R.tagChain nextTags = R.prefixStrip i + R.prefixStrip (chamberGaugeNext i) := by
  have vec : ∀ j, tags j + nextTags j =
      (if j=i then 1 else 0) + (if j=chamberGaugeNext i then 1 else 0) := by
    intro j
    by_cases atFirst : j=i
    · subst j
      simp [first,distinct.symm,← add_assoc,ZModModule.add_self]
    · by_cases atLast : j=chamberGaugeNext i
      · subst j
        simp [last,distinct,← add_assoc,ZModModule.add_self]
      · simp [elsewhere j atFirst atLast,atFirst,atLast,ZModModule.add_self]
  unfold tagChain
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j : Fin M, ((if j=i then 1 else 0 : Bit) • R.prefixStrip j +
        (if j=chamberGaugeNext i then 1 else 0 : Bit) • R.prefixStrip j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← add_smul,vec,add_smul]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [ite_smul]

end ChamberGaugeReference
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeReference

-- P1 SOURCE PaperA.RelayChamberGaugeSection block
/-
module

public import PaperA.RelayChamberGaugeReference
public import PaperA.RelayChamberNativeRingSigns

/-! The reference strip corrections and the tube corrections together
extend a choice of exterior anchor to a syndrome section. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.PauliQuotient
open PaperA.Relay.Current PaperA.Relay.Scan PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L M : ℕ} [NeZero L] [NeZero M] {axis : Axis}

theorem chamberNative_endState_mask (hL : 5 ≤ L) (kind : PauliKind)
    {s t : PhysicalSector L} (other : PhysicalSector L) (word : FaceWord L)
    (update : t.val = s.val + edgeBits (faceWordMask word)) :
    endState hL (syndromeWithActiveMask kind s other) (nativeFaceWord hL kind word) =
      syndromeWithActiveMask kind t other := by
  have encoded : edgeEncoding t.val = edgeEncoding s.val + boundary₂ (faceWordChain word) := by
    rw [update,map_add,faceWordMask_encoding]
  apply Subtype.ext
  rw [nativeFaceWord_endState]
  cases kind with
  | z =>
    change (edgeEncoding s.val + boundary₂ (faceWordChain word),edgeEncoding other.val + 0) = _
    rw [add_zero,← encoded]
    rfl
  | x =>
    change (edgeEncoding other.val + 0,edgeEncoding s.val + boundary₂ (faceWordChain word)) = _
    rw [add_zero,← encoded]
    rfl

theorem chamberTwoBoundary_word (hL : 5 ≤ L) (word : FaceWord L) :
    chamberTwoBoundary (faceWordTwoChain hL word) =
      chamberBondChain (edgeBits (faceWordMask word)) :=
  (faceWordMask_chain word).symm

namespace ChamberGaugeReference

variable {T : ChamberGaugeTubes L M axis} (R : ChamberGaugeReference T)

def gaugeChain (hL : 5 ≤ L) (s : PhysicalSector L) : TwoChain L :=
  R.tagChain (T.tag s) + ∑ i, T.correction hL s i

theorem gaugeChain_boundary (hL : 5 ≤ L) (s : PhysicalSector L) :
    chamberTwoBoundary (R.gaugeChain hL s) = chamberBondChain (s.val - (T.anchor s).val) := by
  have correct : ∀ i, chamberTwoBoundary (T.correction hL s i) = chamberBondChain (T.residual s i) :=
    fun i => (T.correction_spec hL s i).2
  rw [gaugeChain,map_add,R.tagChain_boundary (T.sum_tags hL s),map_sum chamberTwoBoundary]
  simp only [correct]
  rw [← map_sum,← map_add]
  apply congrArg chamberBondChain
  simp only [ChamberGaugeTubes.residual,Finset.sum_add_distrib,T.sum_parts]
  rw [add_left_comm,ZModModule.add_self,add_zero]

def activeClass (hL : 5 ≤ L) (s : PhysicalSector L) : SectorClass L :=
  fillableSectorClass hL (edgeEncoding (T.anchor s).val) (T.anchor s).property +
    sectorClass (R.gaugeChain hL s)

theorem activeClass_boundary (hL : 5 ≤ L) (s : PhysicalSector L) :
    sectorBoundary hL (R.activeClass hL s) = edgeEncoding s.val := by
  rw [activeClass,map_add]
  erw [fillableSectorClass_boundary hL _ (T.anchor s).property]
  rw [chamberSectorBoundary_of_bondChain hL _ _ (R.gaugeChain_boundary hL s),map_sub]
  abel

def gaugeSection (hL : 5 ≤ L) (kind : PauliKind) : SyndromeSection hL :=
  fun s =>
    let p : PhysicalSector L × PhysicalSector L := physicalSectorsEquiv.symm s
    ⟨match kind with
      | .z => (R.activeClass hL p.1,fillableSectorClass hL (edgeEncoding p.2.val) p.2.property)
      | .x => (fillableSectorClass hL (edgeEncoding p.1.val) p.1.property,R.activeClass hL p.2),by
      calc
        _ = physicalSectorsEquiv p := by
          apply Subtype.ext
          cases kind with
          | z => exact Prod.ext (R.activeClass_boundary hL p.1) (fillableSectorClass_boundary hL _ p.2.property)
          | x => exact Prod.ext (fillableSectorClass_boundary hL _ p.1.property) (R.activeClass_boundary hL p.2)
        _ = s := physicalSectorsEquiv.apply_symm_apply s⟩

theorem gaugeSection_val (hL : 5 ≤ L) (kind : PauliKind) (s other : PhysicalSector L) :
    (R.gaugeSection hL kind (syndromeWithActiveMask kind s other)).val =
      placeSector kind (R.activeClass hL s)
        (fillableSectorClass hL (edgeEncoding other.val) other.property) := by
  cases kind <;> simp only [gaugeSection,syndromeWithActiveMask,Equiv.symm_apply_apply,placeSector]

theorem gaugeSection_increment (hL : 5 ≤ L) (kind : PauliKind)
    {s t : PhysicalSector L} (other : PhysicalSector L) (word : FaceWord L)
    (update : t.val = s.val + edgeBits (faceWordMask word))
    (same : T.exterior s = T.exterior t) :
    (totalIncrement hL (R.gaugeSection hL kind) (syndromeWithActiveMask kind s other)
      (nativeFaceWord hL kind word)).val =
      relaySector kind (sectorClass (R.gaugeChain hL s + faceWordTwoChain hL word + R.gaugeChain hL t)) := by
  rw [totalIncrement_val,chamberNative_endState_mask hL kind other word update,
    R.gaugeSection_val,R.gaugeSection_val,nativeFaceWord_applied_class,
    sub_eq_add_neg,ZModModule.neg_eq_self,placeSector_add,placeSector_add,add_zero,ZModModule.add_self]
  have placed (a : SectorClass L) : relaySector kind a = placeSector kind a 0 := by
    cases kind <;> rfl
  rw [placed]
  change placeSector kind (R.activeClass hL s + sectorClass (faceWordTwoChain hL word) + R.activeClass hL t) 0 =
    placeSector kind ((cubeBoundaries L).mkQ (_ + _ + _)) 0
  simp only [map_add,activeClass,T.anchor_eq same]
  congr 1
  change _ = sectorClass (R.gaugeChain hL s) + sectorClass (faceWordTwoChain hL word) + sectorClass (R.gaugeChain hL t)
  let base := fillableSectorClass hL (edgeEncoding (T.anchor t).val) (T.anchor t).property
  calc
    _ = sectorClass (R.gaugeChain hL s) + sectorClass (faceWordTwoChain hL word) +
        sectorClass (R.gaugeChain hL t) + (base+base) := by unfold base; abel
    _ = _ := by rw [ZModModule.add_self,add_zero]

theorem gaugeChain_increment_closed (hL : 5 ≤ L) {s t : PhysicalSector L} (word : FaceWord L)
    (update : t.val = s.val + edgeBits (faceWordMask word))
    (same : T.exterior s = T.exterior t) :
    chamberTwoBoundary (R.gaugeChain hL s + faceWordTwoChain hL word + R.gaugeChain hL t) = 0 := by
  rw [map_add,map_add,R.gaugeChain_boundary,R.gaugeChain_boundary,chamberTwoBoundary_word,T.anchor_eq same]
  rw [← map_add,← map_add]
  have delta : s.val - (T.anchor t).val + edgeBits (faceWordMask word) = t.val - (T.anchor t).val := by
    rw [update]
    abel
  rw [delta,ZModModule.add_self,map_zero]

end ChamberGaugeReference
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeSection

-- P1 SOURCE PaperA.RelayChamberGaugeTransfer block
/-
module

public import PaperA.RelayNativeSystem
public import PaperA.IsingSpinBond

/-! A change of fillings acts by a pointwise sign on the actual native
single-face system. The squared norm and Dirichlet energy are preserved. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.Ising

variable {L : ℕ} [NeZero L]

def sectionDisplacement (hL : 5 ≤ L) (base target : SyndromeSection hL)
    (s : Syndrome (L := L)) : logicalKernel hL :=
  ⟨(target s).val - (base s).val,
    (syndrome_eq_iff_sub_mem hL _ _).mp ((target s).property.trans (base s).property.symm)⟩

theorem shiftSection_displacement (hL : 5 ≤ L) (base target : SyndromeSection hL) :
    shiftSection hL base (sectionDisplacement hL base target) = target := by
  funext s
  apply Subtype.ext
  change (base s).val + ((target s).val - (base s).val) = (target s).val
  abel

def nativeGaugeTransfer (hL : 5 ≤ L) (base target : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (f : Syndrome (L := L) → ℝ) (s : Syndrome (L := L)) : ℝ :=
  spinSign (χ (sectionDisplacement hL base target s)) * f s

theorem nativeGaugeTransfer_energy_norm (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (base target : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (rates : SingleFaceKMSRates (L := L)) (f : Syndrome (L := L) → ℝ) :
    let S := nativeKMSSignedSystem hL wX wZ base χ rates
    let T := nativeKMSSignedSystem hL wX wZ target χ rates
    let F := nativeGaugeTransfer hL base target χ f
    T.energy F = S.energy f ∧ (∑ s, T.π s * (F s)^2) = ∑ s, S.π s * (f s)^2 := by
  intro S T F
  let b := sectionDisplacement hL base target
  let phase (s : Syndrome (L := L)) := spinSign (χ (b s))
  have square (s : Syndrome (L := L)) : phase s^2=1 := by
    unfold phase spinSign
    split <;> norm_num
  have F_eq (s : Syndrome (L := L)) : F s = phase s*f s := rfl
  have sign (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
      T.sign s a = S.sign s a * phase s * phase (updateSyndrome hL a s) := by
    change spinSign (χ (sectionIncrement hL target s a)) =
      spinSign (χ (sectionIncrement hL base s a)) * phase s * phase (updateSyndrome hL a s)
    rw [← shiftSection_displacement hL base target,sectionIncrement_shift]
    simp only [map_add,spinSign_add]
    rfl
  have diff (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
      T.diff F s a = phase s * S.diff f s a := by
    unfold SignedSystem.diff
    change F s - T.sign s a * F (updateSyndrome hL a s) =
      phase s * (f s - S.sign s a * f (updateSyndrome hL a s))
    rw [sign,F_eq,F_eq]
    calc
      _ = phase s * (f s - S.sign s a * (phase (updateSyndrome hL a s))^2 *
          f (updateSyndrome hL a s)) := by ring
      _ = _ := by rw [square,mul_one]
  constructor
  · unfold SignedSystem.energy
    simp_rw [diff,mul_pow,square,one_mul]
    rfl
  · simp_rw [F_eq,mul_pow,square,one_mul]
    rfl

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayChamberGaugeTransfer

-- P1 SOURCE PaperA.RelayChamberIntegerWalk block
/-
module

public import PaperA.RelayChamberShortWalks

/-! Lift the successive vertices of a native walk to the integer cover.
The sheet may change at each occurrence of a vertex in the word. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.IntCast Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay

abbrev ChamberIntegerVertex := Axis → ℤ

variable {L : ℕ} [NeZero L]

def chamberProjectInteger (L : ℕ) [NeZero L] (z : ChamberIntegerVertex) : Vertex L := fun i => (z i : Fin L)

def chamberLiftSheet (u : Vertex L) (sheet : ChamberIntegerVertex) : ChamberIntegerVertex :=
  fun i => ((u i).val : ℤ)+(L : ℤ)*sheet i

@[simp] theorem chamberProjectInteger_lift (u : Vertex L) (sheet : ChamberIntegerVertex) :
    chamberProjectInteger L (chamberLiftSheet u sheet) = u := by
  funext i
  apply Fin.ext
  change (((((u i).val : ℤ)+(L : ℤ)*sheet i : ℤ) : Fin L)).val = _
  rw [Fin.val_intCast,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by positivity)
    (by exact_mod_cast (u i).isLt),Int.toNat_natCast]

/-- Each labelled step is compatible with the physical oriented bond
and has the signed unit displacement at its current lift. -/
inductive ChamberIntegerWalk (L : ℕ) [NeZero L] :
    ChamberIntegerVertex → ChamberIntegerVertex → List (Bond L) → Prop
  | nil (x) : ChamberIntegerWalk L x x []
  | cons {x y z e word} : OrientedEnds (graph L) e (chamberProjectInteger L x) (chamberProjectInteger L y) →
      (∀ i, y i-x i = orientedIntegerBondStep e (chamberProjectInteger L x) i) →
      ChamberIntegerWalk L y z word → ChamberIntegerWalk L x z (e::word)

theorem chamberSheetBondWalk_integer_lift (hL : 5 ≤ L) {A : Finset (Bond L)} {u v : Vertex L}
    {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v word δ) (sheet : ChamberIntegerVertex) :
    ChamberIntegerWalk L (chamberLiftSheet u sheet) (chamberLiftSheet v (sheet+δ)) word := by
  induction walk generalizing sheet with
  | nil u => simpa only [add_zero] using ChamberIntegerWalk.nil (L := L) (chamberLiftSheet u sheet)
  | @cons u z v e edges δ mem ends tail ih =>
    rw [← add_assoc]
    have move (i : Axis) : chamberLiftSheet z (sheet+bondSheetJump e u) i-chamberLiftSheet u sheet i =
        orientedIntegerBondStep e (chamberProjectInteger L (chamberLiftSheet u sheet)) i := by
      simp only [chamberProjectInteger_lift,chamberLiftSheet,Pi.add_apply,mul_add]
      linarith [bondSheetJump_signed_step hL ends i]
    exact .cons (by simpa only [chamberProjectInteger_lift] using ends) move (ih (sheet+bondSheetJump e u))

theorem chamberSheetBondWalk_closed_integer_lift (hL : 5 ≤ L) {A : Finset (Bond L)} {u : Vertex L}
    {word : List (Bond L)} (walk : SheetBondWalk A u u word 0) (sheet : ChamberIntegerVertex) :
    ChamberIntegerWalk L (chamberLiftSheet u sheet) (chamberLiftSheet u sheet) word := by
  simpa only [add_zero] using chamberSheetBondWalk_integer_lift hL walk sheet

theorem ChamberIntegerWalk.to_bondWalk {u v : ChamberIntegerVertex} {word : List (Bond L)}
    (walk : ChamberIntegerWalk L u v word) :
    BondWalk (graph L) (chamberProjectInteger L u) (chamberProjectInteger L v) word := by
  induction walk with
  | nil x => exact .nil _
  | cons ends _ _ ih => exact .cons ends ih

theorem ChamberIntegerWalk.append {u v w : ChamberIntegerVertex} {a b : List (Bond L)}
    (p : ChamberIntegerWalk L u v a) (q : ChamberIntegerWalk L v w b) : ChamberIntegerWalk L u w (a++b) := by
  induction p with
  | nil u => exact q
  | cons ends step _ ih => exact .cons ends step (ih q)

theorem ChamberIntegerWalk.take_drop {u v : ChamberIntegerVertex} {word : List (Bond L)}
    (walk : ChamberIntegerWalk L u v word) (k : ℕ) :
    ∃ z, ChamberIntegerWalk L u z (word.take k) ∧ ChamberIntegerWalk L z v (word.drop k) := by
  induction walk generalizing k with
  | nil u =>
    refine ⟨u,?_,?_⟩ <;> simpa only [List.take_nil,List.drop_nil] using ChamberIntegerWalk.nil (L := L) u
  | @cons u z v e word ends step tail ih =>
    cases k with
    | zero => exact ⟨u,.nil _, .cons ends step tail⟩
    | succ k =>
      obtain ⟨a,p,q⟩ := ih k
      exact ⟨a,.cons ends step p,q⟩

theorem ChamberIntegerWalk.coordinate_distance_le {u v : ChamberIntegerVertex} {word : List (Bond L)}
    (walk : ChamberIntegerWalk L u v word) (i : Axis) :
    -((word.length : ℕ) : ℤ) ≤ v i-u i ∧ v i-u i ≤ (word.length : ℤ) := by
  induction walk with
  | nil x => simp
  | @cons u z v e word ends step tail ih =>
    have cap := chamberOrientedStep_bounds e (chamberProjectInteger L u) i
    have diff := step i
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem ChamberIntegerWalk.take_within {u v : ChamberIntegerVertex} {word : List (Bond L)}
    (walk : ChamberIntegerWalk L u v word) (k : ℕ) :
    ∃ z, ChamberIntegerWalk L u z (word.take k) ∧ ChamberIntegerWalk L z v (word.drop k) ∧
      ∀ i, u i-(k : ℤ) ≤ z i ∧ z i ≤ u i+(k : ℤ) := by
  obtain ⟨z,p,q⟩ := walk.take_drop k
  refine ⟨z,p,q,fun i => ?_⟩
  have cap := p.coordinate_distance_le i
  have h : (word.take k).length ≤ k := by rw [List.length_take]; exact min_le_left _ _
  omega

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberIntegerWalk

-- P1 SOURCE PaperA.RelayChamberJointBlocks block
/-
module

public import PaperA.FKAffineJoint

/-! Split the occupied support and its covering weight into the two
active tubes and the complementary exterior edges. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {E : Type*}

def chamberBlockRestrict (A s : Finset E) : Finset ↥A :=
  s.subtype (· ∈ A)

theorem chamberBlockRestrict_mem (A s : Finset E) (e : ↥A) :
    e ∈ chamberBlockRestrict A s ↔ e.val ∈ s := by
  simp [chamberBlockRestrict]

def chamberBlockExtend (A : Finset E) (s : Finset ↥A) : Finset E :=
  s.map ⟨Subtype.val,Subtype.val_injective⟩

theorem chamberBlockExtend_mem (A : Finset E) (s : Finset ↥A) (e : E) :
    e ∈ chamberBlockExtend A s ↔ ∃ he : e ∈ A, (⟨e,he⟩ : ↥A) ∈ s := by
  unfold chamberBlockExtend
  constructor
  · intro hm
    obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp hm
    change a.val=e at eq
    subst e
    exact ⟨a.property,ha⟩
  · rintro ⟨he,hm⟩
    exact Finset.mem_map.mpr ⟨⟨e,he⟩,hm,rfl⟩

variable [Fintype E]

def chamberExteriorEdges (A C : Finset E) : Finset E := Finset.univ \ (A ∪ C)

theorem chamberExteriorEdges_mem (A C : Finset E) (e : E) :
    e ∈ chamberExteriorEdges A C ↔ e ∉ A ∧ e ∉ C := by
  simp [chamberExteriorEdges,not_or]

def chamberSupportBlocks (A C : Finset E) (apart : Disjoint A C) :
    Finset E ≃ Finset ↥A × Finset ↥C × Finset ↥(chamberExteriorEdges A C) where
  toFun s := (chamberBlockRestrict A s,chamberBlockRestrict C s,chamberBlockRestrict (chamberExteriorEdges A C) s)
  invFun p := chamberBlockExtend A p.1 ∪ chamberBlockExtend C p.2.1 ∪
    chamberBlockExtend (chamberExteriorEdges A C) p.2.2
  left_inv s := by
    ext e
    simp only [Finset.mem_union,chamberBlockExtend_mem,chamberBlockRestrict_mem,
      chamberExteriorEdges_mem,exists_prop]
    by_cases inA : e ∈ A <;> by_cases inC : e ∈ C <;> simp [inA,inC]
  right_inv p := by
    have right_off (e : ↥A) : e.val ∉ C := Finset.disjoint_left.mp apart e.property
    have left_off (e : ↥C) : e.val ∉ A := Finset.disjoint_left.mp apart.symm e.property
    apply Prod.ext
    · ext e
      simp [chamberBlockRestrict_mem,chamberBlockExtend_mem,chamberExteriorEdges_mem,e.property,right_off]
    · apply Prod.ext
      · ext e
        simp [chamberBlockRestrict_mem,chamberBlockExtend_mem,chamberExteriorEdges_mem,e.property,left_off]
      · ext e
        have off := (chamberExteriorEdges_mem A C e.val).mp e.property
        simp [chamberBlockRestrict_mem,chamberBlockExtend_mem,off.1,off.2,e.property]

private theorem chamberCover_product (x : ℝ) (s ω : Finset E) :
    coveringWeight x s ω=∏ e : E, if e∈ω then x else if e∈s then 0 else 1-x := by
  by_cases all : s⊆ω
  · rw [coveringWeight,ite_eq_left all,bernoulliMass,selected]
    apply Finset.prod_congr rfl
    intro e _
    by_cases on : e ∈ ω
    · simp [on]
    · have off : e ∉ s := fun hs => on (all hs)
      simp [on,off]
  · obtain ⟨e,hs,hw⟩ := Finset.not_subset.mp all
    rw [coveringWeight,ite_eq_right all]
    exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [hs,hw])).symm

omit [Fintype E] in
theorem chamberBlock_coveringWeight (x : ℝ) (A s ω : Finset E) :
    coveringWeight x (chamberBlockRestrict A s) (chamberBlockRestrict A ω) =
      ∏ e ∈ A, if e∈ω then x else if e∈s then 0 else 1-x := by
  rw [chamberCover_product]
  let emb : ↥A ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  have range : Finset.univ.map emb=A := by
    ext e
    constructor
    · intro he
      obtain ⟨a,_,eq⟩ := Finset.mem_map.mp he
      exact eq ▸ a.property
    · intro he
      exact Finset.mem_map.mpr ⟨⟨e,he⟩,Finset.mem_univ _,rfl⟩
  conv_rhs => rw [← range,Finset.prod_map]
  apply Finset.prod_congr rfl
  intro e _
  simp only [chamberBlockRestrict_mem,emb,Function.Embedding.coeFn_mk]

theorem chamberCoveringWeight_split (x : ℝ) (A C : Finset E) (apart : Disjoint A C) (s ω : Finset E) :
    coveringWeight x s ω =
      coveringWeight x (chamberBlockRestrict A s) (chamberBlockRestrict A ω) *
      coveringWeight x (chamberBlockRestrict C s) (chamberBlockRestrict C ω) *
      coveringWeight x (chamberBlockRestrict (chamberExteriorEdges A C) s)
        (chamberBlockRestrict (chamberExteriorEdges A C) ω) := by
  have apartExterior : Disjoint (A ∪ C) (chamberExteriorEdges A C) := by
    apply Finset.disjoint_left.mpr
    intro e inside outside
    exact (Finset.mem_sdiff.mp outside).2 inside
  have all : (A ∪ C) ∪ chamberExteriorEdges A C = Finset.univ := by
    ext e
    simp [chamberExteriorEdges]
  rw [chamberCover_product,chamberBlock_coveringWeight,chamberBlock_coveringWeight,
    chamberBlock_coveringWeight,← Finset.prod_union apart,← Finset.prod_union apartExterior,all]

theorem chamberOutsideSupportLaw (x : ℝ) (hx : 0 < x) (s ω : Finset E) :
    coveringWeight x s ω / (∑ η : Finset E, coveringWeight x s η) = bernoulliUnionMass x s ω := by
  rw [sum_coveringWeight,coveringWeight_eq_pow_mul_unionMass,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hx.ne')]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberJointBlocks

-- P1 SOURCE PaperA.RelayChamberLiftedJobSlots block
/-
module

public import PaperA.RelayChamberNativeJob
public import PaperA.RelayChamberCylinderTrailJobs

/-! Realize the integer chunks of a closed bridge job as native fills.
The prefixes are controlled relative to any support containing the job and reference. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {hL : 5 ≤ L} {d : Axis} {B : Axis → Arc L}

private theorem chamberProjectedStart_in_pair (d : Axis) (B : Axis → Arc L)
    {u v : Vertex L} {word : List (Bond L)} (p : BondWalk (graph L) u v word)
    (nonempty : word ≠ []) (inside : ∀ e ∈ word, e ∈ chamberPairCylinderBonds d B) :
    u ∈ chamberPairCylinder d B := by
  cases p with
  | nil => exact (nonempty rfl).elim
  | cons ends rest =>
    have fit := chamberPairCylinder_bond_endpoints d B _ (inside _ List.mem_cons_self)
    rcases ends with ⟨eq,_⟩ | ⟨_,eq⟩
    · exact eq ▸ fit.1
    · exact eq ▸ fit.2

theorem chamberNativeJob_of_integerChunks (C : ChamberPinchedBridge hL d B R)
    {u v : ChamberIntegerVertex} {raw : List (Bond L)} {pieces : List (List (Bond L))}
    (cert : ChamberIntegerChunks L R u v raw pieces)
    (inPair : ∀ e ∈ raw, e ∈ chamberPairCylinderBonds d B) (x y : ChamberLiftedPoint d B)
    (hx : x.val=u) (hy : y.val=v) :
    ∃ fills, ChamberNativeJob (10*R+1) d B (fun p => (C.attachment p).word) C.reference x y raw fills := by
  induction cert generalizing x y with
  | nil u =>
    have same : x=y := Subtype.ext (hx.trans hy.symm)
    subst y
    exact ⟨[],.nil x⟩
  | @cons u z v a b pieces head nonempty short tail ih =>
    have headInside : ∀ e ∈ a, e ∈ chamberPairCylinderBonds d B :=
      fun e he => inPair e (List.mem_append.mpr (.inl he))
    have tailInside : ∀ e ∈ b, e ∈ chamberPairCylinderBonds d B :=
      fun e he => inPair e (List.mem_append.mpr (.inr he))
    let mid : ChamberLiftedPoint d B := ⟨z,
      chamberProjectedStart_in_pair d B head.to_bondWalk.reverse
        (by simpa using nonempty) (fun e he => headInside e (List.mem_reverse.mp he))⟩
    have head' : ChamberIntegerWalk L x.val mid.val a := hx.symm ▸ head
    obtain ⟨fill⟩ := chamberPinched_nativeChunk C head' short headInside
    obtain ⟨fills,rest⟩ := ih tailInside mid y rfl hy
    let item : ChamberBridgeChunk (10*R+1) d B (fun p => (C.attachment p).word) C.reference :=
      ⟨x,mid,a,fill⟩
    exact ⟨item::fills,.cons item nonempty rest⟩

structure ChamberBridgeWord (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (occupied : Finset (Bond L)) (target : Bits (Bond L))
    (lengthBound recordSize recordCount extraEdges : ℕ) where
  word : FaceWord L
  bits : edgeBits (faceWordMask word)=target
  length_le : word.length≤lengthBound
  confined : chamberBridgeWordLocal hL d B word
  records : ∀ t : ℕ, chamberNativeRecordCover recordSize recordCount (faceWordMask (word.take t) \ occupied) ∧
    (faceWordMask (word.take t) \ occupied).card≤extraEdges

theorem chamberNativeRecordCover_empty (K n : ℕ) (positive : 1 ≤ K) :
    chamberNativeRecordCover (L := L) K n ∅ := by
  apply chamberNativeRecordCover_of_walks K n ∅ (fun _ => 0) (fun _ => 0) (fun _ => [])
  · intro _
    exact .nil _
  · intro _
    simpa using positive
  · simp

theorem chamberPinched_nativeJob_exists (C : ChamberPinchedBridge hL d B R) (hR : 0 < R)
    (job : ChamberClosedJob (chamberPairCylinderBonds d B)) (occupied : Finset (Bond L))
    (opened : ∀ e ∈ job.word, e ∈ occupied)
    (refOpen : C.support.map (pinchedNativeBond hL d C.shortRoom C.left C.right C.right_axial) ⊆ occupied) :
    let r := 10*R+1
    let S := chamberSliceLengthBound d B
    Nonempty (ChamberBridgeWord hL d B occupied (walkBits job.word)
      (job.word.length*((4*L^4)*(4*r))) (max (8*r+10) (S+1)) 6 (24*r+3*S)) := by
  intro r S
  by_cases empty : job.word=[]
  · refine ⟨⟨[],?_,by simp,chamberBridgeWordLocal_nil hL d B,?_⟩⟩
    · rw [empty]
      simp [faceWordMask,faceWordChain,edgeBits_edgeSupport,walkBits]
      rfl
    · intro t
      simpa [faceWordMask,faceWordChain,edgeSupport] using
        (show chamberNativeRecordCover (L := L) (max (8*r+10) (S+1)) 6 ∅ ∧ 0≤24*r+3*S from
          ⟨chamberNativeRecordCover_empty _ _ ((Nat.succ_le_succ (Nat.zero_le S)).trans (le_max_right _ _)),
            Nat.zero_le _⟩)
  · let sheet : ChamberIntegerVertex := 0
    let x : ChamberLiftedPoint d B :=
      ⟨chamberLiftSheet job.start sheet,by
        rw [chamberProjectInteger_lift]
        exact chamberPairCylinder_trail_start d B job.walk empty⟩
    obtain ⟨pieces,hpieces⟩ := (job.lifts hL sheet).chunks hR
    obtain ⟨fills,native⟩ := chamberNativeJob_of_integerChunks C hpieces
      (chamberSheetBondWalk_bonds_mem job.walk) x x rfl rfl
    exact ⟨⟨chamberNativeJobWord fills,native.closed_word_bits hL,native.word_length hL,
      chamberNativeJobWord_local hL fills,fun t =>
      native.prefix_record hL occupied opened
        (fun i j e absent => (C.reference_zero_off i refOpen absent).trans (C.reference_zero_off j refOpen absent).symm)
        S (fun p => (C.attachment p).short) (fun p => ⟨_,_,(C.attachment p).walk⟩) t⟩⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberLiftedJobSlots

-- P1 SOURCE PaperA.RelayChamberLocalWords block
/-
module

public import PaperA.RelayChamberTrailGeometry

/-! A deterministic native filling of any even chamber edge set. The
completed trail strips telescope, leaving two root paths and part of
one edge strip at a slot of the word. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Relay.Scan PaperA.Relay.Exchange PaperA.NativeChecks
open PaperA.Relay.Marked PaperA.PauliQuotient

variable {L : ℕ} [NeZero L]

def chamberLocalCells (B : Axis → Arc L) (A : Finset (Bond L)) (closed : even (graph L) (edgeBits A)) :
    List (Grid.Word L 4) :=
  (chamberEvenTrailLists (graph L) A closed).flatten.flatMap fun e => chamberConeCells B (edgeKey e.val)

def chamberLocalNativeWord (B : Axis → Arc L) (A : Finset (Bond L)) (closed : even (graph L) (edgeBits A)) :
    FaceWord L := (chamberLocalCells B A closed).map decodeBatchFace

theorem chamber_cells_of_bond_local (hL : 5 ≤ L) (B : Axis → Arc L)
    (room : ∀ i, (B i).width+1 < L) (e : Bond L)
    (loc : Inside (graph L) {v | ∀ i, (B i).contains (v i)} e) :
    insideWord B (edgeKey e.val) ∧ degree (edgeKey e.val) = 1 := by
  have localChain := bondMaskChain_local_of_endpoints hL B room {e}
    (by intro a ha; rw [Finset.mem_singleton.mp ha]; exact loc)
  apply localChain
  rw [bondMaskChain_support hL]
  exact Finset.mem_map_of_mem (physicalBondWord hL) (Finset.mem_singleton_self e)

private theorem chamberLocalCells_face_inside (hL : 5 ≤ L) (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (room : ∀ i, (B i).width+1 < L)
    (localBond : ∀ e ∈ A, Inside (graph L) {v | ∀ i, (B i).contains (v i)} e)
    {z : Grid.Word L 4} (mem : z ∈ chamberLocalCells B A closed) :
    insideWord B z ∧ degree z = 2 := by
  obtain ⟨e,he,hz⟩ := List.mem_flatMap.mp mem
  have inA := (chamberEvenTrailLists_mem (graph L) A closed e).mp he
  obtain ⟨inside,erank⟩ := chamber_cells_of_bond_local hL B room e (localBond e inA)
  simpa only [erank] using chamberConeCells_inside B inside hz

theorem chamberLocalNativeWord_prefix_chain (hL : 5 ≤ L) (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (room : ∀ i, (B i).width+1 < L)
    (localBond : ∀ e ∈ A, Inside (graph L) {v | ∀ i, (B i).contains (v i)} e) (t : ℕ) :
    (faceWordTwoChain hL ((chamberLocalNativeWord B A closed).take t)).val =
      chamberCellSum ((chamberLocalCells B A closed).take t) := by
  rw [chamberLocalNativeWord,← List.map_take,chamberCellSum_four]
  change recode faceKey (faceWordChain (((chamberLocalCells B A closed).take t).map decodeBatchFace)) = _
  apply decodeBatchFace_chain hL
  intro z hz
  exact (chamberLocalCells_face_inside hL B A closed room localBond (List.mem_of_mem_take hz)).2

theorem chamberLocalNativeWord_prefix_in_box (hL : 5 ≤ L) (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (room : ∀ i, (B i).width+1 < L)
    (localBond : ∀ e ∈ A, Inside (graph L) {v | ∀ i, (B i).contains (v i)} e) (t : ℕ) :
    (faceWordTwoChain hL ((chamberLocalNativeWord B A closed).take t)).val ∈ localChains B 2 := by
  rw [chamberLocalNativeWord_prefix_chain hL B A closed room localBond]
  intro z hz
  have inTake := chamberCellSum_mem_list hz
  exact chamberLocalCells_face_inside hL B A closed room localBond (List.mem_of_mem_take inTake)

private theorem chamberCells_flatMap_chain (B : Axis → Arc L) (l : List (Bond L)) :
    chamberCellSum (l.flatMap fun e => chamberConeCells B (edgeKey e.val)) =
      cone B (chamberBondListChain l) := by
  induction l with
  | nil => simp [chamberCellSum,chamberBondListChain]
  | cons e l ih =>
    change chamberCellSum (chamberConeCells B (edgeKey e.val) ++
      l.flatMap (fun a => chamberConeCells B (edgeKey a.val))) =
      cone B (atom (edgeKey e.val) + chamberBondListChain l)
    rw [chamberCellSum_append,chamberConeCells_sum,ih,map_add]

private theorem chamber_flatMap_length_le {X Y : Type*} (f : X → List Y) (xs : List X) (n : ℕ)
    (size : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have a := size x List.mem_cons_self
    have b := ih (fun y hy => size y (List.mem_cons_of_mem _ hy))
    omega

theorem chamberLocalNativeWord_length (hL : 5 ≤ L) (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (room : ∀ i, (B i).width+1 < L)
    (localBond : ∀ e ∈ A, Inside (graph L) {v | ∀ i, (B i).contains (v i)} e)
    (R : ℕ) (width : ∀ i, (B i).width ≤ R) :
    (chamberLocalNativeWord B A closed).length ≤ A.card*(4*R) := by
  let l := (chamberEvenTrailLists (graph L) A closed).flatten
  have info := (chamberEvenTrailLists_spec (graph L) A closed).2
  have count : l.length = A.card := by
    rw [← chamberEvenTrailLists_toFinset (graph L) A closed,List.toFinset_card_of_nodup info.1]
  rw [chamberLocalNativeWord,List.length_map]
  change (l.flatMap (fun e => chamberConeCells B (edgeKey e.val))).length ≤ A.card*(4*R)
  rw [← count]
  apply chamber_flatMap_length_le
  intro e he
  have inA := (chamberEvenTrailLists_mem (graph L) A closed e).mp he
  exact chamberConeCells_length_le B (chamber_cells_of_bond_local hL B room e (localBond e inA)).1 R width

theorem chamberLocalNativeWord_fills (hL : 5 ≤ L) (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (room : ∀ i, (B i).width+1 < L)
    (localBond : ∀ e ∈ A, Inside (graph L) {v | ∀ i, (B i).contains (v i)} e) :
    faceWordMask (chamberLocalNativeWord B A closed) = A := by
  let w := chamberLocalNativeWord B A closed
  let C := chamberLocalCells B A closed
  have lift := chamberLocalNativeWord_prefix_chain hL B A closed room localBond C.length
  have size : w.length = C.length := by simp [w,C,chamberLocalNativeWord]
  rw [List.take_of_length_le size.le,List.take_of_length_le (Nat.le_refl C.length)] at lift
  have goal : d 4 (chamberCellSum C) = bondMaskChain A := by
    change d 4 (chamberCellSum ((chamberEvenTrailLists (graph L) A closed).flatten.flatMap
      fun e => chamberConeCells B (edgeKey e.val))) = _
    have info := (chamberEvenTrailLists_spec (graph L) A closed).2
    rw [chamberCells_flatMap_chain,chamberBondListChain_eq_mask info.1,
      chamberEvenTrailLists_toFinset (graph L) A closed]
    exact (box_exact B (by decide : 0 < 1) _ (bondMaskChain_local_of_endpoints hL B room A localBond)
      (bondMaskChain_closed A closed)).2
  apply framedMaskChain_injective hL (Equiv.refl Axis)
  change recode (axisWordEquiv (Equiv.refl Axis).symm) (bondMaskChain (faceWordMask w)) =
    recode (axisWordEquiv (Equiv.refl Axis).symm) (bondMaskChain A)
  have eq : bondMaskChain (faceWordMask w) = bondMaskChain A := by
    rw [faceWordMask_chain]
    change d 4 (faceWordTwoChain hL w).val = _
    rw [lift,goal]
  rw [eq]

private theorem chamber_cone_boundary_eq (B : Axis → Arc L) {C : Chain (Grid.Word L 4)}
    (hC : C ∈ localChains B 1) : d 4 (cone B C) = C + cone B (d 4 C) := by
  have each (z : Grid.Word L 4) (hz : z ∈ C.support) :
      d 4 (cone B (atom z)) + cone B (d 4 (atom z)) = atom z := by
    obtain ⟨inside,erank⟩ := hC hz
    simpa only [erank, Nat.one_ne_zero, ite_false, add_zero] using homotopy_atom B z inside
  have eq := on_support (((d 4).comp (cone B)) + ((cone B).comp (d 4))) LinearMap.id C each
  change d 4 (cone B C) + cone B (d 4 C) = C at eq
  calc
    _ = (d 4 (cone B C) + cone B (d 4 C)) + cone B (d 4 C) := by
      rw [add_assoc,ZModModule.add_self,add_zero]
    _ = _ := by rw [eq]

private theorem chamber_take_flatMap {X Y : Type*} (f : X → List Y) (l : List X) (i : ℕ) :
    ∃ j tail, (l.flatMap f).take i = (l.take j).flatMap f ++ tail ∧
      (tail = [] ∨ ∃ e ∈ l, ∃ t, tail = (f e).take t) := by
  induction l generalizing i with
  | nil => exact ⟨0,[],by simp,Or.inl rfl⟩
  | cons e l ih =>
    by_cases stop : i ≤ (f e).length
    · refine ⟨0,(f e).take i,?_,Or.inr ⟨e,List.mem_cons_self,i,rfl⟩⟩
      exact List.take_append_of_le_length stop
    · obtain ⟨j,tail,eq,active⟩ := ih (i-(f e).length)
      refine ⟨j+1,tail,?_,?_⟩
      · simp only [List.flatMap_cons,List.take_append,List.take_of_length_le (Nat.le_of_not_ge stop),
          eq,List.take_succ_cons,List.append_assoc]
      · rcases active with rfl | ⟨a,ha,t,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a,List.mem_cons_of_mem _ ha,t,rfl⟩

/-- The support outside the completed trail edges comes from two vertex
paths and one partial strip. -/
theorem chamberLocalNativeWord_prefix_residual (hL : 5 ≤ L) (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (room : ∀ i, (B i).width+1 < L)
    (localBond : ∀ e ∈ A, Inside (graph L) {v | ∀ i, (B i).contains (v i)} e)
    (t : ℕ) :
    ∃ paths active : Chain (Grid.Word L 4),
      (paths = 0 ∨ ∃ a b : Vertex L, (∀ i, (B i).contains (a i)) ∧ (∀ i, (B i).contains (b i)) ∧
        paths = chamberCellSum (chamberConeCells B (native ∅ a)) + chamberCellSum (chamberConeCells B (native ∅ b))) ∧
      (active = 0 ∨ ∃ e ∈ A, ∃ k, active = d 4 (chamberCellSum ((chamberConeCells B (edgeKey e.val)).take k))) ∧
      ((bondMaskChain (faceWordMask ((chamberLocalNativeWord B A closed).take t))).support \ (bondMaskChain A).support) ⊆
        (paths+active).support := by
  let ls := chamberEvenTrailLists (graph L) A closed
  let f (e : Bond L) := chamberConeCells B (edgeKey e.val)
  let w := (chamberLocalNativeWord B A closed).take t
  have info := chamberEvenTrailLists_spec (graph L) A closed
  have inA (e : Bond L) (he : e ∈ ls.flatten) : e ∈ A :=
    (chamberEvenTrailLists_mem (graph L) A closed e).mp he
  obtain ⟨j,extra,split,active⟩ := chamber_take_flatMap f ls.flatten t
  let P := (ls.flatten.take j).toFinset
  let C := chamberBondListChain (ls.flatten.take j)
  have Psub : P ⊆ A := by
    intro e he
    exact inA e (List.mem_of_mem_take (List.mem_toFinset.mp he))
  have mask : C = bondMaskChain P :=
    chamberBondListChain_eq_mask ((List.take_sublist j ls.flatten).nodup info.2.1)
  have Cinside : C ∈ localChains B 1 := by
    rw [mask]
    exact bondMaskChain_local_of_endpoints hL B room P (fun e he => localBond e (Psub he))
  have Csub : C.support ⊆ (bondMaskChain A).support := by
    rw [mask,bondMaskChain_support hL,bondMaskChain_support hL]
    intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_map_of_mem _ (Psub ha)
  have paths : cone B (d 4 C) = 0 ∨ ∃ a b : Vertex L,
      (∀ i, (B i).contains (a i)) ∧ (∀ i, (B i).contains (b i)) ∧
      cone B (d 4 C) = chamberCellSum (chamberConeCells B (native ∅ a)) +
        chamberCellSum (chamberConeCells B (native ∅ b)) := by
    rcases chamber_trail_prefix_boundary ls info.1 (fun e he => localBond e (inA e he)) j
      with zero | ⟨a,b,ha,hb,bd⟩
    · change d 4 C = 0 at zero
      exact Or.inl (by rw [zero,map_zero])
    · change d 4 C = _ at bd
      refine Or.inr ⟨a,b,ha,hb,?_⟩
      rw [bd,map_add,← chamberConeCells_sum,← chamberConeCells_sum]
  have activeForm : d 4 (chamberCellSum extra) = 0 ∨
      ∃ e ∈ A, ∃ k, d 4 (chamberCellSum extra) = d 4 (chamberCellSum ((chamberConeCells B (edgeKey e.val)).take k)) := by
    rcases active with rfl | ⟨e,he,k,rfl⟩
    · exact Or.inl (by simp [chamberCellSum])
    · exact Or.inr ⟨e,inA e he,k,rfl⟩
  let residual := cone B (d 4 C) + d 4 (chamberCellSum extra)
  have total : bondMaskChain (faceWordMask w) = C+residual := by
    rw [faceWordMask_chain]
    change d 4 (faceWordTwoChain hL w).val = _
    rw [chamberLocalNativeWord_prefix_chain hL B A closed room localBond]
    change d 4 (chamberCellSum ((ls.flatten.flatMap f).take t)) = _
    rw [split,chamberCellSum_append,chamberCells_flatMap_chain,map_add,chamber_cone_boundary_eq B Cinside]
    exact add_assoc _ _ _
  refine ⟨cone B (d 4 C),d 4 (chamberCellSum extra),paths,activeForm,?_⟩
  change ((bondMaskChain (faceWordMask w)).support \ (bondMaskChain A).support) ⊆ residual.support
  rw [total]
  intro z hz
  obtain ⟨own,absent⟩ := Finset.mem_sdiff.mp hz
  exact (Finset.mem_union.mp (Finsupp.support_add own)).resolve_left (fun h => absent (Csub h))

/-- Every prefix leaves at most twenty-four times the maximum box width
edges outside the even set being filled. -/
theorem chamberLocalNativeWord_prefix_outside [DecidableEq (Bond L)] (hL : 5 ≤ L) (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (room : ∀ i, (B i).width+1 < L)
    (localBond : ∀ e ∈ A, Inside (graph L) {v | ∀ i, (B i).contains (v i)} e)
    (R : ℕ) (width : ∀ i, (B i).width ≤ R) (t : ℕ) :
    (faceWordMask ((chamberLocalNativeWord B A closed).take t) \ A).card ≤ 24*R := by
  obtain ⟨paths,active,pathForm,activeForm,outside⟩ :=
    chamberLocalNativeWord_prefix_residual hL B A closed room localBond t
  have pathBound : paths.support.card ≤ 8*R := by
    rcases pathForm with eq | ⟨a,b,ha,hb,eq⟩
    · simp [eq]
    · have atVertex (u : Vertex L) (hu : ∀ i, (B i).contains (u i)) :
          (chamberCellSum (chamberConeCells B (native ∅ u))).support.card ≤ 4*R := by
        have il : insideWord B (native ∅ u) := (insideWord_fin4_iff_tiles B _).mpr (by
          intro i
          simpa [native,tiles_four,insideTile] using hu i)
        exact (chamberCellSum_card_le _).trans (chamberConeCells_length_le B il R width)
      have h := chamberChain_add_card_le (chamberCellSum (chamberConeCells B (native ∅ a)))
        (chamberCellSum (chamberConeCells B (native ∅ b)))
      rw [eq]
      have a' := atVertex a ha
      have b' := atVertex b hb
      omega
  have activeBound : active.support.card ≤ 16*R := by
    rcases activeForm with eq | ⟨e,he,k,eq⟩
    · simp [eq]
    · obtain ⟨i,dg⟩ := chamber_cells_of_bond_local hL B room e (localBond e he)
      rw [eq]
      simpa only [← Nat.mul_assoc] using chamberConeCells_edge_prefix_card_le B i dg R k width
  have small : (paths+active).support.card ≤ 24*R := (chamberChain_add_card_le paths active).trans (by omega)
  have count := (Finset.card_le_card outside).trans small
  rw [bondMaskChain_support hL,bondMaskChain_support hL,← Finset.map_sdiff,Finset.card_map] at count
  exact count

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberLocalWords

-- P1 SOURCE PaperA.RelayChamberNativeBridgeEnergy block
/-
module

public import PaperA.RelayChamberSectorSlot
public import PaperA.RelayChamberSignedPathCost
public import PaperA.RelayNativeThomsonPaths

/-! The controlled bridge gives a signed difference estimate for the
complete native bath. The density of the input draw is an explicit hypothesis. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay PaperA.Relay.Current PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {d : Axis} {B : Axis → Arc L}

abbrev ChamberBridgeSample (L : ℕ) [NeZero L] :=
  PhysicalSector L × (PhysicalSector L × Finset (Bond L))

private theorem chamberBridgeSyndrome_eq_iff (kind : PauliKind) {s u a b : PhysicalSector L} :
    syndromeWithActiveMask kind s a = syndromeWithActiveMask kind u b ↔ s=u ∧ a=b := by
  cases kind <;> simp [syndromeWithActiveMask, and_comm]

private theorem chamberBridgeSyndrome_surj (kind : PauliKind) (s : Syndrome (L := L)) :
    ∃ a b, syndromeWithActiveMask kind a b = s := by
  obtain ⟨⟨a,b⟩,eq⟩ := physicalSectorsEquiv.surjective s
  cases kind
  · exact ⟨b,a,eq⟩
  · exact ⟨a,b,eq⟩

theorem chamberPinched_nativeBridge_energy (hL : 5 ≤ L) (hR : 0 < R)
    {w : ℝ} (hw : 0 ≤ w) (g : ℝ) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s a, g ≤ (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates).rate s a)
    (kind : PauliKind) (supports : Finset (Finset (Bond L)))
    (bridge : ∀ ω ∈ supports, ChamberOccupiedBridge hL d B R ω)
    (inputs : PhysicalSector L → Finset (PhysicalSector L × Finset (Bond L)))
    (valid : ∀ other p, p ∈ inputs other → p.2 ∈ supports)
    (mass : PhysicalSector L → PhysicalSector L × Finset (Bond L) → ℝ)
    (nonneg : ∀ other p, 0 ≤ mass other p) (H : ℝ) (hH : 0 ≤ H)
    (inputDensity : ∀ other p, p ∈ inputs other → mass other p ≤ H * chamberPhysicalJoint (Real.exp (-w)) p.1 p.2)
    (f : Syndrome (L := L) → ℝ) :
    let M := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    let N : ℕ := 448*L^10
    let r := 10*R+1
    let S := chamberSliceLengthBound d B
    let cap := (chamberNativeRecordBound L (max (8*r+10) (S+1)) 14 : ℝ) * (H/(Real.exp (-w))^(24*r+11*S))
    let start := fun p : ChamberBridgeSample L => syndromeWithActiveMask kind p.2.1 p.1
    let word := fun p : ChamberBridgeSample L => nativeFaceWord hL kind (chamberGlobalBridgeWord hR supports bridge p.2.2)
    let weight := fun p : ChamberBridgeSample L =>
      if p.2 ∈ inputs p.1 then Ising.Torus.sectorLaw (fun _ => w) p.1 * mass p.1 p.2 else 0
    (∑ p, weight p * (f (start p)-signProduct hL base χ (start p) (word p)*f (endState hL (start p) (word p)))^2) ≤
      (2*(N : ℝ)^2*cap/g)*M.energy f := by
  intro M N r S cap start word weight
  let law := Ising.Torus.sectorLaw (L := L) (fun _ => w)
  let paths (p : ChamberBridgeSample L) : NativePath M N :=
    nativePathOfWord hL (fun _ => w) (fun _ => w) base χ rates N (start p) (word p)
  have size (p : ChamberBridgeSample L) : (word p).length≤N := by
    simpa [word,nativeFaceWord,N] using chamberGlobalBridgeWord_length hL hR supports bridge p.2.2
  have weightNonneg (p : ChamberBridgeSample L) : 0 ≤ weight p := by
    simp only [weight]
    split
    · exact mul_nonneg (Ising.Torus.sectorLaw_nonneg _ _) (nonneg p.1 p.2)
    · exact le_rfl
  have slot (t : ℕ) (s other : PhysicalSector L) :
      timeMarginal weight paths t (syndromeWithActiveMask kind s other) ≤
        cap*M.π (syndromeWithActiveMask kind s other) := by
    let mask := fun ω => faceWordMask ((chamberGlobalBridgeWord hR supports bridge ω).take t)
    let dest := chamberBridgeSlot mask (chamberBridgePhysicalMove hL)
    have state (p : ChamberBridgeSample L) :
        (paths p).state t = syndromeWithActiveMask kind (dest p.2).1 p.1 := by
      change endState hL (start p) ((word p).take t) = _
      change endState hL (syndromeWithActiveMask kind p.2.1 p.1)
        ((nativeFaceWord hL kind (chamberGlobalBridgeWord hR supports bridge p.2.2)).take t) = _
      rw [nativeFaceWord,← List.map_take,← nativeFaceWord,chamberBridge_nativeEndState]
      rfl
    have projection :
        timeMarginal weight paths t (syndromeWithActiveMask kind s other) =
          law other * ∑ p ∈ (inputs other).filter (fun p => (dest p).1=s), mass other p := by
      rw [timeMarginal,Fintype.sum_prod_type,Finset.sum_eq_single other]
      · rw [Finset.sum_filter,Finset.mul_sum]
        symm
        calc
          _ = ∑ p, if p ∈ inputs other then law other * (if (dest p).1=s then mass other p else 0) else 0 := by
            rw [← Finset.sum_filter]
            congr 1
            ext p
            simp
          _ = _ := by
            apply Finset.sum_congr rfl
            intro p _
            by_cases present : p ∈ inputs other <;> by_cases hit : (dest p).1=s <;>
              simp [state,chamberBridgeSyndrome_eq_iff,weight,law,present,hit]
      · intro b _ different
        exact Finset.sum_eq_zero fun p _ => by simp [state,chamberBridgeSyndrome_eq_iff,different]
      · simp
    have bound :
        (∑ p ∈ (inputs other).filter (fun p => (dest p).1=s), mass other p) ≤ cap * law s :=
      chamberBridgeSector_slot_marginal hL hR hw supports bridge (inputs other) (valid other) (mass other)
        H hH (inputDensity other) t s
    have systemLaw : M.π (syndromeWithActiveMask kind s other)=law s * law other := by
      change (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight (syndromeWithActiveMask kind s other) = _
      cases kind
      · exact (syndromeLaw_eq_twoSector (fun _ => w) (fun _ => w) other s).trans (mul_comm _ _)
      · exact syndromeLaw_eq_twoSector (fun _ => w) (fun _ => w) s other
    calc
      _ = law other * ∑ p ∈ (inputs other).filter (fun p => (dest p).1=s), mass other p := projection
      _ ≤ law other * (cap*law s) := mul_le_mul_of_nonneg_left bound (Ising.Torus.sectorLaw_nonneg _ _)
      _ = _ := by rw [systemLaw]; ring
  have capNonneg : 0 ≤ cap := by
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hH (pow_nonneg (Real.exp_pos _).le _))
  have energy := chamberSigned_paths_le_energy weight weightNonneg paths capNonneg hg floor
    (fun t _ s => by
      obtain ⟨a,b,rfl⟩ := chamberBridgeSyndrome_surj kind s
      exact slot t a b) f
  have first (p : ChamberBridgeSample L) : (paths p).state 0=start p := rfl
  have last (p : ChamberBridgeSample L) : (paths p).state N=endState hL (start p) (word p) := by
    change endState hL (start p) ((word p).take N)=_
    rw [List.take_of_length_le (size p)]
  have sign (p : ChamberBridgeSample L) :
      (paths p).transportSign N=signProduct hL base χ (start p) (word p) := by
    change (nativePathOfWord hL (fun _ => w) (fun _ => w) base χ rates N (start p) (word p)).transportSign N=_
    rw [nativePathOfWord_transportSign,List.take_of_length_le (size p)]
  simpa only [first,last,sign] using energy

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberNativeBridgeEnergy

-- P1 SOURCE PaperA.RelayChamberNativeChunk block
/-
module

public import PaperA.RelayChamberPinchedPieceMask
public import PaperA.RelayChamberIntegerOrientation
public import PaperA.RelayChamberLocalPrefixCover
public import PaperA.ProductChainRetraction
public import PaperA.RelayLaneScanChain

/-! Fixed integer-vertex attachments identify the two local fills at
their shared endpoint. Both orientations of a chunk give the same
binary target for the native fill. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.IntCast Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Cubical.Grid
open PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L]

structure ChamberPinchedBridge (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L) (R : ℕ) where
  room : 10*R+2 < L
  transverse : ∀ i ≠ d, (B i).width ≤ 10*R+1
  left : BoxVertex R
  right : BoxVertex R
  left_axial : (left d).val=0
  right_axial : (right d).val=2*R
  ports_agree : ∀ i, i ≠ d → left i=right i
  count : 0 < pinchedChamberCount L R
  support : PinchedSupport (L := L) (R := R) d
  witness : pinchedWitness d left right count support
  support_inside : support.map (pinchedNativeBond hL d (by omega) left right right_axial) ⊆ chamberPairCylinderBonds d B
  anchors_inside : ∀ k, (pinchedNativeAnchorData hL d (by omega) left_axial right_axial ports_agree witness k).point ∈
    chamberPairCylinder d B

abbrev ChamberLiftedPoint (d : Axis) (B : Axis → Arc L) :=
  {p : ChamberIntegerVertex // chamberProjectInteger L p ∈ chamberPairCylinder d B}

variable {hL : 5 ≤ L} {d : Axis} {B : Axis → Arc L}

theorem ChamberPinchedBridge.shortRoom (C : ChamberPinchedBridge hL d B R) : 2*R+1 < L := by
  have hr := C.room
  omega

def ChamberPinchedBridge.anchor (C : ChamberPinchedBridge hL d B R) (k : Fin L) : Vertex L :=
  (pinchedNativeAnchorData hL d C.shortRoom C.left_axial C.right_axial C.ports_agree C.witness k).point

theorem ChamberPinchedBridge.anchor_level (C : ChamberPinchedBridge hL d B R) (k : Fin L) : C.anchor k d = k :=
  (pinchedNativeAnchorData hL d C.shortRoom C.left_axial C.right_axial C.ports_agree C.witness k).level

def ChamberPinchedBridge.reference (C : ChamberPinchedBridge hL d B R) (p : ChamberLiftedPoint d B) : Bits (Bond L) :=
  pinchedNativeReferenceBits hL d C.shortRoom C.left_axial C.right_axial C.ports_agree C.witness (p.val d)

def ChamberPinchedBridge.attachment (C : ChamberPinchedBridge hL d B R) (p : ChamberLiftedPoint d B) :
    ChamberSliceAttachment d B (chamberProjectInteger L p.val) (C.anchor (chamberProjectInteger L p.val d)) :=
  chamberPairCylinder_attachment hL d B p.property (C.anchors_inside _) (C.anchor_level _).symm

theorem ChamberPinchedBridge.reference_zero_off (C : ChamberPinchedBridge hL d B R) (p : ChamberLiftedPoint d B)
    {occupied : Finset (Bond L)}
    (refOpen : C.support.map (pinchedNativeBond hL d C.shortRoom C.left C.right C.right_axial) ⊆ occupied)
    {e : Bond L} (absent : e ∉ occupied) : C.reference p e=0 := by
  have hr := C.room
  exact pinchedNativeReferenceBits_zero_off hL d (by omega) C.left_axial C.right_axial C.ports_agree C.witness _ e
    (fun he => absent (refOpen he))

def chamberPairCylinderRegion (d : Axis) (B : Axis → Arc L) : Axis → Option (Arc L) :=
  fun i => if i=d then none else some (B i)

omit [NeZero L] in
theorem chamberPairCylinderRegion_periodic (d : Axis) (B : Axis → Arc L) (i : Axis)
    (free : chamberPairCylinderRegion d B i=none) : i=d := by
  by_contra opposite
  simp [chamberPairCylinderRegion,opposite] at free

def chamberBridgeWordLocal (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L) (w : FaceWord L) : Prop :=
  ∀ t : ℕ, (faceWordTwoChain hL (w.take t)).val ∈ productChains (chamberPairCylinderRegion d B) 2

theorem chamberBridgeWordLocal_nil (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L) :
    chamberBridgeWordLocal hL d B [] := by
  intro t
  simp [faceWordTwoChain,faceWordChain]

theorem chamberBridgeWordLocal_append {a b : FaceWord L} (ha : chamberBridgeWordLocal hL d B a)
    (hb : chamberBridgeWordLocal hL d B b) : chamberBridgeWordLocal hL d B (a++b) := by
  intro t
  by_cases short : t ≤ a.length
  · rw [List.take_append_of_le_length short]
    exact ha t
  · have all := ha a.length
    rw [List.take_length] at all
    rw [List.take_append,List.take_of_length_le (Nat.le_of_not_ge short),faceWordTwoChain_append]
    exact Submodule.add_mem _ all (hb _)

omit [NeZero L] in
private theorem chamberInsideProduct_of_insideWord {n : ℕ} (A : Fin n → Arc L) (P : Fin n → Option (Arc L))
    (same : ∀ i a, P i = some a → A i=a) (z : Word L n) (inside : insideWord A z) :
    insideProduct P z := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rcases z with ⟨a,z⟩
    change insideTile (A 0) a ∧ insideWord (Fin.tail A) z at inside
    refine ⟨?_,ih (Fin.tail A) (Fin.tail P) (fun i a eq => same i.succ a eq) z inside.2⟩
    change insideAxis (P 0) a
    cases eq : P 0 with
    | none => trivial
    | some arc => simpa [insideAxis,← same 0 arc eq] using inside.1

structure ChamberNativeChunk (L : ℕ) [NeZero L] (width : ℕ) (d : Axis) (B : Axis → Arc L)
    (target : Bits (Bond L)) where
  box : Axis → Arc L
  mask : Finset (Bond L)
  evenMask : even (graph L) (edgeBits mask)
  room : ∀ i, (box i).width+1 < L
  fits : ∀ e ∈ mask, Inside (graph L) {p | ∀ i, (box i).contains (p i)} e
  small : ∀ i, (box i).width ≤ width
  transverse : ∀ i ≠ d, box i=B i
  bits : edgeBits mask = target

def ChamberNativeChunk.word {r : ℕ} {target : Bits (Bond L)} (C : ChamberNativeChunk L r d B target) : FaceWord L :=
  chamberLocalNativeWord C.box C.mask C.evenMask

theorem ChamberNativeChunk.word_bits {r : ℕ} {target : Bits (Bond L)} (C : ChamberNativeChunk L r d B target)
    (hL : 5 ≤ L) : edgeBits (faceWordMask C.word)=target := by
  rw [ChamberNativeChunk.word,chamberLocalNativeWord_fills hL C.box C.mask C.evenMask C.room C.fits,C.bits]

theorem ChamberNativeChunk.word_length {r : ℕ} {target : Bits (Bond L)} (C : ChamberNativeChunk L r d B target)
    (hL : 5 ≤ L) : C.word.length ≤ (4*L^4)*(4*r) := by
  have hc : C.mask.card ≤ 4*L^4 := (Finset.card_le_univ C.mask).trans_eq (bond_card hL)
  exact (chamberLocalNativeWord_length hL C.box C.mask C.evenMask C.room C.fits r C.small).trans
    (Nat.mul_le_mul_right _ hc)

theorem ChamberNativeChunk.word_local {r : ℕ} {target : Bits (Bond L)}
    (C : ChamberNativeChunk L r d B target) (hL : 5 ≤ L) :
    chamberBridgeWordLocal hL d B C.word := by
  intro t z hz
  obtain ⟨inside,degree⟩ := chamberLocalNativeWord_prefix_in_box hL C.box C.mask C.evenMask C.room C.fits t hz
  refine ⟨chamberInsideProduct_of_insideWord C.box _ ?_ z inside,degree⟩
  intro i A eq
  by_cases axis : i=d
  · simp [chamberPairCylinderRegion,axis] at eq
  · have same : B i=A := by simpa [chamberPairCylinderRegion,axis] using eq
    exact (C.transverse i axis).trans same

private theorem chamberPinched_ascendingChunk (C : ChamberPinchedBridge hL d B R)
    {x y : ChamberLiftedPoint d B} {w : List (Bond L)} (walk : ChamberIntegerWalk L x.val y.val w)
    (short : w.length≤R) (s : ℕ) (sR : s≤R) (rise : y.val d=x.val d+(s : ℤ))
    (inside : ∀ e ∈ w, e ∈ chamberPairCylinderBonds d B) :
    Nonempty (ChamberNativeChunk L (10*R+1) d B
      (chamberAnchoredPieceBits (fun p => (C.attachment p).word) C.reference x y w)) := by
  let k := chamberIntegerResidue L (x.val d)
  let k' : Fin L := ((k.val+s : ℕ) : Fin L)
  have res : chamberProjectInteger L y.val d = k' := by
    change chamberIntegerResidue L (y.val d) = k'
    rw [rise]
    exact chamberFin_intCast_addNat (x.val d) s
  let connector (p : ChamberLiftedPoint d B) (t : Fin L) (level : chamberProjectInteger L p.val d=t) : List (Bond L) :=
    (chamberPairCylinder_attachment hL d B p.property (C.anchors_inside t) (level.trans (C.anchor_level t).symm)).word
  have sameEnd (t : Fin L) (level : chamberProjectInteger L y.val d=t) :
      connector y t level = (C.attachment y).word := by cases level; rfl
  obtain ⟨box,mask,width,free,evenMask,fits,transverse,eq⟩ :=
    chamberPinchedChunk_build_mask hL d C.room B C.transverse C.left_axial C.right_axial C.ports_agree C.witness
      C.support_inside C.anchors_inside walk short s sR rise inside x.property y.property
  change edgeBits mask = walkBits w + walkBits (C.attachment x).word + walkBits (connector y k' res) +
    (C.reference x+C.reference y) at eq
  rw [sameEnd k' res] at eq
  exact ⟨⟨box,mask,evenMask,free,fits,width,transverse,eq⟩⟩

theorem chamberPinched_nativeChunk (C : ChamberPinchedBridge hL d B R)
    {x y : ChamberLiftedPoint d B} {w : List (Bond L)} (walk : ChamberIntegerWalk L x.val y.val w)
    (short : w.length≤R) (inside : ∀ e ∈ w, e ∈ chamberPairCylinderBonds d B) :
    Nonempty (ChamberNativeChunk L (10*R+1) d B
      (chamberAnchoredPieceBits (fun p => (C.attachment p).word) C.reference x y w)) := by
  have coord := walk.coordinate_distance_le d
  by_cases order : x.val d ≤ y.val d
  · let s := (y.val d-x.val d).toNat
    have cast : (s : ℤ)=y.val d-x.val d := Int.toNat_of_nonneg (sub_nonneg.mpr order)
    exact chamberPinched_ascendingChunk C walk short s (by omega) (by omega) inside
  · let s := (x.val d-y.val d).toNat
    have cast : (s : ℤ)=x.val d-y.val d := Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_not_ge order))
    obtain ⟨rev⟩ := chamberPinched_ascendingChunk C (walk.reverse hL)
      (by simpa only [List.length_reverse] using short) s (by omega) (by omega)
      (fun e he => inside e (List.mem_reverse.mp he))
    refine ⟨⟨rev.box,rev.mask,rev.evenMask,rev.room,rev.fits,rev.small,rev.transverse,?_⟩⟩
    rw [rev.bits]
    unfold chamberAnchoredPieceBits
    rw [walkBits_reverse]
    abel

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberNativeChunk

-- P1 SOURCE PaperA.RelayChamberNativeGapPhysical block
/-
module

public import PaperA.RelayChamberNativeGapWindow
public import PaperA.NativeXiPaperCertificate
public import PaperA.IsingXiFiniteCriterion

/-! Read Appendix O's four-dimensional window in the physical Ising
coupling and at the optimized integer radius. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay PaperA.Relay.Current PaperA.Relay.Scan

def chamberPhysicalWindowFactor (K₀ : ℝ) : ℝ :=
  2+2/(Real.exp (2*K₀)-1)

variable {L R : ℕ} [NeZero L]

theorem nativePinched_signed_gap_critical_physical (hL : 5 ≤ L) (hR : 0 < R) (room : 10*R+2<L)
    {K₀ K Kc C c₁ W g : ℝ} (h₀ : 0 < K₀) (low : K₀ ≤ K) (high : K ≤ Kc)
    (hC : 0 ≤ C) (window : (Kc-K)*(R : ℝ)^2 ≤ c₁)
    (massZero : nativeAxialMass (naturalActivity_pos (isingNaturalParameter Kc))
      (naturalActivity_lt_one (isingNaturalParameter Kc)).le = 0)
    (variance : ∀ t ∈ Set.Icc (isingNaturalParameter K) (2*isingNaturalParameter Kc-isingNaturalParameter K),
      naturalOpenEdgeVariance (boxGraph R) t ≤ C*(R : ℝ)^4*Real.log ((R : ℝ)+1))
    (hW : -Real.log (Real.tanh K) ≤ W) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => -Real.log (Real.tanh K))
      (fun _ => -Real.log (Real.tanh K)) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let w := -Real.log (Real.tanh K)
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    let C₀ := 20850+639*W+6*C*(chamberPhysicalWindowFactor K₀*c₁)^2
    (g*Real.exp (-(C₀*criticalChamberCost L R))) * (∑ s, sys.π s * (f s)^2) ≤ sys.energy f := by
  intro w sys C₀
  let h := isingNaturalParameter Kc
  let a := h-isingNaturalParameter K
  let windowFactor := chamberPhysicalWindowFactor K₀
  have Kpos : 0 < K := h₀.trans_le low
  obtain ⟨apos,delta⟩ : 0 ≤ a ∧ a ≤ windowFactor*(Kc-K) := isingNaturalParameter_delta h₀ low high
  have windowFactorNonneg : 0 ≤ windowFactor := by
    have e : 0 < Real.exp (2*K₀)-1 := sub_pos.mpr
      (by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show 0 < 2*K₀ by linarith))
    unfold windowFactor chamberPhysicalWindowFactor
    positivity
  have window' : a*(R : ℝ)^2 ≤ windowFactor*c₁ := by
    calc
      _ ≤ (windowFactor*(Kc-K))*(R : ℝ)^2 := mul_le_mul_of_nonneg_right delta (sq_nonneg _)
      _ = windowFactor*((Kc-K)*(R : ℝ)^2) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left window windowFactorNonneg
  have lower : h-a = isingNaturalParameter K := by unfold a; ring
  have upper : h+a = 2*isingNaturalParameter Kc-isingNaturalParameter K := by unfold a h; ring
  have wEq : -Real.log (naturalActivity (h-a)) = w := by
    rw [lower,naturalActivity_isingNaturalParameter Kpos]
  have result := nativePinched_signed_gap_critical_natural hL hR room
    (h := h) (a := a) (C := C) (c := windowFactor*c₁) (W := W) apos hC window' massZero
    (by rw [lower,upper]; exact variance) (by rw [wEq]; exact hW) hg base χ nonzero rates
    (by rw [wEq]; exact floor) f
  dsimp only at result
  rw [wEq] at result
  exact result

theorem chamberNativeMass_mono {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (order : w ≤ v) :
    chamberNativeMass w hw ≤ chamberNativeMass v hv := by
  let x := Real.exp (-v)
  let y := Real.exp (-w)
  have xPos : 0 < x := Real.exp_pos _
  have yPos : 0 < y := Real.exp_pos _
  have xLe : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)
  have yLe : y ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  have xy : x ≤ y := Real.exp_le_exp.mpr (neg_le_neg order)
  have volume (r : ℕ) (u z : LatticeVertex) : freeVolumePair x r u z ≤ freeVolumePair y r u z := by
    by_cases inside : InFreeCube r u ∧ InFreeCube r z
    · rw [freeVolumePair_eq inside.1 inside.2,freeVolumePair_eq inside.1 inside.2,cubeCorrelation,cubeCorrelation]
      simpa only [sourceCorrelationOn_univ] using sourceCorrelationOn_mono (boxGraph r) Finset.univ
        (fun _ => xPos.le) (fun _ => yLe) (fun _ => xy)
        (vertexOfLatticePoint inside.1) (vertexOfLatticePoint inside.2)
    · simp [freeVolumePair,inside]
  have lim (u z : LatticeVertex) : freeLimitPair x u z ≤ freeLimitPair y u z :=
    le_of_tendsto_of_tendsto' (freeVolumePair_tendsto xPos.le xLe u z)
      (freeVolumePair_tendsto yPos.le yLe u z) (fun r => volume r u z)
  let DX := nativeFreeAxialData xPos xLe
  let DY := nativeFreeAxialData yPos yLe
  have corr (n : ℕ) : DX.g n ≤ DY.g n := lim 0 (latticeAxisPoint 0 n)
  have bound := le_of_tendsto_of_tendsto' (axial_cost_per_step_tendsto_mass DY)
    (axial_cost_per_step_tendsto_mass DX) (fun n =>
      div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (DX.g_pos n) (corr n))) (Nat.cast_nonneg n))
  exact bound

theorem nativePinched_signed_gap_at_or_above_critical (hL : 5 ≤ L) (hR : 0 < R) (room : 10*R+2<L)
    {w wc W g : ℝ} (hw : 0 < w) (atLeastCritical : w ≤ wc) (hW : w ≤ W) (hg : 0 < g)
    (massZero : chamberNativeMass wc (hw.le.trans atLeastCritical) = 0)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    (g*Real.exp (-((20790+639*W)*criticalChamberCost L R))) *
      (∑ s, sys.π s * (f s)^2) ≤ sys.energy f := by
  intro sys
  have nonneg : 0 ≤ chamberNativeMass w hw.le := nativeAxialMass_nonnegative _ _
  have zero := le_antisymm ((chamberNativeMass_mono hw.le (hw.le.trans atLeastCritical) atLeastCritical).trans_eq massZero) nonneg
  have bound := nativePinched_signed_gap_with_mass hL hR room hw hW hg base χ nonzero rates floor f
  simpa only [zero,zero_mul,add_zero] using bound

omit [NeZero L] in
theorem criticalChamberRadius_room_eventually :
    ∀ᶠ L : ℕ in atTop, 5 ≤ L ∧ 0 < criticalChamberRadius L ∧ 10*criticalChamberRadius L+2<L := by
  filter_upwards [criticalChamberRadius_eventually_valid (show (0 : ℝ) < 1/20 by norm_num),
    eventually_ge_atTop (5 : ℕ)] with L radius size
  have realL : (5 : ℝ) ≤ L := by exact_mod_cast size
  have room : (10 : ℝ)*(criticalChamberRadius L : ℝ)+2 < (L : ℝ) := by
    linarith only [radius.2.1,realL]
  exact ⟨size,radius.1,by exact_mod_cast room⟩

omit [NeZero L] in
theorem chamberNativeMass_eq_paper_inverse_length {K : ℝ} (hK : 0 < K) (cold : K < plusCriticalCoupling) :
    chamberNativeMass (nativeXiPaperPenalty K) (nativeXiPaperPenalty_pos hK).le =
      (nativeXiPaperLength hK cold)⁻¹ := by
  let w := nativeXiPaperPenalty K
  let D := nativeFreeAxialData (Real.exp_pos (-w))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nativeXiPaperPenalty_pos hK).le))
  have limit := axial_cost_per_step_tendsto_mass D
  change Tendsto (fun n : ℕ => -(Real.log (freeLimitCorrelation (Real.exp (-w)) (latticeAxisPoint 0 (n : ℤ)))) / n)
    atTop (𝓝 (chamberNativeMass w (nativeXiPaperPenalty_pos hK).le)) at limit
  have act : Real.exp (-w) = Real.tanh K := nativeXiPaperPenalty_activity hK
  rw [act] at limit
  exact tendsto_nhds_unique limit (native_xi_paper_axial_limit hK cold).2

theorem nativePinched_signed_gap_subcritical_coupling (hL : 5 ≤ L) (hR : 0 < R) (room : 10*R+2<L)
    {K W g : ℝ} (hK : 0 < K) (cold : K < plusCriticalCoupling) (hW : nativeXiPaperPenalty K ≤ W) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => nativeXiPaperPenalty K)
      (fun _ => nativeXiPaperPenalty K) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let w := nativeXiPaperPenalty K
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    let shape := criticalChamberCost L R + (nativeXiPaperLength hK cold)⁻¹ * (L : ℝ)
    (g*Real.exp (-((20790+639*W)*shape))) * (∑ s, sys.π s * (f s)^2) ≤ sys.energy f := by
  intro w sys shape
  have bound := nativePinched_signed_gap_with_mass hL hR room (nativeXiPaperPenalty_pos hK)
    hW hg base χ nonzero rates floor f
  simpa only [chamberNativeMass_eq_paper_inverse_length hK cold] using bound

omit [NeZero L] in
theorem nativeAxialMass_zero_iff_no_cube_contraction {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    nativeAxialMass hx hx₁ = 0 ↔ ∀ r : ℕ, 1 ≤ cubeCoefficient x r := by
  constructor
  · intro mass r
    have read := cube_coefficient_ge_native_mass hx hx₁ r
    rwa [mass,zero_mul,neg_zero,Real.exp_zero] at read
  · intro noContraction
    have nonneg := nativeAxialMass_nonnegative hx hx₁
    apply le_antisymm _ nonneg
    by_contra! hmass
    let D := nativeFreeAxialData hx hx₁
    have decay : FreeLimitSubcriticalDecay x := by
      refine ⟨nativeAxialMass hx hx₁,hmass,1,zero_lt_one,fun n => ?_⟩
      change D.g n ≤ 1 * Real.exp (-(nativeAxialMass hx hx₁ * (n : ℝ)))
      rw [one_mul]
      by_cases zero : n=0
      · simpa only [zero,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero] using D.g_le_one 0
      · have positive : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero zero
        have cost := (le_div_iff₀ positive).mp (axialMass_le_cost D (Nat.pos_of_ne_zero zero))
        change nativeAxialMass hx hx₁ * (n : ℝ) ≤ -Real.log (D.g n) at cost
        rw [← Real.exp_log (D.g_pos n)]
        exact Real.exp_le_exp.mpr (by linarith only [cost])
    obtain ⟨r,strict⟩ := (freeLimitSubcriticalDecay_iff_cube_contraction hx hx₁).mp decay
    exact (not_lt_of_ge (noContraction r)) strict

omit [NeZero L] in
theorem criticalChamberRadius_form_compare {L : ℕ} (size : 5 ≤ L) (logLarge : 1 ≤ Real.log (L : ℝ))
    {C g normSq energy : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g) (nonneg : 0 ≤ normSq)
    (bound : (g*Real.exp (-(C*criticalChamberCost L (criticalChamberRadius L))))*normSq ≤ energy) :
    (g*Real.exp (-((6*C)*Real.sqrt ((L : ℝ)*Real.log L))))*normSq ≤ energy := by
  have shape := (criticalChamberRadius_cost (by omega : 4 ≤ L) logLarge).2.2
  have cost := mul_le_mul_of_nonneg_left shape hC
  have expo : -((6*C)*Real.sqrt ((L : ℝ)*Real.log L)) ≤
      -(C*criticalChamberCost L (criticalChamberRadius L)) := by
    linarith only [cost]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr expo) hg) nonneg).trans bound

theorem nativePinched_signed_gap_at_critical_radius (hL : 5 ≤ L) (logLarge : 1 ≤ Real.log (L : ℝ))
    (room : 10*criticalChamberRadius L+2<L)
    {w wc W g : ℝ} (hw : 0 < w) (atLeastCritical : w ≤ wc) (hW : w ≤ W) (hg : 0 < g)
    (massZero : chamberNativeMass wc (hw.le.trans atLeastCritical) = 0)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    (g*Real.exp (-((6*(20790+639*W))*Real.sqrt ((L : ℝ)*Real.log L)))) *
      (∑ s, sys.π s * (f s)^2) ≤ sys.energy f := by
  intro sys
  have hR : 0 < criticalChamberRadius L := (criticalChamberRadius_cost (by omega : 4 ≤ L) logLarge).1
  have Wnonneg : 0 ≤ W := hw.le.trans hW
  exact criticalChamberRadius_form_compare hL logLarge (by positivity) hg.le
    (Finset.sum_nonneg fun s _ => mul_nonneg (sys.mass_pos s).le (sq_nonneg _))
    (nativePinched_signed_gap_at_or_above_critical hL hR room hw atLeastCritical hW hg massZero
      base χ nonzero rates floor f)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberNativeGapPhysical

-- P1 SOURCE PaperA.RelayChamberNativeGapWindow block
/-
module

public import PaperA.RelayChamberNativeGapWitness
public import PaperA.RelayChamberCriticalPorts
public import PaperA.RelayChamberActivityWindow

/-! Four-dimensional critical-window bounds with the finite-box analytic
inputs displayed as assumptions. The witness cost here contains no mass term. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay PaperA.Relay.Current PaperA.Relay.Scan

private theorem pinchedPortWitness_log_cost_of_port_log {L R : ℕ} (hR : 0 < R)
    {w W q D : ℝ} (hw : 0 ≤ w) (hW : w ≤ W) (hq : 0 < q) (hD : 0 ≤ D)
    (portLog : -Real.log q ≤ D*Real.log ((R : ℝ)+1)) :
    Real.log (2/pinchedPortWitnessFloor L R (Real.exp (-w)) q) ≤
      (1+D+2*W)*((R : ℝ)+ ((L : ℝ)/R)*Real.log ((R : ℝ)+1)) := by
  let n := pinchedChamberCount L R
  let ρ := pinchedRemainder L R
  let a := Real.log ((R : ℝ)+1)
  have wnonneg : 0 ≤ W := hw.trans hW
  have rone : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have rpos : (0 : ℝ) < R := by linarith
  have nnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have rhoNonneg : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have rhoLe : (ρ : ℝ) ≤ 2*(R : ℝ) := by
    have short := Nat.mod_lt L (show 0 < 2*R+1 by omega)
    exact_mod_cast (show ρ ≤ 2*R by unfold ρ pinchedRemainder; omega)
  have len : (n : ℝ)*(2*(R : ℝ)+1)+(ρ : ℝ)=L := by exact_mod_cast pinched_length L R
  have atLeastHalf : (1/2 : ℝ) ≤ a := by
    have low := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at low
    have compare : Real.log 2 ≤ a := Real.log_le_log (by norm_num) (by linarith)
    norm_num at low
    linarith only [low,compare]
  have an : 0 ≤ a := by linarith
  have ratio : 2*(n : ℝ) ≤ (L : ℝ)/R :=
    (le_div_iff₀ rpos).mpr (by nlinarith only [len,rhoNonneg,nnonneg])
  have edges₁ : (n : ℝ)*w ≤ W*(((L : ℝ)/R)*a) := by
    calc
      _ ≤ (n : ℝ)*W := mul_le_mul_of_nonneg_left hW nnonneg
      _ ≤ W*(2*(n : ℝ)*a) := by nlinarith only [mul_nonneg wnonneg (mul_nonneg nnonneg (show 0 ≤ 2*a-1 by linarith))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ratio an) wnonneg
  have edges₂ : (ρ : ℝ)*w ≤ 2*W*(R : ℝ) := by
    have h := (mul_le_mul_of_nonneg_right rhoLe hw).trans (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 2*(R : ℝ)))
    linarith only [h]
  have ports : (2*(n : ℝ)) * (-Real.log q) ≤ D*(((L : ℝ)/R)*a) := by
    calc
      _ ≤ (2*(n : ℝ))*(D*a) := mul_le_mul_of_nonneg_left portLog (by positivity)
      _ = D*(2*(n : ℝ)*a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ratio an) hD
  have log2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have midNonneg := mul_nonneg (div_nonneg (Nat.cast_nonneg L) rpos.le) an
  have radiusCost := mul_le_mul_of_nonneg_right (show 1+2*W ≤ 1+D+2*W by linarith) rpos.le
  have middleCost := mul_le_mul_of_nonneg_right (show D+W ≤ 1+D+2*W by linarith) midNonneg
  have ppos : 0 < pinchedPortWitnessFloor L R (Real.exp (-w)) q :=
    mul_pos (pow_pos hq _) (pow_pos (Real.exp_pos _) _)
  rw [Real.log_div (by norm_num) ppos.ne']
  change Real.log 2 - Real.log (q^(2*n)*(Real.exp (-w))^(n+ρ)) ≤
    (1+D+2*W)*((R : ℝ)+((L : ℝ)/R)*a)
  rw [Real.log_mul (pow_pos hq _).ne' (pow_pos (Real.exp_pos _) _).ne',
    Real.log_pow,Real.log_pow,Real.log_exp]
  push_cast
  linarith only [log2,rone,ports,edges₁,edges₂,radiusCost,middleCost]

private theorem criticalWindowPort_log_le (R : ℕ) (hR : 0 < R) (C c : ℝ) :
    -Real.log (criticalWindowPortFloor4 R C c) ≤ (18+C*c^2)*Real.log ((R : ℝ)+1) := by
  have rone : (1 : ℝ) ≤ R := by exact_mod_cast hR
  let a := Real.log ((R : ℝ)+1)
  let den := 8*(2*(R : ℝ)+1)^3
  have dpos : 0 < den := by unfold den; positivity
  have logTwo : Real.log 2 ≤ a := Real.log_le_log (by norm_num) (by linarith)
  have logSide : Real.log (2*(R : ℝ)+1) ≤ 2*a := by
    have step := Real.log_le_log (by positivity : 0 < 2*(R : ℝ)+1)
      (show 2*(R : ℝ)+1 ≤ ((R : ℝ)+1)^2 by nlinarith [sq_nonneg (R : ℝ)])
    rwa [Real.log_pow,Nat.cast_ofNat] at step
  have denLog : Real.log den ≤ 9*a := by
    have eight : Real.log 8 = 3*Real.log 2 := by rw [show (8 : ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
    unfold den
    rw [Real.log_mul (by norm_num) (by positivity),eight,Real.log_pow]
    norm_num
    linarith only [logTwo,logSide]
  change -Real.log (den⁻¹^2*Real.exp (-(C*c^2*a))) ≤ _
  rw [Real.log_mul (pow_pos (inv_pos.mpr dpos) _).ne' (Real.exp_pos _).ne',
    Real.log_pow,Real.log_inv,Real.log_exp]
  norm_num
  linarith only [denLog]

variable {L R : ℕ} [NeZero L]

theorem nativePinched_signed_gap_critical_natural (hL : 5 ≤ L) (hR : 0 < R) (room : 10*R+2<L)
    {h a C c W g : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (window : a*(R : ℝ)^2 ≤ c)
    (massZero : nativeAxialMass (naturalActivity_pos h) (naturalActivity_lt_one h).le = 0)
    (variance : ∀ t ∈ Set.Icc (h-a) (h+a),
      naturalOpenEdgeVariance (boxGraph R) t ≤ C*(R : ℝ)^4*Real.log ((R : ℝ)+1))
    (hW : -Real.log (naturalActivity (h-a)) ≤ W) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => -Real.log (naturalActivity (h-a)))
      (fun _ => -Real.log (naturalActivity (h-a))) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let w := -Real.log (naturalActivity (h-a))
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    (g*Real.exp (-((20850+639*W+6*C*c^2)*criticalChamberCost L R))) *
      (∑ s, sys.π s * (f s)^2) ≤ sys.energy f := by
  intro w sys
  let x := naturalActivity (h-a)
  let q := criticalWindowPortFloor4 R C c
  let D := 18+C*c^2
  let mid := ((L : ℝ)/R)*Real.log ((R : ℝ)+1)
  let J := (1+D+2*W)*((R : ℝ)+mid)
  have xPos : 0 < x := naturalActivity_pos _
  have hw : 0 < w := neg_pos.mpr (Real.log_neg xPos (naturalActivity_lt_one _))
  have activity : Real.exp (-w) = x := by
    change Real.exp (-(-Real.log x)) = x
    rw [neg_neg,Real.exp_log xPos]
  have qpos : 0 < q := criticalWindowPortFloor4_pos R C c
  have Dnonneg : 0 ≤ D := by unfold D; positivity
  have eqPorts (d : Axis) :
      ∃ u v : BoxVertex R, (u d).val=0 ∧ (v d).val=2*R ∧
        (∀ j, j ≠ d → u j=v j) ∧ q ≤ cubeCorrelation (Real.exp (-w)) R (center R) u ∧
        q ≤ cubeCorrelation (Real.exp (-w)) R (center R) v := by
    rw [activity]
    exact exists_critical_window_port_pair R d h a C c ha hC window massZero variance
  have portCost : Real.log (2/pinchedPortWitnessFloor L R (Real.exp (-w)) q) ≤ J :=
    pinchedPortWitness_log_cost_of_port_log hR hw.le hW qpos Dnonneg (criticalWindowPort_log_le R hR C c)
  have bound := nativePinched_signed_gap_from_ports hL hR room hw hW hg qpos eqPorts portCost base χ nonzero rates floor f
  have Wnonneg : 0 ≤ W := hw.le.trans hW
  have midNonneg : 0 ≤ mid := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg R)))
  have lpos : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have costA : (R : ℝ)+Real.log L ≤ criticalChamberCost L R := by unfold criticalChamberCost mid at *; linarith only [midNonneg]
  have costB : (R : ℝ)+mid ≤ criticalChamberCost L R := by
    have logL := Real.log_nonneg lpos
    unfold mid criticalChamberCost
    linarith only [logL]
  have cost : (20736+627*W)*((R : ℝ)+Real.log L)+6*J ≤
      (20850+639*W+6*C*c^2)*criticalChamberCost L R := by
    have x₁ := mul_le_mul_of_nonneg_left costA (show 0 ≤ 20736+627*W by positivity)
    have x₂ := mul_le_mul_of_nonneg_left costB (show 0 ≤ 6*(1+D+2*W) by positivity)
    unfold J D at *
    nlinarith only [x₁,x₂]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg cost)) hg.le)
    (Finset.sum_nonneg fun s _ => mul_nonneg (sys.mass_pos s).le (sq_nonneg _))).trans bound

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberNativeGapWindow

-- P1 SOURCE PaperA.RelayChamberNativeGapWitness block
/-
module

public import PaperA.RelayChamberGapScaling
public import PaperA.RelayChamberGaugeTransfer
public import PaperA.RelayChamberGaugeDetect
public import PaperA.RelayChamberWitnessCost
public import PaperA.RelayCriticalChamberScale

/-! A four-dimensional chamber lower bound for every nonzero logical
character and every filling section. The finite-box port law supplies
the witness without assuming an abstract tube probability. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay PaperA.Relay.Current PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L]

def pinchedPortWitnessFloor (L R : ℕ) (x q : ℝ) : ℝ :=
  q^(2*pinchedChamberCount L R) * x^(pinchedChamberCount L R+pinchedRemainder L R)

theorem nativePinched_signed_gap_from_ports (hL : 5 ≤ L) (hR : 0 < R) (room : 10*R+2<L)
    {w W g q J : ℝ} (hw : 0 < w) (hW : w ≤ W) (hg : 0 < g) (hq : 0 < q)
    (ports : ∀ d : Axis, ∃ u v : BoxVertex R, (u d).val=0 ∧ (v d).val=2*R ∧
      (∀ j, j ≠ d → u j=v j) ∧ q ≤ cubeCorrelation (Real.exp (-w)) R (center R) u ∧
      q ≤ cubeCorrelation (Real.exp (-w)) R (center R) v)
    (portCost : Real.log (2/pinchedPortWitnessFloor L R (Real.exp (-w)) q) ≤ J)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s a, g ≤ (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates).rate s a)
    (f : Syndrome (L := L) → ℝ) :
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    let cost := (20736+627*W)*((R : ℝ)+Real.log L)+6*J
    (g*Real.exp (-cost)) * (∑ s, sys.π s * (f s)^2) ≤ sys.energy f := by
  intro sys cost
  obtain ⟨kind,frame,detected⟩ := exists_chamberRing_detected hL χ nonzero
  obtain ⟨u,v,hu,hv,agree,left,right⟩ := ports (frame 0)
  have different : frame 3 ≠ frame 0 := fun h => (by decide : (3 : Axis) ≠ 0) (frame.injective h)
  let pair : ChamberPinchedPair L R (frame 0) (frame 3) :=
    ⟨room,4*R+1,by omega,by omega,different,u,v,hu,hv,agree⟩
  let M := L/(4*R+1)
  let P := ChamberPinchedGaugeLayout.balanced pair frame rfl rfl
  have twoStations : 2 ≤ M := P.multiple
  let _ : NeZero M := ⟨by omega⟩
  let pStar := pinchedPortWitnessFloor L R (Real.exp (-w)) q
  have ppos : 0 < pStar := mul_pos (pow_pos hq _) (pow_pos (Real.exp_pos _) _)
  have free := pair.witness_mass_of_ports hw.le hq.le left right
  let gauge := (P.reference hL).gaugeSection hL kind
  let gauged := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) gauge χ rates
  let F := nativeGaugeTransfer hL base gauge χ f
  let den := pinchedLayoutGapDenominator L R M w pStar
  have fixed :
      (g/den) * (∑ s, gauged.π s * (F s)^2) ≤ gauged.energy F :=
    P.conditional_gap hL hR hw hg ppos free kind χ (detected P.refShift) rates floor F
  have transport := nativeGaugeTransfer_energy_norm hL (fun _ => w) (fun _ => w) base gauge χ rates f
  obtain ⟨energy,norm⟩ : gauged.energy F = sys.energy f ∧
      (∑ s, gauged.π s * (F s)^2) = ∑ s, sys.π s * (f s)^2 := transport
  rw [energy,norm] at fixed
  have dpos : 0 < den := by
    have vol : 0 < L := by omega
    unfold den pinchedLayoutGapDenominator pinchedChamberLocalCost
    positivity
  have roomR : R ≤ L := by omega
  have stations : M ≤ L := Nat.div_le_self _ _
  have costBound : den ≤ Real.exp cost :=
    (pinchedLayoutGapDenominator_le_exp hL hR roomR stations hw.le hW ppos).trans
      (Real.exp_le_exp.mpr (by unfold cost; gcongr))
  have gapBound : g*Real.exp (-cost) ≤ g/den := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hg.le dpos costBound
  exact (mul_le_mul_of_nonneg_right gapBound
    (Finset.sum_nonneg fun s _ => mul_nonneg (sys.mass_pos s).le (sq_nonneg _))).trans fixed

def chamberNativeMass (w : ℝ) (hw : 0 ≤ w) : ℝ :=
  nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw))

theorem nativePinched_signed_gap_with_mass (hL : 5 ≤ L) (hR : 0 < R) (room : 10*R+2<L)
    {w W g : ℝ} (hw : 0 < w) (hW : w ≤ W) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s a, g ≤ (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates).rate s a)
    (f : Syndrome (L := L) → ℝ) :
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    let shape := criticalChamberCost L R + chamberNativeMass w hw.le * (L : ℝ)
    (g*Real.exp (-((20790+639*W)*shape))) * (∑ s, sys.π s * (f s)^2) ≤ sys.energy f := by
  intro sys shape
  let hx := Real.exp_pos (-w)
  let hx₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  let q := chamberPortFloor hx hx₁ R
  let m := chamberNativeMass w hw.le
  let S := (R : ℝ) + ((L : ℝ)/R)*Real.log ((R : ℝ)+1) + m*L
  let J := (9+2*W)*S
  have cost : Real.log (2/pinchedPortWitnessFloor L R (Real.exp (-w)) q) ≤ J :=
    pinchedWitness_log_cost L R hR hw.le hW
  have bound := nativePinched_signed_gap_from_ports hL hR room hw hW hg (chamberPortFloor_pos hx hx₁ R)
    (fun d => exists_free_chamber_port_pair hx hx₁ R d) cost base χ nonzero rates floor f
  have wnonneg : 0 ≤ W := hw.le.trans hW
  have rlog : 0 ≤ ((L : ℝ)/R)*Real.log ((R : ℝ)+1) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg R)))
  have massCost : 0 ≤ m*(L : ℝ) := mul_nonneg (nativeAxialMass_nonnegative hx hx₁) (Nat.cast_nonneg _)
  have lpos : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have costA : (R : ℝ)+Real.log L ≤ shape := by
    unfold shape criticalChamberCost m at *
    linarith only [rlog,massCost]
  have costB : S ≤ shape := by
    have llog := Real.log_nonneg lpos
    unfold S shape criticalChamberCost m
    linarith only [llog]
  have both :
      (20736+627*W)*((R : ℝ)+Real.log L)+6*J ≤ (20790+639*W)*shape := by
    have a := mul_le_mul_of_nonneg_left costA (show 0 ≤ 20736+627*W by positivity)
    have b := mul_le_mul_of_nonneg_left costB (show 0 ≤ 6*(9+2*W) by positivity)
    unfold J
    nlinarith only [a,b]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg both)) hg.le)
    (Finset.sum_nonneg fun s _ => mul_nonneg (sys.mass_pos s).le (sq_nonneg _))).trans bound

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberNativeGapWitness

-- P1 SOURCE PaperA.RelayChamberNativeRecords block
/-
module

public import PaperA.RelayChamberBridgeRecordCount
public import PaperA.RelayChamberAugmentedSlots
public import PaperA.IsingStaticTorusWalkDistance

/-! Instantiate the bridge record count on the actual native torus.
The admissible record family is uniform in the exterior and in the
input law at a fixed bridge slot. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.Torus PaperA.Ising.StaticWinding

variable {L : ℕ} [NeZero L]

def chamberRecordDirection : Fin 8 ≃ Axis × Bool :=
  Fintype.equivOfCardEq (by simp [Axis])

def chamberNativeRecordStep (v : Vertex L) (code : Fin 8) : Vertex L :=
  let t := chamberRecordDirection code
  if t.2 then forwardVertex t.1 v else Function.update v t.1 (v t.1-1)

def chamberNativeRecordStar (u v : Vertex L) : Prop :=
  ∃ e : Bond L, OrientedEnds (graph L) e u v

theorem chamberNativeRecordStar_symm (u v : Vertex L) :
    chamberNativeRecordStar u v → chamberNativeRecordStar v u := by
  rintro ⟨e,ends⟩
  exact ⟨e,ends.symm⟩

private theorem chamber_bond_anchor_orientation (hL : 5 ≤ L) (e : Bond L) :
    OrientedEnds (graph L) e (bondAnchor e).2 (forwardVertex (bondAnchor e).1 (bondAnchor e).2) := by
  have h := anchoredBond_ends hL (bondAnchor e).1 (bondAnchor e).2
  rwa [show bondOfAnchor hL (bondAnchor e).1 (bondAnchor e).2 = e from bondOfAnchor_bondAnchor hL e] at h

private theorem chamber_record_prev_forward (i : Axis) (v : Vertex L) :
    Function.update (forwardVertex i v) i (forwardVertex i v i-1) = v := by
  funext j
  by_cases same : j = i
  · subst j
    simp [forwardVertex]
  · simp [forwardVertex,Function.update_of_ne same]

theorem chamberNativeRecordStar_step (hL : 5 ≤ L) (u v : Vertex L)
    (near : chamberNativeRecordStar u v) : ∃ bit, chamberNativeRecordStep u bit = v := by
  obtain ⟨e,ends⟩ := near
  let a := (bondAnchor e).2
  let i := (bondAnchor e).1
  let b := forwardVertex i a
  have ord : OrientedEnds (graph L) e a b := chamber_bond_anchor_orientation hL e
  have casesEnds : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    rcases ord with ⟨s,t⟩ | ⟨s,t⟩ <;> rcases ends with ⟨p,q⟩ | ⟨p,q⟩
    · exact Or.inl ⟨p.symm.trans s,q.symm.trans t⟩
    · exact Or.inr ⟨q.symm.trans t,p.symm.trans s⟩
    · exact Or.inr ⟨p.symm.trans s,q.symm.trans t⟩
    · exact Or.inl ⟨q.symm.trans t,p.symm.trans s⟩
  rcases casesEnds with ⟨left,right⟩ | ⟨left,right⟩
  · refine ⟨chamberRecordDirection.symm (i,true),?_⟩
    simp [left,right,chamberNativeRecordStep,b]
  · refine ⟨chamberRecordDirection.symm (i,false),?_⟩
    simp [left,right,chamberNativeRecordStep,b,chamber_record_prev_forward]

private theorem chamber_native_container_ends {V E : Type*} [Fintype E]
    (G : Graph V E) (U : Finset V) {e : E} (he : e ∈ chamberContainerBonds G U) :
    G.src e ∈ U ∧ G.dst e ∈ U := (Finset.mem_filter.mp he).2

theorem chamberNativeRecord_capacity (hL : 5 ≤ L) (U : Finset (Vertex L)) :
    (chamberContainerBonds (graph L) U).card ≤ 4*U.card := by
  calc
    _ ≤ ((Finset.univ : Finset Axis).product U).card := by
      apply Finset.card_le_card_of_injOn (bondAnchorEquiv hL)
      · intro e he
        have ends := chamber_native_container_ends (graph L) U he
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        change (bondAnchor e).2 ∈ U
        rcases chamber_bond_anchor_orientation hL e with ⟨source,_⟩ | ⟨_,target⟩
        · exact source ▸ ends.1
        · exact target ▸ ends.2
      · exact fun _ _ _ _ eq => (bondAnchorEquiv hL).injective eq
    _ = _ := by simp [Finset.card_product,Axis]

def chamberNativeRecordBound (L K n : ℕ) : ℕ :=
  (L^4*((K+1)*(8^(2*K)*2^(4*(2*K+1)))))^n

def chamberNativeRecordCover (K n : ℕ) (D : Finset (Bond L)) : Prop :=
  ∃ (boxes : Fin n → Finset (Vertex L)) (roots : Fin n → Vertex L),
    (∀ j, roots j ∈ boxes j) ∧ (∀ j, (boxes j).card ≤ K) ∧
    (∀ j v, v ∈ boxes j → Relation.ReflTransGen
      (fun a b => a ∈ boxes j ∧ b ∈ boxes j ∧ chamberNativeRecordStar a b) (roots j) v) ∧
    ∀ e ∈ D, ∃ j, e ∈ chamberContainerBonds (graph L) (boxes j)

theorem chamberNativeRecordFamily_card_le (hL : 5 ≤ L) (K n : ℕ) :
    (chamberBridgeRecordFamily (graph L) chamberNativeRecordStep K n).card ≤
      chamberNativeRecordBound L K n := by
  have count : Fintype.card (Vertex L) = L^4 := by simp [Vertex,Axis]
  simpa only [chamberNativeRecordBound,count] using
    chamberBridgeRecordFamily_card_le (graph L) chamberNativeRecordStep K n 4 (chamberNativeRecord_capacity hL)

theorem chamberNativeRecord_mem_of_cover (hL : 5 ≤ L) (K n : ℕ) (D : Finset (Bond L))
    (cover : chamberNativeRecordCover K n D) :
    D ∈ chamberBridgeRecordFamily (graph L) chamberNativeRecordStep K n := by
  obtain ⟨boxes,roots,hr,hsmall,connected,covered⟩ := cover
  exact chamberBridgeRecordFamily_mem_of_cover (graph L) chamberNativeRecordStep K n
    chamberNativeRecordStar chamberNativeRecordStar_symm (chamberNativeRecordStar_step hL)
    boxes roots hr hsmall connected D covered

/-- Conditional on the displayed geometric connected cover, the bridge
marginal has the paper's polynomial-in-volume, exponential-in-width
cost for fixed n and K of order R. -/
theorem chamberNativeBridgeSlot_marginal_of_cover {A : Type*} [Fintype A] [Nonempty A] (hL : 5 ≤ L)
    (x : ℝ) (hx : 0 < x) (hx₁ : x ≤ 1) (S : A → Finset (Bond L))
    (mask : Finset (Bond L) → Finset (Bond L)) (move : Finset (Bond L) → A → A)
    (fixed : ∀ D, Function.Injective (move D)) (inputs : Finset (A × Finset (Bond L)))
    (movesMask : ∀ p ∈ inputs, S (move (mask p.2) p.1) = S p.1 ∆ mask p.2)
    (K n k : ℕ) (cover : ∀ p ∈ inputs, chamberNativeRecordCover K n (chamberBridgeAdded mask p.2))
    (size : ∀ p ∈ inputs, (chamberBridgeAdded mask p.2).card ≤ k)
    (mass : A × Finset (Bond L) → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (inputDensity : ∀ p ∈ inputs, mass p ≤ H * affineJoint x S p.1 p.2)
    (q : A × Finset (Bond L)) :
    (∑ p ∈ inputs.filter (fun p => chamberBridgeSlot mask move p = q), mass p) ≤
      (chamberNativeRecordBound L K n : ℝ) * (H/x^k) * affineJoint x S q.1 q.2 := by
  let family := chamberBridgeRecordFamily (graph L) chamberNativeRecordStep K n
  have h := chamberBridgeSlot_marginal_le x hx hx₁ S mask move fixed inputs family k
    (by intro p hp; ext e; simpa only [Finset.mem_symmDiff] using Finset.ext_iff.mp (movesMask p hp) e)
    (fun p hp => chamberNativeRecord_mem_of_cover hL K n _ (cover p hp)) size mass H hH inputDensity q
  have hc : (family.card : ℝ) ≤ chamberNativeRecordBound L K n := by
    exact_mod_cast chamberNativeRecordFamily_card_le hL K n
  have ratio : 0 ≤ H/x^k := div_nonneg hH (pow_nonneg hx.le _)
  convert h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ratio)
    (affineJoint_nonneg x hx hx₁ S q.1 q.2)) using 2
  congr 1

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberNativeRecords

-- P1 SOURCE PaperA.RelayChamberOpenVariance block
/-
module

public import PaperA.RelayChamberSpinVariance
public import PaperA.RelayChamberCriticalPorts

/-! In the finite Edwards–Sokal distribution the open-edge count variance
is controlled by the Ising spin-energy variance and the number of edges. -/

@[expose] public section
namespace PaperA.Ising
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising.Xi

variable {V E : Type*} [Fintype V] [Fintype E]

private def agreementEdges (G : Graph V E) (s : Bits V) : Finset E :=
  Finset.univ.filter (fun e => s (G.src e) = s (G.dst e))

private def naturalCompatibleWeight (G : Graph V E) (h : ℝ) (s : Bits V) (ω : Finset E) : ℝ :=
  if s ∈ spins G ω then Real.exp (h*ω.card) else 0

omit [Fintype V] in
private theorem naturalCompatibleWeight_selected (G : Graph V E) (h : ℝ) (s : Bits V) (ω : Finset E) :
    naturalCompatibleWeight G h s ω =
      selected ω (fun e => if e ∈ agreementEdges G s then Real.exp h else 0) (fun _ => 1) := by
  by_cases compatible : s ∈ spins G ω
  · have agree (e : E) (he : e ∈ ω) : e ∈ agreementEdges G s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,compatible e he⟩
    rw [naturalCompatibleWeight,ite_eq_left compatible,selected]
    have product : (∏ e : E, if e ∈ ω then (if e ∈ agreementEdges G s then Real.exp h else 0) else 1) =
        ∏ e : E, if e ∈ ω then Real.exp h else 1 := by
      exact Finset.prod_congr rfl fun e _ => by by_cases he : e ∈ ω <;> simp [he,agree]
    rw [product,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const,
      ← Real.exp_nat_mul,mul_comm]
  · have missing : ∃ e ∈ ω, e ∉ agreementEdges G s := by
      by_contra! no
      exact compatible fun e he => (Finset.mem_filter.mp (no e he)).2
    obtain ⟨e,he,absent⟩ := missing
    rw [naturalCompatibleWeight,ite_eq_right compatible,selected]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he,absent])

omit [Fintype E] in
private theorem naturalCompatibleWeight_sum_spin (G : Graph V E) (h : ℝ) (ω : Finset E) :
    (∑ s : Bits V, naturalCompatibleWeight G h s ω) = naturalGraphWeight G h ω := by
  simp only [naturalCompatibleWeight,← Finset.sum_filter,naturalGraphWeight]
  rw [← Finset.sum_attach]
  let e : {s : Bits V // s ∈ (Finset.univ : Finset (Bits V)).filter (· ∈ spins G ω)} ≃ spins G ω :=
    Equiv.subtypeEquivRight (by simp)
  have count : (Fintype.card (spins G ω) : ℝ) = 2 ^ clusters G ω := by
    have hc := Module.natCard_eq_pow_finrank (K := Bit) (V := spins G ω)
    rw [Nat.card_zmod,spin_dimension,Nat.card_eq_fintype_card] at hc
    exact_mod_cast hc
  change (∑ s, (fun _ : spins G ω => Real.exp (h*ω.card)) (e s)) = _
  refine (Equiv.sum_comp e (fun _ : spins G ω => Real.exp (h*ω.card))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count]

private theorem naturalPartition_eq_agreement (G : Graph V E) (h : ℝ) :
    naturalGraphPartition G h = ∑ s : Bits V, (1+Real.exp h)^(agreementEdges G s).card := by
  unfold naturalGraphPartition
  simp_rw [← naturalCompatibleWeight_sum_spin G h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [naturalCompatibleWeight_selected G h s]
  rw [sum_selected]
  have rewrite (e : E) :
      (if e ∈ agreementEdges G s then Real.exp h else 0)+1 =
        if e ∈ agreementEdges G s then 1+Real.exp h else 1 := by
    by_cases hit : e ∈ agreementEdges G s <;> simp [hit,add_comm]
  simp_rw [rewrite]
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]

omit [Fintype V] in
private theorem chamberSpinEnergy_eq_agreement (G : Graph V E) (s : Bits V) :
    chamberSpinEnergy G s = 2*((agreementEdges G s).card : ℝ) - Fintype.card E := by
  have one (e : E) : chamberSpinBond G e s = 2*(if e ∈ agreementEdges G s then (1 : ℝ) else 0)-1 := by
    by_cases h : s (G.src e) = s (G.dst e)
    · simp [chamberSpinBond,agreementEdges,h,ZModModule.add_self]
      norm_num
    · have off : s (G.src e)+s (G.dst e) ≠ 0 := fun eq =>
        h (add_left_cancel (eq.trans (ZModModule.add_self _).symm)).symm
      simp [chamberSpinBond,agreementEdges,h,spinSign,off]
  unfold chamberSpinEnergy
  simp_rw [one,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [← Finset.sum_filter]
  simp

private def chamberSpinMoment (G : Graph V E) (k : ℕ) (u : ℝ) : ℝ :=
  ∑ s : Bits V, (chamberSpinEnergy G s)^k * Real.exp (u * chamberSpinEnergy G s)

private theorem chamberSpinMoment_zero_pos (G : Graph V E) (u : ℝ) : 0 < chamberSpinMoment G 0 u := by
  unfold chamberSpinMoment
  simp only [pow_zero,one_mul]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem hasDerivAt_chamberSpinMoment (G : Graph V E) (k : ℕ) (u : ℝ) :
    HasDerivAt (chamberSpinMoment G k) (chamberSpinMoment G (k+1) u) u := by
  have term (s : Bits V) :
      HasDerivAt (fun v => (chamberSpinEnergy G s)^k * Real.exp (v * chamberSpinEnergy G s))
        ((chamberSpinEnergy G s)^(k+1)*Real.exp (u*chamberSpinEnergy G s)) u := by
    have linear : HasDerivAt (fun v : ℝ => v*chamberSpinEnergy G s) (chamberSpinEnergy G s) u := by
      simpa using (hasDerivAt_id u).mul_const (chamberSpinEnergy G s)
    have main := ((Real.hasDerivAt_exp _).comp u linear).const_mul ((chamberSpinEnergy G s)^k)
    convert main using 1 <;> first | rfl | (rw [pow_succ]; ring)
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun s _ => term s)

private def matchedCoupling (h : ℝ) : ℝ := Real.log (1+Real.exp h)/2

omit [Fintype V] in
private theorem agreement_power_eq_exp (G : Graph V E) (h : ℝ) (s : Bits V) :
    (1+Real.exp h)^(agreementEdges G s).card =
      Real.exp ((Fintype.card E : ℝ)*matchedCoupling h + matchedCoupling h*chamberSpinEnergy G s) := by
  calc
    _ = (Real.exp (Real.log (1+Real.exp h)))^(agreementEdges G s).card := by
      rw [Real.exp_log (by positivity)]
    _ = Real.exp (((agreementEdges G s).card : ℝ)*Real.log (1+Real.exp h)) := by rw [Real.exp_nat_mul]
    _ = _ := by
      rw [chamberSpinEnergy_eq_agreement]
      congr 1
      unfold matchedCoupling
      ring

private theorem naturalGraphLogPartition_eq_spin (G : Graph V E) :
    naturalGraphLogPartition G =
      fun h => (Fintype.card E : ℝ)*matchedCoupling h + Real.log (chamberSpinMoment G 0 (matchedCoupling h)) := by
  funext h
  let K := matchedCoupling h
  let H := (Fintype.card E : ℝ)
  have partition :
      naturalGraphPartition G h = Real.exp (H*K) * chamberSpinMoment G 0 K := by
    rw [naturalPartition_eq_agreement,chamberSpinMoment,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [pow_zero,one_mul,← Real.exp_add]
    exact agreement_power_eq_exp G h s
  unfold naturalGraphLogPartition
  rw [partition,Real.log_mul (Real.exp_pos _).ne' (chamberSpinMoment_zero_pos _ _).ne',Real.log_exp]

private theorem hasDerivAt_matchedCoupling (h : ℝ) :
    HasDerivAt matchedCoupling (naturalBondParameter h/2) h := by
  have part := ((Real.hasDerivAt_exp h).const_add 1).log (by positivity : 1+Real.exp h ≠ 0)
  exact part.div_const 2

private theorem hasDerivAt_naturalBondParameter (h : ℝ) :
    HasDerivAt naturalBondParameter (naturalBondParameter h*(1-naturalBondParameter h)) h := by
  have d := (Real.hasDerivAt_exp h).div ((Real.hasDerivAt_exp h).const_add 1)
    (by positivity : 1+Real.exp h ≠ 0)
  unfold naturalBondParameter
  convert d using 1
  field_simp

omit [Fintype V] in
private theorem chamberSpinWeight_matches (G : Graph V E) (h : ℝ) (s : Bits V) :
    highTempSpinWeight G (fun _ => naturalActivity h) s =
      ((1-naturalActivity h)^(Fintype.card E)*Real.exp ((Fintype.card E : ℝ)*matchedCoupling h)) *
        Real.exp (matchedCoupling h*chamberSpinEnergy G s) := by
  let x := naturalActivity h
  have rel : 1+x = (1-x)*(1+Real.exp h) := by
    unfold x naturalActivity
    have den : 0 < 2+Real.exp h := by positivity
    field_simp [den.ne']
    ring
  have fact : highTempSpinWeight G (fun _ => x) s =
      (1-x)^(Fintype.card E) * (1+Real.exp h)^(agreementEdges G s).card := by
    have per (e : E) : 1+x*spinSign (s (G.src e)+s (G.dst e)) =
        (1-x)*(if e ∈ agreementEdges G s then 1+Real.exp h else 1) := by
      by_cases agree : s (G.src e) = s (G.dst e)
      · simpa [agreementEdges,agree,ZModModule.add_self] using rel
      · have off : s (G.src e)+s (G.dst e) ≠ 0 := fun eq =>
          agree (add_left_cancel (eq.trans (ZModModule.add_self _).symm)).symm
        simp [agreementEdges,agree,spinSign,off,sub_eq_add_neg]
    unfold highTempSpinWeight
    simp_rw [per]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Finset.prod_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]
  rw [fact,mul_assoc]
  apply congrArg ((1-x)^Fintype.card E * ·)
  rw [← Real.exp_add]
  exact agreement_power_eq_exp G h s

private theorem chamberSpinMoments_readout (G : Graph V E) (h : ℝ) (k : ℕ) :
    chamberSpinExpectation G (fun _ => naturalActivity h) (fun s => chamberSpinEnergy G s ^ k) =
      chamberSpinMoment G k (matchedCoupling h) / chamberSpinMoment G 0 (matchedCoupling h) := by
  let c := (1-naturalActivity h)^(Fintype.card E)*Real.exp ((Fintype.card E : ℝ)*matchedCoupling h)
  have weight (s : Bits V) := chamberSpinWeight_matches G h s
  have term (s : Bits V) :
      chamberSpinEnergy G s ^ k * highTempSpinWeight G (fun _ => naturalActivity h) s =
        c * (chamberSpinEnergy G s ^ k * Real.exp (matchedCoupling h * chamberSpinEnergy G s)) := by
    rw [weight]
    exact mul_left_comm _ _ _
  unfold chamberSpinExpectation chamberSpinMoment
  simp_rw [term,weight]
  simp only [pow_zero,one_mul,← Finset.mul_sum]
  exact mul_div_mul_left _ _ (mul_pos (pow_pos (sub_pos.mpr (naturalActivity_lt_one h)) _) (Real.exp_pos _)).ne'

theorem naturalOpenEdgeVariance_le_spinVariance (G : Graph V E) (h : ℝ) :
    naturalOpenEdgeVariance G h ≤
      ((Fintype.card E : ℝ) + chamberSpinEnergyVariance G (fun _ => naturalActivity h))/4 := by
  let Z (u : ℝ) := chamberSpinMoment G 0 u
  let m (u : ℝ) := chamberSpinMoment G 1 u / Z u
  let v (u : ℝ) := chamberSpinMoment G 2 u / Z u - (m u)^2
  let K := matchedCoupling h
  let p := naturalBondParameter h
  let H := (Fintype.card E : ℝ)
  have zp (u : ℝ) : 0 < Z u := chamberSpinMoment_zero_pos G u
  have logDiff (u : ℝ) : HasDerivAt (fun u => Real.log (Z u)) (m u) u :=
    (hasDerivAt_chamberSpinMoment G 0 u).log (zp u).ne'
  have mDiff : HasDerivAt m (v K) K := by
    have q := (hasDerivAt_chamberSpinMoment G 1 K).div (hasDerivAt_chamberSpinMoment G 0 K) (zp K).ne'
    convert q using 1
    unfold v m Z
    field_simp [(zp K).ne']
  have meanEq : naturalOpenEdgeMean G =
      fun h => naturalBondParameter h/2 * (H + m (matchedCoupling h)) := by
    funext u
    have one := (hasDerivAt_matchedCoupling u).const_mul H
    have two := (logDiff (matchedCoupling u)).comp u (hasDerivAt_matchedCoupling u)
    have both := one.add two
    change HasDerivAt (fun h => (Fintype.card E : ℝ)*matchedCoupling h +
      Real.log (chamberSpinMoment G 0 (matchedCoupling h))) _ u at both
    rw [← naturalGraphLogPartition_eq_spin G] at both
    have read := (hasDerivAt_naturalGraphLogPartition G u).unique both
    rw [read]
    ring
  have diff := ((hasDerivAt_naturalBondParameter h).div_const 2).mul
    ((mDiff.comp h (hasDerivAt_matchedCoupling h)).const_add H)
  change HasDerivAt (fun h => naturalBondParameter h/2 * (H + m (matchedCoupling h))) _ h at diff
  rw [← meanEq] at diff
  have variance := (hasDerivAt_naturalOpenEdgeMean G h).unique diff
  change naturalOpenEdgeVariance G h = (p*(1-p)/2)*(H+m K) + (p/2)*(v K*(p/2)) at variance
  have meanRange : -H ≤ m K ∧ m K ≤ H := by
    have energy (s : Bits V) : -H ≤ chamberSpinEnergy G s ∧ chamberSpinEnergy G s ≤ H := by
      have count := Finset.card_le_univ (agreementEdges G s)
      have cap : ((agreementEdges G s).card : ℝ) ≤ H := by
        change _ ≤ (Fintype.card E : ℝ)
        exact_mod_cast count
      rw [chamberSpinEnergy_eq_agreement]
      constructor <;> linarith only [cap,Nat.cast_nonneg (α := ℝ) (agreementEdges G s).card]
    have expectBound (sign : ℝ) (bound : ∀ s, sign*chamberSpinEnergy G s ≤ H) : sign*m K ≤ H := by
      dsimp only [m]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (zp K)).mpr
      unfold Z chamberSpinMoment
      simp only [pow_zero,pow_one,one_mul,Finset.mul_sum,← mul_assoc]
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (bound s) (Real.exp_pos _).le
    have lo := expectBound (-1) (fun s => by linarith [(energy s).1])
    refine ⟨by linarith only [lo],?_⟩
    simpa only [one_mul] using expectBound 1 (fun s => by simpa only [one_mul] using (energy s).2)
  have vnonneg : 0 ≤ v K := by
    have numerator : 0 ≤ ∑ s : Bits V, (chamberSpinEnergy G s - m K)^2 * Real.exp (K*chamberSpinEnergy G s) :=
      Finset.sum_nonneg fun s _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have algebra :
        (∑ s : Bits V, (chamberSpinEnergy G s - m K)^2 * Real.exp (K*chamberSpinEnergy G s)) =
          chamberSpinMoment G 2 K - 2*m K*chamberSpinMoment G 1 K + (m K)^2*Z K := by
      unfold Z chamberSpinMoment
      simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,pow_zero,pow_one,one_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [algebra] at numerator
    apply nonneg_of_mul_nonneg_right _ (zp K)
    have read : chamberSpinMoment G 1 K = m K * Z K := by
      unfold m
      rw [div_mul_cancel₀ _ (zp K).ne']
    change 0 ≤ Z K * (chamberSpinMoment G 2 K / Z K - (m K)^2)
    rw [mul_comm (Z K),sub_mul,div_mul_cancel₀ _ (zp K).ne']
    rw [read] at numerator
    nlinarith only [numerator]
  have pnonneg : 0 ≤ p := div_nonneg (Real.exp_pos _).le (by positivity)
  have ple : p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have pquarter : p*(1-p) ≤ 1/4 := by nlinarith only [sq_nonneg (p-1/2)]
  have first : (p*(1-p)/2)*(H+m K) ≤ H/4 := by
    have pos : 0 ≤ H+m K := by linarith only [meanRange.1]
    have bound := mul_le_mul_of_nonneg_right pquarter pos
    linarith only [bound,meanRange.2]
  have second : (p/2)*(v K*(p/2)) ≤ v K/4 := by
    have p2 := pow_le_one₀ pnonneg ple (n := 2)
    nlinarith only [mul_le_mul_of_nonneg_right p2 vnonneg]
  have varRead : chamberSpinEnergyVariance G (fun _ => naturalActivity h) = v K := by
    unfold chamberSpinEnergyVariance v m Z K
    have readOne := chamberSpinMoments_readout G h 1
    simp only [pow_one] at readOne
    rw [chamberSpinMoments_readout G h 2,readOne]
  rw [variance,varRead]
  linarith only [first,second]

theorem naturalOpenEdgeVariance_le_of_squared_rows (G : Graph V E) (h D Q : ℝ)
    (hD : 0 ≤ D) (degree : ∀ s, (chamberIncidentDegree G s : ℝ) ≤ D)
    (rows : ∀ s, ∑ t, sourceCorrelation G (fun _ => naturalActivity h) s t ^ 2 ≤ Q) :
    naturalOpenEdgeVariance G h ≤ (Fintype.card E : ℝ)*(1+D*Q)/4 := by
  have spin := chamberSpinEnergyVariance_le_of_squared_rows G (fun _ => naturalActivity h)
    (fun _ => (naturalActivity_pos h).le) D Q degree rows hD
  have fk := naturalOpenEdgeVariance_le_spinVariance G h
  linarith only [spin,fk]

end
end PaperA.Ising
-/
-- P1 END PaperA.RelayChamberOpenVariance

-- P1 SOURCE PaperA.RelayChamberOpenVarianceWindowScale block
/-
module

public import PaperA.RelayChamberOpenVarianceBox

/-! Read the optimized four-dimensional gap on the paper's colder
penalty window, with the critical mass and squared-row inputs explicit. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.Ising.StaticWinding PaperA.Relay PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber

theorem couplingDifference_le_penaltyDifference {K Kc : ℝ} (hK : 0 < K) (cold : K ≤ Kc) :
    Kc-K ≤ (nativeXiPaperPenalty K-nativeXiPaperPenalty Kc)/(1-Real.tanh Kc) := by
  let x := Real.tanh K
  let y := Real.tanh Kc
  let δ := nativeXiPaperPenalty K-nativeXiPaperPenalty Kc
  have xPos : 0 < x := native_xi_positive_tanh hK
  have yPos : 0 < y := native_xi_positive_tanh (hK.trans_le cold)
  have xLt : x < 1 := Real.tanh_lt_one _
  have yLt : y < 1 := Real.tanh_lt_one _
  have xLe : x ≤ y := by
    simpa only [nativeXiPaperPenalty_activity (hK.trans_le cold)] using native_xi_paper_activity_lower hK cold
  have δNonneg : 0 ≤ δ := by
    have order := Real.log_le_log xPos xLe
    change 0 ≤ -Real.log x - -Real.log y
    linarith only [order]
  have logEq : Real.log (x/y) = -δ := by
    rw [Real.log_div xPos.ne' yPos.ne']
    change Real.log x - Real.log y = -(-Real.log x - -Real.log y)
    ring
  have δLow : (y-x)/y ≤ δ := by
    have h := Real.log_le_sub_one_of_pos (div_pos xPos yPos)
    rw [logEq] at h
    rw [sub_div,div_self yPos.ne']
    linarith only [h]
  have diff : y-x ≤ δ := by
    calc
      _ = ((y-x)/y)*y := (div_mul_cancel₀ _ yPos.ne').symm
      _ ≤ δ*y := mul_le_mul_of_nonneg_right δLow yPos.le
      _ ≤ _ := mul_le_of_le_one_right δNonneg yLt.le
  have logComp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      Real.log b - Real.log a ≤ (b-a)/a := by
    rw [← Real.log_div hb.ne' ha.ne',sub_div,div_self ha.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb ha)
  have plus : Real.log (1+y) - Real.log (1+x) ≤ (y-x)/(1-y) := by
    have h := logComp (show 0 < 1+x by linarith) (show 0 < 1+y by linarith)
    rw [show 1+y-(1+x)=y-x by ring] at h
    exact h.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr xLe) (by linarith) (by linarith))
  have minus : Real.log (1-x) - Real.log (1-y) ≤ (y-x)/(1-y) := by
    have h := logComp (show 0 < 1-y by linarith) (show 0 < 1-x by linarith)
    rwa [show 1-x-(1-y)=y-x by ring] at h
  have Kread : Real.artanh x = K := Real.artanh_tanh K
  have Kcread : Real.artanh y = Kc := Real.artanh_tanh Kc
  have xIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith,xLt.le⟩
  have yIcc : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith,yLt.le⟩
  have bound : Kc-K ≤ (y-x)/(1-y) := by
    rw [← Kread,← Kcread,Real.artanh_eq_half_log xIcc,Real.artanh_eq_half_log yIcc,
      Real.log_div (by linarith : 1+y ≠ 0) (by linarith : 1-y ≠ 0),
      Real.log_div (by linarith : 1+x ≠ 0) (by linarith : 1-x ≠ 0)]
    linarith only [plus,minus]
  exact bound.trans (div_le_div_of_nonneg_right diff (sub_nonneg.mpr yLt.le))

variable {L : ℕ} [NeZero L]

theorem nativePinched_signed_gap_cold_penalty_at_critical_radius
    (hL : 5 ≤ L) (logLarge : 1 ≤ Real.log (L : ℝ)) (room : 10*criticalChamberRadius L+2<L)
    {K₀ K Kc A c W g : ℝ} (h₀ : 0 < K₀) (low : K₀ ≤ K) (high : K ≤ Kc) (hA : 0 ≤ A)
    (window : (nativeXiPaperPenalty K-nativeXiPaperPenalty Kc)*((L : ℝ)*Real.log L) ≤ c)
    (massZero : nativeAxialMass (naturalActivity_pos (isingNaturalParameter Kc))
      (naturalActivity_lt_one (isingNaturalParameter Kc)).le = 0)
    (rows : let R := criticalChamberRadius L
      ∀ t ∈ Set.Icc (isingNaturalParameter K) (2*isingNaturalParameter Kc-isingNaturalParameter K),
        ∀ s : BoxVertex R, ∑ z : BoxVertex R, cubeCorrelation (naturalActivity t) R s z ^ 2 ≤ A*Real.log ((R : ℝ)+1))
    (hW : nativeXiPaperPenalty K ≤ W) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => nativeXiPaperPenalty K)
      (fun _ => nativeXiPaperPenalty K) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let w := nativeXiPaperPenalty K
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    let C₀ := 20850+639*W+6*(162+648*A)*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh Kc)))^2
    (g*Real.exp (-((6*C₀)*Real.sqrt ((L : ℝ)*Real.log L)))) *
      (∑ s, sys.π s * (f s)^2) ≤ sys.energy f := by
  intro w sys C₀
  let R := criticalChamberRadius L
  let A₀ := (L : ℝ)*Real.log L
  let δ := nativeXiPaperPenalty K-nativeXiPaperPenalty Kc
  let den := 1-Real.tanh Kc
  have denPos : 0 < den := sub_pos.mpr (Real.tanh_lt_one _)
  have A₀Nonneg : 0 ≤ A₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  obtain ⟨hR,upper,_⟩ := criticalChamberRadius_cost (by omega : 4 ≤ L) logLarge
  have rk : (R : ℝ)^2 ≤ A₀ :=
    (pow_le_pow_left₀ (Nat.cast_nonneg R) upper 2).trans_eq (Real.sq_sqrt A₀Nonneg)
  have band : (Kc-K)*(R : ℝ)^2 ≤ c/den := by
    calc
      _ ≤ (Kc-K)*A₀ := mul_le_mul_of_nonneg_left rk (sub_nonneg.mpr high)
      _ ≤ (δ/den)*A₀ := mul_le_mul_of_nonneg_right (couplingDifference_le_penaltyDifference (h₀.trans_le low) high) A₀Nonneg
      _ = (δ*A₀)/den := by ring
      _ ≤ _ := div_le_div_of_nonneg_right window denPos.le
  have wpos : 0 < w := nativeXiPaperPenalty_pos (h₀.trans_le low)
  have Wpos : 0 ≤ W := wpos.le.trans hW
  exact criticalChamberRadius_form_compare hL logLarge (by unfold C₀; positivity) hg.le
    (Finset.sum_nonneg fun s _ => mul_nonneg (sys.mass_pos s).le (sq_nonneg _))
    (nativePinched_signed_gap_critical_physical_of_rows hL hR room h₀ low high hA band massZero rows hW hg
      base χ nonzero rates floor f)
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberOpenVarianceWindowScale

-- P1 SOURCE PaperA.RelayChamberPairCosts block
/-
module

public import PaperA.RelayChamberPhysicalBoxes
public import PaperA.RelayDensity

/-! The two-copy shift in the chamber variance proof is invertible
because the selected word depends only on the two-copy XOR.
The physical prefix bound makes its Boltzmann cost exponential in
the chamber width. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Relay.Scan PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def chamberLocalPrefixMask (B : Axis → Arc L) (slot : ℕ) (E : Finset (Bond L)) : Finset (Bond L) :=
  if closed : even (graph L) (edgeBits E) then
    faceWordMask ((chamberLocalNativeWord B E closed).take slot)
  else ∅

theorem chamberLocalPrefixMask_even (hL : 5 ≤ L) (B : Axis → Arc L) (slot : ℕ) (E : Finset (Bond L)) :
    even (graph L) (edgeBits (chamberLocalPrefixMask B slot E)) := by
  by_cases closed : even (graph L) (edgeBits E)
  · rw [chamberLocalPrefixMask,dite_eq_left closed]
    exact ((physical_iff hL _).mp (faceWordMask_physical _)).1
  · rw [chamberLocalPrefixMask,dite_eq_right closed]
    have zero : edgeBits (∅ : Finset (Bond L)) = 0 := by funext e; simp [edgeBits]
    rw [zero,even,map_zero]

theorem chamberPair_same_boundary_even_xor [DecidableEq (Bond L)] (X Y : Finset (Bond L))
    (same : (incident (graph L)).mulVecLin (edgeBits X) = (incident (graph L)).mulVecLin (edgeBits Y)) :
    even (graph L) (edgeBits (X ∆ Y)) := by
  rw [even,edgeBits_xor,map_add,same,ZModModule.add_self]

theorem chamberPairLocalSlot_involutive (B : Axis → Arc L) (slot : ℕ) :
    Function.Involutive (toggle (chamberLocalPrefixMask B slot)) :=
  toggle_involutive _

theorem chamberLocalPrefixMask_preserves_boundary (hL : 5 ≤ L) (B : Axis → Arc L) (slot : ℕ) (E X : Finset (Bond L)) :
    (incident (graph L)).mulVecLin (edgeBits (X ∆ chamberLocalPrefixMask B slot E)) =
      (incident (graph L)).mulVecLin (edgeBits X) := by
  rw [edgeBits_xor,map_add,show (incident (graph L)).mulVecLin
    (edgeBits (chamberLocalPrefixMask B slot E)) = 0 from chamberLocalPrefixMask_even hL B slot E,add_zero]

theorem chamberPairLocalSlot_weight_lower (hL : 5 ≤ L) (B : Axis → Arc L)
    (room : ∀ i, (B i).width+1 < L) (R : ℕ) (width : ∀ i, (B i).width ≤ R) {w : ℝ} (hw : 0 ≤ w)
    (X Y : Finset (Bond L))
    (same : (incident (graph L)).mulVecLin (edgeBits X) = (incident (graph L)).mulVecLin (edgeBits Y))
    (localBond : ∀ e ∈ X ∆ Y, Inside (graph L) {v | ∀ i, (B i).contains (v i)} e) (slot : ℕ) :
    Real.exp (-48*w*(R : ℝ))*pairWeight w (X,Y) ≤
      pairWeight w (toggle (chamberLocalPrefixMask B slot) (X,Y)) := by
  letI : DecidableEq (Bond L) := Classical.decEq _
  let E := X ∆ Y
  let D := chamberLocalPrefixMask B slot E
  have closed := chamberPair_same_boundary_even_xor X Y same
  have localE (e : Bond L) (he : e ∈ E) : Inside (graph L) {v | ∀ i, (B i).contains (v i)} e :=
    localBond e (by simpa only [E,Finset.mem_symmDiff] using he)
  have bd : (D \ E).card ≤ 24*R := by
    change (chamberLocalPrefixMask B slot E \ E).card ≤ _
    rw [chamberLocalPrefixMask,dite_eq_left closed]
    exact chamberLocalNativeWord_prefix_outside hL B E closed room localE R width slot
  have cap : ((D \ E).card : ℝ) ≤ 24*(R : ℝ) := by exact_mod_cast bd
  have exp : Real.exp (-48*w*(R : ℝ)) ≤ Real.exp (-2*w*((D \ E).card : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left cap hw
    nlinarith only [h]
  change Real.exp (-48*w*(R : ℝ))*pairWeight w (X,Y) ≤ pairWeight w (X ∆ D,Y ∆ D)
  exact (mul_le_mul_of_nonneg_right exp (by unfold pairWeight; positivity)).trans
    (pair_weight_lower hw X Y D E (by intro e he; exact he))

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPairCosts

-- P1 SOURCE PaperA.RelayChamberPeriodicReference block
/-
module

public import PaperA.RelayChamberAnchoredPrefixes
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The reference chain at an integer level consists of complete
periods, complete blocks of the current period and a prefix of one
block. These three identities leave only the selected nearby blocks. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding

variable {E : Type*} {M : ℕ}

def chamberReferenceBefore (block : Fin M → Bits E) (j : Fin M) : Bits E :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < j.val), block i

theorem chamberReferenceBefore_succ (block : Fin M → Bits E) (j k : Fin M) (next : k.val=j.val+1) :
    chamberReferenceBefore block k = chamberReferenceBefore block j+block j := by
  have sets : (Finset.univ.filter fun i : Fin M => i.val < k.val) =
      insert j (Finset.univ.filter fun i : Fin M => i.val < j.val) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,next]
    constructor
    · intro hi
      by_cases eq : i.val=j.val
      · exact .inl (Fin.ext eq)
      · exact .inr (by omega)
    · rintro (rfl | lt) <;> omega
  rw [chamberReferenceBefore,chamberReferenceBefore,sets,Finset.sum_insert (by simp),add_comm]

theorem chamberReferenceBefore_first (block : Fin M → Bits E) (j : Fin M) (first : j.val=0) :
    chamberReferenceBefore block j = 0 := by
  simp [chamberReferenceBefore,first]

theorem chamberReferenceBefore_last (block : Fin M → Bits E) (j : Fin M) (last : j.val+1=M) :
    (∑ i, block i) = chamberReferenceBefore block j+block j := by
  have eq : Finset.univ.erase j = Finset.univ.filter (fun i : Fin M => i.val<j.val) := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_univ,Finset.mem_filter,and_true,true_and]
    constructor
    · intro ne
      have ne' : i.val ≠ j.val := fun h => ne (Fin.ext h)
      have cap := i.isLt
      omega
    · intro lt eq
      subst i
      omega
  rw [chamberReferenceBefore,← eq,Finset.sum_erase_add _ _ (Finset.mem_univ j)]

def chamberPeriodicReference (block : Fin M → Bits E) (period : ℤ) (j : Fin M) (firstPart : Bits E) : Bits E :=
  (period : Bit) • (∑ i, block i) + chamberReferenceBefore block j + firstPart

theorem chamberPeriodicReference_same_block (block : Fin M → Bits E) (period : ℤ) (j : Fin M) (P Q : Bits E) :
    chamberPeriodicReference block period j P + chamberPeriodicReference block period j Q = P+Q := by
  unfold chamberPeriodicReference
  rw [show ∀ x : Bits E, x+P+(x+Q) = (x+x)+(P+Q) from fun x => by abel,
    ZModModule.add_self,zero_add]

theorem chamberPeriodicReference_next_block (block : Fin M → Bits E) (period : ℤ) (j k : Fin M)
    (next : k.val=j.val+1) (P Q : Bits E) :
    chamberPeriodicReference block period j P + chamberPeriodicReference block period k Q = block j+P+Q := by
  unfold chamberPeriodicReference
  rw [chamberReferenceBefore_succ block j k next]
  let Z := (period : Bit) • (∑ i, block i) + chamberReferenceBefore block j
  calc
    _ = (Z+Z)+(block j+P+Q) := by dsimp only [Z]; abel
    _ = _ := by rw [ZModModule.add_self,zero_add]

theorem chamberPeriodicReference_wrap (block : Fin M → Bits E) (period : ℤ) (j k : Fin M)
    (last : j.val+1=M) (first : k.val=0) (P Q : Bits E) :
    chamberPeriodicReference block period j P + chamberPeriodicReference block (period+1) k Q = block j+P+Q := by
  unfold chamberPeriodicReference
  rw [chamberReferenceBefore_first block k first,add_zero,Int.cast_add,Int.cast_one,add_smul,one_smul]
  let Z := (period : Bit) • (∑ i, block i) + chamberReferenceBefore block j
  calc
    _ = Z+P+(Z+block j+Q) := by
      dsimp only [Z]
      let T := (period : Bit) • (∑ i, block i)
      change (T + chamberReferenceBefore block j + P) + (T + (∑ i, block i) + Q) = _
      calc
        _ = (T+chamberReferenceBefore block j+P)+(T+(chamberReferenceBefore block j+block j)+Q) :=
          congrArg (fun t => (T+chamberReferenceBefore block j+P)+(T+t+Q)) (chamberReferenceBefore_last block j last)
        _ = _ := by abel
    _ = (Z+Z)+(block j+P+Q) := by abel
    _ = _ := by rw [ZModModule.add_self,zero_add]

theorem chamberPeriodicReference_zero_off (block : Fin M → Bits E) (period : ℤ) (j : Fin M)
    (P : Bits E) (e : E) (hblock : ∀ i, block i e=0) (hP : P e=0) :
    chamberPeriodicReference block period j P e = 0 := by
  simp [chamberPeriodicReference,chamberReferenceBefore,Finset.sum_apply,hblock,hP]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPeriodicReference

-- P1 SOURCE PaperA.RelayChamberPhysicalFiber block
/-
module

public import PaperA.RelayChamberGlobalSlot
public import PaperA.RelayFluxTranslation

/-! Fixing the exterior syndrome and the two axial tags gives an
affine product of physical increments supported on the two tubes. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.StaticWinding PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

structure ChamberTubeRegion (L : ℕ) [NeZero L] (d : Axis) where
  box : Axis → Arc L
  room : ∀ i ≠ d, (box i).width+1<L
  edges : Finset (Bond L)
  inside : edges ⊆ chamberPairCylinderBonds d box

def chamberSyndromeMask (A : Finset (Bond L)) (s : Bits (Bond L)) : Bits (Bond L) :=
  fun e => if e ∈ A then s e else 0

theorem chamberSyndromeMask_supported (A : Finset (Bond L)) (s : Bits (Bond L)) :
    chamberSyndromeMask A s ∈ openSpace A :=
  fun e absent => by simp [chamberSyndromeMask,absent]

theorem chamberSyndromeMask_sub (A : Finset (Bond L)) (s t : Bits (Bond L)) :
    chamberSyndromeMask A (s-t) = chamberSyndromeMask A s-chamberSyndromeMask A t := by
  funext e
  by_cases mem : e ∈ A <;> simp [chamberSyndromeMask,mem]

theorem chamberSyndromeMask_split {A C : Finset (Bond L)} (apart : Disjoint A C) {s : Bits (Bond L)}
    (supported : s ∈ openSpace (A ∪ C)) :
    chamberSyndromeMask A s+chamberSyndromeMask C s=s := by
  funext e
  by_cases left : e ∈ A
  · have right : e ∉ C := Finset.disjoint_left.mp apart left
    simp [chamberSyndromeMask,left,right]
  · by_cases right : e ∈ C
    · simp [chamberSyndromeMask,left,right]
    · have off : e ∉ A ∪ C := by simp [left,right]
      simp [chamberSyndromeMask,left,right,supported e off]

theorem ChamberTubeRegion.boundary_zero_off {d : Axis} (T : ChamberTubeRegion L d)
    {q : Bits (Bond L)} (supported : q ∈ openSpace T.edges)
    {v : Vertex L} (outside : v ∉ chamberPairCylinder d T.box) :
    (incident (graph L)).mulVecLin q v=0 := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro e _
  by_cases inside : e ∈ T.edges
  · have ends := chamberPairCylinder_bond_endpoints d T.box e (T.inside inside)
    have x : v ≠ (graph L).src e := fun eq => outside (eq.symm ▸ ends.1)
    have y : v ≠ (graph L).dst e := fun eq => outside (eq.symm ▸ ends.2)
    simp [incident,x,y]
  · simp [supported e inside]

theorem ChamberTubeRegion.winding_transverse (hL : 5 ≤ L) {d : Axis} (T : ChamberTubeRegion L d)
    {q : Bits (Bond L)} (supported : q ∈ openSpace T.edges)
    (evenQ : even (graph L) q) (i : Axis) (transverse : i≠d) :
    h q i=0 := by
  let A := edgeSupport q
  have bits : edgeBits A=q := edgeBits_edgeSupport q
  have close : (incident (graph L)).mulVecLin (edgeBits A)=0 := bits.symm ▸ evenQ
  let arc := T.box i
  let cut : Fin L := arc.start + (arc.width+1 : ℕ)
  have room : arc.width+1<L := T.room i transverse
  have cutOutside : ¬arc.contains cut := by
    change ¬(arc.start + ((arc.width+1 : ℕ) : Fin L)-arc.start).val≤arc.width
    rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt room]
    omega
  rw [← bits,winding_eq_layerFlux hL,layerFlux_constant hL i A close _ cut]
  apply Finset.sum_eq_zero
  intro e he
  have mem : e ∈ T.edges := by
    by_contra absent
    exact (mem_edgeSupport.mp he) (supported e absent)
  have localBond := (chamberPairCylinderBonds_iff d T.box e).mp (T.inside mem)
  have anchor := (physical_anchor_endpoints hL e localBond).1 i transverse
  have misses : ¬crossesLayer i cut e := by
    intro hit
    exact cutOutside (hit.2 ▸ anchor)
  simp [misses]

theorem ChamberTubeRegion.physical_of_tag_zero (hL : 5 ≤ L) {d : Axis} (T : ChamberTubeRegion L d)
    {q : Bits (Bond L)} (supported : q ∈ openSpace T.edges)
    (evenQ : even (graph L) q) (tagZero : h q d=0) :
    physical q := by
  refine (physical_iff hL q).mpr ⟨evenQ,?_⟩
  funext i
  by_cases axis : i=d
  · subst i
    exact tagZero
  · exact T.winding_transverse hL supported evenQ i axis

theorem ChamberTubeRegion.disjoint_edges {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box)) :
    Disjoint T.edges U.edges := by
  apply Finset.disjoint_left.mpr
  intro e l r
  exact Set.disjoint_left.mp apart
    (chamberPairCylinder_bond_endpoints _ _ _ (T.inside l)).1
    (chamberPairCylinder_bond_endpoints _ _ _ (U.inside r)).1

theorem chamberTube_even_left {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box))
    {p q : Bits (Bond L)} (left : p ∈ openSpace T.edges) (right : q ∈ openSpace U.edges)
    (closed : even (graph L) (p+q)) : even (graph L) p := by
  funext v
  by_cases inLeft : v ∈ chamberPairCylinder d T.box
  · have off : v ∉ chamberPairCylinder d U.box := fun yes => Set.disjoint_left.mp apart inLeft yes
    have zero := congrFun closed v
    rw [map_add,Pi.add_apply,U.boundary_zero_off right off,add_zero] at zero
    exact zero
  · exact T.boundary_zero_off left inLeft

def chamberTubeTag (d : Axis) (A : Finset (Bond L)) (s : PhysicalSector L) : Bit :=
  h (chamberSyndromeMask A s.val) d

def chamberTubeFiberMatch (d : Axis) (A C : Finset (Bond L)) (base s : PhysicalSector L) : Prop :=
  (∀ e ∉ A ∪ C, s.val e=base.val e) ∧
    chamberTubeTag d A s=chamberTubeTag d A base ∧ chamberTubeTag d C s=chamberTubeTag d C base

abbrev ChamberTubeFiber (d : Axis) (A C : Finset (Bond L)) (base : PhysicalSector L) :=
  {s : PhysicalSector L // chamberTubeFiberMatch d A C base s}

abbrev ChamberTubeIncrement (A : Finset (Bond L)) :=
  {q : PhysicalSector L // q.val ∈ openSpace A}

theorem chamberTubeFiberMatch_iff_masks (d : Axis) (A C : Finset (Bond L)) (base s : PhysicalSector L) :
    chamberTubeFiberMatch d A C base s ↔
      s.val-base.val ∈ openSpace (A ∪ C) ∧ h (chamberSyndromeMask A (s.val-base.val)) d=0 ∧
        h (chamberSyndromeMask C (s.val-base.val)) d=0 := by
  unfold chamberTubeFiberMatch chamberTubeTag
  rw [chamberSyndromeMask_sub,chamberSyndromeMask_sub,map_sub,map_sub,Pi.sub_apply,Pi.sub_apply,
    sub_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨eq,p,q⟩
    exact ⟨fun e off => sub_eq_zero.mpr (eq e off),p,q⟩
  · rintro ⟨eq,p,q⟩
    exact ⟨fun e off => sub_eq_zero.mp (eq e off),p,q⟩

theorem chamberTubeFiber_split_bits (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box))
    (base : PhysicalSector L) (s : ChamberTubeFiber d T.edges U.edges base) :
    let p := chamberSyndromeMask T.edges (s.val.val-base.val)
    let q := chamberSyndromeMask U.edges (s.val.val-base.val)
    physical p ∧ physical q ∧ base.val+p+q=s.val.val := by
  intro p q
  obtain ⟨support,tagLeft,tagRight⟩ := (chamberTubeFiberMatch_iff_masks _ _ _ _ _).mp s.property
  have supportedP : p ∈ openSpace T.edges := chamberSyndromeMask_supported _ _
  have supportedQ : q ∈ openSpace U.edges := chamberSyndromeMask_supported _ _
  have split : p+q=s.val.val-base.val := chamberSyndromeMask_split (ChamberTubeRegion.disjoint_edges apart) support
  have es := ((physical_iff hL _).mp s.val.property).1
  have eb := ((physical_iff hL _).mp base.property).1
  have both : even (graph L) (p+q) := by
    unfold even at *
    rw [split,map_sub,es,eb,sub_self]
  refine ⟨T.physical_of_tag_zero hL supportedP (chamberTube_even_left apart supportedP supportedQ both) tagLeft,
    U.physical_of_tag_zero hL supportedQ
      (chamberTube_even_left apart.symm supportedQ supportedP (by rwa [add_comm])) tagRight,?_⟩
  rw [add_assoc,split,add_comm base.val,sub_add_cancel]

theorem chamberSyndromeMask_add_disjoint {A C : Finset (Bond L)} (apart : Disjoint A C)
    {p q : Bits (Bond L)} (ps : p ∈ openSpace A) (qs : q ∈ openSpace C) :
    chamberSyndromeMask A (p+q)=p := by
  funext e
  by_cases on : e ∈ A
  · simp [chamberSyndromeMask,on,qs e (Finset.disjoint_left.mp apart on)]
  · simp [chamberSyndromeMask,on,ps e on]

def chamberTubeAssemble (hL : 5 ≤ L) {A C : Finset (Bond L)} (base : PhysicalSector L)
    (p : ChamberTubeIncrement A) (q : ChamberTubeIncrement C) : PhysicalSector L :=
  ⟨base.val+p.val.val+q.val.val,chamberPhysical_add hL (chamberPhysical_add hL base.property p.val.property)
    q.val.property⟩

theorem chamberTubeAssemble_delta (hL : 5 ≤ L) {A C : Finset (Bond L)} (base : PhysicalSector L)
    (p : ChamberTubeIncrement A) (q : ChamberTubeIncrement C) :
    (chamberTubeAssemble hL base p q).val-base.val=p.val.val+q.val.val := by
  change base.val+p.val.val+q.val.val-base.val = _
  abel

theorem chamberTubeAssemble_matches (hL : 5 ≤ L) {d : Axis} {A C : Finset (Bond L)} (apart : Disjoint A C)
    (base : PhysicalSector L) (p : ChamberTubeIncrement A) (q : ChamberTubeIncrement C) :
    chamberTubeFiberMatch d A C base (chamberTubeAssemble hL base p q) := by
  apply (chamberTubeFiberMatch_iff_masks _ _ _ _ _).mpr
  rw [chamberTubeAssemble_delta]
  refine ⟨?_,?_,?_⟩
  · intro e off
    have pe := p.property e (fun he => off (Finset.mem_union_left C he))
    have qe := q.property e (fun he => off (Finset.mem_union_right A he))
    simp [pe,qe]
  · rw [chamberSyndromeMask_add_disjoint apart p.property q.property,((physical_iff hL _).mp p.val.property).2]
    rfl
  · rw [add_comm, chamberSyndromeMask_add_disjoint apart.symm q.property p.property,
      ((physical_iff hL _).mp q.val.property).2]
    rfl

def chamberTubeFiberEquiv (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box)) (base : PhysicalSector L) :
    ChamberTubeFiber d T.edges U.edges base ≃ ChamberTubeIncrement T.edges × ChamberTubeIncrement U.edges where
  toFun s :=
    let split := chamberTubeFiber_split_bits hL apart base s
    (⟨⟨_,split.1⟩,chamberSyndromeMask_supported _ _⟩,⟨⟨_,split.2.1⟩,chamberSyndromeMask_supported _ _⟩)
  invFun p := ⟨chamberTubeAssemble hL base p.1 p.2,
    chamberTubeAssemble_matches hL (ChamberTubeRegion.disjoint_edges apart) base p.1 p.2⟩
  left_inv s := Subtype.ext (Subtype.ext (chamberTubeFiber_split_bits hL apart base s).2.2)
  right_inv p := by
    have disj := ChamberTubeRegion.disjoint_edges apart
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      change chamberSyndromeMask T.edges ((chamberTubeAssemble hL base p.1 p.2).val-base.val)=_
      rw [chamberTubeAssemble_delta,chamberSyndromeMask_add_disjoint disj p.1.property p.2.property]
    · apply Subtype.ext
      apply Subtype.ext
      change chamberSyndromeMask U.edges ((chamberTubeAssemble hL base p.1 p.2).val-base.val)=_
      rw [chamberTubeAssemble_delta,add_comm,chamberSyndromeMask_add_disjoint disj.symm p.2.property p.1.property]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPhysicalFiber

-- P1 SOURCE PaperA.RelayChamberPinchedDraw block
/-
module

public import PaperA.RelayChamberGlobalDraw
public import PaperA.RelayChamberSourceChartLaw
public import PaperA.RelayChamberPinchedChartWinding

/-! The averaged draw on the actual two pinched tubes uses the
port-and-edge witnesses and has input density at most (2/pStar)^2. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding PaperA.Relay.Current PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {hL : 5 ≤ L} {d station : Axis}

structure ChamberPinchedPair (L R : ℕ) [NeZero L] (d station : Axis) where
  room : 10*R+2<L
  gap : ℕ
  separated : 2*R<gap
  neighboring : gap≤8*R+1
  transverse : station≠d
  left : BoxVertex R
  right : BoxVertex R
  left_axial : (left d).val=0
  right_axial : (right d).val=2*R
  ports_agree : ∀ i, i≠d → left i=right i

variable (P : ChamberPinchedPair L R d station)

include P in
theorem ChamberPinchedPair.shortRoom : 2*R+1<L := by have r := P.room; omega

include P in
theorem ChamberPinchedPair.count : 0 < pinchedChamberCount L R := by
  unfold pinchedChamberCount
  exact Nat.div_pos P.shortRoom.le (by omega)

def ChamberPinchedPair.offset : Vertex L := Pi.single station (P.gap : Fin L)

def ChamberPinchedPair.pairBox : Axis → Arc L :=
  chamberPinchedPairBox (R := R) d station P.gap (by have a := P.room; have b := P.neighboring; omega)

def ChamberPinchedPair.region (hL : 5 ≤ L) (o : Vertex L) : ChamberTubeRegion L d :=
  chamberPinchedStationRegion hL d P.shortRoom P.left P.right P.left_axial P.right_axial P.ports_agree o

def ChamberPinchedPair.chart (hL : 5 ≤ L) (o : Vertex L) :
    ChamberSourceChart (P.region hL o).edges (pinchedGraph (L := L) d P.left P.right) :=
  chamberPinchedChart hL d P.shortRoom P.left P.right P.left_axial P.right_axial P.ports_agree o

theorem ChamberPinchedPair.disjoint (hL : 5 ≤ L) :
    Disjoint (chamberPairCylinder d (P.region hL 0).box)
      (chamberPairCylinder d (P.region hL P.offset).box) :=
  chamberPinchedStationBox_disjoint d station P.transverse P.shortRoom P.gap P.separated
    (by have a := P.room; have b := P.neighboring; omega)

def ChamberPinchedPair.witness (ω : PinchedSupport (L := L) (R := R) d) : Prop :=
  pinchedWitness d P.left P.right P.count ω

theorem ChamberPinchedPair.witness_mono {ω η : PinchedSupport (L := L) (R := R) d} (sub : ω⊆η) :
    P.witness ω → P.witness η :=
  chamberWitnessEvent_mono (pinchedGraph d P.left P.right) _ _ _ _ _ sub

def ChamberPinchedPair.regionWitness (hL : 5 ≤ L) (o : Vertex L)
    (η : Finset ↥(P.region hL o).edges) : Prop :=
  P.witness (η.map (P.chart hL o).edge.symm.toEmbedding)

def ChamberPinchedPair.activeSupports (hL : 5 ≤ L) : Finset (Finset (Bond L)) :=
  Finset.univ.filter fun ω =>
    P.regionWitness hL 0 (chamberBlockRestrict (P.region hL 0).edges ω) ∧
      P.regionWitness hL P.offset (chamberBlockRestrict (P.region hL P.offset).edges ω)

def ChamberPinchedPair.bridge (hL : 5 ≤ L) (ω : Finset (Bond L)) (mem : ω ∈ P.activeSupports hL) :
    ChamberOccupiedBridge hL d P.pairBox R ω := by
  have events := (Finset.mem_filter.mp mem).2
  let C₀ := P.chart hL 0
  let C₁ := P.chart hL P.offset
  let A := (chamberBlockRestrict (P.region hL 0).edges ω).map C₀.edge.symm.toEmbedding
  let A' := (chamberBlockRestrict (P.region hL P.offset).edges ω).map C₁.edge.symm.toEmbedding
  have left : A.map (pinchedNativeBond hL d P.shortRoom P.left P.right P.right_axial)⊆ω := by
    have openNative := C₀.occupied_pullback_sub ω
    change A.map (chamberPinchedChartEdge hL d P.shortRoom P.left P.right P.right_axial (0 : Vertex L))⊆ω
      at openNative
    rwa [chamberPinchedChartEdge_zero] at openNative
  have right : translated hL P.offset (A'.map (pinchedNativeBond hL d P.shortRoom P.left P.right P.right_axial))⊆ω := by
    have openNative := C₁.occupied_pullback_sub ω
    change A'.map (chamberPinchedChartEdge hL d P.shortRoom P.left P.right P.right_axial P.offset)⊆ω at openNative
    simpa only [translated,Finset.map_map,chamberPinchedChartEdge] using openNative
  exact chamberPinchedAdjacentBridge hL d station P.room P.gap P.neighboring
    P.left_axial P.right_axial P.ports_agree events.1 events.2 ω left right

def ChamberPinchedPair.draw (hL : 5 ≤ L) (x : ℝ) (s : PhysicalSector L) (ω : Finset (Bond L)) : ℝ :=
  chamberGlobalTwoTubeDraw hL (P.disjoint hL) x (P.regionWitness hL 0) (P.regionWitness hL P.offset) s ω

theorem ChamberPinchedPair.localWitness_ge (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (o : Vertex L) (base : PhysicalSector L) :
    pStar/2 ≤ chamberWitnessProbability (chamberTubeRow (Real.exp (-w)) base (A := (P.region hL o).edges))
      (fun z => P.regionWitness hL o z.2) := by
  apply (P.chart hL o).witnessProbability_ge hL hw base P.witness
    (fun _ _ sub => P.witness_mono sub) _ positive free
  intro ω witness
  obtain ⟨q,openQ,windQ⟩ := pinchedWitness_supplies_odd_cycle witness
  refine ⟨q,openQ,?_⟩
  exact (chamberPinchedChart_wind hL d P.shortRoom P.left_axial P.right_axial P.ports_agree P.count o q).trans windQ

theorem ChamberPinchedPair.draw_density (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (s : PhysicalSector L) (ω : Finset (Bond L)) :
    P.draw hL (Real.exp (-w)) s ω ≤ (2/pStar)^2 * chamberPhysicalJoint (Real.exp (-w)) s ω := by
  apply chamberGlobalTwoTubeDraw_density hL (P.disjoint hL) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) _ _ (div_pos (by norm_num) positive) _ _ s ω
  · intro k
    rw [inv_div]
    exact P.localWitness_ge hL hw positive free 0 (chamberTubeKeyBase k)
  · intro k
    rw [inv_div]
    exact P.localWitness_ge hL hw positive free P.offset (chamberTubeKeyBase k)

theorem ChamberPinchedPair.draw_sum (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness) :
    (∑ p : PhysicalSector L × Finset (Bond L), P.draw hL (Real.exp (-w)) p.1 p.2)=1 := by
  apply chamberGlobalTwoTubeDraw_sum hL (P.disjoint hL) (Real.exp_pos _)
  · intro k
    exact (by positivity : 0 < pStar/2).trans_le (P.localWitness_ge hL hw positive free 0 (chamberTubeKeyBase k))
  · intro k
    exact (by positivity : 0 < pStar/2).trans_le (P.localWitness_ge hL hw positive free P.offset (chamberTubeKeyBase k))

theorem ChamberPinchedPair.draw_reweight (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (s : PhysicalSector L) (ω : Finset (Bond L)) :
    let b := chamberTubeKeyBase (chamberRealizedTubeKey d (P.region hL 0).edges (P.region hL P.offset).edges s)
    let probability (o : Vertex L) := chamberWitnessProbability
      (chamberTubeRow (Real.exp (-w)) b (A := (P.region hL o).edges)) (fun z => P.regionWitness hL o z.2)
    P.draw hL (Real.exp (-w)) s ω = chamberPhysicalJoint_twoWitness (Real.exp (-w)) s ω
      (P.regionWitness hL 0 (chamberBlockRestrict (P.region hL 0).edges ω))
      (P.regionWitness hL P.offset (chamberBlockRestrict (P.region hL P.offset).edges ω))
      (probability 0) (probability P.offset) := by
  intro b probability
  exact chamberGlobalTwoTubeDraw_reweight hL (P.disjoint hL) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) (P.regionWitness hL 0) (P.regionWitness hL P.offset) s ω
    ((by positivity : 0 < pStar/2).trans_le (P.localWitness_ge hL hw positive free 0 b))
    ((by positivity : 0 < pStar/2).trans_le (P.localWitness_ge hL hw positive free P.offset b))

theorem ChamberPinchedPair.draw_nonneg (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (s : PhysicalSector L) (ω : Finset (Bond L)) :
    0 ≤ P.draw hL (Real.exp (-w)) s ω := by
  rw [P.draw_reweight hL hw positive free s ω]
  apply chamberPhysicalJoint_twoWitness_nonneg (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
  · exact (by positivity : 0≤pStar/2).trans (P.localWitness_ge hL hw positive free 0 _)
  · exact (by positivity : 0≤pStar/2).trans (P.localWitness_ge hL hw positive free P.offset _)

theorem ChamberPinchedPair.draw_zero_of_inactive (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (s : PhysicalSector L) {ω : Finset (Bond L)} (absent : ω ∉ P.activeSupports hL) :
    P.draw hL (Real.exp (-w)) s ω=0 := by
  rw [P.draw_reweight hL hw positive free s ω]
  by_cases left : P.regionWitness hL 0 (chamberBlockRestrict (P.region hL 0).edges ω)
  · have right : ¬P.regionWitness hL P.offset (chamberBlockRestrict (P.region hL P.offset).edges ω) :=
      fun event => absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,left,event⟩)
    simp [chamberPhysicalJoint_twoWitness,chamberWitnessReweight,right]
  · simp [chamberPhysicalJoint_twoWitness,chamberWitnessReweight,left]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedDraw

-- P1 SOURCE PaperA.RelayChamberPinchedEndpointLaw block
/-
module

public import PaperA.RelayChamberPinchedDraw
public import PaperA.RelayChamberSectorSlot

/-! At the terminal slot both selected cycles lie in the sampled
support. The bridge is an involution preserving the global joint weight. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.Relay.Current PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {d station : Axis}

theorem chamberBridgePhysicalMove_involutive (hL : 5 ≤ L) (D : Finset (Bond L)) :
    Function.Involutive (chamberBridgePhysicalMove hL D) := by
  intro s
  by_cases allowed : physical (edgeBits D)
  · apply Subtype.ext
    simp only [chamberBridgePhysicalMove,dite_eq_left allowed]
    rw [add_assoc,ZModModule.add_self,add_zero]
  · simp [chamberBridgePhysicalMove,allowed]

theorem chamberPhysicalJoint_move_on_support (hL : 5 ≤ L) (x : ℝ)
    {D ω : Finset (Bond L)} (opened : D⊆ω) (allowed : physical (edgeBits D)) (s : PhysicalSector L) :
    chamberPhysicalJoint x (chamberBridgePhysicalMove hL D s) ω=chamberPhysicalJoint x s ω := by
  unfold chamberPhysicalJoint affineJoint coveringWeight
  have support := chamberBridgePhysicalMove_support hL D s allowed
  have iff : chamberPhysicalSupport (chamberBridgePhysicalMove hL D s) ⊆ ω ↔ chamberPhysicalSupport s ⊆ ω := by
    rw [support]
    constructor
    · intro before e he
      by_cases hm : e ∈ D
      · exact opened hm
      · exact before (Finset.mem_symmDiff.mpr (.inl ⟨he,hm⟩))
    · intro before e he
      exact (Finset.mem_symmDiff.mp he).elim (fun h => before h.1) (fun h => opened h.1)
  by_cases covered : chamberPhysicalSupport s ⊆ ω
  · simp [covered,iff.mpr covered]
  · have uncovered : ¬ chamberPhysicalSupport (chamberBridgePhysicalMove hL D s) ⊆ ω :=
      fun h => covered (iff.mp h)
    simp only [covered,uncovered,ite_false]

variable (P : ChamberPinchedPair L R d station)

def ChamberPinchedPair.endMask (hL : 5 ≤ L) (hR : 0 < R) (ω : Finset (Bond L)) : Finset (Bond L) :=
  faceWordMask (chamberGlobalBridgeWord hR (P.activeSupports hL) (P.bridge hL) ω)

theorem ChamberPinchedPair.endMask_open (hL : 5 ≤ L) (hR : 0 < R) (ω : Finset (Bond L)) :
    P.endMask hL hR ω⊆ω := by
  by_cases active : ω ∈ P.activeSupports hL
  · let bridge := P.bridge hL ω active
    have final := congrArg (fun z : Bits (Bond L) => edgeSupport z) (bridge.nativeWord hR).bits
    have same : P.endMask hL hR ω=bridge.target := by
      simpa only [ChamberPinchedPair.endMask,chamberGlobalBridgeWord,dite_eq_left active,edgeSupport_edgeBits] using final
    exact same ▸ bridge.target_open
  · simp [ChamberPinchedPair.endMask,chamberGlobalBridgeWord,active,faceWordMask,faceWordChain,edgeSupport]

def ChamberPinchedPair.endTransport (hL : 5 ≤ L) (hR : 0 < R) :
    Equiv.Perm (PhysicalSector L × Finset (Bond L)) :=
  Function.Involutive.toPerm
    (fun p => (chamberBridgePhysicalMove hL (P.endMask hL hR p.2) p.1,p.2))
    (fun p => Prod.ext (chamberBridgePhysicalMove_involutive hL _ p.1) rfl)

theorem ChamberPinchedPair.endTransport_joint (hL : 5 ≤ L) (hR : 0 < R) (x : ℝ)
    (p : PhysicalSector L × Finset (Bond L)) :
    chamberPhysicalJoint x (P.endTransport hL hR p).1 (P.endTransport hL hR p).2 =
      chamberPhysicalJoint x p.1 p.2 :=
  chamberPhysicalJoint_move_on_support hL x (P.endMask_open hL hR p.2) (faceWordMask_physical _) p.1

theorem ChamberPinchedPair.endTransport_native (hL : 5 ≤ L) (hR : 0 < R) (kind : PauliKind)
    (p : PhysicalSector L × Finset (Bond L)) (other : PhysicalSector L) :
    endState hL (syndromeWithActiveMask kind p.1 other)
        (nativeFaceWord hL kind (chamberGlobalBridgeWord hR (P.activeSupports hL) (P.bridge hL) p.2)) =
      syndromeWithActiveMask kind (P.endTransport hL hR p).1 other :=
  chamberBridge_nativeEndState hL kind p.1 other _

def ChamberPinchedPair.outputDraw (hL : 5 ≤ L) (hR : 0 < R) (x : ℝ)
    (p : PhysicalSector L × Finset (Bond L)) : ℝ :=
  let q := (P.endTransport hL hR).symm p
  P.draw hL x q.1 q.2

theorem ChamberPinchedPair.outputDraw_density (hL : 5 ≤ L) (hR : 0 < R) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (p : PhysicalSector L × Finset (Bond L)) :
    P.outputDraw hL hR (Real.exp (-w)) p ≤ (2/pStar)^2 * chamberPhysicalJoint (Real.exp (-w)) p.1 p.2 := by
  let q := (P.endTransport hL hR).symm p
  have equal := P.endTransport_joint hL hR (Real.exp (-w)) q
  change chamberPhysicalJoint (Real.exp (-w))
    (P.endTransport hL hR ((P.endTransport hL hR).symm p)).1
    (P.endTransport hL hR ((P.endTransport hL hR).symm p)).2 =
      chamberPhysicalJoint (Real.exp (-w)) q.1 q.2 at equal
  rw [Equiv.apply_symm_apply] at equal
  rw [equal]
  exact P.draw_density hL hw positive free q.1 q.2

theorem chamberPhysicalJoint_expectation (w : ℝ) (F : PhysicalSector L → ℝ) :
    (∑ p : PhysicalSector L × Finset (Bond L), chamberPhysicalJoint (Real.exp (-w)) p.1 p.2 * F p.1) =
      ∑ s, Ising.Torus.sectorLaw (fun _ => w) s * F s := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  change (∑ η : Finset (Bond L), chamberPhysicalJoint (Real.exp (-w)) s η * F s)=_
  rw [← Finset.sum_mul,chamberPhysicalJoint_firstMarginal]

theorem ChamberPinchedPair.output_expectation_le (hL : 5 ≤ L) (hR : 0 < R) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (F : PhysicalSector L → ℝ) (nonneg : ∀ s, 0≤F s) :
    (∑ p : PhysicalSector L × Finset (Bond L), P.draw hL (Real.exp (-w)) p.1 p.2 * F (P.endTransport hL hR p).1) ≤
      (2/pStar)^2 * ∑ s, Ising.Torus.sectorLaw (fun _ => w) s * F s := by
  let e := P.endTransport hL hR
  let both := fun p : PhysicalSector L × Finset (Bond L) => P.draw hL (Real.exp (-w)) p.1 p.2 * F (e p).1
  calc
    _ = ∑ p : PhysicalSector L × Finset (Bond L), P.outputDraw hL hR (Real.exp (-w)) p * F p.1 := by
      rw [← Equiv.sum_comp e.symm both]
      apply Finset.sum_congr rfl
      intro p _
      simp only [both,Equiv.apply_symm_apply,ChamberPinchedPair.outputDraw,e]
    _ ≤ ∑ p : PhysicalSector L × Finset (Bond L), ((2/pStar)^2 * chamberPhysicalJoint (Real.exp (-w)) p.1 p.2) * F p.1 :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (P.outputDraw_density hL hR hw positive free p) (nonneg _)
    _ = _ := by
      simp only [mul_assoc,← Finset.mul_sum]
      rw [chamberPhysicalJoint_expectation]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedEndpointLaw

-- P1 SOURCE PaperA.RelayChamberPinchedEndpointTags block
/-
module

public import PaperA.RelayChamberPinchedEndpointLaw

/-! The terminal native bridge fixes the exterior syndrome and
changes exactly the two active winding tags. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding PaperA.Relay.Current PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {d station : Axis}
variable (P : ChamberPinchedPair L R d station)

theorem ChamberPinchedPair.target_two_cycles (hL : 5 ≤ L) (ω : Finset (Bond L)) (active : ω ∈ P.activeSupports hL) :
    ∃ X Y : Finset (Bond L), X⊆(P.region hL 0).edges ∧ Y⊆(P.region hL P.offset).edges ∧
      h (edgeBits X) d=1 ∧ h (edgeBits Y) d=1 ∧
        edgeBits (P.bridge hL ω active).target=edgeBits X+edgeBits Y := by
  have events := (Finset.mem_filter.mp active).2
  let C₀ := P.chart hL 0
  let C₁ := P.chart hL P.offset
  let A := (chamberBlockRestrict (P.region hL 0).edges ω).map C₀.edge.symm.toEmbedding
  let A' := (chamberBlockRestrict (P.region hL P.offset).edges ω).map C₁.edge.symm.toEmbedding
  have first : pinchedWitness d P.left P.right P.count A := events.1
  have second : pinchedWitness d P.left P.right P.count A' := events.2
  let ref := chamberPinchedPairReference hL d station P.room P.gap P.neighboring
    P.left_axial P.right_axial P.ports_agree first
  let X := ref.windingMask
  let next := pinchedWitness_native_integer_winding hL d P.shortRoom P.left_axial P.right_axial P.ports_agree P.count second
  let Y := (ChamberAxialWindingMask.ofSheetWalk hL next.choose_spec).translate hL P.offset
  have supportedX : X.mask⊆(P.region hL 0).edges := by
    apply X.support.trans
    change A.map (pinchedNativeBond hL d P.shortRoom P.left P.right P.right_axial)⊆
      Finset.univ.map (chamberPinchedChartEdge hL d P.shortRoom P.left P.right P.right_axial (0 : Vertex L))
    rw [chamberPinchedChartEdge_zero]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have supportedY : Y.mask⊆(P.region hL P.offset).edges := by
    apply Y.support.trans
    change translated hL P.offset (A'.map (pinchedNativeBond hL d P.shortRoom P.left P.right P.right_axial))⊆
      Finset.univ.map (chamberPinchedChartEdge hL d P.shortRoom P.left P.right P.right_axial P.offset)
    rw [translated,Finset.map_map,chamberPinchedChartEdge]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  refine ⟨X.mask,Y.mask,supportedX,supportedY,X.winding,Y.winding,?_⟩
  change edgeBits (edgeSupport (edgeBits X.mask+edgeBits Y.mask))=_
  exact edgeBits_edgeSupport _

theorem chamberSyndromeMask_add (A : Finset (Bond L)) (p q : Bits (Bond L)) :
    chamberSyndromeMask A (p+q)=chamberSyndromeMask A p+chamberSyndromeMask A q := by
  funext e
  by_cases on : e∈A <;> simp [chamberSyndromeMask,on]

theorem ChamberPinchedPair.endTransport_tags (hL : 5 ≤ L) (hR : 0 < R)
    (s : PhysicalSector L) (ω : Finset (Bond L)) (active : ω ∈ P.activeSupports hL) :
    let T := (P.region hL 0).edges
    let U := (P.region hL P.offset).edges
    let out := (P.endTransport hL hR (s,ω)).1
    (∀ e ∉ T ∪ U, out.val e=s.val e) ∧
      chamberTubeTag d T out=chamberTubeTag d T s+1 ∧ chamberTubeTag d U out=chamberTubeTag d U s+1 := by
  intro T U out
  obtain ⟨X,Y,xsub,ysub,xwind,ywind,bits⟩ := P.target_two_cycles hL ω active
  have final : P.endMask hL hR ω=(P.bridge hL ω active).target := by
    have eq := congrArg (fun z : Bits (Bond L) => edgeSupport z) ((P.bridge hL ω active).nativeWord hR).bits
    simpa only [ChamberPinchedPair.endMask,chamberGlobalBridgeWord,dite_eq_left active,edgeSupport_edgeBits] using eq
  have allowed : physical (edgeBits (P.endMask hL hR ω)) := faceWordMask_physical _
  have state : out.val=s.val+(edgeBits X+edgeBits Y) := by
    change (chamberBridgePhysicalMove hL (P.endMask hL hR ω) s).val=_
    rw [chamberBridgePhysicalMove,dite_eq_left allowed]
    change s.val+edgeBits (P.endMask hL hR ω)=_
    rw [final,bits]
  have disjoint : Disjoint T U := ChamberTubeRegion.disjoint_edges (P.disjoint hL)
  have xopen : edgeBits X ∈ openSpace T := fun e off => by
    simp [edgeBits,show e∉X from fun on => off (xsub on)]
  have yopen : edgeBits Y ∈ openSpace U := fun e off => by
    simp [edgeBits,show e∉Y from fun on => off (ysub on)]
  refine ⟨?_,?_,?_⟩
  · intro e off
    have a : e ∉ T := fun on => off (Finset.mem_union_left U on)
    have b : e ∉ U := fun on => off (Finset.mem_union_right T on)
    simp [state,xopen e a,yopen e b]
  · unfold chamberTubeTag
    rw [state,chamberSyndromeMask_add,chamberSyndromeMask_add_disjoint disjoint xopen yopen,map_add,Pi.add_apply,xwind]
  · unfold chamberTubeTag
    rw [state,add_comm (edgeBits X) (edgeBits Y),chamberSyndromeMask_add,
      chamberSyndromeMask_add_disjoint disjoint.symm yopen xopen,map_add,Pi.add_apply,ywind]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedEndpointTags

-- P1 SOURCE PaperA.RelayChamberReferenceBlocks block
/-
module

public import PaperA.RelayChamberPhysicalBoxes
public import PaperA.RelayChamberLayoutWind
public import PaperA.RelayChamberShortWalks

/-! An occupied reference route can be chosen chamber by chamber. Each
block stays in the corresponding chamber and can be split at every
integer axial level it spans. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.FreeLatticeBox
open PaperA.Ising.StaticWinding PaperA.Relay.Marked

theorem chamberBondWalk_split_at_level {V E : Type*} {G : Graph V E} {u v : V} {word : List E}
    (walk : BondWalk G u v word) (f : V → ℕ) (k : ℕ) (low : f u ≤ k) (high : k ≤ f v)
    (unitStep : ∀ e ∈ word, f (G.src e) ≤ f (G.dst e)+1 ∧ f (G.dst e) ≤ f (G.src e)+1) :
    ∃ (z : V) (front back : List E), f z = k ∧ word = front++back ∧
      BondWalk G u z front ∧ BondWalk G z v back := by
  induction walk with
  | nil u => exact ⟨u,[],[],by omega,rfl,.nil u,.nil u⟩
  | @cons u z v e word ends tail ih =>
    by_cases atLevel : f u = k
    · exact ⟨u,[],e::word,atLevel,rfl,.nil u,.cons ends tail⟩
    · have step := unitStep e List.mem_cons_self
      have step' : f z ≤ f u+1 := by
        rcases ends with ⟨src,dst⟩ | ⟨src,dst⟩
        · simpa only [src,dst] using step.2
        · simpa only [src,dst] using step.1
      have below : f z ≤ k := by omega
      obtain ⟨x,front,back,eq,split,p,q⟩ := ih below high (fun e he => unitStep e (List.mem_cons_of_mem _ he))
      exact ⟨x,e::front,back,eq,congrArg (e :: ·) split,.cons ends p,q⟩

variable {L R : ℕ} [NeZero L]

def pinchedReferenceLocalSupport (d : Axis) (u v : BoxVertex R) (j : PinchedIndex L R)
    (ω : PinchedSupport (L := L) (R := R) d) : Finset (RectBond (pinchedChamberTop d j)) :=
  (pinchedLocal d u v j).restrict ω

omit [NeZero L] in
private theorem pinchedReference_spine_mem {d : Axis} {u v : BoxVertex R} {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω)
    (j : PinchedIndex L R) (s : ℕ) (hs : s < pinchedExtension j) :
    pinchedSpineEdge d j s hs ∈ pinchedReferenceLocalSupport d u v j ω := by
  have jLast : j = pinchedLast hn := by
    unfold pinchedExtension at hs
    split at hs
    · apply Fin.ext
      change j.val = pinchedChamberCount L R-1
      omega
    · omega
  subst j
  let t : Fin (pinchedRemainder L R) := ⟨s,by rwa [pinchedExtension_last] at hs⟩
  have h := W.2.2 (Fin.natAdd (pinchedChamberCount L R) t)
  rw [pinchedRequired,finSumFinEquiv_symm_apply_natAdd] at h
  exact ((pinchedLocal d u v _).mem_restrict _ _).mpr h

omit [NeZero L] in
theorem pinchedReference_chamber_reach {d : Axis} {u v : BoxVertex R} {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (j : PinchedIndex L R) :
    Reach (rectGraph (pinchedChamberTop d j)) (pinchedReferenceLocalSupport d u v j ω)
      ((pinchedLeftLocal d j).vertex u) ((pinchedRightLocal d j).vertex v) := by
  let A := pinchedReferenceLocalSupport d u v j ω
  let left := pinchedLeftLocal d j
  let right := pinchedRightLocal d j
  have lift (m : (boxGraph R).Embedding (rectGraph (pinchedChamberTop d j))) (p : BoxVertex R)
      (route : Reach (boxGraph R) ((liftPinchedPort d u v j m).restrict ω) (center R) p) :
      Reach (rectGraph (pinchedChamberTop d j)) A (m.vertex (center R)) (m.vertex p) := by
    apply reach_restrict_image m A
    apply reach_mono _ _ route
    intro e he
    apply (m.mem_restrict _ _).mpr
    apply ((pinchedLocal d u v j).mem_restrict _ _).mpr
    exact ((liftPinchedPort d u v j m).mem_restrict _ _).mp he
  have p := lift left u (W.1 j)
  have q := lift right v (W.2.1 j)
  have rev : Reach (rectGraph (pinchedChamberTop d j)) A (left.vertex u) (left.vertex (center R)) :=
    (componentOf_eq_iff_reach _ _ _ _).mp ((componentOf_eq_iff_reach _ _ _ _).mpr p).symm
  have spine (s : ℕ) (hs : s ≤ pinchedExtension j) : Reach (rectGraph (pinchedChamberTop d j)) A
      (pinchedSpineVertex d j 0 (Nat.zero_le _)) (pinchedSpineVertex d j s hs) := by
    induction s with
    | zero => exact .refl
    | succ s ih =>
      have lt : s < pinchedExtension j := Nat.lt_of_succ_le hs
      refine (ih lt.le).tail ⟨pinchedSpineEdge d j s lt,pinchedReference_spine_mem W j s lt,?_⟩
      exact .inl ⟨rfl,pinchedSpineEdge_dst d j s lt⟩
  have middle : Reach (rectGraph (pinchedChamberTop d j)) A (left.vertex (center R)) (right.vertex (center R)) :=
    by simpa only [left,right,pinchedLeft_center,pinchedRight_center] using spine _ le_rfl
  exact (rev.trans middle).trans q

omit [NeZero L] in
def pinchedReferenceLocalWord {d : Axis} {u v : BoxVertex R} {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (j : PinchedIndex L R) :
    List (RectBond (pinchedChamberTop d j)) := (chamberReach_short_bondWalk (pinchedReference_chamber_reach W j)).choose

omit [NeZero L] in
theorem pinchedReferenceLocalWord_spec {d : Axis} {u v : BoxVertex R} {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (j : PinchedIndex L R) :
    let word := pinchedReferenceLocalWord W j
    BondWalk (rectGraph (pinchedChamberTop d j)) ((pinchedLeftLocal d j).vertex u) ((pinchedRightLocal d j).vertex v) word ∧
      (∀ e ∈ word, e ∈ pinchedReferenceLocalSupport d u v j ω) ∧ word.length ≤ (pinchedReferenceLocalSupport d u v j ω).card :=
  (chamberReach_short_bondWalk (pinchedReference_chamber_reach W j)).choose_spec

omit [NeZero L] in
theorem pinchedReferenceLocalWord_anchors {d : Axis} {u v : BoxVertex R} {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω)
    (hu : (u d).val = 0) (hv : (v d).val = 2*R) (j : PinchedIndex L R) (k : ℕ)
    (level : k ≤ 2*R+pinchedExtension j) :
    ∃ (z : RectVertex (pinchedChamberTop d j)) (front back : List (RectBond (pinchedChamberTop d j))),
      (z d).val = k ∧ pinchedReferenceLocalWord W j = front++back ∧
      BondWalk (rectGraph (pinchedChamberTop d j)) ((pinchedLeftLocal d j).vertex u) z front ∧
      BondWalk (rectGraph (pinchedChamberTop d j)) z ((pinchedRightLocal d j).vertex v) back := by
  let f (z : RectVertex (pinchedChamberTop d j)) := (z d).val
  apply chamberBondWalk_split_at_level (pinchedReferenceLocalWord_spec W j).1 f k
  · change (u d).val+0 ≤ k
    simp [hu]
  · change k ≤ (v d).val + pinchedRightOffset d j d
    simpa only [hv,pinchedRightOffset,ite_true] using level
  · intro e _
    change (e.val.2 d).val ≤ ((rectGraph (pinchedChamberTop d j)).dst e d).val+1 ∧
      ((rectGraph (pinchedChamberTop d j)).dst e d).val ≤ (e.val.2 d).val+1
    rw [rectGraph_dst_val]
    split <;> omega

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberReferenceBlocks

-- P1 SOURCE PaperA.RelayChamberSliceCut block
/-
module

public import PaperA.RelayChamberBridgeFilling

/-! Cut a native bridge walk at successive visits to its zero transverse
slice. A piece has at most its two end crossings of the axial seam. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay

variable {L : ℕ} [NeZero L]

inductive ChamberSliceSegment (A : Finset (Bond L)) (d : Axis) :
    Vertex L → Vertex L → List (Bond L) → (Axis → ℤ) → Prop
  | nil (u) : ChamberSliceSegment A d u u [] 0
  | cons {u z v e edges δ} : e ∈ A → OrientedEnds (graph L) e u z →
      (z d ≠ 0 ∨ edges = []) → ChamberSliceSegment A d z v edges δ →
      ChamberSliceSegment A d u v (e :: edges) (bondSheetJump e u + δ)

theorem ChamberSliceSegment.to_walk {A : Finset (Bond L)} {d : Axis} {u v : Vertex L}
    {l : List (Bond L)} {δ : Axis → ℤ} (p : ChamberSliceSegment A d u v l δ) :
    SheetBondWalk A u v l δ := by
  induction p with
  | nil u => exact .nil u
  | cons mem ends _ _ ih => exact .cons mem ends ih

private theorem chamber_slice_jump (hL : 5 ≤ L) {e : Bond L} {u v : Vertex L}
    (ends : OrientedEnds (graph L) e u v) (d : Axis) :
    -(if u d = 0 then 1 else 0 : ℤ) ≤ bondSheetJump e u d ∧
      bondSheetJump e u d ≤ (if v d = 0 then 1 else 0 : ℤ) := by
  have hl := bondSheetJump_signed_step hL ends d
  have step : -1 ≤ orientedIntegerBondStep e u d ∧ orientedIntegerBondStep e u d ≤ 1 := by
    unfold orientedIntegerBondStep
    split <;> (try split) <;> norm_num
  have hu := (u d).isLt
  have hv := (v d).isLt
  have nonzero (x : Fin L) (hx : x ≠ 0) : 0 < x.val := by
    by_contra! h
    apply hx
    apply Fin.ext
    simpa using Nat.eq_zero_of_le_zero h
  have casesJump : bondSheetJump e u d = -1 ∨ bondSheetJump e u d = 0 ∨ bondSheetJump e u d = 1 := by
    unfold bondSheetJump positiveSheetJump
    split <;> simp only [Pi.neg_apply] <;> split <;> norm_num
  rcases casesJump with jump | jump | jump <;> rw [jump] at hl ⊢
  · rw [mul_neg_one] at hl
    have start : u d = 0 := by
      by_contra h
      have h' := nonzero (u d) h
      omega
    simp [start]
    split <;> norm_num
  · split <;> split <;> norm_num
  · rw [mul_one] at hl
    have finish : v d = 0 := by
      by_contra h
      have h' := nonzero (v d) h
      omega
    simp [finish]
    split <;> norm_num

theorem ChamberSliceSegment.wind_bounds (hL : 5 ≤ L) {A : Finset (Bond L)} {d : Axis} {u v : Vertex L}
    {l : List (Bond L)} {δ : Axis → ℤ} (p : ChamberSliceSegment A d u v l δ) :
    -(if u d = 0 then 1 else 0 : ℤ) ≤ δ d ∧ δ d ≤ (if v d = 0 then 1 else 0 : ℤ) := by
  induction p with
  | nil u => simp only [Pi.zero_apply]; split <;> norm_num
  | @cons u z v e edges δ mem ends valid tail ih =>
    have step := chamber_slice_jump hL ends d
    rcases valid with nonzero | empty
    · simp only [nonzero,ite_false,neg_zero] at step ih
      simp only [Pi.add_apply]
      omega
    · subst edges
      cases tail
      simpa only [add_zero] using step

/-- Between successive visits, the integer axial winding can only be
zero or one in either direction. -/
theorem ChamberSliceSegment.wind_cases (hL : 5 ≤ L) {A : Finset (Bond L)} {d : Axis} {u v : Vertex L}
    {l : List (Bond L)} {δ : Axis → ℤ} (p : ChamberSliceSegment A d u v l δ)
    (left : u d = 0) (right : v d = 0) : δ d = -1 ∨ δ d = 0 ∨ δ d = 1 := by
  have b := p.wind_bounds hL
  simp only [left,right,ite_true] at b
  omega

theorem chamberSlice_first_cut {A : Finset (Bond L)} (d : Axis) {u v : Vertex L}
    {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v word δ) (atEnd : v d = 0) :
    ∃ (m : Vertex L) (p q : List (Bond L)) (α β : Axis → ℤ), m d = 0 ∧ word = p++q ∧ δ = α+β ∧
      ChamberSliceSegment A d u m p α ∧ SheetBondWalk A m v q β ∧ (word ≠ [] → p ≠ []) := by
  induction walk with
  | nil u => exact ⟨u,[],[],0,0,atEnd,rfl,(zero_add _).symm,.nil u,.nil u,fun h => (h rfl).elim⟩
  | @cons u z v e edges δ mem ends tail ih =>
    by_cases zero : z d = 0
    · exact ⟨z,[e],edges,bondSheetJump e u,δ,zero,rfl,rfl,
        by simpa only [add_zero] using
          (ChamberSliceSegment.cons mem ends (.inr rfl) (ChamberSliceSegment.nil (A := A) (d := d) z)),
        tail,fun _ => List.cons_ne_nil _ _⟩
    · obtain ⟨m,p,q,α,β,mid,split,wind,seg,rest,_⟩ := ih atEnd
      refine ⟨m,e::p,q,bondSheetJump e u+α,β,mid,?_,?_,
        .cons mem ends (.inl zero) seg,rest,fun _ => List.cons_ne_nil _ _⟩
      · exact congrArg (e :: ·) split
      · rw [wind,add_assoc]

/-- The boundary vertices, words and integer winding add exactly across
the ordered first-visit pieces. -/
inductive ChamberSliceCut (A : Finset (Bond L)) (d : Axis) :
    Vertex L → Vertex L → List (Bond L) → (Axis → ℤ) → Prop
  | nil {u} : u d = 0 → ChamberSliceCut A d u u [] 0
  | cons {u z v a b α β} : u d = 0 → z d = 0 → a ≠ [] →
      ChamberSliceSegment A d u z a α → ChamberSliceCut A d z v b β →
      ChamberSliceCut A d u v (a++b) (α+β)

theorem chamberSlice_cut {A : Finset (Bond L)} (d : Axis) {u v : Vertex L}
    {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v word δ)
    (left : u d = 0) (right : v d = 0) : ChamberSliceCut A d u v word δ := by
  by_cases empty : word = []
  · subst word
    cases walk
    exact .nil left
  · obtain ⟨m,p,q,α,β,mid,split,wind,seg,rest,nonempty⟩ := chamberSlice_first_cut d walk right
    have hp := nonempty empty
    have short : q.length < word.length := by
      rw [split,List.length_append]
      have h := List.length_pos_iff.mpr hp
      omega
    rw [split,wind]
    exact .cons left mid hp seg (chamberSlice_cut d rest mid right)
termination_by word.length

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberSliceCut

-- P1 SOURCE PaperA.RelayChamberSliceFrontier block
/-
module

public import PaperA.RelayChamberPairPrefixes
public import PaperA.RelayChamberShortWalks

/-! Record the original segment and the two fixed root paths of each
rooted piece. Completed trails cancel their root paths at every join. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay

variable {L : ℕ} [NeZero L] {A : Finset (Bond L)} {U : Set (Vertex L)}
  {d : Axis} {root : Vertex L} {S : ℕ}

abbrev ChamberSlicePoint (U : Set (Vertex L)) (d : Axis) := {u : Vertex L // u d = 0 ∧ u ∈ U}

inductive ChamberSlicedTrail (paths : ChamberSliceRootPaths A U d root S) (occupied : Finset (Bond L)) :
    ChamberSlicePoint U d → ChamberSlicePoint U d → List (Bond L) → List (ChamberRootedPiece A d root) → Prop
  | nil (u) : ChamberSlicedTrail paths occupied u u [] []
  | cons {u z v raw rest p ps} : (∀ e ∈ raw, e ∈ occupied) → raw ≠ [] →
      p.word = paths.word u ++ raw ++ (paths.word z).reverse →
      ChamberSlicedTrail paths occupied z v rest ps →
      ChamberSlicedTrail paths occupied u v (raw++rest) (p::ps)

theorem ChamberSlicedTrail.raw_mem {paths : ChamberSliceRootPaths A U d root S} {occupied : Finset (Bond L)}
    {u v : ChamberSlicePoint U d} {raw : List (Bond L)} {parts : List (ChamberRootedPiece A d root)}
    (trail : ChamberSlicedTrail paths occupied u v raw parts) : ∀ e ∈ raw, e ∈ occupied := by
  induction trail with
  | nil u => simp
  | cons old _ _ _ ih => exact fun e he => (List.mem_append.mp he).elim (old e) (ih e)

theorem ChamberSlicedTrail.bits {paths : ChamberSliceRootPaths A U d root S} {occupied : Finset (Bond L)}
    {u v : ChamberSlicePoint U d} {raw : List (Bond L)} {parts : List (ChamberRootedPiece A d root)}
    (trail : ChamberSlicedTrail paths occupied u v raw parts) :
    (parts.map (fun p => walkBits p.word)).sum = walkBits raw + (walkBits (paths.word u) + walkBits (paths.word v)) := by
  induction trail with
  | nil u => simp [walkBits,ZModModule.add_self]
  | @cons u z v raw rest p ps opened ne shape tail ih =>
    simp only [List.map_cons,List.sum_cons,shape,walkBits_append,walkBits_reverse,ih]
    calc
      _ = ((walkBits raw+walkBits rest)+(walkBits (paths.word u)+walkBits (paths.word v))) +
          (walkBits (paths.word z)+walkBits (paths.word z)) := by abel
      _ = _ := by rw [ZModModule.add_self,add_zero]

theorem ChamberSlicedTrail.take {paths : ChamberSliceRootPaths A U d root S} {occupied : Finset (Bond L)}
    {u v : ChamberSlicePoint U d} {raw : List (Bond L)} {parts : List (ChamberRootedPiece A d root)}
    (trail : ChamberSlicedTrail paths occupied u v raw parts) (n : ℕ) :
    ∃ (z : ChamberSlicePoint U d) (passed : List (Bond L)),
      ChamberSlicedTrail paths occupied u z passed (parts.take n) := by
  induction trail generalizing n with
  | nil u => exact ⟨u,[],by simpa only [List.take_nil] using ChamberSlicedTrail.nil (paths := paths) (occupied := occupied) u⟩
  | @cons u z v raw rest p ps opened ne shape tail ih =>
    cases n with
    | zero => exact ⟨u,[],.nil u⟩
    | succ n =>
      obtain ⟨q,passed,prep⟩ := ih n
      exact ⟨q,raw++passed,.cons opened ne shape prep⟩

theorem ChamberSlicedTrail.piece_excess {paths : ChamberSliceRootPaths A U d root S} {occupied : Finset (Bond L)}
    {u v : ChamberSlicePoint U d} {raw : List (Bond L)} {parts : List (ChamberRootedPiece A d root)}
    (trail : ChamberSlicedTrail paths occupied u v raw parts) {p : ChamberRootedPiece A d root} (hp : p ∈ parts) :
    ∃ a b : ChamberSlicePoint U d, ∀ e ∈ p.word, e ∉ occupied → e ∈ paths.word a ∨ e ∈ paths.word b := by
  induction trail with
  | nil u => simp at hp
  | @cons u z v raw rest q qs opened ne shape tail ih =>
    rcases List.mem_cons.mp hp with eq | hm
    · subst p
      refine ⟨u,z,?_⟩
      intro e he closed
      rw [shape] at he
      rcases List.mem_append.mp he with front | back
      · rcases List.mem_append.mp front with path | rawEdge
        · exact .inl path
        · exact (closed (opened e rawEdge)).elim
      · exact .inr (List.mem_reverse.mp back)
    · exact ih hm

theorem ChamberSlicedTrail.length_control {paths : ChamberSliceRootPaths A U d root S} {occupied : Finset (Bond L)}
    {u v : ChamberSlicePoint U d} {raw : List (Bond L)} {parts : List (ChamberRootedPiece A d root)}
    (trail : ChamberSlicedTrail paths occupied u v raw parts) :
    (parts.map (fun p => p.word.length)).sum ≤ raw.length*(2*S+1) := by
  induction trail with
  | nil u => simp
  | @cons u z v raw rest p ps opened ne shape tail ih =>
    have a := paths.short u
    have b := paths.short z
    have h : 1 ≤ raw.length := List.length_pos_iff.mpr ne
    have mul := Nat.mul_le_mul_right (2*S) h
    simp only [one_mul] at mul
    simp only [Nat.mul_add,Nat.mul_one] at ih
    simp only [List.map_cons,List.sum_cons,shape,List.length_append,List.length_reverse,Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega

private theorem chamberSlice_endpoint_in_region (inside : ∀ e ∈ A, (graph L).src e ∈ U ∧ (graph L).dst e ∈ U)
    {x y : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ}
    (walk : SheetBondWalk A x y word δ) (nonempty : word ≠ []) : x ∈ U := by
  cases walk with
  | nil => exact (nonempty rfl).elim
  | cons mem ends _ =>
    have loc := inside _ mem
    rcases ends with ⟨eq,_⟩ | ⟨_,eq⟩
    · exact eq ▸ loc.1
    · exact eq ▸ loc.2

theorem chamberSliceCut_record {paths : ChamberSliceRootPaths A U d root S} (hL : 5 ≤ L)
    (inside : ∀ e ∈ A, (graph L).src e ∈ U ∧ (graph L).dst e ∈ U)
    {u v : ChamberSlicePoint U d} {raw : List (Bond L)} {δ : Axis → ℤ}
    (cut : ChamberSliceCut A d u.val v.val raw δ) (occupied : Finset (Bond L)) (opened : ∀ e ∈ raw, e ∈ occupied) :
    ∃ parts, ChamberSlicedTrail paths occupied u v raw parts := by
  generalize he₁ : u.val = u' at cut
  generalize he₂ : v.val = v' at cut
  induction cut generalizing u v with
  | nil hx =>
    have eq : u=v := Subtype.ext (he₁.trans he₂.symm)
    subst v
    exact ⟨[],.nil u⟩
  | @cons x z y a b α β xs zs ne head tail ih =>
    have zin : z ∈ U := by
      have nonempty : a.reverse ≠ [] := by simpa using ne
      exact chamberSlice_endpoint_in_region inside (head.to_walk.reverse hL) nonempty
    let mid : ChamberSlicePoint U d := ⟨z,zs,zin⟩
    obtain ⟨parts,rest⟩ := ih (fun e he => opened e (List.mem_append.mpr (.inr he))) (show mid.val=z from rfl) he₂
    let γ := paths.wind u+α+-paths.wind mid
    have align : γ d = α d := by simp [γ,paths.axial]
    have first : SheetBondWalk A u.val z a α := he₁.symm ▸ head.to_walk
    let p : ChamberRootedPiece A d root :=
      ⟨paths.word u ++ a ++ (paths.word mid).reverse,γ,
        ((paths.route u).append first).append ((paths.route mid).reverse hL),align ▸ head.wind_cases hL xs zs⟩
    exact ⟨p::parts,.cons (fun e he => opened e (List.mem_append.mpr (.inl he))) ne rfl rest⟩

inductive ChamberSlicedTrails (paths : ChamberSliceRootPaths A U d root S) (occupied : Finset (Bond L)) :
    List (List (Bond L)) → List (ChamberRootedPiece A d root) → Prop
  | nil : ChamberSlicedTrails paths occupied [] []
  | cons {a raw rest ps qs} : ChamberSlicedTrail paths occupied a a raw ps → ChamberSlicedTrails paths occupied rest qs →
      ChamberSlicedTrails paths occupied (raw::rest) (ps++qs)

theorem ChamberSlicedTrails.bits_closed {paths : ChamberSliceRootPaths A U d root S} {occupied : Finset (Bond L)}
    {words : List (List (Bond L))} {parts : List (ChamberRootedPiece A d root)}
    (trails : ChamberSlicedTrails paths occupied words parts) :
    (parts.map (fun p => walkBits p.word)).sum = walkBits words.flatten := by
  induction trails with
  | nil => rfl
  | cons one rest ih =>
    simp only [List.map_append,List.sum_append,one.bits,ih,List.flatten_cons,walkBits_append,ZModModule.add_self,add_zero]

theorem ChamberSlicedTrails.piece_excess {paths : ChamberSliceRootPaths A U d root S} {occupied : Finset (Bond L)}
    {words : List (List (Bond L))} {parts : List (ChamberRootedPiece A d root)}
    (trails : ChamberSlicedTrails paths occupied words parts) {p : ChamberRootedPiece A d root} (hp : p ∈ parts) :
    ∃ a b : ChamberSlicePoint U d, ∀ e ∈ p.word, e ∉ occupied → e ∈ paths.word a ∨ e ∈ paths.word b := by
  induction trails with
  | nil => simp at hp
  | cons one rest ih => exact (List.mem_append.mp hp).elim one.piece_excess ih

theorem ChamberSlicedTrails.length_control {paths : ChamberSliceRootPaths A U d root S} {occupied : Finset (Bond L)}
    {words : List (List (Bond L))} {parts : List (ChamberRootedPiece A d root)}
    (trails : ChamberSlicedTrails paths occupied words parts) :
    (parts.map (fun p => p.word.length)).sum ≤ words.flatten.length*(2*S+1) := by
  induction trails with
  | nil => simp
  | cons one _ ih =>
    simpa only [List.map_append,List.sum_append,List.flatten_cons,List.length_append,Nat.add_mul] using
      Nat.add_le_add one.length_control ih

theorem ChamberSlicedTrails.prefix_bits_off {paths : ChamberSliceRootPaths A U d root S} {occupied : Finset (Bond L)}
    {words : List (List (Bond L))} {parts : List (ChamberRootedPiece A d root)}
    (trails : ChamberSlicedTrails paths occupied words parts) (seed : ChamberSlicePoint U d) (n : ℕ) :
    ∃ a b : ChamberSlicePoint U d, ∀ e ∉ occupied,
      (((parts.take n).map (fun p => walkBits p.word)).sum) e = walkBits (paths.word a) e + walkBits (paths.word b) e := by
  induction trails generalizing n with
  | nil => exact ⟨seed,seed,by simp [ZModModule.add_self]⟩
  | @cons a raw rest ps qs one tail ih =>
    by_cases cut : n≤ps.length
    · obtain ⟨b,passed,first⟩ := one.take n
      refine ⟨a,b,?_⟩
      intro e he
      rw [List.take_append_of_le_length cut,first.bits,Pi.add_apply,Pi.add_apply,
        walkBits_eq_zero_of_notMem (fun m => he (first.raw_mem e m)),zero_add]
    · have large := Nat.le_of_not_ge cut
      obtain ⟨a',b',hb⟩ := ih (n-ps.length)
      refine ⟨a',b',?_⟩
      intro e he
      rw [List.take_append,List.take_of_length_le large,List.map_append,List.sum_append,one.bits,
        ZModModule.add_self,add_zero,Pi.add_apply,walkBits_eq_zero_of_notMem (fun m => he (one.raw_mem e m)),zero_add]
      exact hb e he

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberSliceFrontier

-- P1 SOURCE PaperA.RelayChamberSliceRootPaths block
/-
module

public import PaperA.RelayChamberShortWalks
public import PaperA.RelayChamberRootedPieces
public import PaperA.SlabCoordinatePaths
public import PaperA.RelayPhysicalCylinderGeometry

/-! The fixed slice attachments used by the pinched bridge come from
coordinate paths inside the transverse arcs, including arcs that wrap. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.NativeCellGap PaperA.Relay PaperA.Relay.Marked PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

def chamberPairCylinder (d : Axis) (B : Axis → Arc L) : Set (Vertex L) :=
  {v | ∀ i ≠ d, (B i).contains (v i)}

def chamberPairCylinderBonds (d : Axis) (B : Axis → Arc L) : Finset (Bond L) :=
  Finset.univ.filter (Inside (graph L) (chamberPairCylinder d B))

theorem chamberPairCylinderBonds_iff (d : Axis) (B : Axis → Arc L) (e : Bond L) :
    e ∈ chamberPairCylinderBonds d B ↔ Inside (graph L) (chamberPairCylinder d B) e := by
  simp [chamberPairCylinderBonds]

omit [NeZero L] in
def chamberSliceLengthBound (d : Axis) (B : Axis → Arc L) : ℕ :=
  ∑ i : Axis, if i = d then 0 else (B i).width

omit [NeZero L] in
theorem chamberSliceLengthBound_le (d : Axis) (B : Axis → Arc L) (R : ℕ)
    (width : ∀ i ≠ d, (B i).width ≤ R) : chamberSliceLengthBound d B ≤ 3*R := by
  classical
  have s : chamberSliceLengthBound d B = ∑ i ∈ (Finset.univ.erase d), (B i).width := by
    rw [chamberSliceLengthBound,← Finset.sum_erase_add _ (fun i : Axis => if i = d then 0 else (B i).width)
      (Finset.mem_univ d)]
    simp only [ite_true,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [s]
  calc
    _ ≤ ∑ i ∈ (Finset.univ.erase d), R := Finset.sum_le_sum fun i hi => width i (Finset.ne_of_mem_erase hi)
    _ = _ := by simp [Finset.card_erase_of_mem,Axis]

def chamberSliceCoordinates (d : Axis) (B : Axis → Arc L) (v : Vertex L) : LiftedVertex :=
  fun i => if i = d then (v i).val else (B i).start.val+(v i-(B i).start).val

theorem chamberSliceCoordinates_projects (d : Axis) (B : Axis → Arc L) (v : Vertex L) :
    projectLiftedVertex (Equiv.refl Axis) (chamberSliceCoordinates d B v) = v := by
  funext i
  change ((chamberSliceCoordinates d B v i : ℕ) : Fin L) = v i
  by_cases same : i = d
  · simp [chamberSliceCoordinates,same]
  · simp [chamberSliceCoordinates,same,Nat.cast_add]

private theorem chamber_coordinates_in_arc (A : Arc L) {q : ℕ}
    (low : A.start.val ≤ q) (high : q ≤ A.start.val+A.width) : A.contains (q : Fin L) := by
  change ((q : Fin L)-A.start).val ≤ A.width
  rw [← Fin.cast_val_eq_self A.start,← Arc.cast_diff low,Fin.val_natCast]
  exact (Nat.mod_le _ _).trans (by omega)

theorem chamberPairCylinder_slice_walk (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    {u v : Vertex L} (left : u ∈ chamberPairCylinder d B) (right : v ∈ chamberPairCylinder d B)
    (level : u d = v d) :
    ∃ (word : List (Bond L)) (δ : Axis → ℤ), SheetBondWalk (chamberPairCylinderBonds d B) u v word δ ∧
      δ d = 0 ∧ word.length ≤ chamberSliceLengthBound d B ∧
      ∀ e ∈ word, (graph L).src e d = u d ∧ (graph L).dst e d = u d := by
  let F : Equiv.Perm Axis := Equiv.refl Axis
  let a := chamberSliceCoordinates d B u
  let b := chamberSliceCoordinates d B v
  let S := coordinatePathBonds hL F a b
  have start : projectLiftedVertex F a = u := chamberSliceCoordinates_projects d B u
  have finish : projectLiftedVertex F b = v := chamberSliceCoordinates_projects d B v
  have projected (p : LiftedVertex) (i : Axis) : projectLiftedVertex (L := L) F p i = (p i : Fin L) := rfl
  have flat : a d = b d := by simp [a,b,chamberSliceCoordinates,level]
  have point (p : LiftedVertex) (fits : ∀ i, min (a i) (b i) ≤ p i ∧ p i ≤ max (a i) (b i)) :
      projectLiftedVertex F p ∈ chamberPairCylinder d B ∧ projectLiftedVertex F p d = u d := by
    constructor
    · intro i hi
      have hu := left i hi
      have hv := right i hi
      have q := fits i
      dsimp [Arc.contains] at hu hv
      simp only [a,b,chamberSliceCoordinates,hi,ite_false] at q
      rw [projected]
      apply chamber_coordinates_in_arc (B i)
      · exact (le_min (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans q.1
      · exact q.2.trans (max_le (Nat.add_le_add_left hu _) (Nat.add_le_add_left hv _))
    · have eq : p d = a d := by
        have h : a d ≤ p d ∧ p d ≤ a d := by simpa [← flat] using fits d
        exact le_antisymm h.2 h.1
      rw [projected,eq,← projected a d,start]
  have support (e : Bond L) (he : e ∈ S) :
      Inside (graph L) (chamberPairCylinder d B) e ∧ (graph L).src e d = u d ∧ (graph L).dst e d = u d := by
    obtain ⟨p,q,hp,hq,hpI,hqI⟩ := coordinatePathBonds_lifted_endpoints hL F a b he
    exact ⟨⟨hp ▸ (point p hpI).1,hq ▸ (point q hqI).1⟩,hp ▸ (point p hpI).2,hq ▸ (point q hqI).2⟩
  have size : S.card ≤ chamberSliceLengthBound d B := by
    refine (coordinatePathBonds_card_le hL F a b).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases same : i = d
    · subst i
      simp [flat]
    · have hu := left i same
      have hv := right i same
      change (u i-(B i).start).val ≤ (B i).width at hu
      change (v i-(B i).start).val ≤ (B i).width at hv
      simp only [a,b,chamberSliceCoordinates,same,ite_false]
      have top := max_le (Nat.add_le_add_left hu (B i).start.val) (Nat.add_le_add_left hv (B i).start.val)
      have bottom := le_min (Nat.le_add_right (B i).start.val (u i-(B i).start).val)
        (Nat.le_add_right (B i).start.val (v i-(B i).start).val)
      omega
  have path : Reach (graph L) S u v := by
    simpa only [start,finish] using coordinatePathBonds_reach hL F a b
  obtain ⟨word,walk,mem,len⟩ := chamberReach_short_bondWalk path
  obtain ⟨δ,p⟩ := SheetBondWalk.of_bondWalk walk mem
  have zero := chamberSheetBondWalk_constant_axis hL p d (fun e he =>
    (support e he).2.1.trans (support e he).2.2.symm)
  have sub : S ⊆ chamberPairCylinderBonds d B :=
    fun e he => (chamberPairCylinderBonds_iff d B e).mpr (support e he).1
  exact ⟨word,δ,chamberSheetBondWalk_mono sub p,zero,len.trans size,fun e he => (support e (mem e he)).2⟩

def chamberPairSliceRoot (d : Axis) (B : Axis → Arc L) : Vertex L :=
  fun i => if i = d then 0 else (B i).start

theorem chamberPairSliceRoot_mem (d : Axis) (B : Axis → Arc L) :
    chamberPairSliceRoot d B ∈ chamberPairCylinder d B := by
  intro i hi
  simp [chamberPairSliceRoot,hi,Arc.contains]

def chamberPairCylinder_rootPaths (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L) :
    ChamberSliceRootPaths (chamberPairCylinderBonds d B) (chamberPairCylinder d B) d
      (chamberPairSliceRoot d B) (chamberSliceLengthBound d B) := by
  let choice (v : {u : Vertex L // u d = 0 ∧ u ∈ chamberPairCylinder d B}) :=
    chamberPairCylinder_slice_walk hL d B (chamberPairSliceRoot_mem d B) v.property.2
      (by simp [chamberPairSliceRoot,v.property.1])
  exact ⟨fun v => (choice v).choose,fun v => (choice v).choose_spec.choose,
    fun v => (choice v).choose_spec.choose_spec.1,
    fun v => (choice v).choose_spec.choose_spec.2.1,
    fun v => (choice v).choose_spec.choose_spec.2.2.1⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberSliceRootPaths

-- P1 SOURCE PaperA.RelayChamberSourceChartLaw block
/-
module

public import PaperA.RelayChamberSourceChart
public import PaperA.RelayChamberFiberWitness
public import PaperA.RelayChamberWindTags

/-! The tube factor of a native physical fiber is exactly the local
fixed-source FK joint law conditioned on its axial winding tag. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Relay.Current

variable {L : ℕ} [NeZero L] {V E : Type*} [Fintype E] {G : Graph V E} {d : Axis}
variable {T : ChamberTubeRegion L d}

theorem chamberCoveringWeight_map_equiv {F : Type*} [Fintype F] (e : E ≃ F) (x : ℝ) (s ω : Finset E) :
    coveringWeight x (s.map e.toEmbedding) (ω.map e.toEmbedding)=coveringWeight x s ω := by
  have size := Fintype.card_congr e
  simp [coveringWeight,bernoulliMass_eq_pow,← size]

def ChamberSourceChart.augmentationEquiv (hL : 5 ≤ L) (C : ChamberSourceChart T.edges G) :
    ChamberTubeAugmentation T.edges ≃ {s : cycles G Finset.univ // C.wind d s=0} × Finset E :=
  (C.incrementEquiv hL).prodCongr (Equiv.finsetCongr C.edge.symm)

theorem ChamberSourceChart.RowWeight_eq (hL : 5 ≤ L) (C : ChamberSourceChart T.edges G) (w : ℝ)
    (base : PhysicalSector L) (p : {s : cycles G Finset.univ // C.wind d s=0} × Finset E) :
    let b := C.restrict base.val
    chamberTubeRow (Real.exp (-w)) base ((C.augmentationEquiv hL).symm p) =
      chamberSourceJoint G b w p.1.val p.2 *
        affinePartition (Real.exp (-w)) (fun s : cycles G Finset.univ => affineSyndromeSupport (b+s.val)) := by
  intro b
  have cover :
      chamberBlockRestrict T.edges (edgeSupport (base.val+C.extend p.1.val.val)) =
        (affineSyndromeSupport (b+p.1.val.val)).map C.edge.toEmbedding := by
    ext e
    obtain ⟨f,rfl⟩ := C.edge.surjective e
    simp only [chamberBlockRestrict_mem,mem_edgeSupport,Finset.mem_map,Equiv.toEmbedding_apply,
      C.edge.injective.eq_iff,exists_eq_right]
    have atEdge : C.extend p.1.val.val (C.edge f).val=p.1.val.val f := C.extend_apply_edge _ f
    simp [affineSyndromeSupport,b,ChamberSourceChart.restrict,ChamberSourceChart.edgeEmbedding,atEdge]
  change coveringWeight (Real.exp (-w))
    (chamberBlockRestrict T.edges (edgeSupport (base.val+C.extend p.1.val.val))) (p.2.map C.edge.toEmbedding) = _
  rw [cover,chamberCoveringWeight_map_equiv]
  unfold chamberSourceJoint affineJoint
  exact (div_mul_cancel₀ _ (affinePartition_pos _ (Real.exp_pos _) _).ne').symm

private theorem chamberSource_event_zeroTag_sum (C : ChamberSourceChart T.edges G) (b : Bits E) (w : ℝ)
    (W : Finset E → Prop) :
    (∑ p : {s : cycles G Finset.univ // C.wind d s=0} × Finset E,
      if W p.2 then chamberSourceJoint G b w p.1.val p.2 else 0) =
        chamberSourceEventMass G b w (fun s ω => W ω ∧ C.wind d s=0) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  unfold chamberSourceEventMass
  apply Finset.sum_congr rfl
  intro ω _
  let F := (Finset.univ : Finset (cycles G Finset.univ)).filter (fun s => C.wind d s=0)
  rw [← Finset.sum_subtype (p := fun s : cycles G Finset.univ => C.wind d s=0) F (by simp [F])
    (fun s => if W ω then chamberSourceJoint G b w s ω else 0)]
  unfold F
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases event : W ω <;> by_cases tag : C.wind d s=0 <;> simp [event,tag]

theorem ChamberSourceChart.rowEventMass_eq (hL : 5 ≤ L) (C : ChamberSourceChart T.edges G) (w : ℝ)
    (base : PhysicalSector L) (W : Finset E → Prop) :
    let b := C.restrict base.val
    (∑ p : ChamberTubeAugmentation T.edges,
      if W (p.2.map C.edge.symm.toEmbedding) then chamberTubeRow (Real.exp (-w)) base p else 0) =
      chamberSourceEventMass G b w (fun s ω => W ω ∧ C.wind d s=0) *
        affinePartition (Real.exp (-w)) (fun s : cycles G Finset.univ => affineSyndromeSupport (b+s.val)) := by
  intro b
  let e := C.augmentationEquiv hL
  let Z := affinePartition (Real.exp (-w)) (fun s : cycles G Finset.univ => affineSyndromeSupport (b+s.val))
  rw [← Equiv.sum_comp e.symm]
  calc
    _ = ∑ p : {s : cycles G Finset.univ // C.wind d s=0} × Finset E,
        (if W p.2 then chamberSourceJoint G b w p.1.val p.2 else 0)*Z := by
      apply Finset.sum_congr rfl
      intro p _
      have support : ((e.symm p).2.map C.edge.symm.toEmbedding)=p.2 :=
        (Equiv.finsetCongr C.edge.symm).apply_symm_apply p.2
      rw [support]
      by_cases good : W p.2
      · simp only [good,ite_true]
        exact C.RowWeight_eq hL w base p
      · simp [good]
    _ = _ := by
      rw [← Finset.sum_mul,chamberSource_event_zeroTag_sum]

theorem ChamberSourceChart.witnessProbability_eq (hL : 5 ≤ L) (C : ChamberSourceChart T.edges G) (w : ℝ)
    (base : PhysicalSector L) (W : Finset E → Prop) :
    let b := C.restrict base.val
    chamberWitnessProbability (chamberTubeRow (Real.exp (-w)) base (A := T.edges))
      (fun z => W (z.2.map C.edge.symm.toEmbedding)) =
      chamberSourceEventMass G b w (fun s ω => W ω ∧ C.wind d s=0) /
        chamberSourceEventMass G b w (fun s _ => C.wind d s=0) := by
  intro b
  have all := C.rowEventMass_eq hL w base (fun _ => True)
  simp only [ite_true,true_and] at all
  rw [chamberWitnessProbability_eq_ratio,C.rowEventMass_eq hL w base W,all]
  apply mul_div_mul_right
  exact (affinePartition_pos _ (Real.exp_pos _) _).ne'

theorem ChamberSourceChart.witnessProbability_ge [Fintype V] (hL : 5 ≤ L)
    (C : ChamberSourceChart T.edges G) {w : ℝ} (hw : 0 < w)
    (base : PhysicalSector L) (W : Finset E → Prop)
    (increasing : ∀ ω η, ω⊆η → W ω → W η)
    (witness : ∀ ω, W ω → ∃ q : cycles G Finset.univ, q.val ∈ openSpace ω ∧ C.wind d q=1)
    {pStar : ℝ} (positive : 0 < pStar)
    (freeProbability : pStar ≤ graphEvent G (parameter (fun _ => w)) W) :
    pStar/2 ≤ chamberWitnessProbability (chamberTubeRow (Real.exp (-w)) base (A := T.edges))
      (fun z => W (z.2.map C.edge.symm.toEmbedding)) := by
  rw [C.witnessProbability_eq hL w base W]
  exact (chamberSource_tag_and_conditional_witness_ge G (C.restrict base.val) hw (C.wind d) W
    increasing witness positive freeProbability 0).2

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberSourceChartLaw

-- P1 SOURCE PaperA.RelayChamberSpinVariance block
/-
module

public import PaperA.RelayFourPointCovariance

/-! Sum the finite Ising four-point inequality over edges. A bound on
the squared correlation row sums bounds the variance of the bond energy. -/

@[expose] public section
namespace PaperA.Ising
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Relay.Exchange

variable {V E : Type*} [Fintype V] [Fintype E]

def chamberSpinExpectation (G : Graph V E) (x : E → ℝ) (f : Bits V → ℝ) : ℝ :=
  (∑ s, f s * highTempSpinWeight G x s) / ∑ s, highTempSpinWeight G x s

def chamberSpinBond (G : Graph V E) (e : E) (s : Bits V) : ℝ :=
  spinSign (s (G.src e) + s (G.dst e))

def chamberSpinEnergy (G : Graph V E) (s : Bits V) : ℝ := ∑ e, chamberSpinBond G e s

def chamberSpinEnergyVariance (G : Graph V E) (x : E → ℝ) : ℝ :=
  chamberSpinExpectation G x (fun s => chamberSpinEnergy G s ^ 2) -
    (chamberSpinExpectation G x (chamberSpinEnergy G))^2

def chamberIncidentDegree (G : Graph V E) (v : V) : ℕ :=
  (Fintype.card {e : E // G.src e = v}) + (Fintype.card {e : E // G.dst e = v})

private theorem chamberSpinExpectation_sum (G : Graph V E) (x : E → ℝ) {I : Type*} [Fintype I]
    (f : I → Bits V → ℝ) :
    chamberSpinExpectation G x (fun s => ∑ i, f i s) = ∑ i, chamberSpinExpectation G x (f i) := by
  unfold chamberSpinExpectation
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

private theorem chamberSpinCharacter_expectation (G : Graph V E) (x : E → ℝ) (q : Bits V) :
    chamberSpinExpectation G x (fun s => spinSign (dotProduct q s)) =
      sourceSum G x q / sourceSum G x 0 := by
  unfold chamberSpinExpectation
  rw [highTemp_spin_expansion]
  have den := highTemp_spin_expansion G x (0 : Bits V)
  simp only [zero_dotProduct, spinSign_zero, one_mul] at den
  rw [den, mul_div_mul_left _ _ (by positivity : (2 : ℝ)^Fintype.card V ≠ 0)]

private theorem chamberSpinBond_covariance_le (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (e f : E) :
    chamberSpinExpectation G x (fun s => chamberSpinBond G e s * chamberSpinBond G f s) -
      chamberSpinExpectation G x (chamberSpinBond G e) * chamberSpinExpectation G x (chamberSpinBond G f) ≤
      sourceCorrelation G x (G.src e) (G.src f) * sourceCorrelation G x (G.dst e) (G.dst f) +
      sourceCorrelation G x (G.src e) (G.dst f) * sourceCorrelation G x (G.dst e) (G.src f) := by
  have bond (a : E) (s : Bits V) :
      chamberSpinBond G a s = spinSign (dotProduct (twoSource (G.src a) (G.dst a)) s) := by
    unfold twoSource chamberSpinBond
    rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
  have expected (a : E) : chamberSpinExpectation G x (chamberSpinBond G a) =
      sourceCorrelation G x (G.src a) (G.dst a) := by
    rw [funext (bond a), chamberSpinCharacter_expectation]
    rfl
  simp only [expected, bond, ← spinSign_add, ← add_dotProduct, chamberSpinCharacter_expectation]
  exact source_four_point_covariance_le G x hx _ _ _ _

private theorem sum_chamber_endpoints (G : Graph V E) (g : V → ℝ) :
    (∑ e, (g (G.src e) + g (G.dst e))) = ∑ v, (chamberIncidentDegree G v : ℝ) * g v := by
  rw [Finset.sum_add_distrib, ← Fintype.sum_fiberwise' G.src g, ← Fintype.sum_fiberwise' G.dst g,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, chamberIncidentDegree, Nat.cast_add]
  ring

theorem chamberSpinEnergyVariance_le_of_squared_rows (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (D Q : ℝ) (degree : ∀ v, (chamberIncidentDegree G v : ℝ) ≤ D)
    (rows : ∀ v, ∑ u, sourceCorrelation G x v u ^ 2 ≤ Q) (hD : 0 ≤ D) :
    chamberSpinEnergyVariance G x ≤ (Fintype.card E : ℝ)*D*Q := by
  let g := sourceCorrelation G x
  let cov (e f : E) :=
    chamberSpinExpectation G x (fun s => chamberSpinBond G e s * chamberSpinBond G f s) -
      chamberSpinExpectation G x (chamberSpinBond G e) * chamberSpinExpectation G x (chamberSpinBond G f)
  have sumSquare (f : E → ℝ) : (∑ e, f e)^2 = ∑ e, ∑ j, f e * f j := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have summed : chamberSpinEnergyVariance G x = ∑ e, ∑ f, cov e f := by
    unfold chamberSpinEnergyVariance
    have square : (fun s => chamberSpinEnergy G s ^ 2) =
        fun s => ∑ e, ∑ f, chamberSpinBond G e s * chamberSpinBond G f s :=
      funext fun s => sumSquare (fun e => chamberSpinBond G e s)
    have mean : chamberSpinExpectation G x (chamberSpinEnergy G) =
        ∑ e, chamberSpinExpectation G x (chamberSpinBond G e) :=
      chamberSpinExpectation_sum G x (chamberSpinBond G)
    rw [square, mean, sumSquare]
    simp only [chamberSpinExpectation_sum, cov, Finset.sum_sub_distrib]
  have row_bound (v : V) : (∑ f, (g v (G.src f)^2 + g v (G.dst f)^2)) ≤ D*Q := by
    rw [sum_chamber_endpoints G (fun u => g v u^2)]
    calc
      _ ≤ ∑ u, D*g v u^2 := Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_right (degree u) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (rows v) hD
  have weighted (e f : E) :
      cov e f ≤ ((g (G.src e) (G.src f)^2 + g (G.src e) (G.dst f)^2) +
        (g (G.dst e) (G.src f)^2 + g (G.dst e) (G.dst f)^2))/2 := by
    have h := chamberSpinBond_covariance_le G x hx e f
    have first := sq_nonneg (g (G.src e) (G.src f) - g (G.dst e) (G.dst f))
    have second := sq_nonneg (g (G.src e) (G.dst f) - g (G.dst e) (G.src f))
    change cov e f ≤ _ at h
    nlinarith only [h, first, second]
  have edge (e : E) : (∑ f, cov e f) ≤ D*Q := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun f _ => weighted e f)
    rw [← Finset.sum_div, Finset.sum_add_distrib] at h
    have a := row_bound (G.src e)
    have b := row_bound (G.dst e)
    linarith only [h,a,b]
  rw [summed]
  calc
    _ ≤ ∑ _e : E, D*Q := Finset.sum_le_sum fun e _ => edge e
    _ = _ := by simp [mul_assoc]

end
end PaperA.Ising
-/
-- P1 END PaperA.RelayChamberSpinVariance

-- P1 SOURCE PaperA.RelayChamberTagRing block
/-
module

public import PaperA.RelayChamberSignedRing
public import PaperA.FKMarginal

/-! A parity-conditioned product of station tag masses. A ring prefix
changes only its two endpoint tags, so its density cost is at most B². -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {I : Type*} [Fintype I]

abbrev ChamberTags (p : Bit) := {τ : Bits I // ∑ i, τ i = p}

def chamberTagProduct (a : I → Bit → ℝ) (τ : Bits I) : ℝ := ∏ i, a i (τ i)

def chamberTagLaw (p : Bit) (a : I → Bit → ℝ) (τ : ChamberTags (I := I) p) : ℝ :=
  chamberTagProduct a τ.val / ∑ t : ChamberTags (I := I) p, chamberTagProduct a t.val

def chamberTagTranslate (p : Bit) (δ : Bits I) (even : ∑ i, δ i = 0) :
    Equiv.Perm (ChamberTags (I := I) p) :=
  Function.Involutive.toPerm
    (f := fun τ => ⟨τ.val+δ, by
      simp only [Pi.add_apply, Finset.sum_add_distrib, τ.property, even, add_zero]⟩)
    (by intro τ; apply Subtype.ext; simp only [add_assoc τ.val, ZModModule.add_self, add_zero])

theorem chamberTagLaw_nonneg (p : Bit) (a : I → Bit → ℝ) (nonneg : ∀ i t, 0 ≤ a i t)
    (τ : ChamberTags (I := I) p) : 0 ≤ chamberTagLaw p a τ := by
  have pos (t : ChamberTags (I := I) p) : 0 ≤ chamberTagProduct a t.val :=
    Finset.prod_nonneg fun i _ => nonneg i _
  exact div_nonneg (pos τ) (Finset.sum_nonneg fun t _ => pos t)

theorem chamberTagLaw_translate_le (p : Bit) (a : I → Bit → ℝ) {B : ℝ}
    (one : 1 ≤ B) (lo : ∀ i t, B⁻¹ ≤ a i t) (hi : ∀ i t, a i t ≤ 1)
    (δ : Bits I) (even : ∑ i, δ i = 0) (k : ℕ)
    (small : (Finset.univ.filter (fun i => δ i ≠ 0)).card ≤ k)
    (τ : ChamberTags (I := I) p) :
    chamberTagLaw p a τ ≤ B^k * chamberTagLaw p a (chamberTagTranslate p δ even τ) := by
  let J := Finset.univ.filter (fun i => δ i ≠ 0)
  let t := chamberTagTranslate p δ even τ
  let c (i : I) : ℝ := if i ∈ J then B else 1
  have bp : 0 < B := zero_lt_one.trans_le one
  have nn (i : I) (z : Bit) : 0 ≤ a i z := (inv_nonneg.mpr bp.le).trans (lo i z)
  have compare (i : I) : a i (τ.val i) ≤ c i * a i (t.val i) := by
    by_cases active : i ∈ J
    · rw [show c i = B from ite_eq_left active]
      have h := mul_le_mul_of_nonneg_left (lo i (t.val i)) bp.le
      rw [mul_inv_cancel₀ bp.ne'] at h
      exact (hi i _).trans h
    · have stay : δ i = 0 := by simpa [J] using active
      have unchanged : t.val i = τ.val i := by
        change τ.val i + δ i = τ.val i
        rw [stay, add_zero]
      rw [show c i = 1 from ite_eq_right active, unchanged, one_mul]
  have prodC : (∏ i, c i) = B^J.card := by
    rw [← Finset.prod_const (s := J)]
    simp only [c, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have point : chamberTagProduct a τ.val ≤ B^k * chamberTagProduct a t.val := by
    calc
      _ ≤ ∏ i, c i * a i (t.val i) :=
        Finset.prod_le_prod₀ (fun i _ => nn i _) (fun i _ => compare i)
      _ = B^J.card * chamberTagProduct a t.val := by rw [Finset.prod_mul_distrib, prodC]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one small)
        (Finset.prod_nonneg fun i _ => nn i _)
  have den : 0 ≤ ∑ t' : ChamberTags (I := I) p, chamberTagProduct a t'.val :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => nn i _
  unfold chamberTagLaw
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right point den

def chamberPairToggle (i j : I) : Bits I :=
  Pi.single i 1 + Pi.single j 1

theorem chamberPairToggle_even (i j : I) : ∑ k, chamberPairToggle i j k = 0 := by
  simp [chamberPairToggle, Finset.sum_add_distrib, Pi.single_apply, ZModModule.add_self]

private theorem chamberPairToggle_small (i j : I) :
    (Finset.univ.filter (fun k => chamberPairToggle i j k ≠ 0)).card ≤ 2 := by
  have sub : Finset.univ.filter (fun k => chamberPairToggle i j k ≠ 0) ⊆ {i,j} := by
    intro k hk
    by_contra absent
    have h := (Finset.mem_filter.mp hk).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at absent
    exact h (by simp [chamberPairToggle, absent.1, absent.2])
  exact (Finset.card_le_card sub).trans (by simpa using Finset.card_insert_le i ({j} : Finset I))

def chamberTagRingMove (p : Bit) (station : ℕ → I) (k : ℕ) :
    Equiv.Perm (ChamberTags (I := I) p) :=
  chamberTagTranslate p (chamberPairToggle (station k) (station (k+1))) (by apply chamberPairToggle_even)

theorem chamberTagRingPrefix (p : Bit) (station : ℕ → I) (k : ℕ) (τ : ChamberTags (I := I) p) :
    signedRingPrefix (chamberTagRingMove p station) k τ =
      chamberTagTranslate p (chamberPairToggle (station 0) (station k)) (chamberPairToggle_even _ _) τ := by
  induction k with
  | zero =>
    apply Subtype.ext
    change τ.val = τ.val + (Pi.single (station 0) 1 + Pi.single (station 0) 1)
    rw [ZModModule.add_self, add_zero]
  | succ k ih =>
    rw [signedRingPrefix, Equiv.trans_apply, ih]
    apply Subtype.ext
    let a : Bits I := Pi.single (station 0) 1
    let b : Bits I := Pi.single (station k) 1
    let c : Bits I := Pi.single (station (k+1)) 1
    change (τ.val+(a+b))+(b+c) = τ.val+(a+c)
    calc
      _ = τ.val + a + (b+b) + c := by abel
      _ = _ := by rw [ZModModule.add_self, add_zero, add_assoc]

/-- Appendix O's numerical ring comparison for the parity-conditioned
product law. The gauged holonomy of the physical bridge signs is an input. -/
theorem chamberTagRing_comparison (p : Bit) (a : I → Bit → ℝ) {B : ℝ}
    (one : 1 ≤ B) (lo : ∀ i t, B⁻¹ ≤ a i t) (hi : ∀ i t, a i t ≤ 1)
    (station : ℕ → I) (N : ℕ) (ring : station N = station 0)
    (sign : ℕ → ChamberTags (I := I) p → ℝ) (signSq : ∀ k t, sign k t ^ 2 = 1)
    (negative : ∀ t, signedRingSign (chamberTagRingMove p station) sign t N = -1)
    (f : ChamberTags (I := I) p → ℝ) :
    4 * ∑ t, chamberTagLaw p a t * f t ^ 2 ≤ (N * B^2) * ∑ k ∈ Finset.range N,
      ∑ t, chamberTagLaw p a t * (f t - sign k t * f (chamberTagRingMove p station k t)) ^ 2 := by
  apply signedRing_comparison (chamberTagLaw p a) _ (chamberTagRingMove p station)
    sign signSq N (B^2) _ negative _ f
  · exact chamberTagLaw_nonneg p a fun i t =>
      (inv_nonneg.mpr (zero_le_one.trans one)).trans (lo i t)
  · intro t
    rw [chamberTagRingPrefix]
    apply Subtype.ext
    change t.val + (Pi.single (station 0) 1 + Pi.single (station N) 1) = t.val
    rw [ring, ZModModule.add_self, add_zero]
  · intro k _ t
    rw [chamberTagRingPrefix]
    exact chamberTagLaw_translate_le p a one lo hi _ _ 2 (chamberPairToggle_small _ _) t

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayChamberTagRing

-- P1 SOURCE PaperA.RelayChamberTrackBoundary block
/-
module

public import PaperA.RelayChamberConeTracks
public import PaperA.RelayEndpointFillingClass

/-! Project the corners of a partial strip boundary to the two connected
native tracks issued from the endpoints of its original bond. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.StaticWinding PaperA.Ising.Torus
open PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

theorem chamberWordCorner_fin4_iff (w : Grid.Word L 4) (p : Vertex L) :
    chamberWordCorner w p ↔ ∀ i, chamberTileCorner (p i) (tiles w i) := by
  obtain ⟨a,b,c,d,t⟩ := w
  cases t
  constructor
  · intro hm i
    fin_cases i
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
    · exact hm.2.2.2.1
  · intro hm
    exact ⟨hm 0,hm 1,hm 2,hm 3,trivial⟩

theorem chamberWordCorner_local {n : ℕ} (B : Fin n → Arc L) {w : Grid.Word L n} (inside : insideWord B w)
    {x : Fin n → Fin L} (corner : chamberWordCorner w x) : ∀ i, (B i).contains (x i) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    have head : (B 0).contains (x 0) := by
      have h := inside.1
      have hx := corner.1
      cases a with
      | vertex t => exact (show x 0 = t from hx).symm ▸ h
      | edge t =>
        rcases hx with e | e
        · rw [e]
          change (t-(B 0).start).val+1 ≤ (B 0).width at h
          exact (Nat.le_succ _).trans h
        · rw [e]
          change (t+1-(B 0).start).val ≤ (B 0).width
          rw [arc_offset_succ_of_inside_edge _ _ h]
          exact h
    exact Fin.cases head (ih (Fin.tail B) inside.2 corner.2)

theorem chamberWordCorner_native_bond (hL : 5 ≤ L) (e : Bond L) (p : Vertex L) :
    chamberWordCorner (edgeKey e.val) p ↔ p = (graph L).src e ∨ p = (graph L).dst e := by
  let j := (bondAnchor e).1
  let a := (bondAnchor e).2
  let b := forwardVertex j a
  have ends : OrientedEnds (graph L) e a b := by
    have h := anchoredBond_ends hL j a
    rwa [show bondOfAnchor hL j a = e from bondOfAnchor_bondAnchor hL e] at h
  suffices viaAnchor : chamberWordCorner (edgeKey e.val) p ↔ p = a ∨ p = b by
    rcases ends with ⟨s,t⟩ | ⟨s,t⟩
    · simpa only [s,t] using viaAnchor
    · simpa only [s,t,or_comm] using viaAnchor
  rw [chamberWordCorner_fin4_iff,edgeKey_bond_anchor hL]
  have corner_iff (q : Vertex L) (i : Axis) :
      chamberTileCorner (q i) (tiles (native {j} a) i) ↔ if i=j then q i=a i ∨ q i=a i+1 else q i=a i := by
    by_cases same : i = j <;> simp [same,native,tiles_four,chamberTileCorner]
  constructor
  · intro h
    have fixed (i : Axis) (hi : i ≠ j) : p i = a i := by simpa [hi] using (corner_iff p i).mp (h i)
    have active : p j = a j ∨ p j = a j+1 := by simpa using (corner_iff p j).mp (h j)
    rcases active with left | right
    · apply Or.inl
      funext i
      by_cases hi : i=j
      · subst i
        exact left
      · exact fixed i hi
    · apply Or.inr
      funext i
      by_cases hi : i = j
      · subst i
        simpa [b,forwardVertex] using right
      · simpa [b,forwardVertex,hi] using fixed i hi
  · rintro (rfl | rfl) i
    · apply (corner_iff a i).mpr
      split <;> simp
    · apply (corner_iff b i).mpr
      by_cases same : i=j <;> simp [b,forwardVertex,same]

private theorem chamberCorner_of_endTerm {z w : Grid.Word L 4} (i : Axis)
    (hw : w ∈ (endTerms (tiles z) i).support) {p : Vertex L} (corner : chamberWordCorner w p) :
    chamberWordCorner z p := by
  cases atI : tiles z i with
  | vertex x => simp [endTerms,atI] at hw
  | edge x =>
    rw [endTerms,atI] at hw
    have one : w = four (Function.update (tiles z) i (vertex x)) ∨
        w = four (Function.update (tiles z) i (vertex (x+1))) := by
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
      · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
      · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
    apply (chamberWordCorner_fin4_iff z p).mpr
    intro j
    have hj := (chamberWordCorner_fin4_iff w p).mp corner j
    rcases one with eq | eq <;> rw [eq,tiles_four] at hj <;> by_cases same : j=i
    · subst j
      exact atI.symm ▸ Or.inl (show p i = x by simpa [chamberTileCorner] using hj)
    · simpa only [Function.update_of_ne same] using hj
    · subst j
      exact atI.symm ▸ Or.inr (show p i = x+1 by simpa [chamberTileCorner] using hj)
    · simpa only [Function.update_of_ne same] using hj

theorem chamberWordCorner_boundary_atom {z w : Grid.Word L 4}
    (hw : w ∈ (d 4 (atom z)).support) {p : Vertex L} (corner : chamberWordCorner w p) :
    chamberWordCorner z p := by
  have eq : d 4 (atom z) = ∑ i, endTerms (tiles z) i := by rw [← d_four,four_tiles]
  have any : ∃ i, w ∈ (endTerms (tiles z) i).support := by
    by_contra! missing
    refine (Finsupp.mem_support_iff.mp hw) ?_
    rw [eq]
    let read : Chain (Grid.Word L 4) →ₗ[Bit] Bit := Finsupp.lapply w
    change read (∑ i, endTerms (tiles z) i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero (fun i _ => Finsupp.notMem_support_iff.mp (missing i))
  obtain ⟨i,hi⟩ := any
  exact chamberCorner_of_endTerm i hi corner

theorem chamberCellSum_boundary_mem_atom {faces : List (Grid.Word L 4)} {w : Grid.Word L 4}
    (hw : w ∈ (d 4 (chamberCellSum faces)).support) :
    ∃ z ∈ faces, w ∈ (d 4 (atom z)).support := by
  induction faces with
  | nil => simp [chamberCellSum] at hw
  | cons z zs ih =>
    rw [chamberCellSum,map_add] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with f | fs
    · exact ⟨z,List.mem_cons_self,f⟩
    · obtain ⟨a,ma,ha⟩ := ih fs
      exact ⟨a,List.mem_cons_of_mem _ ma,ha⟩

theorem chamberTrackAdjacent_native (hL : 5 ≤ L) {u v : Vertex L}
    (step : chamberTrackAdjacent u v) : chamberNativeRecordStar u v := by
  obtain ⟨i,off,ahead⟩ := step
  rcases ahead with pos | neg
  · have eq : v = forwardVertex i u := by
      funext j
      by_cases hj : j = i
      · subst j; simpa [forwardVertex] using pos
      · simpa [forwardVertex,hj] using off j hj
    exact ⟨bondOfAnchor hL i u,eq.symm ▸ anchoredBond_ends hL i u⟩
  · have eq : u = forwardVertex i v := by
      funext j
      by_cases hj : j = i
      · subst j; simpa [forwardVertex] using neg
      · simpa [forwardVertex,hj] using (off j hj).symm
    exact ⟨bondOfAnchor hL i v,eq.symm ▸ (anchoredBond_ends hL i v).symm⟩

theorem chamberConeTrack_native_connected (hL : 5 ≤ L) (B : Axis → Arc L) (x p : Vertex L)
    (hp : p ∈ chamberConeTrack B x) :
    Relation.ReflTransGen (fun a b => a ∈ chamberConeTrack B x ∧ b ∈ chamberConeTrack B x ∧
      chamberNativeRecordStar a b) x p :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1,h.2.1,chamberTrackAdjacent_native hL h.2.2⟩) _ _
    (chamberConeTrack_connected B x p hp)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberTrackBoundary

-- P1 SOURCE PaperA.RelayChamberTrailGeometry block
/-
module

public import PaperA.RelayChamberConeWords
public import PaperA.RelayChamberTrailOrder
public import PaperA.RelayIntegerLiftFilling

/-! In the native cubical complex, the completed parts of the chosen
trail list have only the two charges of their unfinished trail. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay.Scan PaperA.Relay.Exchange
open PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

def chamberBondListChain (l : List (Bond L)) : Chain (Grid.Word L 4) :=
  chamberCellSum (l.map fun e => edgeKey e.val)

theorem chamberBondListChain_append (l m : List (Bond L)) :
    chamberBondListChain (l++m) = chamberBondListChain l + chamberBondListChain m := by
  unfold chamberBondListChain
  rw [List.map_append]
  exact chamberCellSum_append _ _

theorem chamberBondListChain_eq_mask [DecidableEq (Bond L)] {l : List (Bond L)} (disjoint : l.Nodup) :
    chamberBondListChain l = bondMaskChain l.toFinset := by
  induction l with
  | nil => simp [chamberBondListChain,chamberCellSum,bondMaskChain_eq_sum]
  | cons e l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp disjoint
    change atom (edgeKey e.val) + chamberBondListChain l = _
    rw [List.toFinset_cons,bondMaskChain_eq_sum,Finset.sum_insert (by simpa using fresh),ih tail,
      bondMaskChain_eq_sum]

private theorem chamber_bond_atom_boundary (e : Bond L) :
    d 4 (atom (edgeKey e.val)) =
      atom (native ∅ ((graph L).src e)) + atom (native ∅ ((graph L).dst e)) := by
  rw [d_edgeKey e.property,boundary_single,map_add,recode_atom,recode_atom]
  have point (v : Vertex L) : vertexKey (diagonal v) = native ∅ v := by
    unfold vertexKey word native
    apply congrArg four
    funext j
    simp [fact,diagonal]
  rw [point,point]

theorem chamberBondListChain_boundary {u v : Vertex L} {l : List (Bond L)}
    (walk : BondWalk (graph L) u v l) :
    d 4 (chamberBondListChain l) = atom (native ∅ u) + atom (native ∅ v) := by
  induction walk with
  | nil u => simp [chamberBondListChain,chamberCellSum,ZModModule.add_self]
  | @cons u x v e es ends tail ih =>
    change d 4 (atom (edgeKey e.val) + chamberBondListChain es) = _
    rw [map_add,chamber_bond_atom_boundary,ih]
    have head : atom (native ∅ ((graph L).src e)) + atom (native ∅ ((graph L).dst e)) =
        atom (native ∅ u) + atom (native ∅ x) := by
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b,add_comm]
    rw [head]
    calc
      _ = (atom (native ∅ u) + atom (native ∅ v)) + (atom (native ∅ x) + atom (native ∅ x)) := by abel
      _ = _ := by rw [ZModModule.add_self, add_zero]

private theorem chamber_walk_start_inside {U : Set (Vertex L)} {u v : Vertex L} {l : List (Bond L)}
    (walk : BondWalk (graph L) u v l) (nonempty : l ≠ [])
    (localBond : ∀ e ∈ l, Inside (graph L) U e) : u ∈ U := by
  cases walk with
  | nil u => exact (nonempty rfl).elim
  | @cons u x v e es ends _ =>
    have h := localBond e List.mem_cons_self
    rcases ends with ⟨a,_⟩ | ⟨_,b⟩
    · exact a ▸ h.1
    · exact b ▸ h.2

private theorem chamber_walk_prefix_boundary {U : Set (Vertex L)} {u : Vertex L} {l : List (Bond L)}
    (walk : BondWalk (graph L) u u l) (localBond : ∀ e ∈ l, Inside (graph L) U e) (j : ℕ) :
    d 4 (chamberBondListChain (l.take j)) = 0 ∨
      ∃ (a b : Vertex L), a ∈ U ∧ b ∈ U ∧
        d 4 (chamberBondListChain (l.take j)) = atom (native ∅ a) + atom (native ∅ b) := by
  by_cases empty : l.take j = []
  · left
    simp [empty,chamberBondListChain,chamberCellSum]
  · obtain ⟨v,part⟩ := chamberBondWalk_take walk j
    have ini (e) (he : e ∈ l.take j) : Inside (graph L) U e :=
      localBond e (List.mem_of_mem_take he)
    have leftIn := chamber_walk_start_inside part empty ini
    have revne : (l.take j).reverse ≠ [] := by simpa using empty
    have rightIn := chamber_walk_start_inside part.reverse revne
      (fun e he => ini e (List.mem_reverse.mp he))
    exact Or.inr ⟨u,v,leftIn,rightIn,chamberBondListChain_boundary part⟩

theorem chamber_trail_prefix_boundary {U : Set (Vertex L)} (ls : List (List (Bond L)))
    (walks : ∀ l ∈ ls, ∃ u, BondWalk (graph L) u u l)
    (localBond : ∀ e ∈ ls.flatten, Inside (graph L) U e) (j : ℕ) :
    d 4 (chamberBondListChain (ls.flatten.take j)) = 0 ∨
      ∃ (a b : Vertex L), a ∈ U ∧ b ∈ U ∧
        d 4 (chamberBondListChain (ls.flatten.take j)) = atom (native ∅ a) + atom (native ∅ b) := by
  induction ls generalizing j with
  | nil => exact Or.inl (by simp [chamberBondListChain,chamberCellSum])
  | cons l rest ih =>
    obtain ⟨u,walk⟩ := walks l List.mem_cons_self
    change d 4 (chamberBondListChain ((l++rest.flatten).take j)) = 0 ∨ _
    by_cases stop : j ≤ l.length
    · simp only [List.flatten_cons,List.take_append_of_le_length stop]
      exact chamber_walk_prefix_boundary walk
        (fun e he => localBond e (List.mem_append.mpr (Or.inl he))) j
    · have hdone : d 4 (chamberBondListChain l) = 0 := by
        rw [chamberBondListChain_boundary walk,ZModModule.add_self]
      simp only [List.flatten_cons,List.take_append,List.take_of_length_le (Nat.le_of_not_ge stop),
        chamberBondListChain_append,map_add,hdone,zero_add]
      exact ih (fun a ha => walks a (List.mem_cons_of_mem _ ha))
        (fun e he => localBond e (List.mem_append.mpr (Or.inr he))) (j-l.length)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberTrailGeometry

-- P1 SOURCE PaperA.RelayChamberTrailSlice block
/-
module

public import PaperA.RelayChamberShortWalks
public import PaperA.IsingStaticCoverSection

/-! A closed labelled trail can be rotated to any slice it meets. A
trail that misses the chosen slice has zero axial integer winding. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay

variable {L : ℕ} [NeZero L]

def chamberWalkVisits (P : Vertex L → Prop) (u v : Vertex L) (word : List (Bond L)) : Prop :=
  P u ∨ P v ∨ ∃ e ∈ word, P ((graph L).src e) ∨ P ((graph L).dst e)

theorem chamberSheetBondWalk_split_at_visit {A : Finset (Bond L)} {u v : Vertex L}
    {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v word δ) (P : Vertex L → Prop)
    (hit : chamberWalkVisits P u v word) :
    ∃ (z : Vertex L) (a b : List (Bond L)) (α β : Axis → ℤ), P z ∧ word = a++b ∧ δ = α+β ∧
      SheetBondWalk A u z a α ∧ SheetBondWalk A z v b β := by
  induction walk with
  | nil u =>
    have h : P u := by simpa [chamberWalkVisits] using hit
    exact ⟨u,[],[],0,0,h,rfl,(zero_add _).symm,.nil u,.nil u⟩
  | @cons u z v e word δ mem ends rest ih =>
    by_cases start : P u
    · exact ⟨u,[],e::word,0,_,start,rfl,(zero_add _).symm,.nil u,.cons mem ends rest⟩
    · have later : chamberWalkVisits P z v word := by
        rcases hit with hu | hv | ⟨f,hf,here⟩
        · exact (start hu).elim
        · exact Or.inr (Or.inl hv)
        · rcases List.mem_cons.mp hf with rfl | hf
          · apply Or.inl
            rcases ends with ⟨a,b⟩ | ⟨a,b⟩
            · have h : P u ∨ P z := by simpa only [a,b] using here
              exact h.resolve_left start
            · have h : P z ∨ P u := by simpa only [a,b] using here
              exact h.resolve_right start
          · exact Or.inr (Or.inr ⟨f,hf,here⟩)
      obtain ⟨x,a,b,α,β,hx,eq,wind,front,tail⟩ := ih later
      refine ⟨x,e::a,b,bondSheetJump e u+α,β,hx,congrArg (e :: ·) eq,?_,.cons mem ends front,tail⟩
      rw [wind,add_assoc]

theorem chamberSheetBondWalk_rotate_to_visit {A : Finset (Bond L)} {u : Vertex L}
    {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u u word δ) (P : Vertex L → Prop)
    (hit : chamberWalkVisits P u u word) :
    ∃ (v : Vertex L) (rotated : List (Bond L)), P v ∧ SheetBondWalk A v v rotated δ ∧
      walkBits rotated = walkBits word ∧ rotated.length = word.length := by
  obtain ⟨v,a,b,α,β,hv,eq,wind,front,tail⟩ := chamberSheetBondWalk_split_at_visit walk P hit
  refine ⟨v,b++a,hv,?_,?_,?_⟩
  · rw [wind,add_comm]
    exact tail.append front
  · rw [eq,walkBits_append,walkBits_append,add_comm]
  · rw [eq,List.length_append,List.length_append,Nat.add_comm]

private theorem chamberSheetJump_zero_away_from_slice (hL : 5 ≤ L) {e : Bond L} {u v : Vertex L}
    (ends : OrientedEnds (graph L) e u v) (i : Axis) (hu : u i ≠ 0) (hv : v i ≠ 0) :
    bondSheetJump e u i = 0 := by
  have step := bondSheetJump_signed_step hL ends i
  have cap := chamberOrientedStep_bounds e u i
  have le₀ := (u i).isLt
  have le₁ := (v i).isLt
  have pos₀ : 0 < (u i).val := Nat.pos_of_ne_zero (fun h => hu (Fin.ext h))
  have pos₁ : 0 < (v i).val := Nat.pos_of_ne_zero (fun h => hv (Fin.ext h))
  rcases chamberSheetJump_three_values e u i with neg | zero | pos
  · rw [neg,mul_neg_one] at step
    omega
  · exact zero
  · rw [pos,mul_one] at step
    omega

theorem chamberSheetBondWalk_axial_zero_away_from_slice (hL : 5 ≤ L) {A : Finset (Bond L)}
    {u v : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v word δ)
    (d : Axis) (miss : ¬ chamberWalkVisits (fun p => p d = 0) u v word) : δ d = 0 := by
  induction walk with
  | nil u => rfl
  | @cons u z v e word δ mem ends tail ih =>
    have avoids : (graph L).src e d ≠ 0 ∧ (graph L).dst e d ≠ 0 :=
      ⟨fun h => miss (Or.inr (Or.inr ⟨e,List.mem_cons_self,.inl h⟩)),
       fun h => miss (Or.inr (Or.inr ⟨e,List.mem_cons_self,.inr h⟩))⟩
    have first : u d ≠ 0 ∧ z d ≠ 0 := by
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩
      · simpa only [a,b] using avoids
      · simpa only [a,b] using avoids.symm
    have later : ¬ chamberWalkVisits (fun p => p d = 0) z v word := by
      rintro (hz | hv | ⟨f,hf,cond⟩)
      · exact first.2 hz
      · exact miss (Or.inr (Or.inl hv))
      · exact miss (Or.inr (Or.inr ⟨f,List.mem_cons_of_mem _ hf,cond⟩))
    rw [Pi.add_apply, chamberSheetJump_zero_away_from_slice hL ends d first.1 first.2,ih later,add_zero]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberTrailSlice

-- P1 SOURCE PaperA.RelayChamberTranslatedWitness block
/-
module

public import PaperA.RelayChamberWitnessBridge
public import PaperA.RelayTypeTranslation

/-! An adjacent station can be translated before the bridge target is
formed. Translation preserves the winding bit of the selected cycle. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox
open PaperA.Relay.Current PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {hL : 5 ≤ L} {d : Axis} {B : Axis → Arc L}

structure ChamberAxialWindingMask (d : Axis) (A : Finset (Bond L)) where
  mask : Finset (Bond L)
  support : mask ⊆ A
  evenMask : even (graph L) (edgeBits mask)
  winding : h (edgeBits mask) d=1

def ChamberAxialWindingMask.ofSheetWalk (hL : 5 ≤ L) {A : Finset (Bond L)}
    {u : Vertex L} {word : List (Bond L)} (p : SheetBondWalk A u u word (Pi.single d 1)) :
    ChamberAxialWindingMask d A := by
  refine ⟨edgeSupport (walkBits word),chamberSheetBondWalk_support p,?_,?_⟩
  · rw [edgeBits_edgeSupport,even,(chamberSheetBondWalk_to_bondWalk p).boundary]
    simp [twoSource,ZModModule.add_self]
  · rw [edgeBits_edgeSupport,chamberSheetBondWalk_winding_bits hL p]
    simp

def ChamberAxialWindingMask.translate (hL : 5 ≤ L) {A : Finset (Bond L)}
    (p : ChamberAxialWindingMask d A) (offset : Vertex L) :
    ChamberAxialWindingMask d (translated hL offset A) := by
  have together : translated hL offset p.mask ⊆ translated hL offset A := by
    unfold translated
    exact Finset.map_subset_map.mpr p.support
  refine ⟨translated hL offset p.mask,together,(translated_even_iff hL offset p.mask).mpr p.evenMask,?_⟩
  rw [winding_translate_even hL offset p.mask p.evenMask,p.winding]

def ChamberPinchedBridge.windingMask (C : ChamberPinchedBridge hL d B R) :
    ChamberAxialWindingMask d (C.support.map (pinchedNativeBond hL d C.shortRoom C.left C.right C.right_axial)) :=
  let w := pinchedWitness_native_integer_winding hL d C.shortRoom
    C.left_axial C.right_axial C.ports_agree C.count C.witness
  ChamberAxialWindingMask.ofSheetWalk hL w.choose_spec

def ChamberOccupiedBridge.ofTranslatedStation (C : ChamberPinchedBridge hL d B R)
    {ω A : Finset (Bond L)} (neighbor : ChamberAxialWindingMask d A) (offset : Vertex L)
    (refOpen : C.support.map (pinchedNativeBond hL d C.shortRoom C.left C.right C.right_axial) ⊆ ω)
    (inside : translated hL offset A ⊆ chamberPairCylinderBonds d B)
    (opened : translated hL offset A ⊆ ω) :
    ChamberOccupiedBridge hL d B R ω := by
  let p := C.windingMask
  let q := neighbor.translate hL offset
  let E := edgeSupport (edgeBits p.mask+edgeBits q.mask)
  have included (D : Finset (Bond L)) (hp : p.mask ⊆ D) (hq : q.mask ⊆ D) : E ⊆ D := by
    intro e he
    by_contra absent
    have off₀ : e ∉ p.mask := fun h => absent (hp h)
    have off₁ : e ∉ q.mask := fun h => absent (hq h)
    exact (mem_edgeSupport.mp he) (by simp [edgeBits,off₀,off₁])
  refine ⟨C,E,refOpen,included _ (p.support.trans C.support_inside) (q.support.trans inside),
    included _ (p.support.trans refOpen) (q.support.trans opened),?_,?_⟩
  · have zero₀ := p.evenMask
    have zero₁ := q.evenMask
    unfold even at *
    rw [show edgeBits E=edgeBits p.mask+edgeBits q.mask from edgeBits_edgeSupport _,map_add,zero₀,zero₁,add_zero]
  · rw [show edgeBits E=edgeBits p.mask+edgeBits q.mask from edgeBits_edgeSupport _,map_add,Pi.add_apply,p.winding,q.winding]
    exact ZModModule.add_self _

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberTranslatedWitness

-- P1 SOURCE PaperA.RelayChamberWitnessCost block
/-
module

public import PaperA.RelayChamberLayoutWind

/-! The exact FK witness probability has Appendix O's exponential cost
throughout a bounded range of activities. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Ising.Xi PaperA.Ising.StaticWinding

/-- Quantitative version of `crit:eq:chamber-weight`, with an explicit
constant uniform over `0 ≤ w ≤ W` in dimension four. -/
theorem pinchedWitness_log_cost (L R : ℕ) (hR : 1 ≤ R) {w W : ℝ} (hw : 0 ≤ w) (hW : w ≤ W) :
    let hx := Real.exp_pos (-w)
    let hx₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
    let q := chamberPortFloor hx hx₁ R
    let pStar := q^(2*pinchedChamberCount L R) * (Real.exp (-w))^(pinchedChamberCount L R + pinchedRemainder L R)
    Real.log (2/pStar) ≤ (9+2*W)*((R : ℝ) + ((L : ℝ)/R)*Real.log ((R : ℝ)+1) +
      nativeAxialMass hx hx₁ * L) := by
  intro hx hx₁ q pStar
  let n := pinchedChamberCount L R
  let ρ := pinchedRemainder L R
  let m := nativeAxialMass hx hx₁
  let a := Real.log ((R : ℝ)+1)
  let denom := 8*(2*(R : ℝ)+1)^3
  have rp : (0 : ℝ) < R := by exact_mod_cast hR
  have rone : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have Wnonneg : 0 ≤ W := hw.trans hW
  have mn : 0 ≤ m := nativeAxialMass_nonnegative hx hx₁
  have qp : 0 < q := chamberPortFloor_pos hx hx₁ R
  have dn : 0 < denom := by positivity
  have pp : 0 < pStar := mul_pos (pow_pos qp _) (pow_pos hx _)
  have two : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have lowTwo : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at h
    norm_num at h
    linarith only [h]
  have loglow : Real.log 2 ≤ a := Real.log_le_log (by norm_num) (by linarith)
  have an : 0 ≤ a := by linarith only [lowTwo, loglow]
  have log_square : Real.log (2*(R : ℝ)+1) ≤ 2*a := by
    have b : 2*(R : ℝ)+1 ≤ ((R : ℝ)+1)^2 := by nlinarith [sq_nonneg (R : ℝ)]
    have h := Real.log_le_log (by positivity) b
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have log_denom : Real.log denom ≤ 9*a := by
    have eight : Real.log 8 = 3*Real.log 2 := by
      rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
      norm_num
    change Real.log (8*(2*(R : ℝ)+1)^3) ≤ _
    rw [Real.log_mul (by norm_num) (by positivity), eight, Real.log_pow]
    norm_num
    linarith only [loglow, log_square]
  have qlog : Real.log q = -(m*((R : ℝ)+1)) - Real.log denom := by
    change Real.log (Real.exp (-(m*(R+1 : ℕ)))/denom) = _
    rw [Real.log_div (Real.exp_pos _).ne' dn.ne', Real.log_exp, Nat.cast_add, Nat.cast_one]
  have length : (n : ℝ)*(2*(R : ℝ)+1) + (ρ : ℝ) = L := by
    exact_mod_cast pinched_length L R
  have ρlt : ρ < 2*R+1 := Nat.mod_lt _ (by omega)
  have ρle : (ρ : ℝ) ≤ 2*(R : ℝ) := by exact_mod_cast (show ρ ≤ 2*R by omega)
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ρn : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have nR : (n : ℝ)*((R : ℝ)+1) ≤ L := by
    have h := mul_le_mul_of_nonneg_left (show (R : ℝ)+1 ≤ 2*(R : ℝ)+1 by linarith) nn
    linarith only [length,ρn,h]
  have nRatio : 2*(n : ℝ) ≤ (L : ℝ)/R := by
    apply (le_div_iff₀ rp).mpr
    nlinarith only [length,ρn,nn]
  have nlog : 2*(n : ℝ)*a ≤ ((L : ℝ)/R)*a := mul_le_mul_of_nonneg_right nRatio an
  have mCost := mul_le_mul_of_nonneg_left nR mn
  have wCost : w ≤ 2*W*a := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2*a by linarith only [lowTwo, loglow]) Wnonneg
    nlinarith only [h,hW]
  have ports := mul_le_mul_of_nonneg_left log_denom (show 0 ≤ 2*(n : ℝ) by positivity)
  have edges₁ := mul_le_mul_of_nonneg_left wCost nn
  have edges₂ := (mul_le_mul_of_nonneg_right ρle hw).trans
    (mul_le_mul_of_nonneg_left hW (show 0 ≤ 2*(R : ℝ) by positivity))
  have ratioCost := mul_le_mul_of_nonneg_left nlog (show 0 ≤ 9+W by positivity)
  have radiusCost := mul_le_mul_of_nonneg_right (show 1+2*W ≤ 9+2*W by linarith) rp.le
  have sizeNonneg : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have middleCost := mul_le_mul_of_nonneg_right (show 9+W ≤ 9+2*W by linarith)
    (mul_nonneg (div_nonneg sizeNonneg rp.le) an)
  have massCost := mul_le_mul_of_nonneg_right (show 2 ≤ 9+2*W by linarith)
    (mul_nonneg mn sizeNonneg)
  rw [Real.log_div (by norm_num) pp.ne']
  change Real.log 2 - Real.log (q^(2*n)*(Real.exp (-w))^(n+ρ)) ≤ _
  rw [Real.log_mul (pow_pos qp _).ne' (pow_pos hx _).ne', Real.log_pow, Real.log_pow, Real.log_exp, qlog]
  push_cast
  change _ ≤ (9+2*W)*((R : ℝ) + ((L : ℝ)/R)*a + m*(L : ℝ))
  nlinarith only [two,rone,mCost,ports,edges₁,edges₂,ratioCost,radiusCost,middleCost,massCost]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberWitnessCost

-- P1 SOURCE PaperA.RelayChamberWitnessReweight block
/-
module

public import PaperA.RelayChamberGlobalSlot

/-! Conditional witnesses in two tubes reweight the global physical
joint law by one reciprocal probability per active tube. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

def chamberWitnessReweight (present : Prop) (probability : ℝ) : ℝ :=
  if present then probability⁻¹ else 0

def chamberPhysicalJoint_twoWitness (x : ℝ) (s : PhysicalSector L) (ω : Finset (Bond L))
    (first second : Prop) (q₀ q₁ : ℝ) : ℝ :=
  chamberPhysicalJoint x s ω * chamberWitnessReweight first q₀ * chamberWitnessReweight second q₁

theorem chamberWitnessReweight_mem_Icc (present : Prop) {B q : ℝ}
    (hB : 0 < B) (probability : B⁻¹ ≤ q) :
    chamberWitnessReweight present q ∈ Set.Icc (0 : ℝ) B := by
  have pos := (inv_pos.mpr hB).trans_le probability
  by_cases occurs : present
  · have lower : 1 ≤ q*B := (div_le_iff₀ hB).mp (by simpa only [one_div] using probability)
    rw [chamberWitnessReweight,ite_eq_left occurs]
    exact ⟨(inv_pos.mpr pos).le,by
      rw [← one_div]
      exact (div_le_iff₀ pos).mpr (by rwa [mul_comm])⟩
  · simp [chamberWitnessReweight,occurs,hB.le]

theorem chamberPhysicalJoint_twoWitness_density {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (s : PhysicalSector L) (ω : Finset (Bond L))
    (first second : Prop) {B q₀ q₁ : ℝ} (hB : 0 < B) (p₀ : B⁻¹ ≤ q₀) (p₁ : B⁻¹ ≤ q₁) :
    chamberPhysicalJoint_twoWitness x s ω first second q₀ q₁ ≤ B^2 * chamberPhysicalJoint x s ω := by
  have : Nonempty (PhysicalSector L) := ⟨s⟩
  have nonneg : 0 ≤ chamberPhysicalJoint x s ω := affineJoint_nonneg x hx hx₁ chamberPhysicalSupport s ω
  have a := chamberWitnessReweight_mem_Icc first hB p₀
  have b := chamberWitnessReweight_mem_Icc second hB p₁
  calc
    _ = chamberPhysicalJoint x s ω *
        (chamberWitnessReweight first q₀ * chamberWitnessReweight second q₁) := by
      unfold chamberPhysicalJoint_twoWitness
      ring
    _ ≤ chamberPhysicalJoint x s ω * (B*B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul a.2 b.2 b.1 hB.le) nonneg
    _ = _ := by ring

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberWitnessReweight
