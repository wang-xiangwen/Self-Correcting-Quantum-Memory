module

public import PaperA.CoherenceTime

/-!
# G.11 · Polynomial coherence time

Paper label: ae:cor:cohtime.

Checked Lean declarations:
- `PaperA.CoherenceTime.coherenceDecay_lt`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.CoherenceTime block
/-
module

public import PaperA.SyndromeCoherence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Corollary G.11 for the diamond norm of the native coherence map. -/

@[expose] public section
namespace PaperA.CoherenceTime
noncomputable section

open scoped Matrix Nat
open PaperA.NativePauli PaperA.NativeDavies PaperA.PairChainSurvival
open PaperA.SyndromeCoherence PaperA.DiamondNorm

/-- The exact polynomial coherence time from G.11. -/
def coherenceTime (L : ℕ) (w γ η : ℝ) : ℝ :=
  (1 + (6 * (L : ℝ) ^ 4 * Real.log 2 + Real.log (1 / η)) / qw w γ) / (20 * γ)

/-- The coherence diamond norm is strictly below the prescribed tolerance
at and after the time in G.11. -/
theorem coherenceDecay_lt (L : ℕ) [NeZero L] (hL : 5 ≤ L)
    (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (t : ℝ) (ht : coherenceTime L w γ η ≤ t) :
    diamondNorm (coherenceMap hL w γ HLS t) < η := by
  let q := qw w γ
  let A : ℝ := 6 * (L : ℝ) ^ 4 * Real.log 2
  let B : ℝ := Real.log (1 / η)
  let n := Nat.floor (20 * γ * t)
  obtain ⟨hq0, hq1⟩ := qw_bounds w γ hγ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 < B := Real.log_pos ((lt_div_iff₀ hη0).mpr (by linarith))
  have htime : 0 < coherenceTime L w γ η := by
    change 0 < (1 + (A + B) / q) / (20 * γ)
    positivity
  have ht0 : 0 ≤ t := (htime.trans_le ht).le
  have hm : A + B < q * (n : ℝ) := by
    have hmul := (div_le_iff₀ (show 0 < 20 * γ by positivity)).mp ht
    have hfloor : 20 * γ * t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    change 1 + (A + B) / q ≤ t * (20 * γ) at hmul
    rw [mul_comm t] at hmul
    have h := (div_lt_iff₀ hq0).mp (show (A + B) / q < (n : ℝ) by linarith)
    simpa only [mul_comm] using h
  have hcap : ((2 ^ (6 * L ^ 4 - 6) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (6 * L ^ 4) := by
    have h : (2 : ℕ) ^ (6 * L ^ 4 - 6) - 1 ≤ 2 ^ (6 * L ^ 4) :=
      (Nat.sub_le _ _).trans (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (Nat.sub_le _ _))
    exact_mod_cast h
  have hp : (1 - q) ^ n ≤ Real.exp (-q * (n : ℝ)) := by
    calc
      _ ≤ (Real.exp (-q)) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr hq1.le) (Real.one_sub_le_exp_neg q) n
      _ = _ := by rw [← Real.exp_nat_mul, mul_comm]
  have hpow : (2 : ℝ) ^ (6 * L ^ 4) = Real.exp A := by
    calc
      _ = (Real.exp (Real.log 2)) ^ (6 * L ^ 4) := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = _ := by rw [← Real.exp_nat_mul]; simp [A]
  have hlog : Real.exp (-B) = η := by
    dsimp [B]
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / η)]
    simp
  calc
    diamondNorm (coherenceMap hL w γ HLS t) ≤
        ((2 ^ (6 * L ^ 4 - 6) - 1 : ℕ) : ℝ) * (1 - q) ^ n :=
      coherenceDecay hL w γ hw hγ HLS ha hs t ht0
    _ ≤ (2 : ℝ) ^ (6 * L ^ 4) * (1 - q) ^ n :=
      mul_le_mul_of_nonneg_right hcap (pow_nonneg (sub_nonneg.mpr hq1.le) _)
    _ ≤ Real.exp (A - q * (n : ℝ)) := by
      rw [hpow, show A - q * (n : ℝ) = A + -q * (n : ℝ) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hp (Real.exp_nonneg A)
    _ < Real.exp (-B) := Real.exp_lt_exp.mpr (by linarith)
    _ = η := hlog

end
end PaperA.CoherenceTime
-/
-- P1 END PaperA.CoherenceTime

-- P1 SOURCE PaperA.DiamondNorm block
/-
module

public import PaperA.TraceNorm
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Amplification by a finite reference and the trace-norm definition of
the diamond norm. -/

@[expose] public section
namespace PaperA.DiamondNorm
noncomputable section

open scoped BigOperators Classical Kronecker Matrix
open PaperA.TraceNorm

variable {I J K : Type*}

/-- Select the system matrix at a fixed pair of reference indices. -/
def referenceBlock {R : Type*} (Y : Matrix (I × R) (I × R) ℂ) (r s : R) : Matrix I I ℂ :=
  Matrix.of fun i j => Y (i, r) (j, s)

/-- Tensor a system map with the identity on the reference. -/
def amplify (R : Type*) (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) :
    Matrix (I × R) (I × R) ℂ →ₗ[ℂ] Matrix (J × R) (J × R) ℂ where
  toFun Y := Matrix.of fun i j => F (referenceBlock Y i.2 j.2) i.1 j.1
  map_add' X Y := Matrix.ext fun i j =>
    congrArg (fun Z : Matrix J J ℂ => Z i.1 j.1)
      (F.map_add (referenceBlock X i.2 j.2) (referenceBlock Y i.2 j.2))
  map_smul' c Y := Matrix.ext fun i j =>
    congrArg (fun Z : Matrix J J ℂ => Z i.1 j.1) (F.map_smul c (referenceBlock Y i.2 j.2))

theorem amplify_comp (R : Type*) (F : Matrix J J ℂ →ₗ[ℂ] Matrix K K ℂ)
    (G : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) :
    amplify R (F.comp G) = (amplify R F).comp (amplify R G) := by
  ext Y i j
  rfl

theorem amplify_sub (R : Type*) (F G : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) :
    amplify R (F - G) = amplify R F - amplify R G := by
  ext Y i j
  rfl

theorem amplify_kronecker {R : Type*} (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (A : Matrix I I ℂ) (B : Matrix R R ℂ) : amplify R F (A ⊗ₖ B) = F A ⊗ₖ B := by
  ext i j
  have h : referenceBlock (A ⊗ₖ B) i.2 j.2 = B i.2 j.2 • A := by
    ext k l
    simp [referenceBlock, mul_comm]
  change F (referenceBlock (A ⊗ₖ B) i.2 j.2) i.1 j.1 = _
  rw [h, map_smul]
  simp [mul_comm]

private theorem sum_referenceBlocks {R : Type*} [Fintype R] [DecidableEq R]
    (Y : Matrix (I × R) (I × R) ℂ) :
    (∑ p : R × R, referenceBlock Y p.1 p.2 ⊗ₖ Matrix.single p.1 p.2 1) = Y := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single (i.2, j.2)]
  · simp [referenceBlock]
  · intro p _ hp
    have h : ¬ (p.1 = i.2 ∧ p.2 = j.2) := fun h => hp (Prod.ext h.1 h.2)
    change referenceBlock Y p.1 p.2 i.1 j.1 * Matrix.single p.1 p.2 1 i.2 j.2 = 0
    rw [Matrix.single_apply, ite_eq_right h, mul_zero]
  · simp

/-- An amplified map is determined by its action on elementary tensors. -/
theorem amplify_eq_of_kronecker {R : Type*} [Fintype R] [DecidableEq R]
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (G : Matrix (I × R) (I × R) ℂ →ₗ[ℂ] Matrix (J × R) (J × R) ℂ)
    (hG : ∀ A B, G (A ⊗ₖ B) = F A ⊗ₖ B) : amplify R F = G := by
  apply LinearMap.ext
  intro Y
  rw [← sum_referenceBlocks Y, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [amplify_kronecker, hG]

theorem amplify_sum_apply {ι R : Type*} (s : Finset ι)
    (F : ι → Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (Y : Matrix (I × R) (I × R) ℂ) :
    amplify R (∑ i ∈ s, F i) Y = ∑ i ∈ s, amplify R (F i) Y := by
  ext i j
  simp only [amplify, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    LinearMap.sum_apply, Matrix.sum_apply]

theorem amplify_smul_apply {R : Type*} (c : ℂ)
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (Y : Matrix (I × R) (I × R) ℂ) :
    amplify R (c • F) Y = c • amplify R F Y := by
  ext i j
  rfl

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Trace norms tested on the unit ball over all finite reference dimensions. -/
def diamondValues (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) : Set ℝ :=
  {x | ∃ d : ℕ, ∃ Y : Matrix (I × Fin d) (I × Fin d) ℂ,
    traceNorm Y ≤ 1 ∧ x = traceNorm (amplify (Fin d) F Y)}

/-- The completely bounded trace norm, using a reference of arbitrary
finite dimension. -/
def diamondNorm (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) : ℝ :=
  sSup (diamondValues F)

theorem diamondNorm_le (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (C : ℝ)
    (h : ∀ d : ℕ, ∀ Y : Matrix (I × Fin d) (I × Fin d) ℂ,
      traceNorm Y ≤ 1 → traceNorm (amplify (Fin d) F Y) ≤ C) :
    diamondNorm F ≤ C := by
  have hn : (diamondValues F).Nonempty := by
    refine ⟨0, 1, 0, ?_, ?_⟩ <;> simp
  apply csSup_le hn
  rintro _ ⟨d, Y, hY, rfl⟩
  exact h d Y hY

end
end PaperA.DiamondNorm
-/
-- P1 END PaperA.DiamondNorm

-- P1 SOURCE PaperA.FiniteChainExit block
/-
module

public import PaperA.FiniteChainEvolution
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Survival upper bounds from a local killing rate and a bounded exit rate. -/

@[expose] public section
namespace PaperA.FiniteChainExit
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator Nat
open Matrix PaperA.FiniteChainEvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scalar_exp_hasSum (t k : ℝ) :
    HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹ * t ^ n) * k ^ n) (Real.exp (t * k)) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * k)
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [smul_eq_mul, mul_pow, mul_assoc] using h

/-- In a region where killing is at least `l` and exits have total rate
at most `b`, survival is bounded by the two competing rates. -/
theorem evolve_one_le_competing_rates (A : Matrix ι ι ℝ) (T : Finset ι)
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ 0)
    (l b : ℝ) (hl : 0 < l) (hb : 0 ≤ b)
    (hkill : ∀ i ∈ T, (∑ j, A i j) ≤ -l)
    (hexit : ∀ i ∈ T, (∑ j ∈ Finset.univ.filter (fun j => j ∉ T), A i j) ≤ b)
    (t : ℝ) (ht : 0 ≤ t) (s : ι) (hs : s ∈ T) :
    evolve A t (fun _ => 1) s ≤ 1 - (l / (l + b)) * (1 - Real.exp (-t * (l + b))) := by
  let p := l + b
  let k := p + ∑ i, |A i i|
  let P := A + k • (1 : Matrix ι ι ℝ)
  let a := l / p
  have hp : 0 < p := by dsimp [p]; linarith
  have hpk : p ≤ k := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hk : 0 ≤ k := hp.le.trans hpk
  have ha : 0 ≤ a := div_nonneg hl.le hp.le
  have ha1 : a ≤ 1 := (div_le_one hp).mpr (by dsimp [p]; linarith)
  have hap : a * p = l := div_mul_cancel₀ _ (ne_of_gt hp)
  have hP (i j : ι) : 0 ≤ P i j := by
    by_cases h : i = j
    · subst j
      have hi : |A i i| ≤ ∑ j, |A j j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (A j j)) (Finset.mem_univ i)
      simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      dsimp [k]
      linarith [neg_abs_le (A i i)]
    · simpa [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, h] using hA i j h
  have hProw (i : ι) : (∑ j, P i j) = (∑ j, A i j) + k := by
    simp [P, Matrix.add_apply, Finset.sum_add_distrib, Matrix.smul_apply, Matrix.one_apply]
  have hPexit (i : ι) (hi : i ∈ T) :
      (∑ j ∈ Finset.univ.filter (fun j => j ∉ T), P i j) ≤ b := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (hexit i hi)
    have hij : i ≠ j := by
      intro he
      exact (Finset.mem_filter.mp hj).2 (he ▸ hi)
    simp [P, Matrix.add_apply, Matrix.smul_apply, hij]
  let d (n : ℕ) := a * (k ^ n - (k - p) ^ n)
  let g (n : ℕ) (i : ι) := if i ∈ T then k ^ n - d n else k ^ n
  have hd0 (n : ℕ) : 0 ≤ d n := by
    dsimp [d]
    exact mul_nonneg ha (sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hpk) (by linarith) n))
  have hdle (n : ℕ) : d n ≤ k ^ n := by
    dsimp [d]
    have hd : 0 ≤ k ^ n - (k - p) ^ n :=
      sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hpk) (by linarith) n)
    calc
      _ ≤ 1 * (k ^ n - (k - p) ^ n) := mul_le_mul_of_nonneg_right ha1 hd
      _ ≤ _ := by linarith [pow_nonneg (sub_nonneg.mpr hpk) n]
  have hdnext (n : ℕ) : d (n + 1) = l * k ^ n + (k - p) * d n := by
    dsimp [d]
    simp only [pow_succ]
    nlinarith [congrArg (fun r : ℝ => r * k ^ n) hap]
  have hg (n : ℕ) (i : ι) : (P *ᵥ g n) i ≤ g (n + 1) i := by
    have hform : (P *ᵥ g n) i =
        (∑ j, P i j) * (k ^ n - d n) +
          (∑ j ∈ Finset.univ.filter (fun j => j ∉ T), P i j) * d n := by
      unfold Matrix.mulVec dotProduct
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ T <;> simp [g, hj, mul_sub]
    by_cases hi : i ∈ T
    · rw [hform]
      change _ ≤ (if i ∈ T then k ^ (n + 1) - d (n + 1) else k ^ (n + 1))
      rw [ite_eq_left hi, hdnext, pow_succ]
      calc
        _ ≤ (k - l) * (k ^ n - d n) + b * d n := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hdle n))
            rw [hProw]
            linarith [hkill i hi]
          · exact mul_le_mul_of_nonneg_right (hPexit i hi) (hd0 n)
        _ = _ := by dsimp [p]; ring
    · change _ ≤ (if i ∈ T then k ^ (n + 1) - d (n + 1) else k ^ (n + 1))
      rw [ite_eq_right hi, pow_succ]
      calc
        (P *ᵥ g n) i ≤ (∑ j, P i j) * k ^ n := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_left _ (hP i j)
          by_cases hj : j ∈ T <;> simp [g, hj, hd0]
        _ ≤ _ := by
          rw [mul_comm (k ^ n)]
          exact mul_le_mul_of_nonneg_right (by rw [hProw]; linarith [hrow i]) (pow_nonneg hk n)
  have hpow (n : ℕ) (i : ι) : (P ^ n *ᵥ (fun _ => 1)) i ≤ g n i := by
    induction n generalizing i with
    | zero => simp [g, d]
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      refine le_trans ?_ (hg n i)
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hP i j)
  let c (n : ℕ) := (n ! : ℝ)⁻¹ * t ^ n
  have hright : HasSum (fun n => c n * (k ^ n - d n))
      (Real.exp (t * k) - a * (Real.exp (t * k) - Real.exp (t * (k - p)))) := by
    have hK := scalar_exp_hasSum t k
    have hD := scalar_exp_hasSum t (k - p)
    convert hK.sub ((hK.sub hD).mul_left a) using 1
    funext n
    dsimp [c, d]
    ring
  have hleft := action_hasSum P t (fun _ => 1) s
  have h : evolve P t (fun _ => 1) s ≤
      Real.exp (t * k) - a * (Real.exp (t * k) - Real.exp (t * (k - p))) := by
    rw [← hleft.tsum_eq, ← hright.tsum_eq]
    apply hleft.summable.tsum_le_tsum _ hright.summable
    intro n
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [g, ite_eq_left hs] using hpow n s
  dsimp only [P] at h
  rw [evolve_shift, show t * (k - p) = t * k + -t * p by ring, Real.exp_add] at h
  apply le_of_mul_le_mul_left _ (Real.exp_pos (t * k))
  convert h using 1
  ring

private theorem competing_rates_ge (l b : ℝ) (hl : 0 < l) (hb : 0 ≤ b) (t : ℝ) :
    Real.exp (-t * b) * (1 - Real.exp (-t * l)) ≤
      l / (l + b) * (1 - Real.exp (-t * (l + b))) := by
  have hp : 0 < l + b := by linarith
  have hlin := add_le_add (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * b)) hl.le)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t * l)) hb)
  have hbase : l + b ≤ l * Real.exp (t * b) + b * Real.exp (-t * l) := by
    calc
      _ = l * (t * b + 1) + b * (-t * l + 1) := by ring
      _ ≤ _ := hlin
  have h := mul_le_mul_of_nonneg_left hbase (Real.exp_nonneg (-t * b))
  have hr : Real.exp (-t * b) * (l * Real.exp (t * b) + b * Real.exp (-t * l)) =
      l + b * Real.exp (-t * (l + b)) := by
    calc
      _ = l * (Real.exp (-t * b) * Real.exp (t * b)) +
          b * (Real.exp (-t * b) * Real.exp (-t * l)) := by ring
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, show -t * b + t * b = 0 by ring, Real.exp_zero,
          mul_one, show -t * b + -t * l = -t * (l + b) by ring]
  rw [hr] at h
  rw [mul_sub, ← Real.exp_add, show -t * b + -t * l = -t * (l + b) by ring,
    div_mul_eq_mul_div, le_div_iff₀ hp]
  nlinarith

/-- The no-exit form of the local killing bound used in the first case of G.9. -/
theorem evolve_one_le_no_exit (A : Matrix ι ι ℝ) (T : Finset ι)
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ 0)
    (l b : ℝ) (hl : 0 < l) (hb : 0 ≤ b)
    (hkill : ∀ i ∈ T, (∑ j, A i j) ≤ -l)
    (hexit : ∀ i ∈ T, (∑ j ∈ Finset.univ.filter (fun j => j ∉ T), A i j) ≤ b)
    (t : ℝ) (ht : 0 ≤ t) (s : ι) (hs : s ∈ T) :
    evolve A t (fun _ => 1) s ≤ 1 - Real.exp (-t * b) * (1 - Real.exp (-t * l)) :=
  (evolve_one_le_competing_rates A T hA hrow l b hl hb hkill hexit t ht s hs).trans
    (sub_le_sub_left (competing_rates_ge l b hl hb t) 1)

end
end PaperA.FiniteChainExit
-/
-- P1 END PaperA.FiniteChainExit

-- P1 SOURCE PaperA.NativeCodeSpace block
/-
module
public import PaperA.NativeCSSChains
public import PaperA.NativeCorrection
public import PaperA.TorusMembraneBasis
public import PaperA.R1BAlgorithm

/-! The native zero-syndrome space consists of one complex amplitude per
binary membrane class. -/

@[expose] public section
namespace PaperA.NativeCodeSpace

noncomputable section
open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.NativePauli PaperA.NativePauliProducts PaperA.NativeChecks
open PaperA.NativeCheckAlgebra PaperA.NativeCheckActions PaperA.NativeCSSChains
open PaperA.NativeCorrection PaperA.ThermalFrame PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

/-- The simultaneous (+1) eigenspace of the actual native checks. -/
def nativeGroundSpace (hL : 5 ≤ L) : Submodule ℂ (PhysicalConfig (L := L) → ℂ) :=
  ⨅ c : Check (L := L), LinearMap.ker ((nativeStabilizerCheck hL c).mulVecLin - LinearMap.id)

theorem mem_nativeGroundSpace_iff (hL : 5 ≤ L) (v : PhysicalConfig (L := L) → ℂ) :
    v ∈ nativeGroundSpace hL ↔ ∀ c : Check (L := L), nativeStabilizerCheck hL c *ᵥ v = v := by
  simp [nativeGroundSpace, sub_eq_zero]

private theorem zeroSyndromeBit (c : Check (L := L)) :
    syndromeBit zeroSyndrome c = false := by
  cases c <;> simp [syndromeBit, zeroSyndrome]

private theorem nativeCheck_mul_factor_zero (hL : 5 ≤ L) (c : Check (L := L)) :
    nativeStabilizerCheck hL c * stabilizerFactor (nativeStabilizerCheck hL c) false =
      stabilizerFactor (nativeStabilizerCheck hL c) false := by
  simp only [stabilizerFactor, Bool.false_eq_true, ite_false, one_smul,
    Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, nativeStabilizerCheck_mul_self]
  rw [add_comm (nativeStabilizerCheck hL c) 1]

theorem nativeCheck_mul_zeroProjector (hL : 5 ≤ L) (c : Check (L := L)) :
    nativeStabilizerCheck hL c * nativeSyndromeProjector hL zeroSyndrome =
      nativeSyndromeProjector hL zeroSyndrome := by
  rw [nativeSyndromeProjector_split hL zeroSyndrome c, ← Matrix.mul_assoc,
    zeroSyndromeBit, nativeCheck_mul_factor_zero]

private theorem zeroFactor_mulVec_of_fixed (hL : 5 ≤ L) (c : Check (L := L))
    (v : PhysicalConfig (L := L) → ℂ) (hv : nativeStabilizerCheck hL c *ᵥ v = v) :
    stabilizerFactor (nativeStabilizerCheck hL c) false *ᵥ v = v := by
  simp only [stabilizerFactor, Bool.false_eq_true, ite_false, one_smul,
    Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hv]
  rw [smul_add, ← add_smul, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul]

/-- The zero-syndrome projector has precisely the common (+1) eigenspace
as its range. -/
theorem range_nativeZeroProjector (hL : 5 ≤ L) :
    LinearMap.range (nativeSyndromeProjector (L := L) hL zeroSyndrome).mulVecLin =
      nativeGroundSpace hL := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    rw [mem_nativeGroundSpace_iff]
    intro c
    change nativeStabilizerCheck hL c *ᵥ ((nativeSyndromeProjector hL zeroSyndrome) *ᵥ u) = _
    rw [Matrix.mulVec_mulVec, nativeCheck_mul_zeroProjector]
    rfl
  · intro hv
    refine ⟨v, ?_⟩
    have hfixed := (mem_nativeGroundSpace_iff hL v).mp hv
    let F := fun c : Check (L := L) => stabilizerFactor (nativeStabilizerCheck hL c) false
    have hf (cs : List (Check (L := L))) : (cs.map F).prod *ᵥ v = v := by
      induction cs with
      | nil => simp [Matrix.one_mulVec]
      | cons c cs ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [← Matrix.mulVec_mulVec, ih]
        exact zeroFactor_mulVec_of_fixed hL c v (hfixed c)
    change nativeSyndromeProjector hL zeroSyndrome *ᵥ v = v
    unfold nativeSyndromeProjector stabilizerProjector
    simp only [zeroSyndromeBit]
    exact hf _

private theorem xCheck_mulVec (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e)
    (v : PhysicalConfig (L := L) → ℂ) (b : PhysicalConfig (L := L)) :
    (nativeStabilizerCheck hL (Sum.inl e) *ᵥ v) b =
      v (toggleFaces (primalEdgeXSupport e) b) := by
  simp only [nativeStabilizerCheck, ite_eq_left he]
  exact xProduct_mulVec_apply _ v b

private theorem zCheck_mulVec (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e)
    (v : PhysicalConfig (L := L) → ℂ) (b : PhysicalConfig (L := L)) :
    (nativeStabilizerCheck hL (Sum.inr e) *ᵥ v) b =
      coefficientSign (d 4 (dualConfigChain hL b) (edgeKey e)) * v b := by
  simp only [nativeStabilizerCheck, ite_eq_left he, ← zSupport_parity_eq_boundary hL e he]
  exact zProduct_mulVec_apply _ v b

/-- Ground amplitudes are supported on dual cycles and invariant under
the actual X-check translations. -/
theorem nativeGroundSpace_amplitudes (hL : 5 ≤ L) (v : PhysicalConfig (L := L) → ℂ) :
    v ∈ nativeGroundSpace hL ↔
      (∀ b, d 4 (dualConfigChain hL b) ≠ 0 → v b = 0) ∧
      (∀ e : Edge (Fin L), legalEdge e → ∀ b, v (toggleFaces (primalEdgeXSupport e) b) = v b) := by
  rw [mem_nativeGroundSpace_iff]
  constructor
  · intro h
    constructor
    · intro b hcycle
      by_contra hv
      apply hcycle
      apply (dualConfigChain_cycle_iff hL b).mpr
      intro e he
      rw [zSupport_parity_eq_boundary hL e he]
      by_contra hne
      have hb := congrFun (h (Sum.inr e)) b
      rw [zCheck_mulVec hL e he, zmod_two_eq_one_of_ne_zero _ hne, coefficientSign_one] at hb
      have hsign : (-1 : ℂ) * v b = 1 * v b := by simpa only [one_mul] using hb
      have hh := mul_right_cancel₀ hv hsign
      norm_num at hh
    · intro e he b
      simpa only [xCheck_mulVec hL e he] using congrFun (h (Sum.inl e)) b
  · rintro ⟨hzero, hx⟩ c
    cases c with
    | inl e =>
      by_cases he : legalEdge e
      · funext b
        rw [xCheck_mulVec hL e he]
        exact hx e he b
      · simp [nativeStabilizerCheck, he, Matrix.one_mulVec]
    | inr e =>
      by_cases he : legalEdge e
      · funext b
        rw [zCheck_mulVec hL e he]
        by_cases hb : d 4 (dualConfigChain hL b) = 0
        · simp [hb]
        · simp [hzero b hb]
      · simp [nativeStabilizerCheck, he, Matrix.one_mulVec]

private theorem invariant_under_cube_sum (hL : 5 ≤ L) (v : PhysicalConfig (L := L) → ℂ)
    (hx : ∀ e : Edge (Fin L), legalEdge e → ∀ b, v (toggleFaces (primalEdgeXSupport e) b) = v b)
    (S : Finset (Word L 4)) :
    (∀ w ∈ S, degree w = 3) → ∀ a b : PhysicalConfig (L := L),
      dualConfigChain hL b = dualConfigChain hL a + d 4 (∑ w ∈ S, atom w) → v b = v a := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ a b h
    have he : b = a := dualConfigChain_injective hL (by simpa using h)
    rw [he]
  | @insert w S hw ih =>
    intro hS a b h
    obtain ⟨e, he, heq⟩ := exists_xCheckDualCubeWord hL w (hS w (Finset.mem_insert_self _ _))
    let a' := toggleFaces (primalEdgeXSupport e) a
    have ha' : dualConfigChain hL a' = dualConfigChain hL a + d 4 (atom w) := by
      rw [show a' = toggleFaces (primalEdgeXSupport e) a by rfl,
        dualConfigChain_toggle_xCheck hL e he, heq]
    have hstep : dualConfigChain hL b = dualConfigChain hL a' + d 4 (∑ q ∈ S, atom q) := by
      rw [ha', add_assoc, ← map_add, ← Finset.sum_insert hw]
      exact h
    exact (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)) a' b hstep).trans (hx e he a)

/-- The X-check invariances imply invariance under every dual three-boundary. -/
theorem groundAmplitude_eq_of_boundary (hL : 5 ≤ L) (v : PhysicalConfig (L := L) → ℂ)
    (hv : v ∈ nativeGroundSpace hL) (a b : PhysicalConfig (L := L))
    (g : Chain (Word L 4)) (hg : g ∈ grade 3)
    (h : dualConfigChain hL b = dualConfigChain hL a + d 4 g) :
    v b = v a := by
  have hs : (∑ w ∈ g.support, atom w) = g := by
    calc
      (∑ w ∈ g.support, atom w) = ∑ w ∈ g.support, g w • atom w := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [zmod_two_eq_one_of_ne_zero _ (Finsupp.mem_support_iff.mp hw), one_smul]
      _ = g := expand_atoms g
  exact invariant_under_cube_sum hL v ((nativeGroundSpace_amplitudes hL v).mp hv).2
    g.support (fun w hw => hg hw) a b (by rwa [hs])

/-- The six binary membrane coefficients of a configuration. -/
def configMembraneLabel (hL : 5 ≤ L) (b : PhysicalConfig (L := L)) : MembraneDirection → ZMod 2 :=
  fun I => torusP 4 (dualConfigChain hL b) (membraneRepresentative I.val)

theorem groundAmplitude_eq_of_membraneLabel (hL : 5 ≤ L)
    (v : PhysicalConfig (L := L) → ℂ) (hv : v ∈ nativeGroundSpace hL)
    (a b : PhysicalConfig (L := L)) (ha : d 4 (dualConfigChain hL a) = 0)
    (hb : d 4 (dualConfigChain hL b) = 0) (he : configMembraneLabel hL a = configMembraneLabel hL b) :
    v a = v b := by
  have hproject : torusP 4 (dualConfigChain hL a) = torusP 4 (dualConfigChain hL b) := by
    calc
      torusP 4 (dualConfigChain hL a) =
          ∑ I, configMembraneLabel hL a I • coordinateMembraneClass I :=
        torusP_twoChain_expansion _ (dualConfigChain_grade hL a)
      _ = ∑ I, configMembraneLabel hL b I • coordinateMembraneClass I := by rw [he]
      _ = torusP 4 (dualConfigChain hL b) :=
        (torusP_twoChain_expansion _ (dualConfigChain_grade hL b)).symm
  obtain ⟨g, hg, hd⟩ := (torusP_eq_iff_boundary_of_cycles (dualConfigChain_grade hL a)
    (dualConfigChain_grade hL b) ha hb).mp hproject
  symm
  apply groundAmplitude_eq_of_boundary hL v hv a b g hg
  rw [hd, ← add_assoc, ZModModule.add_self, zero_add]

theorem exists_config_for_membraneLabel (hL : 5 ≤ L) (a : MembraneDirection → ZMod 2) :
    ∃ b : PhysicalConfig (L := L),
      d 4 (dualConfigChain hL b) = 0 ∧ configMembraneLabel hL b = a := by
  obtain ⟨c, hc⟩ := membraneCoordinates_surjective L a
  obtain ⟨b, h⟩ := dualConfigChain_surjective_on_grade hL c.property.1
  refine ⟨b, ?_, ?_⟩
  · rw [h]
    exact c.property.2
  · funext I
    change torusP 4 (dualConfigChain hL b) (membraneRepresentative I.val) = a I
    rw [h]
    exact congrFun hc I

/-- Choose one cycle configuration for a membrane label. -/
def membraneLabelConfig (hL : 5 ≤ L) (a : MembraneDirection → ZMod 2) :
    PhysicalConfig (L := L) :=
  (exists_config_for_membraneLabel hL a).choose

theorem membraneLabelConfig_spec (hL : 5 ≤ L) (a : MembraneDirection → ZMod 2) :
    d 4 (dualConfigChain hL (membraneLabelConfig hL a)) = 0 ∧
      configMembraneLabel hL (membraneLabelConfig hL a) = a :=
  (exists_config_for_membraneLabel hL a).choose_spec

/-- Read one amplitude per membrane class. -/
def groundMembraneAmplitudes (hL : 5 ≤ L) :
    nativeGroundSpace (L := L) hL →ₗ[ℂ] (MembraneDirection → ZMod 2) → ℂ where
  toFun v a := v.val (membraneLabelConfig hL a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem groundMembraneAmplitudes_bijective (hL : 5 ≤ L) :
    Function.Bijective (groundMembraneAmplitudes (L := L) hL) := by
  constructor
  · intro u v h
    apply Subtype.ext
    funext b
    by_cases hb : d 4 (dualConfigChain hL b) = 0
    · let a := configMembraneLabel hL b
      let r := membraneLabelConfig hL a
      have hr := membraneLabelConfig_spec hL a
      have hu : u.val b = u.val r :=
        groundAmplitude_eq_of_membraneLabel hL _ u.property b r hb hr.1 hr.2.symm
      have hv : v.val b = v.val r :=
        groundAmplitude_eq_of_membraneLabel hL _ v.property b r hb hr.1 hr.2.symm
      exact hu.trans ((congrFun h a).trans hv.symm)
    · exact (((nativeGroundSpace_amplitudes hL _).mp u.property).1 b hb).trans
        (((nativeGroundSpace_amplitudes hL _).mp v.property).1 b hb).symm
  · intro a
    let v : PhysicalConfig (L := L) → ℂ := fun b =>
      if d 4 (dualConfigChain hL b) = 0 then a (configMembraneLabel hL b) else 0
    have hv : v ∈ nativeGroundSpace hL := by
      apply (nativeGroundSpace_amplitudes hL v).mpr
      constructor
      · intro b hb
        simp [v, hb]
      · intro e he b
        have hs := dualConfigChain_toggle_xCheck hL e he b
        have hd : d 4 (dualConfigChain hL (toggleFaces (primalEdgeXSupport e) b)) =
            d 4 (dualConfigChain hL b) := by
          rw [hs, map_add]
          have hz : d 4 (d 4 (atom (xCheckDualCubeWord e))) = 0 :=
            LinearMap.congr_fun (d_squared (L := L) 4) _
          rw [hz, add_zero]
        have hl : configMembraneLabel hL (toggleFaces (primalEdgeXSupport e) b) =
            configMembraneLabel hL b := by
          funext I
          simp only [configMembraneLabel, hs, map_add]
          rw [torusP_boundary_zero 4 (atom (xCheckDualCubeWord e)), add_zero]
        simp only [v, hd, hl]
    refine ⟨⟨v, hv⟩, ?_⟩
    funext i
    exact ite_eq_left (membraneLabelConfig_spec hL i).1 |>.trans
      (congrArg a (membraneLabelConfig_spec hL i).2)

/-- The physical code space has exactly one independent amplitude per
binary membrane class. -/
def nativeGroundMembraneEquiv (hL : 5 ≤ L) :
    nativeGroundSpace (L := L) hL ≃ₗ[ℂ] (MembraneDirection → ZMod 2) → ℂ :=
  LinearEquiv.ofBijective (groundMembraneAmplitudes hL) (groundMembraneAmplitudes_bijective hL)

/-- The original native zero-syndrome projector has rank 64. -/
theorem nativeZeroProjector_rank (hL : 5 ≤ L) :
    (nativeSyndromeProjector (L := L) hL zeroSyndrome).rank = 64 := by
  change Module.finrank ℂ (LinearMap.range (nativeSyndromeProjector hL zeroSyndrome).mulVecLin) = 64
  rw [range_nativeZeroProjector hL, (nativeGroundMembraneEquiv hL).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, membraneDirection_card]
  decide

/-- All legal syndrome projectors have rank 64. -/
theorem nativeSyndromeProjector_rank64 (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    (nativeSyndromeProjector hL s).rank = 64 :=
  (nativeSyndromeProjector_rank_eq_zero (canonicalR1BShortBranchDataExtension hL) hL s).trans
    (nativeZeroProjector_rank hL)

end
end PaperA.NativeCodeSpace
-/
-- P1 END PaperA.NativeCodeSpace

-- P1 SOURCE PaperA.TorusHomology block
/-
module
public import PaperA.TorusHomotopy
public import PaperA.ProjectionSafety

/-! The periodic cubical projection detects precisely the boundaries among
homogeneous cycles. -/

@[expose] public section
namespace PaperA.Cubical.Grid

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical
open Tile

variable {L : ℕ} [NeZero L]

/-- Projecting a cubical boundary gives zero. -/
theorem torusP_boundary_zero (n : ℕ) (c : Chain (Word L n)) :
    torusP n (d n c) = 0 := by
  induction n with
  | zero => simp [d]
  | succ n ih =>
    apply on_support ((torusP (n + 1)).comp (d (n + 1))) 0 c
    rintro ⟨a, w⟩ _
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, ← cons_atom (n := n) a w]
    cases a with
    | vertex x => rw [d_vertex, p_cons, ih, map_zero]
    | edge x =>
      rw [d_edge, map_add, map_add, p_cons, p_cons, p_cons, ih, map_zero, zero_add]
      exact ZModModule.add_self (cons (vertex 0) (torusP n (atom w)))

/-- The image of the periodic projection consists of cycles. -/
theorem torusP_cycle (n : ℕ) (c : Chain (Word L n)) :
    d n (torusP n c) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply on_support ((d (n + 1)).comp (torusP (n + 1))) 0 c
    rintro ⟨a, w⟩ _
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, ← cons_atom (n := n) a w]
    rw [p_cons, d_circleP, ih, map_zero]

/-- The homotopy retract is idempotent on cycles. -/
theorem torusP_idempotent_of_cycle {n : ℕ} {c : Chain (Word L n)} (hz : d n c = 0) :
    torusP n (torusP n c) = torusP n c := by
  have hh : d n (torusH n c) = c + torusP n c := by
    simpa only [hz, map_zero, add_zero] using torus_homotopy n c
  have hsum : torusP n c + torusP n (torusP n c) = 0 := by
    rw [← map_add, ← hh, torusP_boundary_zero]
  exact add_left_cancel (hsum.trans (ZModModule.add_self (torusP n c)).symm)

/-- Two cycles in degree `q` have the same periodic projection exactly
when their sum is the boundary of a chain in degree `q + 1`. -/
theorem torusP_eq_iff_boundary_of_cycles {n q : ℕ} {c c' : Chain (Word L n)}
    (hc : c ∈ grade q) (hc' : c' ∈ grade q) (hz : d n c = 0) (hz' : d n c' = 0) :
    torusP n c = torusP n c' ↔
      ∃ g ∈ grade (q + 1), d n g = c + c' := by
  constructor
  · intro hp
    have hsum : c + c' ∈ grade q := Submodule.add_mem _ hc hc'
    refine ⟨torusH n (c + c'), torusH_grade hsum, ?_⟩
    have hd : d n (c + c') = 0 := by simp [hz, hz']
    have hp' : torusP n (c + c') = 0 := by
      rw [map_add, hp, ZModModule.add_self]
    simpa only [hd, map_zero, add_zero, hp'] using torus_homotopy n (c + c')
  · rintro ⟨g, _, hg⟩
    have hp : torusP n c + torusP n c' = 0 := by
      rw [← map_add, ← hg, torusP_boundary_zero]
    exact add_right_cancel (hp.trans (ZModModule.add_self (torusP n c')).symm)

/-- The boundary of a homogeneous chain lowers its degree. -/
theorem d_grade {n q : ℕ} {c : Chain (Word L n)} (hc : c ∈ grade (q + 1)) :
    d n c ∈ grade q := by
  rw [← expand_atoms c, map_sum]
  apply Submodule.sum_mem
  intro w hw
  rw [map_smul]
  apply Submodule.smul_mem
  intro v hv
  have h := d_support_degree w v hv
  have hq : degree w = q + 1 := hc hw
  show degree v = q
  omega

/-- Projecting a homogeneous cycle preserves its degree. -/
theorem torusP_grade_of_cycle {n q : ℕ} {c : Chain (Word L n)}
    (hc : c ∈ grade q) (hz : d n c = 0) : torusP n c ∈ grade q := by
  have hh : d n (torusH n c) = c + torusP n c := by
    simpa only [hz, map_zero, add_zero] using torus_homotopy n c
  have he : c + d n (torusH n c) = torusP n c := by
    rw [hh, ← add_assoc, ZModModule.add_self, zero_add]
  rw [← he]
  exact Submodule.add_mem _ hc (d_grade (torusH_grade hc))

/-- Legal physical face chains encode to homogeneous degree-two words. -/
theorem recode_faces_grade (hL : 5 ≤ L) (c : FC L)
    (hc : ∀ p ∈ c.support, legalFace p) : recode faceKey c ∈ grade 2 := by
  intro w hw
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  have hs := word_shape hL {p.first, p.second} p.shape (by
    simpa [legal, legalFace] using hc p hp)
  show degree (faceKey p) = 2
  rw [degree_dirs, faceKey, hs.1]
  simp [p.ordered.ne]

/-- The degree-two periodic projection classifies physical face cycles
modulo the boundaries of physical three-chains. -/
theorem physical_faceCycles_same_projection_iff (hL : 5 ≤ L) (c c' : FC L)
    (hc : ∀ p ∈ c.support, legalFace p) (hc' : ∀ p ∈ c'.support, legalFace p)
    (hz : boundary₂ c = 0) (hz' : boundary₂ c' = 0) :
    torusP 4 (recode faceKey c) = torusP 4 (recode faceKey c') ↔
      ∃ g : Chain (Word L 4), g ∈ grade 3 ∧ physicalBoundary₃ g = c + c' := by
  have hd : d 4 (recode faceKey c) = 0 := by rw [d_faces c hc, hz, map_zero]
  have hd' : d 4 (recode faceKey c') = 0 := by rw [d_faces c' hc', hz', map_zero]
  rw [torusP_eq_iff_boundary_of_cycles (recode_faces_grade hL c hc)
    (recode_faces_grade hL c' hc') hd hd']
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, ?_⟩
    change faceCoordinates (d 4 g) = c + c'
    simpa only [map_add, physical_roundtrip hL hc, physical_roundtrip hL hc'] using
      congrArg faceCoordinates he
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, ?_⟩
    rw [← map_add, ← he]
    exact (face_roundtrip hL (d 4 g) (d_grade hg)).symm

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.TorusHomology
