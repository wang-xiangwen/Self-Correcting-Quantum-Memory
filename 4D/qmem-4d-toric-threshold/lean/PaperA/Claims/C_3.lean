module

public import PaperA.NativeFiberWordComparison

/-!
# C.3 · Logical-fiber comparison by physical face words

Paper label: lem:fiber-paths.

Checked Lean declarations:
- `PaperA.LowTemperature.native_logical_fiber_comparison`
- `PaperA.LowTemperature.native_logical_fiber_comparison_complex`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.NativeFiberWordComparison block
/-
module

public import PaperA.NativeLowTemperatureFiberPaths
import Mathlib.Algebra.Field.ZMod

/-! Appendix C.3. Path congestion counts positions in the physical words,
with arbitrary lengths and repeated coupling labels. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Cubical.Grid
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.CompletePauliLift

variable {L : ℕ} [NeZero L]

/-- Number of positions with the given single-face label across the words. -/
def faceWordMultiplicity {J : Type*} [Fintype J] (length : J → ℕ)
    (word : J → ℕ → SingleFaceLabel L) (a : SingleFaceLabel L) : ℕ :=
  ∑ j, ((Finset.range (length j)).filter fun i => word j i = a).card

set_option maxHeartbeats 1300000 in
/-- The comparison of the two forms in C.3, retaining all occurrences
of an original coupling label in the congestion bound. -/
theorem logical_reference_form_le_of_face_word_multiplicity {J : Type*} [Fintype J]
    (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : CompletePauliLift.Rates L) (g Δ : ℝ)
    (hg : 0 < g) (floor : ∀ x a, g ≤ CompletePauliLift.rate hL wX wZ r x a)
    (u : J → logicalKernel hL) (word : J → ℕ → SingleFaceLabel L) (length : J → ℕ)
    (N M : ℕ) (size : ∀ j, length j ≤ N)
    (ends : ∀ j, faceWordPrefix hL (word j) (length j) = (u j).val)
    (multiplicity : ∀ a, faceWordMultiplicity length word a ≤ M)
    (rise : ∀ j i, i < length j → ∀ x,
      syndromeEnergy wX wZ (syndrome hL (x + faceWordPrefix hL (word j) i)) -
        syndromeEnergy wX wZ (syndrome hL x) ≤ Δ)
    (f : PauliClass L → ℝ) :
    logicalReferenceForm hL wX wZ u f ≤
      (N : ℝ) * ((M : ℝ) * (Real.exp Δ / g)) * dirichletForm hL wX wZ r f := by
  let ν := weight hL wX wZ
  let q := CompletePauliLift.rate hL wX wZ r
  let S := PauliClass L × J
  let T := PauliClass L × SingleFaceLabel L
  letI : DecidableEq T := Classical.decEq T
  let P (j : J) (i : ℕ) := faceWordPrefix hL (word j) i
  let atState (s : S) (i : ℕ) := s.1 + P s.2 i
  let target (s : S) (i : ℕ) : T := (atState s i, word s.2 i)
  let W (p : T) := ν p.1 * q p.1 p.2
  let cost (p : T) := (f (move hL p.2 p.1) - f p.1)^2
  let cap (p : T) := (Real.exp Δ / g) * W p
  have cap_nonneg (p : T) : 0 ≤ cap p :=
    mul_nonneg (div_nonneg (Real.exp_nonneg _) hg.le)
      (mul_nonneg (weight_pos hL wX wZ _).le (hg.le.trans (floor _ _)))
  have step (s : S) (i : ℕ) (_ : i < length s.2) :
      ‖f (atState s (i+1)) - f (atState s i)‖^2 = cost (target s i) := by
    rw [Real.norm_eq_abs, sq_abs]
    change (f (s.1 + faceWordPrefix hL (word s.2) (i+1)) - f (atState s i))^2 = _
    rw [faceWordPrefix, Finset.sum_range_succ, ← add_assoc]
    rfl
  have atPosition (p : T) (j : J) (i : ℕ) (hi : i < length j) :
      (∑ x : PauliClass L, if target (x,j) i = p then ν x else 0) ≤
        if word j i = p.2 then cap p else 0 := by
    by_cases label : word j i = p.2
    · let start := p.1 - P j i
      have dest : start + P j i = p.1 := sub_add_cancel _ _
      have hit : target (start,j) i = p := Prod.ext dest label
      rw [ite_eq_left label, Finset.sum_eq_single start]
      · rw [ite_eq_left hit]
        have ratio := weight_le_exp_mul_of_energy_difference hL wX wZ start p.1 Δ (by
          rw [← dest]
          exact rise j i hi start)
        have rateRatio : 1 ≤ q p.1 p.2 / g :=
          (le_div_iff₀ hg).2 (by simpa only [one_mul] using floor p.1 p.2)
        calc
          _ ≤ Real.exp Δ * ν p.1 := ratio
          _ ≤ (Real.exp Δ * ν p.1) * (q p.1 p.2 / g) :=
            le_mul_of_one_le_right
              (mul_nonneg (Real.exp_nonneg _) (weight_pos hL wX wZ _).le) rateRatio
          _ = cap p := by dsimp [cap,W]; ring
      · intro x _ ne
        apply ite_eq_right
        intro hx
        have eq : x + P j i = start + P j i := (congrArg Prod.fst hx).trans dest.symm
        exact ne (add_right_cancel eq)
      · simp
    · rw [ite_eq_right label]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro x _
      exact ite_eq_right (fun hx => label (congrArg Prod.snd hx))
  have congestion (p : T) :
      (∑ s : S, ∑ i ∈ Finset.range (length s.2), if target s i = p then ν s.1 else 0) ≤
        ((M : ℝ) * (Real.exp Δ / g)) * W p := by
    let term (x : PauliClass L) (j : J) (i : ℕ) : ℝ :=
      if target (x,j) i = p then ν x else 0
    change (∑ s : PauliClass L × J, ∑ i ∈ Finset.range (length s.2), term s.1 s.2 i) ≤ _
    rw [Fintype.sum_prod_type
      (fun s : PauliClass L × J => ∑ i ∈ Finset.range (length s.2), term s.1 s.2 i),
      Finset.sum_comm]
    calc
      _ = ∑ j, ∑ i ∈ Finset.range (length j), ∑ x : PauliClass L, term x j i :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ ∑ j, ∑ i ∈ Finset.range (length j), if word j i = p.2 then cap p else 0 :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum
          (fun i hi => atPosition p j i (Finset.mem_range.mp hi)))
      _ = (faceWordMultiplicity length word p.2 : ℝ) * cap p := by
        unfold faceWordMultiplicity
        rw [Nat.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * cap p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast multiplicity p.2) (cap_nonneg p)
      _ = _ := by dsimp [cap]; rw [mul_assoc]
  have cmp := PaperA.weightedPaths_le_of_congestion (fun s : S => length s.2) N
    (fun s => size s.2) (fun s i => f (atState s i)) target (fun s => ν s.1)
    (fun _ => (weight_pos hL wX wZ _).le) W cost (fun _ => sq_nonneg _)
    ((M : ℝ) * (Real.exp Δ / g)) step congestion
  have zero (s : S) : atState s 0 = s.1 := by simp [atState,P,faceWordPrefix]
  have dst (s : S) : atState s (length s.2) = s.1 + (u s.2).val := by
    change s.1 + faceWordPrefix hL (word s.2) (length s.2) = _
    rw [ends]
  simp only [dst,zero,Real.norm_eq_abs,sq_abs] at cmp
  change (∑ s : PauliClass L × J, _) ≤ _ * ∑ p : PauliClass L × SingleFaceLabel L, _ at cmp
  rw [Fintype.sum_prod_type
    (fun s : PauliClass L × J => ν s.1*(f (s.1+(u s.2).val)-f s.1)^2),
    Fintype.sum_prod_type (fun p : PauliClass L × SingleFaceLabel L => W p * cost p)] at cmp
  change (∑ x : PauliClass L, ∑ j : J, ν x * (f (x+(u j).val)-f x)^2) ≤
    (N : ℝ) * ((M : ℝ) * (Real.exp Δ / g)) *
      (∑ x : PauliClass L, ∑ a : SingleFaceLabel L, ν x * q x a * (f (move hL a x)-f x)^2) at cmp
  unfold logicalReferenceForm dirichletForm
  linarith

/-- C.3 for the complete physical chain. The twelve independent logical
translations determine the reference gap. The hypotheses allow repeated
coupling labels and different word lengths. -/
theorem native_logical_fiber_comparison (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : CompletePauliLift.Rates L) (g Δ : ℝ)
    (hg : 0 < g) (floor : ∀ x a, g ≤ CompletePauliLift.rate hL wX wZ r x a)
    (u : Fin 12 → logicalKernel hL) (independent : LinearIndependent (ZMod 2) u)
    (word : Fin 12 → ℕ → SingleFaceLabel L) (length : Fin 12 → ℕ) (N M : ℕ)
    (size : ∀ j, length j ≤ N)
    (ends : ∀ j, faceWordPrefix hL (word j) (length j) = (u j).val)
    (multiplicity : ∀ a, faceWordMultiplicity length word a ≤ M)
    (rise : ∀ j i, i < length j → ∀ x,
      syndromeEnergy wX wZ (syndrome hL (x + faceWordPrefix hL (word j) i)) -
        syndromeEnergy wX wZ (syndrome hL x) ≤ Δ)
    (f : PauliClass L → ℝ) (center : logicalAverage hL f = 0) :
    (2*g/((N : ℝ)*(M : ℝ)))*Real.exp (-Δ) * weightedNormSq hL wX wZ f ≤
      dirichletForm hL wX wZ r f := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have dimension : Module.finrank (ZMod 2) (logicalKernel hL) = 12 := by
    rw [Module.finrank_eq_card_basis (PaperA.LogicalSignDecomposition.logicalMembraneBasis hL),
      Fintype.card_sum, membraneDirection_card]
  have spans : Submodule.span (ZMod 2) (Set.range u) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank (K := ZMod 2) (V := logicalKernel hL)
      (b := u) independent (by rw [dimension, Fintype.card_fin])
  have nonemptyWord : 0 < length 0 := by
    by_contra! empty
    have hz : length 0 = 0 := by omega
    apply independent.ne_zero 0
    apply Subtype.ext
    have eq := ends 0
    rw [hz] at eq
    simpa [faceWordPrefix] using eq.symm
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (nonemptyWord.trans_le (size 0))
  have hM : 0 < (M : ℝ) := by
    apply Nat.cast_pos.mpr
    let a := word 0 0
    have positive : 0 < ((Finset.range (length 0)).filter (fun i => word 0 i = a)).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr nonemptyWord, rfl⟩⟩
    have oneWord :
        ((Finset.range (length 0)).filter (fun i => word 0 i = a)).card ≤ faceWordMultiplicity length word a :=
      Finset.single_le_sum (fun j _ => Nat.zero_le
        (((Finset.range (length j)).filter (fun i => word j i = a)).card)) (Finset.mem_univ 0)
    exact positive.trans_le (oneWord.trans (multiplicity a))
  have h := (logical_reference_gap_two hL wX wZ u spans f center).trans
    (logical_reference_form_le_of_face_word_multiplicity hL wX wZ r g Δ hg floor
      u word length N M size ends multiplicity rise f)
  have hc : 0 < (N : ℝ)*((M : ℝ)*(Real.exp Δ/g)) :=
    mul_pos hN (mul_pos hM (div_pos (Real.exp_pos _) hg))
  have hdiv : 2*weightedNormSq hL wX wZ f / ((N : ℝ)*((M : ℝ)*(Real.exp Δ/g))) ≤
      dirichletForm hL wX wZ r f := (div_le_iff₀ hc).2 (by simpa only [mul_comm] using h)
  convert hdiv using 1
  rw [Real.exp_neg]
  field_simp [hN.ne', hM.ne', hg.ne', (Real.exp_pos Δ).ne']

/-- The paper's complex Hilbert-space version of C.3 on the orthogonal
complement of the syndrome functions. -/
theorem native_logical_fiber_comparison_complex (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : CompletePauliLift.Rates L) (g Δ : ℝ)
    (hg : 0 < g) (floor : ∀ x a, g ≤ CompletePauliLift.rate hL wX wZ r x a)
    (u : Fin 12 → logicalKernel hL) (independent : LinearIndependent (ZMod 2) u)
    (word : Fin 12 → ℕ → SingleFaceLabel L) (length : Fin 12 → ℕ) (N M : ℕ)
    (size : ∀ j, length j ≤ N)
    (ends : ∀ j, faceWordPrefix hL (word j) (length j) = (u j).val)
    (multiplicity : ∀ a, faceWordMultiplicity length word a ≤ M)
    (rise : ∀ j i, i < length j → ∀ x,
      syndromeEnergy wX wZ (syndrome hL (x + faceWordPrefix hL (word j) i)) -
        syndromeEnergy wX wZ (syndrome hL x) ≤ Δ)
    (f : PauliClass L → ℂ) (center : ∀ s, (∑ x : SyndromeFiber hL s, f x.val) = 0) :
    (2*g/((N : ℝ)*(M : ℝ)))*Real.exp (-Δ) *
        (∑ x, weight hL wX wZ x * ‖f x‖^2) ≤
      (1/2 : ℝ) * ∑ x, ∑ a : SingleFaceLabel L,
        weight hL wX wZ x * CompletePauliLift.rate hL wX wZ r x a *
          ‖f (move hL a x) - f x‖^2 := by
  let re := fun x => (f x).re
  let im := fun x => (f x).im
  have centeredRe : logicalAverage hL re = 0 := by
    funext x
    have h := congrArg Complex.re (center (syndrome hL x))
    rw [Complex.re_sum, Complex.zero_re] at h
    rw [logicalAverage_eq_fiber_average]
    change (4096 : ℝ)⁻¹ * (∑ y : SyndromeFiber hL (syndrome hL x), (f y.val).re) = 0
    rw [h, mul_zero]
  have centeredIm : logicalAverage hL im = 0 := by
    funext x
    have h := congrArg Complex.im (center (syndrome hL x))
    rw [Complex.im_sum, Complex.zero_im] at h
    rw [logicalAverage_eq_fiber_average]
    change (4096 : ℝ)⁻¹ * (∑ y : SyndromeFiber hL (syndrome hL x), (f y.val).im) = 0
    rw [h, mul_zero]
  have normSplit (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, pow_two]
  have splitNorm :
      (∑ x, weight hL wX wZ x * ‖f x‖^2) =
        weightedNormSq hL wX wZ re + weightedNormSq hL wX wZ im := by
    simp only [normSplit, mul_add, Finset.sum_add_distrib, weightedNormSq, re, im]
  have splitForm :
      (1/2 : ℝ) * (∑ x, ∑ a : SingleFaceLabel L,
        weight hL wX wZ x * CompletePauliLift.rate hL wX wZ r x a *
          ‖f (move hL a x) - f x‖^2) =
        dirichletForm hL wX wZ r re + dirichletForm hL wX wZ r im := by
    simp only [normSplit, Complex.sub_re, Complex.sub_im, mul_add, Finset.sum_add_distrib,
      dirichletForm, re, im]
  rw [splitNorm, splitForm, mul_add]
  exact add_le_add
    (native_logical_fiber_comparison hL wX wZ r g Δ hg floor u independent word length
      N M size ends multiplicity rise re centeredRe)
    (native_logical_fiber_comparison hL wX wZ r g Δ hg floor u independent word length
      N M size ends multiplicity rise im centeredIm)

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeFiberWordComparison

-- P1 SOURCE PaperA.NativeLowTemperatureFiberPaths block
/-
module

public import PaperA.NativeLowTemperatureFiberReference
public import PaperA.WeightedPaths

/-! Translate each word prefix in the exact Pauli quotient. The injection
of the word positions into physical coupling labels gives congestion one. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.CompletePauliLift

variable {L : ℕ} [NeZero L]

def faceWordPrefix (hL : 5 ≤ L) (word : ℕ → SingleFaceLabel L) (n : ℕ) : PauliClass L :=
  ∑ i ∈ Finset.range n, labelClass hL (word i)

theorem weight_le_exp_mul_of_energy_difference (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (x y : PauliClass L) (Δ : ℝ)
    (rise : syndromeEnergy wX wZ (syndrome hL y) - syndromeEnergy wX wZ (syndrome hL x) ≤ Δ) :
    weight hL wX wZ x ≤ Real.exp Δ * weight hL wX wZ y := by
  let E (z : PauliClass L) := syndromeEnergy wX wZ (syndrome hL z)
  have ex : Real.exp (- E x) ≤ Real.exp Δ * Real.exp (- E y) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    dsimp [E]
    linarith
  have he := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right ex (syndromePartitionFunction_pos wX wZ).le)
    (by norm_num : (0 : ℝ) ≤ 4096)
  simpa only [weight,syndromeGibbsWeight,gibbsWeight, mul_div_assoc,E] using he

theorem logical_reference_form_le_of_face_words {J : Type*} [Fintype J]
    (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : CompletePauliLift.Rates L) (g Δ : ℝ)
    (hg : 0 < g) (floor : ∀ x a, g ≤ CompletePauliLift.rate hL wX wZ r x a)
    (u : J → logicalKernel hL) (word : J → ℕ → SingleFaceLabel L) (N : ℕ)
    (ends : ∀ j, faceWordPrefix hL (word j) N = (u j).val)
    (unique : ∀ j k i l, i < N → l < N → word j i = word k l → j = k ∧ i = l)
    (rise : ∀ j i, i < N → ∀ x,
      syndromeEnergy wX wZ (syndrome hL (x + faceWordPrefix hL (word j) i)) -
        syndromeEnergy wX wZ (syndrome hL x) ≤ Δ)
    (f : PauliClass L → ℝ) :
    logicalReferenceForm hL wX wZ u f ≤
      (N : ℝ) * (Real.exp Δ / g) * dirichletForm hL wX wZ r f := by
  let ν := weight hL wX wZ
  let q := CompletePauliLift.rate hL wX wZ r
  let P (j : J) (i : ℕ) := faceWordPrefix hL (word j) i
  let S := PauliClass L × J
  let T := PauliClass L × SingleFaceLabel L
  letI : DecidableEq T := Classical.decEq T
  let atState (s : S) (i : ℕ) := s.1 + P s.2 i
  let target (s : S) (i : ℕ) : T := (atState s i,word s.2 i)
  let W (p : T) := ν p.1*q p.1 p.2
  let cost (p : T) := (f (move hL p.2 p.1)-f p.1)^2
  have hstep (s : S) (i : ℕ) (_ : i < N) :
      ‖f (atState s (i+1)) - f (atState s i)‖^2 = cost (target s i) := by
    rw [Real.norm_eq_abs,sq_abs]
    change (f (s.1 + faceWordPrefix hL (word s.2) (i+1)) - f (atState s i))^2 = _
    rw [faceWordPrefix,Finset.sum_range_succ,← add_assoc]
    rfl
  have hcong (p : T) :
      (∑ s : S, ∑ i ∈ Finset.range N, if target s i = p then ν s.1 else 0) ≤
        (Real.exp Δ / g) * W p := by
    by_cases occurs : ∃ s : S, ∃ i < N, target s i = p
    · obtain ⟨s₀,i₀,hi₀,hp₀⟩ := occurs
      have uniq (s : S) (i : ℕ) (hi : i < N) (hit : target s i = p) :
          s = s₀ ∧ i = i₀ := by
        have eq := hit.trans hp₀.symm
        obtain ⟨jEq,iEq⟩ := unique s.2 s₀.2 i i₀ hi hi₀ (congrArg Prod.snd eq)
        have eqX : s.1 + P s.2 i = s₀.1 + P s₀.2 i₀ := congrArg Prod.fst eq
        rw [jEq,iEq] at eqX
        exact ⟨Prod.ext (add_right_cancel eqX) jEq,iEq⟩
      have sumEq :
          (∑ s : S, ∑ i ∈ Finset.range N, if target s i = p then ν s.1 else 0) = ν s₀.1 := by
        rw [Finset.sum_eq_single s₀]
        · rw [Finset.sum_eq_single i₀]
          · simp [hp₀]
          · intro i hi ne
            exact ite_eq_right (fun hit => ne (uniq s₀ i (Finset.mem_range.mp hi) hit).2)
          · exact fun hn => (hn (Finset.mem_range.mpr hi₀)).elim
        · intro s _ ne
          apply Finset.sum_eq_zero
          intro i hi
          exact ite_eq_right (fun hit => ne (uniq s i (Finset.mem_range.mp hi) hit).1)
        · simp
      rw [sumEq,← hp₀]
      have h := weight_le_exp_mul_of_energy_difference hL wX wZ s₀.1 (atState s₀ i₀) Δ
        (rise s₀.2 i₀ hi₀ s₀.1)
      refine h.trans ?_
      change Real.exp Δ * ν (atState s₀ i₀) ≤
        (Real.exp Δ / g) * (ν (atState s₀ i₀) * q (atState s₀ i₀) (word s₀.2 i₀))
      have factor : 1 ≤ q (atState s₀ i₀) (word s₀.2 i₀) / g :=
        (le_div_iff₀ hg).2 (by simpa using floor (atState s₀ i₀) (word s₀.2 i₀))
      calc
        _ ≤ (Real.exp Δ * ν (atState s₀ i₀)) *
            (q (atState s₀ i₀) (word s₀.2 i₀) / g) := le_mul_of_one_le_right
          (mul_nonneg (Real.exp_nonneg _) (weight_pos hL wX wZ _).le) factor
        _ = _ := by ring
    · push Not at occurs
      have zero : (∑ s : S, ∑ i ∈ Finset.range N, if target s i = p then ν s.1 else 0) = 0 :=
        Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i hi =>
          ite_eq_right (occurs s i (Finset.mem_range.mp hi))
      rw [zero]
      exact mul_nonneg (div_nonneg (Real.exp_nonneg _) hg.le)
        (mul_nonneg (weight_pos hL wX wZ _).le (hg.le.trans (floor _ _)))
  have cmp := PaperA.weightedPaths_le_of_congestion (fun _ : S => N) N (fun _ => le_rfl)
    (fun s i => f (atState s i)) target (fun s => ν s.1) (fun _ => (weight_pos hL wX wZ _).le)
    W cost (fun _ => sq_nonneg _) (Real.exp Δ / g) hstep hcong
  have zero (s : S) : atState s 0 = s.1 := by simp [atState,P,faceWordPrefix]
  have dst (s : S) : atState s N = s.1 + (u s.2).val := by
    change s.1 + faceWordPrefix hL (word s.2) N = _
    rw [ends]
  simp only [dst,zero,Real.norm_eq_abs,sq_abs] at cmp
  change (∑ s : PauliClass L × J, _) ≤ _ * ∑ p : PauliClass L × SingleFaceLabel L, _ at cmp
  rw [Fintype.sum_prod_type (fun s : PauliClass L × J =>
    ν s.1*(f (s.1+(u s.2).val)-f s.1)^2),
    Fintype.sum_prod_type (fun p : PauliClass L × SingleFaceLabel L => W p * cost p)] at cmp
  change (∑ x : PauliClass L, ∑ j : J, ν x * (f (x+(u j).val)-f x)^2) ≤
    (N : ℝ) * (Real.exp Δ / g) *
      (∑ x : PauliClass L, ∑ a : SingleFaceLabel L, ν x * q x a * (f (move hL a x)-f x)^2) at cmp
  unfold logicalReferenceForm dirichletForm
  linarith

theorem native_fiber_gap_of_face_words {J : Type*} [Fintype J]
    (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : CompletePauliLift.Rates L) (g Δ : ℝ)
    (hg : 0 < g) (floor : ∀ x a, g ≤ CompletePauliLift.rate hL wX wZ r x a)
    (u : J → logicalKernel hL) (spans : Submodule.span (ZMod 2) (Set.range u) = ⊤)
    (word : J → ℕ → SingleFaceLabel L) (N : ℕ) (hN : 0 < N)
    (ends : ∀ j, faceWordPrefix hL (word j) N = (u j).val)
    (unique : ∀ j k i l, i < N → l < N → word j i = word k l → j = k ∧ i = l)
    (rise : ∀ j i, i < N → ∀ x,
      syndromeEnergy wX wZ (syndrome hL (x + faceWordPrefix hL (word j) i)) -
        syndromeEnergy wX wZ (syndrome hL x) ≤ Δ)
    (f : PauliClass L → ℝ) (center : logicalAverage hL f = 0) :
    (2*g/(N : ℝ))*Real.exp (-Δ) * weightedNormSq hL wX wZ f ≤
      dirichletForm hL wX wZ r f := by
  have h := (logical_reference_gap_two hL wX wZ u spans f center).trans
    (logical_reference_form_le_of_face_words hL wX wZ r g Δ hg floor u word N ends unique rise f)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc : 0 < (N : ℝ) * (Real.exp Δ / g) :=
    mul_pos hN' (div_pos (Real.exp_pos _) hg)
  have hdiv : 2 * weightedNormSq hL wX wZ f / ((N : ℝ)*(Real.exp Δ/g)) ≤
      dirichletForm hL wX wZ r f := (div_le_iff₀ hc).2 (by simpa only [mul_comm] using h)
  convert hdiv using 1
  rw [Real.exp_neg]
  field_simp [hN'.ne',hg.ne',(Real.exp_pos Δ).ne']
  <;> ring

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureFiberPaths

-- P1 SOURCE PaperA.NativeLowTemperatureFiberReference block
/-
module

public import PaperA.CompletePauliFiberDecay
public import PaperA.FiniteCayleyGap
public import PaperA.LogicalSignDecomposition

/-! The reference translations preserve the actual Gibbs fibers.
On the kernel of logical averaging their Dirichlet form has gap two. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.CompletePauliLift
open PaperA.FiniteCayleyGap

variable {L : ℕ} [NeZero L]

def logicalReferenceForm {J : Type*} [Fintype J] (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (u : J → logicalKernel hL) (f : PauliClass L → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ x, ∑ j, weight hL wX wZ x * (f (x + (u j).val) - f x)^2

private theorem weighted_sum_kernel_translate (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (g : PauliClass L → ℝ) (k : logicalKernel hL) :
    (∑ x, weight hL wX wZ x * g (x+k.val)) = ∑ x, weight hL wX wZ x * g x := by
  have invariant (x : PauliClass L) : weight hL wX wZ (x+k.val) = weight hL wX wZ x := by
    unfold weight
    rw [syndrome_add_kernel]
  have changeVars := Equiv.sum_comp (Equiv.addRight k.val) (fun x => weight hL wX wZ x * g x)
  change (∑ x, weight hL wX wZ (x+k.val) * g (x+k.val)) = _ at changeVars
  simpa only [invariant] using changeVars

private theorem sum_kernel_shifts (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (g : PauliClass L → ℝ) :
    (∑ x, weight hL wX wZ x * ∑ k : logicalKernel hL, g (x+k.val)) =
      (4096 : ℝ) * ∑ x, weight hL wX wZ x * g x := by
  have card : Fintype.card (logicalKernel hL) = 4096 :=
    Nat.card_eq_fintype_card.symm.trans (logicalKernel_card hL)
  calc
    _ = ∑ x, ∑ k : logicalKernel hL, weight hL wX wZ x * g (x+k.val) := by
      simp only [Finset.mul_sum]
    _ = ∑ k : logicalKernel hL, ∑ x, weight hL wX wZ x * g (x+k.val) := Finset.sum_comm
    _ = ∑ _k : logicalKernel hL, ∑ x, weight hL wX wZ x * g x :=
      Finset.sum_congr rfl fun k _ => weighted_sum_kernel_translate hL wX wZ g k
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card]; norm_num

theorem logical_reference_gap_two {J : Type*} [Fintype J] (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (u : J → logicalKernel hL)
    (spans : Submodule.span (ZMod 2) (Set.range u) = ⊤)
    (f : PauliClass L → ℝ) (center : logicalAverage hL f = 0) :
    2 * weightedNormSq hL wX wZ f ≤ logicalReferenceForm hL wX wZ u f := by
  let ν := weight hL wX wZ
  let a (x : PauliClass L) := f x ^ 2
  let b (x : PauliClass L) (j : J) := (f (x+(u j).val) - f x)^2
  have localGap (x : PauliClass L) :
      2 * (∑ k : logicalKernel hL, a (x+k.val)) ≤
        (1/2 : ℝ) * ∑ k : logicalKernel hL, ∑ j, b (x+k.val) j := by
    let F (k : logicalKernel hL) := f (x+k.val)
    have mean : uniformMean F = 0 := by
      have card : Fintype.card (logicalKernel hL) = 4096 :=
        Nat.card_eq_fintype_card.symm.trans (logicalKernel_card hL)
      have hc := congrFun center x
      simp only [logicalAverage, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_apply, translate, LinearMap.funLeft_apply, Pi.zero_apply] at hc
      simpa [uniformMean,card,F,div_eq_mul_inv,mul_comm] using hc
    have h := uniformCayley_gap_two u spans F
    simp only [mean,sub_zero,unitJumpSq,F,Submodule.coe_add,← add_assoc] at h
    rw [Finset.sum_comm]
    exact h
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (PauliClass L))) fun x _ =>
    mul_le_mul_of_nonneg_left (localGap x) (weight_pos hL wX wZ x).le
  have lhs :
      (∑ x, ν x * (2 * ∑ k : logicalKernel hL, a (x+k.val))) =
        2 * (4096 * weightedNormSq hL wX wZ f) := by
    simp only [mul_left_comm (ν _) 2, ← Finset.mul_sum]
    rw [show (∑ x, ν x * ∑ k : logicalKernel hL, a (x+k.val)) =
      (4096 : ℝ) * ∑ x, ν x * a x from sum_kernel_shifts hL wX wZ a]
    rfl
  have rhs :
      (∑ x, ν x * ((1/2 : ℝ) * ∑ k : logicalKernel hL, ∑ j, b (x+k.val) j)) =
        4096 * logicalReferenceForm hL wX wZ u f := by
    simp only [mul_left_comm (ν _) (1/2 : ℝ), ← Finset.mul_sum]
    rw [show (∑ x, ν x * ∑ k : logicalKernel hL, ∑ j, b (x+k.val) j) =
      (4096 : ℝ) * ∑ x, ν x * ∑ j, b x j from sum_kernel_shifts hL wX wZ (fun x => ∑ j, b x j)]
    change (1/2 : ℝ) * (4096 * ∑ x, ν x * ∑ j, b x j) =
      4096 * ((1/2 : ℝ) * ∑ x, ∑ j, ν x * b x j)
    simp only [Finset.mul_sum]
    ring
  change _ ≤ _ at h
  rw [← show ν = weight hL wX wZ from rfl, lhs, rhs] at h
  linarith

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureFiberReference
