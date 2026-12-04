module

public import PaperA.CoordinatePairSurvival
public import PaperA.PairChainSurvival

/-!
# G.9 · Uniform survival bound

Paper label: ae:prop:survival.

Checked Lean declarations:
- `PaperA.CoordinatePairSurvival.uniformSurvival`
- `PaperA.PairChainSurvival.uniformSurvival_native`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.CoordinatePairSurvival block
/-
module

public import PaperA.PairSurvivalModel
public import PaperA.SurvivalGeometry

/-! Appendix G in signed primal and dual cell coordinates. The state space
is the image of the face boundary over F₂, and is closed under all label
updates. No matrix representation of the physical qubits is needed. -/

@[expose] public section
namespace PaperA.CoordinatePairSurvival
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator Nat symmDiff
open PaperA.Cubical PaperA.Incidence PaperA.SurvivalGeometry PaperA.LocalAgreement
open PaperA.PairChainSurvival PaperA.FiniteBlockMajorant PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

/-- The boundary of an elementary face, in the coordinates of its sector. -/
def faceBoundaryChain (a : CouplingIndex L) : Chain (CheckIndex L) :=
  ∑ e ∈ couplingBoundary a, atom e

theorem faceBoundaryChain_support (a : CouplingIndex L) :
    (faceBoundaryChain a).support = couplingBoundary a := by
  ext e
  simp [faceBoundaryChain, Finset.sum_apply', Finsupp.mem_support_iff, atom,
    Finsupp.single_apply]

/-- The joint boundary operator, on two disjoint copies of the periodic
face chain group. -/
def boundary : Chain (CouplingIndex L) →ₗ[ZMod 2] Chain (CheckIndex L) :=
  Finsupp.linearCombination (ZMod 2) faceBoundaryChain

/-- Legal syndromes are exactly the boundaries of finite face chains. -/
abbrev Syndrome (L : ℕ) [NeZero L] := LinearMap.range (boundary (L := L))

noncomputable instance : Fintype (Syndrome L) := Fintype.ofFinite _

/-- The currently violated checks of a legal coordinate syndrome. -/
def checks (s : Syndrome L) : Finset (CheckIndex L) := s.val.support

/-- Flipping the label adds its boundary, which preserves fillability. -/
def move (a : CouplingIndex L) (s : Syndrome L) : Syndrome L :=
  s + ⟨faceBoundaryChain a, ⟨atom a, by simp [boundary, atom]⟩⟩

theorem checks_move (a : CouplingIndex L) (s : Syndrome L) :
    checks (move a s) = checks s ∆ couplingBoundary a := by
  change (s.val + faceBoundaryChain a).support = _
  rw [support_add_symmDiff, faceBoundaryChain_support]
  ext e
  simp only [checks, Finset.mem_symmDiff]

theorem move_ne_self (hL : 3 ≤ L) (a : CouplingIndex L) (s : Syndrome L) :
    move a s ≠ s := by
  intro he
  have h := checks_move a s
  rw [he, eq_comm, symmDiff_eq_left] at h
  have hc := couplingBoundary_card hL a
  rw [h] at hc
  simp at hc

theorem move_injective_label (hL : 3 ≤ L) (s : Syndrome L) :
    Function.Injective (fun a : CouplingIndex L => move a s) := by
  intro a b hab
  have he := congrArg checks hab
  rw [checks_move, checks_move, symmDiff_right_inj] at he
  by_contra hne
  have hc := couplingBoundary_inter_card_le_one hL hne
  rw [he, Finset.inter_self, couplingBoundary_card hL] at hc
  omega

def localCount (a : CouplingIndex L) (s : Syndrome L) : ℕ :=
  (checks s ∩ couplingBoundary a).card

/-- Agreeing labels retain the original rate and the other labels do
not jump in the pair chain. -/
def jump (w γ : ℝ) (δ s : Syndrome L) (a : CouplingIndex L) : ℝ :=
  if agreesOn a (checks s) (checks δ) then heatBathRate w γ (localCount a s) else 0

def killingRate (w γ : ℝ) (δ s : Syndrome L) (a : CouplingIndex L) : ℝ :=
  if agreesOn a (checks s) (checks δ) then 0 else
    (heatBathRate w γ (localCount a s) +
      heatBathRate w γ ((checks (s + δ) ∩ couplingBoundary a).card)) / 2

def killing (w γ : ℝ) (δ s : Syndrome L) : ℝ :=
  ∑ a, killingRate w γ δ s a

/-- The row generator Gδ minus the diagonal killing rate. -/
def killedGenerator (w γ : ℝ) (δ : Syndrome L) : Matrix (Syndrome L) (Syndrome L) ℝ :=
  rowGenerator (fun s a => move a s) (jump w γ δ) (fun s => (∑ a, jump w γ δ s a) + killing w γ δ s)

theorem killedGenerator_diagonal (hL : 3 ≤ L) (w γ : ℝ) (δ s : Syndrome L) :
    killedGenerator w γ δ s s = -((∑ a, jump w γ δ s a) + killing w γ δ s) := by
  simp [killedGenerator, rowGenerator, move_ne_self hL]

theorem killedGenerator_jump (hL : 3 ≤ L) (w γ : ℝ) (δ s : Syndrome L) (a : CouplingIndex L) :
    killedGenerator w γ δ s (move a s) = jump w γ δ s a := by
  simp only [killedGenerator, rowGenerator, (move_ne_self hL a s).symm, ite_false, sub_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    exact ite_eq_right ((move_injective_label hL s).ne hba)
  · simp

def survival (w γ : ℝ) (δ : Syndrome L) (t : ℝ) (s : Syndrome L) : ℝ :=
  evolve (killedGenerator w γ δ) t (fun _ => 1) s

private theorem killingRate_nonneg (w γ : ℝ) (hγ : 0 < γ)
    (δ s : Syndrome L) (a : CouplingIndex L) : 0 ≤ killingRate w γ δ s a := by
  unfold killingRate
  split
  · exact le_rfl
  · unfold heatBathRate
    positivity

private theorem killing_ge (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (δ s : Syndrome L) (a : CouplingIndex L) (ha : ¬ agreesOn a (checks s) (checks δ)) :
    kw w γ * γ ≤ killing w γ δ s := by
  have hc : checks (s + δ) = checks s ∆ checks δ := by
    change (s.val + δ.val).support = _
    rw [support_add_symmDiff]
    ext e
    simp only [checks, Finset.mem_symmDiff]
  have hn : localCount a s ≠ (checks (s + δ) ∩ couplingBoundary a).card := by
    intro he
    apply ha
    apply (agreesOn_iff_local_counts a (checks s) (checks δ)).mpr
    exact hc ▸ he
  have hrate := heatBath_mean_ge_kw w γ hw hγ hn
  have hlocal : kw w γ * γ ≤ killingRate w γ δ s a := by
    simpa [killingRate, ha] using hrate
  exact hlocal.trans (Finset.single_le_sum (fun b _ => killingRate_nonneg w γ hγ δ s b)
    (Finset.mem_univ a))

private def model (hL : 3 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (δ : Syndrome L) :
    PairSurvivalModel.LocalModel (Syndrome L) (CouplingIndex L) (Finset (CheckIndex L)) w γ where
  observe a s := checks s ∩ couplingBoundary a
  move := move
  neighbors := neighbors
  agrees a s := agreesOn a (checks s) (checks δ)
  jump := jump w γ δ
  killing := killing w γ δ
  agreement_local a s r h := by unfold agreesOn; rw [h]
  move_local a b s r h := by simp_rw [checks_move, inter_symmDiff_update, h]
  move_outside a b s h := by rw [checks_move]; exact restrict_update_of_not_mem_neighbors a b _ h
  neighbors_card := neighbors_card_le_21 hL
  jump_nonneg s a := by
    unfold jump
    split
    · unfold heatBathRate
      positivity
    · exact le_rfl
  jump_le s a := by
    unfold jump
    split
    · exact (heatBathRate_lt w γ hγ _).le
    · exact hγ.le
  jump_ge s a h := by
    rw [jump, ite_eq_left h]
    exact heatBathRate_ge w γ hw.le hγ.le _
  killing_nonneg s := Finset.sum_nonneg fun a _ => killingRate_nonneg w γ hγ δ s a
  killing_ge s a h := killing_ge w γ hw hγ δ s a h

/-- G.9 pointwise, including sizes three and four, for the exact killed
pair chain on the legal coordinate syndromes. -/
theorem uniformSurvival_pointwise (hL : 3 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (δ : Syndrome L) (hδ : δ ≠ 0) :
    (∀ s, survival w γ δ (τ γ) s ≤ 1 - qw w γ) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s, survival w γ δ t s ≤ (1 - qw w γ) ^ Nat.floor (20 * γ * t)) := by
  apply PairSurvivalModel.uniformSurvival (model hL w γ hw hγ δ) hγ
  intro s hagree
  have hδ' : (checks δ).Nonempty := by
    by_contra he
    exact hδ (Subtype.ext (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp he)))
  obtain ⟨a, b, _, _, hbad, hcard⟩ :=
    exists_update_creating_disagreement hL (checks s) (checks δ) hδ' hagree
  refine ⟨a, b, ?_, ?_⟩
  · change ¬ agreesOn b (checks (move a s)) (checks δ)
    rw [checks_move]
    exact hbad
  · calc
      _ = (neighbors a ∪ neighbors b).card := by
        congr 1
        ext c
        simp [model]
      _ ≤ _ := hcard

/-- Proposition G.9, with the maximum over the finite legal syndrome space. -/
theorem uniformSurvival (hL : 3 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (δ : Syndrome L) (hδ : δ ≠ 0) :
    (∀ s, survival w γ δ (τ γ) s ≤ 1 - qw w γ) ∧
      (∀ t : ℝ, 0 ≤ t →
        Finset.univ.sup' ⟨(0 : Syndrome L), Finset.mem_univ _⟩ (survival w γ δ t) ≤
          (1 - qw w γ) ^ Nat.floor (20 * γ * t)) := by
  obtain ⟨hstep, ht⟩ := uniformSurvival_pointwise hL w γ hw hγ δ hδ
  exact ⟨hstep, fun t h => Finset.sup'_le _ _ fun s _ => ht t h s⟩

end
end PaperA.CoordinatePairSurvival
-/
-- P1 END PaperA.CoordinatePairSurvival

-- P1 SOURCE PaperA.FiniteChainEntrance block
/-
module

public import PaperA.FiniteChainExit
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A lower bound on transition into a second region in a finite chain. -/

@[expose] public section
namespace PaperA.FiniteChainEntrance
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator Nat
open Matrix PaperA.FiniteChainEvolution PaperA.FiniteChainExit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator function of a region, treated as a real observable. -/
def regionIndicator (U : Finset ι) (s : ι) : ℝ := if s ∈ U then 1 else 0

private theorem mulVec_regionIndicator (A : Matrix ι ι ℝ) (U : Finset ι) (s : ι) :
    (A *ᵥ regionIndicator U) s = ∑ j ∈ U, A s j := by
  simp only [Matrix.mulVec, dotProduct, regionIndicator, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem weighted_succ (t p a : ℝ) (n : ℕ) :
    (a * t) * (((n ! : ℝ)⁻¹ * t ^ n) * p ^ n) =
      (((n + 1)! : ℝ)⁻¹ * t ^ (n + 1)) * ((n + 1 : ℕ) : ℝ) * a * p ^ n := by
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp

/-- If the exit rates from both regions are at most `b`, a transition
from the first region into the second with rate at least `a` contributes
at least `a * t * exp (-t * b)` to the mass in the second region. -/
theorem evolve_indicator_ge_of_regions (A : Matrix ι ι ℝ) (S T : Finset ι)
    (hST : Disjoint S T) (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 0)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hExitS : ∀ i ∈ S, (∑ j ∈ Finset.univ.filter (fun j => j ∉ S), A i j) ≤ b)
    (hExitT : ∀ i ∈ T, (∑ j ∈ Finset.univ.filter (fun j => j ∉ T), A i j) ≤ b)
    (hEnter : ∀ i ∈ S, a ≤ ∑ j ∈ T, A i j)
    (t : ℝ) (ht : 0 ≤ t) (s : ι) (hs : s ∈ S) :
    a * t * Real.exp (-t * b) ≤ evolve A t (regionIndicator T) s := by
  let k := b + ∑ i, |A i i|
  let p := k - b
  let P := A + k • (1 : Matrix ι ι ℝ)
  have hp : 0 ≤ p := by
    change 0 ≤ b + (∑ i, |A i i|) - b
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (A i i))]
  have hP (i j : ι) : 0 ≤ P i j := by
    by_cases h : i = j
    · subst j
      have hi : |A i i| ≤ ∑ j, |A j j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (A j j)) (Finset.mem_univ i)
      simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      dsimp [k]
      linarith [neg_abs_le (A i i)]
    · simpa [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, h] using hA i j h
  have hdiagOff (i j : ι) (h : i ≠ j) : P i j = A i j := by
    simp [P, Matrix.add_apply, Matrix.smul_apply, h]
  have hProw (i : ι) : (∑ j, P i j) = k := by
    simp [P, Matrix.add_apply, Finset.sum_add_distrib, Matrix.smul_apply, Matrix.one_apply, hrow i]
  have hstay (U : Finset ι) (i : ι) (hi : i ∈ U)
      (hexit : (∑ j ∈ Finset.univ.filter (fun j => j ∉ U), A i j) ≤ b) :
      p ≤ (P *ᵥ regionIndicator U) i := by
    rw [mulVec_regionIndicator]
    have hsplit : (∑ j ∈ U, P i j) +
        (∑ j ∈ Finset.univ.filter (fun j => j ∉ U), P i j) = k := by
      rw [← hProw i]
      simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using
        (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
          (fun j => j ∈ U) (fun j => P i j))
    have heq : (∑ j ∈ Finset.univ.filter (fun j => j ∉ U), P i j) =
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ U), A i j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hdiagOff i j (fun he => (Finset.mem_filter.mp hj).2 (he ▸ hi))
    rw [heq] at hsplit
    dsimp [p]
    linarith
  have hnonneg (U : Finset ι) (i : ι) : 0 ≤ (P *ᵥ regionIndicator U) i := by
    rw [mulVec_regionIndicator]
    exact Finset.sum_nonneg fun j _ => hP i j
  have hS (i : ι) : p * regionIndicator S i ≤ (P *ᵥ regionIndicator S) i := by
    by_cases hi : i ∈ S
    · simpa [regionIndicator, hi] using hstay S i hi (hExitS i hi)
    · simpa [regionIndicator, hi] using hnonneg S i
  have hT (i : ι) : p * regionIndicator T i + a * regionIndicator S i ≤
      (P *ᵥ regionIndicator T) i := by
    by_cases hs' : i ∈ S
    · have ht' : i ∉ T := fun ht' => Finset.disjoint_left.mp hST hs' ht'
      simp only [regionIndicator, hs', ht', ite_true, ite_false, mul_one, mul_zero, zero_add]
      rw [mulVec_regionIndicator, Finset.sum_congr rfl fun j hj =>
        hdiagOff i j (fun he => ht' (he ▸ hj))]
      exact hEnter i hs'
    · by_cases ht' : i ∈ T
      · simpa [regionIndicator, hs', ht'] using hstay T i ht' (hExitT i ht')
      · simpa [regionIndicator, hs', ht'] using hnonneg T i
  let q (n : ℕ) := (n : ℝ) * a * p ^ (n - 1)
  have hq (n : ℕ) : 0 ≤ q n := by dsimp [q]; positivity
  have hqnext (n : ℕ) : p ^ n * a + q n * p = q (n + 1) := by
    cases n with
    | zero => simp [q]
    | succ n => simp [q, Nat.cast_succ, pow_succ]; ring
  have hpowers (n : ℕ) (i : ι) :
      p ^ n * regionIndicator T i + q n * regionIndicator S i ≤
        (P ^ n *ᵥ regionIndicator T) i := by
    induction n generalizing i with
    | zero => simp [q]
    | succ n ih =>
      rw [pow_succ' P, ← Matrix.mulVec_mulVec]
      let f : ι → ℝ := p ^ n • regionIndicator T + q n • regionIndicator S
      have hPf : (P *ᵥ f) i ≤ (P *ᵥ (P ^ n *ᵥ regionIndicator T)) i :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hP i j)
      refine le_trans ?_ hPf
      simp only [f, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        _ = p ^ n * (p * regionIndicator T i + a * regionIndicator S i) +
            q n * (p * regionIndicator S i) := by rw [← hqnext, pow_succ]; ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hT i) (pow_nonneg hp n))
          (mul_le_mul_of_nonneg_left (hS i) (hq n))
  have hterms (n : ℕ) : ((n + 1 : ℕ) : ℝ) * a * p ^ n ≤
      (P ^ (n + 1) *ᵥ regionIndicator T) s := by
    have ht' : s ∉ T := fun ht' => Finset.disjoint_left.mp hST hs ht'
    simpa [regionIndicator, hs, ht', q] using hpowers (n + 1) s
  have hplus := action_hasSum P t (regionIndicator T) s
  have hminus := (scalar_exp_hasSum t p).mul_left (a * t)
  have hseries : (a * t) * Real.exp (t * p) ≤ evolve P t (regionIndicator T) s := by
    rw [← hminus.tsum_eq, ← hplus.tsum_eq, hplus.summable.tsum_eq_zero_add]
    have hz : regionIndicator T s = 0 :=
      ite_eq_right (fun hs' => Finset.disjoint_left.mp hST hs hs')
    simp only [pow_zero, one_mulVec, hz, mul_zero, zero_add]
    apply hminus.summable.tsum_le_tsum _ ((summable_nat_add_iff 1).mpr hplus.summable)
    intro n
    rw [weighted_succ]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hterms n)
      (show 0 ≤ (((n + 1)! : ℝ)⁻¹ * t ^ (n + 1)) by positivity)
  dsimp only [P] at hseries
  rw [evolve_shift, show t * p = t * k + -t * b by dsimp [p]; ring, Real.exp_add] at hseries
  apply le_of_mul_le_mul_left _ (Real.exp_pos (t * k))
  convert hseries using 1
  ring

/-- A lower bound on mass in a region at the midpoint propagates a
local survival deficit through two equal time intervals. -/
theorem evolve_one_le_of_midpoint (A C : Matrix ι ι ℝ) (T : Finset ι)
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ 0)
    (hAC : ∀ i j, A i j ≤ C i j) (hC : ∀ i, ∑ j, C i j = 0)
    (t : ℝ) (ht : 0 ≤ t) (d m : ℝ) (hd : 0 ≤ d)
    (hpost : ∀ i ∈ T, evolve A t (fun _ => 1) i ≤ 1 - d)
    (s : ι) (hm : m ≤ evolve C t (regionIndicator T) s) :
    evolve A (t + t) (fun _ => 1) s ≤ 1 - d * m := by
  let f : ι → ℝ := fun _ => 1
  let g := f - d • regionIndicator T
  have hfg (i : ι) : evolve A t f i ≤ g i := by
    by_cases hi : i ∈ T
    · simpa [g, f, regionIndicator, hi] using hpost i hi
    · simpa [g, f, regionIndicator, hi] using evolve_one_le_one A hA hrow t ht i
  have hCf : C *ᵥ f = 0 := by
    funext i
    simpa [f, Matrix.mulVec, dotProduct] using hC i
  rw [evolve_add]
  calc
    _ ≤ evolve C t g s :=
      evolve_le_evolve A C hA hAC t ht (evolve A t f) g
        (fun i => evolve_nonneg A hA t ht f (fun _ => zero_le_one) i) hfg s
    _ = 1 - d * evolve C t (regionIndicator T) s := by
      have h := evolve_of_mulVec_zero C f hCf t s
      change evolve C t f s = 1 at h
      unfold evolve g
      rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact congrArg (fun x : ℝ => x - d * evolve C t (regionIndicator T) s) h
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hm hd) _

end
end PaperA.FiniteChainEntrance
-/
-- P1 END PaperA.FiniteChainEntrance

-- P1 SOURCE PaperA.FiniteChainEvolution block
/-
module

public import PaperA.FiniteBlockMajorant
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Positivity, comparison, and iteration for finite real killed generators. -/

@[expose] public section
namespace PaperA.FiniteChainEvolution
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator Nat
open Matrix PaperA.FiniteBlockMajorant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evolve a function of the starting state by the row-oriented generator. -/
def evolve (A : Matrix ι ι ℝ) (t : ℝ) (f : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp (t • A) *ᵥ f

theorem evolve_zero (A : Matrix ι ι ℝ) (f : ι → ℝ) : evolve A 0 f = f := by
  simp [evolve]

theorem evolve_add (A : Matrix ι ι ℝ) (t r : ℝ) (f : ι → ℝ) :
    evolve A (t + r) f = evolve A t (evolve A r f) := by
  have he : NormedSpace.exp ((t + r) • A) =
      NormedSpace.exp (t • A) * NormedSpace.exp (r • A) := by
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left t).smul_right r)
  unfold evolve
  rw [he, Matrix.mulVec_mulVec]

private def actionLinear (f : ι → ℝ) (s : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (A *ᵥ f) s
      map_add' := by intro A B; simp [Matrix.add_mulVec]
      map_smul' := by intro c A; simp [Matrix.smul_mulVec] }

theorem action_hasSum (A : Matrix ι ι ℝ) (t : ℝ) (f : ι → ℝ) (s : ι) :
    HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹ * t ^ n) * ((A ^ n) *ᵥ f) s) (evolve A t f s) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL (actionLinear f s)
  convert h using 1
  · funext n
    rw [smul_pow, smul_smul, map_smul]
    rfl
  · rfl

omit [DecidableEq ι] in
private theorem mulVec_nonneg_of_entrywise {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (s : ι) : 0 ≤ (A *ᵥ f) s := by
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA s j) (hf j)

omit [DecidableEq ι] in
private theorem mulVec_le_of_entrywise {A B : Matrix ι ι ℝ}
    (hAB : ∀ i j, A i j ≤ B i j) (hB : ∀ i j, 0 ≤ B i j)
    {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) (s : ι) :
    (A *ᵥ f) s ≤ (B *ᵥ g) s := by
  exact Finset.sum_le_sum fun j _ => mul_le_mul (hAB s j) (hfg j) (hf j) (hB s j)

theorem evolve_shift (A : Matrix ι ι ℝ) (t k : ℝ) (f : ι → ℝ) (s : ι) :
    evolve (A + k • 1) t f s = Real.exp (t * k) * evolve A t f s := by
  have he : NormedSpace.exp (t • (A + k • (1 : Matrix ι ι ℝ))) =
      Real.exp (t * k) • NormedSpace.exp (t • A) := by
    rw [smul_add, smul_smul, Real.exp_eq_exp_ℝ]
    exact exp_add_smul_one (t • A) (t * k)
  rw [evolve, he, Matrix.smul_mulVec]
  rfl

/-- Order comparison for nonnegative observables, with entrywise comparison
of generators whose off-diagonal entries are nonnegative. -/
theorem evolve_le_evolve (A B : Matrix ι ι ℝ)
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j)
    (t : ℝ) (ht : 0 ≤ t) (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, f i ≤ g i) (s : ι) :
    evolve A t f s ≤ evolve B t g s := by
  let k := ∑ i, |A i i|
  let P := A + k • 1
  let Q := B + k • 1
  have hP (i j : ι) : 0 ≤ P i j := by
    by_cases h : i = j
    · subst j
      have hk : |A i i| ≤ k :=
        Finset.single_le_sum (fun j _ => abs_nonneg (A j j)) (Finset.mem_univ i)
      simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith [neg_abs_le (A i i)]
    · simpa [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, h] using hA i j h
  have hPQ (i j : ι) : P i j ≤ Q i j := by
    exact add_le_add (hAB i j) le_rfl
  have hp (n : ℕ) :
      (∀ i, 0 ≤ (P ^ n *ᵥ f) i) ∧ ∀ i, (P ^ n *ᵥ f) i ≤ (Q ^ n *ᵥ g) i := by
    induction n with
    | zero => simpa using And.intro hf hfg
    | succ n ih =>
      simp only [pow_succ', ← Matrix.mulVec_mulVec]
      exact ⟨mulVec_nonneg_of_entrywise hP ih.1,
        mulVec_le_of_entrywise hPQ (fun i j => (hP i j).trans (hPQ i j)) ih.1 ih.2⟩
  have hleft := action_hasSum P t f s
  have hright := action_hasSum Q t g s
  have hs : evolve P t f s ≤ evolve Q t g s := by
    rw [← hleft.tsum_eq, ← hright.tsum_eq]
    apply hleft.summable.tsum_le_tsum _ hright.summable
    intro n
    exact mul_le_mul_of_nonneg_left ((hp n).2 s) (by positivity)
  dsimp only [P, Q] at hs
  rw [evolve_shift, evolve_shift] at hs
  exact le_of_mul_le_mul_left hs (Real.exp_pos _)

theorem evolve_mono (A : Matrix ι ι ℝ) (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (t : ℝ) (ht : 0 ≤ t) (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, f i ≤ g i) (s : ι) :
    evolve A t f s ≤ evolve A t g s :=
  evolve_le_evolve A A hA (fun _ _ => le_rfl) t ht f g hf hfg s

theorem evolve_nonneg (A : Matrix ι ι ℝ) (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (t : ℝ) (ht : 0 ≤ t) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : ι) :
    0 ≤ evolve A t f s := by
  simpa [evolve] using evolve_mono A hA t ht 0 f (fun _ => le_rfl) hf s

theorem evolve_const_mul (A : Matrix ι ι ℝ) (t c : ℝ) (f : ι → ℝ) (s : ι) :
    evolve A t (c • f) s = c * evolve A t f s := by
  rw [evolve, Matrix.mulVec_smul]
  rfl

theorem evolve_of_mulVec_zero (A : Matrix ι ι ℝ) (f : ι → ℝ)
    (hf : A *ᵥ f = 0) (t : ℝ) (s : ι) : evolve A t f s = f s := by
  have hs := action_hasSum A t f s
  rw [← hs.tsum_eq, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [pow_succ, ← Matrix.mulVec_mulVec, hf]

/-- A nonpositive row sum bounds the evolved constant-one function by one. -/
theorem evolve_one_le_one (A : Matrix ι ι ℝ) (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j ≤ 0) (t : ℝ) (ht : 0 ≤ t) (s : ι) :
    evolve A t (fun _ => 1) s ≤ 1 := by
  let B := A - Matrix.diagonal (fun i => ∑ j, A i j)
  have hAB (i j : ι) : A i j ≤ B i j := by
    by_cases h : i = j
    · subst j
      simp only [B, Matrix.sub_apply, Matrix.diagonal_apply_eq]
      linarith [hrow i]
    · simp [B, Matrix.sub_apply, Matrix.diagonal_apply_ne _ h]
  have hB : B *ᵥ (fun _ => 1) = 0 := by
    funext i
    change ((A - Matrix.diagonal (fun r => ∑ j, A r j)) *ᵥ (fun _ => 1)) i = 0
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
    simp [Matrix.mulVec, dotProduct]
  exact (evolve_le_evolve A B hA hAB t ht (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) s).trans_eq (evolve_of_mulVec_zero B _ hB t s)

/-- An upper bound for one time interval propagates to all times by the
positive, substochastic semigroup law. -/
theorem evolve_one_le_pow_floor (A : Matrix ι ι ℝ)
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ 0)
    (τ c : ℝ) (hτ : 0 < τ) (hc : 0 ≤ c)
    (hstep : ∀ s, evolve A τ (fun _ => 1) s ≤ c)
    (t : ℝ) (ht : 0 ≤ t) (s : ι) :
    evolve A t (fun _ => 1) s ≤ c ^ Nat.floor (t / τ) := by
  let f : ι → ℝ := fun _ => 1
  have hpow (n : ℕ) (s : ι) : evolve A ((n : ℝ) * τ) f s ≤ c ^ n := by
    induction n generalizing s with
    | zero => simp [f, evolve_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, evolve_add, pow_succ]
      have hp := evolve_mono A hA τ hτ.le (evolve A ((n : ℝ) * τ) f) (c ^ n • f)
        (fun i => evolve_nonneg A hA _ (by positivity) f (fun _ => zero_le_one) i)
        (fun i => by simpa [f] using ih i) s
      rw [evolve_const_mul] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left (hstep s) (pow_nonneg hc n))
  let n := Nat.floor (t / τ)
  have hn : (n : ℝ) * τ ≤ t :=
    (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht hτ.le))
  have hrem : 0 ≤ t - (n : ℝ) * τ := sub_nonneg.mpr hn
  calc
    evolve A t f s = evolve A ((n : ℝ) * τ) (evolve A (t - (n : ℝ) * τ) f) s := by
      rw [← evolve_add]
      congr 2
      ring
    _ ≤ evolve A ((n : ℝ) * τ) f s :=
      evolve_mono A hA _ (by positivity) _ f
        (fun i => evolve_nonneg A hA _ hrem f (fun _ => zero_le_one) i)
        (fun i => evolve_one_le_one A hA hrow _ hrem i) s
    _ ≤ c ^ n := hpow n s

end
end PaperA.FiniteChainEvolution
-/
-- P1 END PaperA.FiniteChainEvolution

-- P1 SOURCE PaperA.PairSurvivalModel block
/-
module

public import PaperA.FiniteChainEntrance
public import PaperA.PairSurvivalRates

/-! The two-window proof of G.9 for a finite pair chain. The local
observations and their incidence bounds are supplied by the lattice model. -/

@[expose] public section
namespace PaperA.PairSurvivalModel
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator Nat
open PaperA.FiniteBlockMajorant PaperA.FiniteChainEvolution PaperA.FiniteChainExit
open PaperA.FiniteChainEntrance PaperA.LocalAgreement PaperA.PairChainSurvival

/-- Local update and rate data used by the survival estimate. -/
structure LocalModel (S A O : Type*) (w γ : ℝ) where
  observe : A → S → O
  move : A → S → S
  neighbors : A → Finset A
  agrees : A → S → Prop
  jump : S → A → ℝ
  killing : S → ℝ
  agreement_local : ∀ a s r, observe a s = observe a r → (agrees a s ↔ agrees a r)
  move_local : ∀ a b s r, observe b s = observe b r → observe b (move a s) = observe b (move a r)
  move_outside : ∀ a b s, a ∉ neighbors b → observe b (move a s) = observe b s
  neighbors_card : ∀ a, (neighbors a).card ≤ 21
  jump_nonneg : ∀ s a, 0 ≤ jump s a
  jump_le : ∀ s a, jump s a ≤ γ
  jump_ge : ∀ s a, agrees a s → γ * gw w ≤ jump s a
  killing_nonneg : ∀ s, 0 ≤ killing s
  killing_ge : ∀ s a, ¬ agrees a s → kw w γ * γ ≤ killing s

variable {S A O : Type*} [Fintype S] [DecidableEq S] [Fintype A]
variable {w γ : ℝ} (M : LocalModel S A O w γ)

/-- The row generator with total diagonal loss equal to the sum of jump
rates and the killing rate. -/
def generator : Matrix S S ℝ :=
  rowGenerator (fun s a => M.move a s) M.jump (fun s => (∑ a, M.jump s a) + M.killing s)

def survive (t : ℝ) (s : S) : ℝ :=
  evolve (generator M) t (fun _ => 1) s

omit [Fintype S] in
private theorem offDiagonal_nonneg (s t : S) (h : s ≠ t) :
    0 ≤ generator M s t := by
  simp only [generator, rowGenerator, h, ite_false, sub_zero]
  exact Finset.sum_nonneg fun a _ => by split; exact M.jump_nonneg s a; exact le_rfl

private theorem row_sum (s : S) : ∑ t, generator M s t = -M.killing s := by
  have h : (∑ t, ∑ a, if M.move a s = t then M.jump s a else 0) = ∑ a, M.jump s a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp
  simp [generator, rowGenerator, Finset.sum_sub_distrib, h]

private theorem exit_rate_le (r : S) (T : Finset S) (hrT : r ∈ T)
    (N : Finset A) (hN : ∀ a ∉ N, M.move a r ∈ T) :
    (∑ x ∈ Finset.univ.filter (fun x => x ∉ T), generator M r x) ≤ (N.card : ℝ) * γ := by
  let X := Finset.univ.filter fun x : S => x ∉ T
  change (∑ x ∈ X, generator M r x) ≤ (N.card : ℝ) * γ
  calc
    _ = ∑ x ∈ X, ∑ a, if M.move a r = x then M.jump r a else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hne : r ≠ x := fun he => (Finset.mem_filter.mp hx).2 (he ▸ hrT)
      simp [generator, rowGenerator, hne]
    _ = ∑ a, if M.move a r ∈ X then M.jump r a else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp
    _ ≤ ∑ a, if a ∈ N then γ else 0 := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : a ∈ N
      · rw [ite_eq_left ha]
        split
        · exact M.jump_le r a
        · exact (M.jump_nonneg r a).trans (M.jump_le r a)
      · have hn : M.move a r ∉ X := fun hh => (Finset.mem_filter.mp hh).2 (hN a ha)
        simp [ha, hn]
    _ = (N.card : ℝ) * γ := by rw [← Finset.sum_filter]; simp [nsmul_eq_mul]

private theorem survive_le_no_exit (hγ : 0 < γ) (s : S) (b : A)
    (hb : ¬ M.agrees b s) (t : ℝ) (ht : 0 ≤ t) :
    survive M t s ≤ 1 - Real.exp (-t * (21 * γ)) * (1 - Real.exp (-t * (kw w γ * γ))) := by
  let T := Finset.univ.filter fun r => M.observe b r = M.observe b s
  have hs : s ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hrow (r : S) : (∑ j, generator M r j) ≤ 0 := by
    rw [row_sum M]
    exact neg_nonpos.mpr (M.killing_nonneg r)
  have hkill (r : S) (hr : r ∈ T) : (∑ j, generator M r j) ≤ -(kw w γ * γ) := by
    have hbr : ¬ M.agrees b r := fun h =>
      hb ((M.agreement_local b r s (Finset.mem_filter.mp hr).2).mp h)
    rw [row_sum M]
    exact neg_le_neg (M.killing_ge r b hbr)
  have hexit (r : S) (hr : r ∈ T) :
      (∑ x ∈ Finset.univ.filter (fun x => x ∉ T), generator M r x) ≤ 21 * γ := by
    have h := exit_rate_le M r T hr (M.neighbors b) (fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (M.move_outside a b r ha).trans (Finset.mem_filter.mp hr).2⟩)
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast M.neighbors_card b) hγ.le)
  exact evolve_one_le_no_exit (generator M) T (offDiagonal_nonneg M)
    hrow (kw w γ * γ) (21 * γ) (mul_pos (kw_pos w γ hγ) hγ) (by positivity)
    hkill hexit t ht s hs

theorem survive_le_of_disagree (hγ : 0 < γ) (s : S) (b : A) (hb : ¬ M.agrees b s) :
    survive M (τ γ) s ≤ 1 - qw w γ := by
  refine (survive_le_no_exit M hγ s b hb (τ γ) (by unfold τ; positivity)).trans
    (sub_le_sub_left ?_ 1)
  have h1 : -τ γ * (21 * γ) = -21 / 20 := by
    unfold τ
    field_simp [ne_of_gt hγ]
  have h2 : -τ γ * (kw w γ * γ) = -kw w γ / 20 := by
    unfold τ
    field_simp [ne_of_gt hγ]
  rw [h1, h2]
  exact qw_le_no_attempt_loss w γ hγ

private def conservative : Matrix S S ℝ :=
  generator M + Matrix.diagonal M.killing

private theorem conservative_row_sum (r : S) : ∑ j, conservative M r j = 0 := by
  simp [conservative, Matrix.add_apply, Finset.sum_add_distrib, Matrix.diagonal_apply, row_sum M]

omit [Fintype S] in
private theorem conservative_offDiagonal (r j : S) (h : r ≠ j) :
    conservative M r j = generator M r j := by
  simp [conservative, Matrix.add_apply, Matrix.diagonal_apply_ne _ h]

/-- The second case uses a jump from an agreeing state to a region with a
disagreement. Its two local neighborhoods involve at most forty attempts. -/
theorem survive_le_of_all_agree (hγ : 0 < γ) (s : S) (hagree : ∀ a, M.agrees a s)
    (a b : A) (hdisagree : ¬ M.agrees b (M.move a s))
    (hcard : (M.neighbors a ∪ M.neighbors b).card ≤ 40) :
    survive M (τ γ) s ≤ 1 - qw w γ := by
  let U := Finset.univ.filter fun r => M.observe a r = M.observe a s ∧ M.observe b r = M.observe b s
  let V := Finset.univ.filter fun r => M.observe b r = M.observe b (M.move a s)
  let N := M.neighbors a ∪ M.neighbors b
  have hs : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
  have htarget (r : S) (hr : r ∈ V) : ¬ M.agrees b r := fun h =>
    hdisagree ((M.agreement_local b r (M.move a s) (Finset.mem_filter.mp hr).2).mp h)
  have hUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    exact htarget r hr' ((M.agreement_local b r s (Finset.mem_filter.mp hr).2.2).mpr (hagree b))
  let K := generator M
  let C := conservative M
  have hrow (r : S) : (∑ j, K r j) ≤ 0 := by
    change (∑ j, generator M r j) ≤ 0
    rw [row_sum M]
    exact neg_nonpos.mpr (M.killing_nonneg r)
  have hKC (r j : S) : K r j ≤ C r j := by
    by_cases hr : r = j
    · subst j
      change K r r ≤ (K + Matrix.diagonal M.killing) r r
      simp [Matrix.add_apply, M.killing_nonneg r]
    · exact le_of_eq (conservative_offDiagonal M r j hr).symm
  have hC (r j : S) (h : r ≠ j) : 0 ≤ C r j :=
    (offDiagonal_nonneg M r j h).trans (hKC r j)
  have hexit (T : Finset S) (r : S) (hr : r ∈ T)
      (hstable : ∀ c ∉ N, M.move c r ∈ T) :
      (∑ j ∈ Finset.univ.filter (fun j => j ∉ T), C r j) ≤ 40 * γ := by
    have he : (∑ j ∈ Finset.univ.filter (fun j => j ∉ T), C r j) =
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ T), generator M r j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact conservative_offDiagonal M r j (fun h => (Finset.mem_filter.mp hj).2 (h ▸ hr))
    rw [he]
    exact (exit_rate_le M r T hr N hstable).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hγ.le)
  have hExitU (r : S) (hr : r ∈ U) :
      (∑ j ∈ Finset.univ.filter (fun j => j ∉ U), C r j) ≤ 40 * γ := by
    apply hexit U r hr
    intro c hc
    have ha := M.move_outside c a r (fun hh => hc (Finset.mem_union_left _ hh))
    have hb := M.move_outside c b r (fun hh => hc (Finset.mem_union_right _ hh))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans (Finset.mem_filter.mp hr).2.1,
      hb.trans (Finset.mem_filter.mp hr).2.2⟩
  have hExitV (r : S) (hr : r ∈ V) :
      (∑ j ∈ Finset.univ.filter (fun j => j ∉ V), C r j) ≤ 40 * γ := by
    apply hexit V r hr
    intro c hc
    have hb := M.move_outside c b r (fun hh => hc (Finset.mem_union_right _ hh))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.trans (Finset.mem_filter.mp hr).2⟩
  have hEnter (r : S) (hr : r ∈ U) : γ * gw w ≤ ∑ j ∈ V, C r j := by
    have hr' := (Finset.mem_filter.mp hr).2
    have hmem : M.move a r ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      M.move_local a b r s hr'.2⟩
    have hneV (j : S) (hj : j ∈ V) : r ≠ j := fun h => Finset.disjoint_left.mp hUV hr (h.symm ▸ hj)
    have ha := (M.agreement_local a r s hr'.1).mpr (hagree a)
    have he : M.jump r a ≤ C r (M.move a r) := by
      have hne := hneV _ hmem
      change M.jump r a ≤ conservative M r (M.move a r)
      rw [conservative_offDiagonal M _ _ hne, generator, rowGenerator, ite_eq_right hne, sub_zero]
      apply (le_of_eq ?_).trans (Finset.single_le_sum (f := fun c =>
        if M.move c r = M.move a r then M.jump r c else 0) (fun c _ => ?_) (Finset.mem_univ a))
      · simp
      · split
        · exact M.jump_nonneg r c
        · exact le_rfl
    exact (M.jump_ge r a ha).trans (he.trans (Finset.single_le_sum
      (fun j hj => hC r j (hneV j hj)) hmem))
  let t := τ γ / 2
  let d := Real.exp (-t * (40 * γ)) * (1 - Real.exp (-t * (kw w γ * γ)))
  let m := γ * gw w * t * Real.exp (-t * (40 * γ))
  have ht : 0 ≤ t := by unfold t τ; positivity
  have hk : 0 ≤ kw w γ * γ := mul_nonneg (kw_pos w γ hγ).le hγ.le
  have hd0 : 0 ≤ 1 - Real.exp (-t * (kw w γ * γ)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hpost (r : S) (hr : r ∈ V) : evolve K t (fun _ => 1) r ≤ 1 - d := by
    refine (survive_le_no_exit M hγ r b (htarget r hr) t ht).trans ?_
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht hγ.le])) hd0) 1
  have hm : m ≤ evolve C t (regionIndicator V) s :=
    evolve_indicator_ge_of_regions C U V hUV hC (conservative_row_sum M)
      (γ * gw w) (40 * γ) (mul_nonneg hγ.le (gw_bounds w).1.le) (by positivity)
      hExitU hExitV hEnter t ht s hs
  have hsurvival := evolve_one_le_of_midpoint K C V (offDiagonal_nonneg M) hrow hKC
    (conservative_row_sum M) t ht d m (mul_nonneg (Real.exp_nonneg _) hd0) hpost s hm
  have hscale : t * γ = 1 / 40 := by dsimp [t, τ]; field_simp [ne_of_gt hγ]; norm_num
  have h40 : -t * (40 * γ) = -1 := by nlinarith
  have hkw : -t * (kw w γ * γ) = -kw w γ / 40 := by
    calc
      _ = -kw w γ * (t * γ) := by ring
      _ = _ := by rw [hscale]; ring
  have hgw : γ * gw w * t = gw w / 40 := by
    calc
      _ = gw w * (t * γ) := by ring
      _ = _ := by rw [hscale]; ring
  have hdm : d * m = qw w γ := by
    dsimp [d, m]
    rw [h40, hkw, hgw, qw]
    calc
      _ = (gw w / 40) * (Real.exp (-1) * Real.exp (-1)) * (1 - Real.exp (-kw w γ / 40)) := by ring
      _ = _ := by rw [← Real.exp_add, show (-1 : ℝ) + -1 = -2 by norm_num]
  rw [hdm, show t + t = τ γ by dsimp [t]; ring] at hsurvival
  exact hsurvival

theorem survive_le_pow_of_one_step (hγ : 0 < γ)
    (hone : ∀ s, survive M (τ γ) s ≤ 1 - qw w γ)
    (t : ℝ) (ht : 0 ≤ t) (s : S) :
    survive M t s ≤ (1 - qw w γ) ^ Nat.floor (20 * γ * t) := by
  have hr (r : S) : (∑ j, generator M r j) ≤ 0 := by
    rw [row_sum M]
    exact neg_nonpos.mpr (M.killing_nonneg r)
  have h := evolve_one_le_pow_floor _ (offDiagonal_nonneg M) hr
    (τ γ) (1 - qw w γ) (by unfold τ; positivity) (sub_nonneg.mpr (qw_bounds w γ hγ).2.le)
    hone t ht s
  rwa [show t / τ γ = 20 * γ * t by rw [τ, div_div_eq_mul_div, div_one, mul_comm t]] at h

theorem uniformSurvival (hγ : 0 < γ)
    (hwitness : ∀ s, (∀ a, M.agrees a s) → ∃ a b, ¬ M.agrees b (M.move a s) ∧
      (M.neighbors a ∪ M.neighbors b).card ≤ 40) :
    (∀ s, survive M (τ γ) s ≤ 1 - qw w γ) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s, survive M t s ≤ (1 - qw w γ) ^ Nat.floor (20 * γ * t)) := by
  have hstep (s : S) : survive M (τ γ) s ≤ 1 - qw w γ := by
    by_cases h : ∀ a, M.agrees a s
    · obtain ⟨a, b, hab, hcard⟩ := hwitness s h
      exact survive_le_of_all_agree M hγ s h a b hab hcard
    · obtain ⟨b, hb⟩ := not_forall.mp h
      exact survive_le_of_disagree M hγ s b hb
  exact ⟨hstep, survive_le_pow_of_one_step M hγ hstep⟩

end
end PaperA.PairSurvivalModel
-/
-- P1 END PaperA.PairSurvivalModel

-- P1 SOURCE PaperA.PairSurvivalRates block
/-
module

public import PaperA.LocalAgreement

/-! The heat-bath constants and scalar inequalities used in G.9. -/

@[expose] public section
namespace PaperA.PairChainSurvival
noncomputable section

open PaperA.LocalAgreement

/-- The smallest attempt acceptance probability. -/
def gw (w : ℝ) : ℝ := 1 / (1 + Real.exp (4 * w))

/-- The time interval used in G.9. -/
def τ (γ : ℝ) : ℝ := 1 / (20 * γ)

/-- The probability loss guaranteed by the local event in G.9. -/
def qw (w γ : ℝ) : ℝ := (gw w / 40) * Real.exp (-2) * (1 - Real.exp (-kw w γ / 40))

theorem heatBathRate_ge (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (j : ℕ) :
    γ * gw w ≤ heatBathRate w γ j := by
  have he : Real.exp (w * (4 - 2 * (j : ℝ))) ≤ Real.exp (4 * w) :=
    Real.exp_le_exp.mpr (by nlinarith)
  unfold gw heatBathRate
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left hγ (by positivity) (add_le_add (le_refl 1) he)

theorem heatBathRate_lt (w γ : ℝ) (hγ : 0 < γ) (j : ℕ) :
    heatBathRate w γ j < γ := by
  rw [heatBathRate, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hγ (Real.exp_pos (w * (4 - 2 * (j : ℝ))))]

theorem kw_pos (w γ : ℝ) (hγ : 0 < γ) : 0 < kw w γ := by
  unfold kw heatBathRate
  positivity

theorem gw_bounds (w : ℝ) : 0 < gw w ∧ gw w < 1 := by
  unfold gw
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith [Real.exp_pos (4 * w)]

theorem qw_bounds (w γ : ℝ) (hγ : 0 < γ) : 0 < qw w γ ∧ qw w γ < 1 := by
  obtain ⟨hg, hg'⟩ := gw_bounds w
  have hu := Real.exp_pos (-kw w γ / 40)
  have hu' : Real.exp (-kw w γ / 40) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [kw_pos w γ hγ])
  have he : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hp : (gw w / 40) * Real.exp (-2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left he (by positivity)).trans (by linarith)
  unfold qw
  exact ⟨by positivity, (mul_le_mul_of_nonneg_right hp (by linarith)).trans_lt (by linarith)⟩

/-- The loss from the already-disagreeing local event suffices for the
same coefficient as the one-accepted-attempt event. -/
theorem qw_le_no_attempt_loss (w γ : ℝ) (hγ : 0 < γ) :
    qw w γ ≤ Real.exp (-21 / 20) * (1 - Real.exp (-kw w γ / 20)) := by
  have hg := gw_bounds w
  have hk := kw_pos w γ hγ
  have hp : (gw w / 40) * Real.exp (-2) ≤ Real.exp (-21 / 20) := by
    calc
      _ ≤ Real.exp (-2) := by
        exact mul_le_of_le_one_left (Real.exp_nonneg _) (by linarith [hg.2])
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)
  have hq : 1 - Real.exp (-kw w γ / 40) ≤ 1 - Real.exp (-kw w γ / 20) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _
  have hq0 : 0 ≤ 1 - Real.exp (-kw w γ / 40) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  exact mul_le_mul hp hq hq0 (Real.exp_nonneg _)

end
end PaperA.PairChainSurvival
-/
-- P1 END PaperA.PairSurvivalRates

-- P1 SOURCE PaperA.SurvivalGeometry block
/-
module

public import PaperA.Incidence

/-! The local event geometry in G.9 for all periodic sizes L ≥ 3. -/

@[expose] public section
namespace PaperA.SurvivalGeometry
noncomputable section

open scoped Classical symmDiff
open PaperA.Incidence

variable {L : ℕ} [NeZero L]

/-- Agreement expressed on the two-sector check coordinates of G.5. -/
def agreesOn (b : CouplingIndex L) (S δ : Finset (CheckIndex L)) : Prop :=
  (δ ∩ couplingBoundary b).card = 2 * ((S ∩ couplingBoundary b) ∩ δ).card

theorem inter_symmDiff_update {χ : Type*} [DecidableEq χ] (S T U : Finset χ) :
    (S ∆ T) ∩ U = (S ∩ U) ∆ (T ∩ U) := by
  ext c
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  tauto

/-- In the coordinate model, agreement is equality of the two local counts. -/
theorem agreesOn_iff_local_counts (b : CouplingIndex L) (S δ : Finset (CheckIndex L)) :
    agreesOn b S δ ↔
      (S ∩ couplingBoundary b).card = ((S ∆ δ) ∩ couplingBoundary b).card := by
  rw [inter_symmDiff_update]
  have h := PaperA.LocalAgreement.card_symmDiff_add_inter (S ∩ couplingBoundary b)
    (δ ∩ couplingBoundary b)
  have he : (S ∩ couplingBoundary b) ∩ (δ ∩ couplingBoundary b) =
      (S ∩ couplingBoundary b) ∩ δ := by
    ext c
    simp only [Finset.mem_inter]
    tauto
  rw [he] at h
  unfold agreesOn
  omega

/-- Any attempt outside N(b) leaves the local state at b unchanged. -/
theorem restrict_update_of_not_mem_neighbors (a b : CouplingIndex L)
    (S : Finset (CheckIndex L)) (ha : a ∉ neighbors b) :
    (S ∆ couplingBoundary a) ∩ couplingBoundary b = S ∩ couplingBoundary b := by
  have he : couplingBoundary a ∩ couplingBoundary b = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (fun h => ha ((mem_neighbors a b).mpr h))
  rw [inter_symmDiff_update, he]
  ext c
  simp [Finset.mem_symmDiff]

private theorem agreesOn_breaks (b : CouplingIndex L) (S S' δ : Finset (CheckIndex L))
    (χ : CheckIndex L) (hχ : χ ∈ δ) (hagree : agreesOn b S δ)
    (hflip : S' ∩ couplingBoundary b = (S ∩ couplingBoundary b) ∆ {χ}) :
    ¬ agreesOn b S' δ := by
  intro h'
  have hh := congrArg (fun F : Finset (CheckIndex L) => F ∩ δ) hflip
  rw [inter_symmDiff_update] at hh
  rw [show ({χ} : Finset (CheckIndex L)) ∩ δ = {χ} from
    Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hχ)] at hh
  have hc := PaperA.LocalAgreement.card_symmDiff_add_inter ((S ∩ couplingBoundary b) ∩ δ) {χ}
  rw [← hh, Finset.card_singleton] at hc
  unfold agreesOn at hagree h'
  omega

private theorem exists_couplings_sharing_check (hL : 3 ≤ L) (χ : CheckIndex L) :
    ∃ a b : CouplingIndex L, a ≠ b ∧
      couplingBoundary a ∩ couplingBoundary b = {χ} ∧ (neighbors a ∪ neighbors b).card ≤ 40 := by
  have hstar : 1 < (checkStar χ).card := by rw [checkStar_card hL]; decide
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hstar
  have hmem : χ ∈ couplingBoundary a ∩ couplingBoundary b :=
    Finset.mem_inter.mpr ⟨(mem_checkStar a χ).mp ha, (mem_checkStar b χ).mp hb⟩
  have hc : (couplingBoundary a ∩ couplingBoundary b).Nonempty := ⟨χ, hmem⟩
  have hsingle : couplingBoundary a ∩ couplingBoundary b = {χ} := by
    apply Finset.Subset.antisymm
    · intro c hm
      exact Finset.mem_singleton.mpr
        ((Finset.card_le_one.mp (couplingBoundary_inter_card_le_one hL hab)) c hm χ hmem)
    · exact Finset.singleton_subset_iff.mpr hmem
  exact ⟨a, b, hab, hsingle, neighbors_union_card_le_40 hL hc⟩

/-- With a nonempty difference and agreement everywhere, one specified
coupling generates a disagreement at another coupling. Their full attempt
neighborhood has size at most forty. -/
theorem exists_update_creating_disagreement (hL : 3 ≤ L) (S δ : Finset (CheckIndex L))
    (hδ : δ.Nonempty) (hagree : ∀ a, agreesOn a S δ) :
    ∃ a b : CouplingIndex L, a ≠ b ∧
      (couplingBoundary a ∩ couplingBoundary b).Nonempty ∧
      ¬ agreesOn b (S ∆ couplingBoundary a) δ ∧ ((neighbors a) ∪ (neighbors b)).card ≤ 40 := by
  obtain ⟨χ, hχ⟩ := hδ
  obtain ⟨a, b, hab, hsingle, hcard⟩ := exists_couplings_sharing_check hL χ
  refine ⟨a, b, hab, by rw [hsingle]; exact ⟨χ, Finset.mem_singleton_self χ⟩, ?_, hcard⟩
  exact agreesOn_breaks b S _ δ χ hχ (hagree b) (by rw [inter_symmDiff_update, hsingle])

open PaperA.ThermalDynamics PaperA.ThermalFrame PaperA.LocalAgreement
open PaperA.Cubical PaperA.Cubical.Grid PaperA.NativeCheckAlgebra

/-- In physical label coordinates, the attempts whose check support meets b. -/
def nativeNeighbors (hL : 5 ≤ L) (b : SingleFaceLabel L) : Finset (SingleFaceLabel L) :=
  Finset.univ.filter fun a => nativeCouplingIndex hL a ∈ neighbors (nativeCouplingIndex hL b)

theorem nativeNeighbors_card_le (hL : 5 ≤ L) (b : SingleFaceLabel L) :
    (nativeNeighbors hL b).card ≤ 21 := by
  have hcard : (nativeNeighbors hL b).card ≤ (neighbors (nativeCouplingIndex hL b)).card := by
    apply Finset.card_le_card_of_injOn (nativeCouplingIndex hL)
    · intro a ha
      exact (Finset.mem_filter.mp (show a ∈ nativeNeighbors hL b from ha)).2
    · exact (nativeCouplingIndex_bijective hL).1.injOn
  exact hcard.trans (neighbors_card_le_21 (by omega) _)

theorem native_restrict_update_of_not_mem_neighbors (hL : 5 ≤ L) (a b : SingleFaceLabel L)
    (s : Syndrome (L := L)) (ha : a ∉ nativeNeighbors hL b) :
    syndromeChecks (updateSyndrome hL a s) ∩ couplingChecks hL b =
      syndromeChecks s ∩ couplingChecks hL b := by
  have he : couplingBoundary (nativeCouplingIndex hL a) ∩
      couplingBoundary (nativeCouplingIndex hL b) = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro h
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_neighbors _ _).mpr h⟩)
  have hc : couplingChecks hL a ∩ couplingChecks hL b = ∅ := by
    rw [← nativeCoupling_boundary hL a, ← nativeCoupling_boundary hL b, ← Finset.map_inter,
      he, Finset.map_empty]
  rw [syndromeChecks_update, inter_symmDiff_update, hc]
  ext c
  simp [Finset.mem_symmDiff]

theorem native_restrict_update_congr (hL : 5 ≤ L) (a b : SingleFaceLabel L)
    (s r : Syndrome (L := L))
    (h : syndromeChecks s ∩ couplingChecks hL b = syndromeChecks r ∩ couplingChecks hL b) :
    syndromeChecks (updateSyndrome hL a s) ∩ couplingChecks hL b =
      syndromeChecks (updateSyndrome hL a r) ∩ couplingChecks hL b := by
  simp_rw [syndromeChecks_update, inter_symmDiff_update, h]

/-- A fillable syndrome only violates checks in the native coordinate enumeration. -/
theorem syndromeChecks_legal (s : Syndrome (L := L)) (χ : Check (L := L))
    (hχ : χ ∈ syndromeChecks s) : LegalCheck χ := by
  cases χ with
  | inl e =>
    obtain ⟨c, hc, he⟩ := s.property.1
    change legalEdge e
    apply boundary₂_valid_of_faces hc e
    rw [he]
    simpa [syndromeChecks] using hχ
  | inr e =>
    obtain ⟨c, hc, he⟩ := s.property.2
    change legalEdge e
    apply boundary₂_valid_of_faces hc e
    rw [he]
    simpa [syndromeChecks] using hχ

/-- The forced disagreement and the forty-label bound in physical coordinates. -/
theorem native_exists_update_creating_disagreement (hL : 5 ≤ L) (w : ℝ) (hw : 0 < w)
    (s δ : Syndrome (L := L)) (hδ : δ ≠ zeroSyndrome)
    (hagree : ∀ a, agrees hL w a s δ) :
    ∃ a b : SingleFaceLabel L, a ≠ b ∧ ¬ agrees hL w b (updateSyndrome hL a s) δ ∧
      ((nativeNeighbors hL a) ∪ (nativeNeighbors hL b)).card ≤ 40 := by
  have hnonempty : (syndromeChecks δ).Nonempty := by
    by_contra he
    have h := Finset.disjSum_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp he)
    exact hδ (Subtype.ext (Prod.ext (Finsupp.support_eq_empty.mp h.1) (Finsupp.support_eq_empty.mp h.2)))
  obtain ⟨χ, hχ⟩ := hnonempty
  obtain ⟨c, hc⟩ := (range_nativeCheckAt hL χ).mpr (syndromeChecks_legal δ χ hχ)
  have hc' : nativeCheckEmbedding hL c = χ := hc
  obtain ⟨a', b', hab', hsingle, hbound⟩ := exists_couplings_sharing_check (by omega : 3 ≤ L) c
  obtain ⟨a, ha⟩ := (nativeCouplingIndex_bijective hL).2 a'
  obtain ⟨b, hb⟩ := (nativeCouplingIndex_bijective hL).2 b'
  have hphys : couplingChecks hL a ∩ couplingChecks hL b = {χ} := by
    rw [← nativeCoupling_boundary hL a, ← nativeCoupling_boundary hL b, ha, hb, ← Finset.map_inter,
      hsingle, Finset.map_singleton, hc']
  have hχb : χ ∈ couplingChecks hL b :=
    (Finset.mem_inter.mp (show χ ∈ couplingChecks hL a ∩ couplingChecks hL b by simp [hphys])).2
  refine ⟨a, b, fun he => hab' (ha.symm.trans (he ▸ hb)), ?_, ?_⟩
  · refine (localAgreementCriterion hL w 1 hw zero_lt_one b s δ).2.2.2
      (updateSyndrome hL a s) χ (Finset.mem_inter.mpr ⟨hχ, hχb⟩) (hagree b) ?_
    rw [syndromeChecks_update, inter_symmDiff_update, hphys]
  · have hcard : ((nativeNeighbors hL a) ∪ (nativeNeighbors hL b)).card ≤
        ((neighbors a') ∪ (neighbors b')).card := by
      apply Finset.card_le_card_of_injOn (nativeCouplingIndex hL)
      · intro r hr
        rcases Finset.mem_union.mp (show r ∈ nativeNeighbors hL a ∪ nativeNeighbors hL b from hr)
          with hr | hr
        · exact Finset.mem_union_left _ (ha ▸ (Finset.mem_filter.mp hr).2)
        · exact Finset.mem_union_right _ (hb ▸ (Finset.mem_filter.mp hr).2)
      · exact (nativeCouplingIndex_bijective hL).1.injOn
    exact hcard.trans hbound

end
end PaperA.SurvivalGeometry
-/
-- P1 END PaperA.SurvivalGeometry
