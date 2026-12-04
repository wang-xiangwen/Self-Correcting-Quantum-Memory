module

public import PaperA.IsingXiFiniteIsing
public import PaperA.NativeFiniteIsingPaper

/-!
# B.1 · Source paths and the finite-set criterion on the torus

Paper label: lem:finite-Ising.

Checked Lean declarations:
- `PaperA.Ising.Xi.finite_ising_of_free_decay`
- `PaperA.Ising.Xi.paper_ising_source_path_bound`
- `PaperA.Ising.Xi.paper_ising_torus_high_temperature_tail`
- `PaperA.Ising.Xi.paper_ising_torus_certificate`
- `PaperA.Ising.FreeLatticeBox.FreeCertificate.toFiniteCertificate`
- `PaperA.Ising.FreeLatticeBox.ising_torus_correlation_of_free_certificate`
- `PaperA.Ising.FreeLatticeBox.fk_reaches_radius_of_free_certificate`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKOrderedCoupling block
/-
module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Field

/-! Ordered coupling of positive finite point laws satisfying the Holley
cross inequality. The proof reveals one Boolean coordinate at a time. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped BigOperators Classical

/-- A joint mass with given marginals supported on ordered pairs. -/
structure OrderedCoupling {A : Type*} [Fintype A] [LE A] (μ ν : A → ℝ) where
  mass : A → A → ℝ
  nonneg (x y : A) : 0 ≤ mass x y
  left (x : A) : ∑ y, mass x y = μ x
  right (y : A) : ∑ x, mass x y = ν y
  ordered (x y : A) : ¬ x ≤ y → mass x y = 0

private abbrev Cube (n : ℕ) := Fin n → Bool

private theorem sum_cons {n : ℕ} (f : Cube (n + 1) → ℝ) :
    ∑ x, f x = ∑ b : Bool, ∑ t : Cube n, f (Fin.cons b t) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)).symm _ _
    (fun x => (congrArg f (Fin.cons_self_tail x)).symm)

private def headMass {n : ℕ} (μ : Cube (n + 1) → ℝ) (b : Bool) : ℝ :=
  ∑ t : Cube n, μ (Fin.cons b t)

private theorem headMass_pos {n : ℕ} {μ : Cube (n + 1) → ℝ}
    (hμ : ∀ x, 0 < μ x) (b : Bool) : 0 < headMass μ b :=
  Finset.sum_pos (fun _ _ => hμ _) Finset.univ_nonempty

private theorem headMass_total {n : ℕ} {μ : Cube (n + 1) → ℝ}
    (hμ : ∑ x, μ x = 1) : headMass μ false + headMass μ true = 1 := by
  rw [sum_cons, Fintype.sum_bool] at hμ
  simpa only [headMass, add_comm] using hμ

private def tailLaw {n : ℕ} (μ : Cube (n + 1) → ℝ) (b : Bool) (x : Cube n) : ℝ :=
  μ (Fin.cons b x) / headMass μ b

private theorem tailLaw_sum {n : ℕ} {μ : Cube (n + 1) → ℝ}
    (hμ : ∀ x, 0 < μ x) (b : Bool) : ∑ x, tailLaw μ b x = 1 := by
  simp only [tailLaw, ← Finset.sum_div]
  exact div_self (headMass_pos hμ b).ne'

private theorem cons_inf {n : ℕ} (a b : Bool) (x y : Cube n) :
    (@Fin.cons n (fun _ => Bool) a x) ⊓ Fin.cons b y =
      @Fin.cons n (fun _ => Bool) (a ⊓ b) (x ⊓ y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem cons_sup {n : ℕ} (a b : Bool) (x y : Cube n) :
    (@Fin.cons n (fun _ => Bool) a x) ⊔ Fin.cons b y =
      @Fin.cons n (fun _ => Bool) (a ⊔ b) (x ⊔ y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem headMass_ordered {n : ℕ} {μ ν : Cube (n + 1) → ℝ}
    (hμ : ∀ x, 0 < μ x) (hν : ∀ x, 0 < ν x) (ht : ∑ x, μ x = ∑ x, ν x)
    (cross : ∀ x y, μ x * ν y ≤ μ (x ⊓ y) * ν (x ⊔ y)) :
    headMass μ true ≤ headMass ν true := by
  let obs (x : Cube (n + 1)) : ℝ := if x 0 then 1 else 0
  have ho : Monotone obs := by
    intro x y hxy
    have h := hxy 0
    cases hx : x 0 <;> cases hy : y 0 <;> simp_all [obs]
    exact (by decide : ¬ true ≤ false) h |>.elim
  have hnon : 0 ≤ obs := fun x => by dsimp [obs]; split <;> norm_num
  have h := holley μ ν obs hnon (fun x => (hμ x).le) (fun x => (hν x).le) ho ht cross
  simpa only [sum_cons, Fintype.sum_bool, obs, Fin.cons_zero, Bool.false_eq_true,
    ite_false, ite_true, zero_mul, one_mul, Finset.sum_const_zero, add_zero, headMass] using h

private def headCoupling (u v : Bool → ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | false, false => v false
  | false, true => v true - u true
  | true, false => 0
  | true, true => u true

private theorem cube_coupling (n : ℕ) (μ ν : Cube n → ℝ) (hμ : ∀ x, 0 < μ x)
    (hν : ∀ x, 0 < ν x) (hμt : ∑ x, μ x = 1) (hνt : ∑ x, ν x = 1)
    (cross : ∀ x y, μ x * ν y ≤ μ (x ⊓ y) * ν (x ⊔ y)) :
    Nonempty (OrderedCoupling μ ν) := by
  induction n with
  | zero =>
    have hone (f : Cube 0 → ℝ) (x : Cube 0) : ∑ y, f y = f x :=
      Finset.sum_eq_single x (fun y _ h => (h (Subsingleton.elim y x)).elim)
        (fun h => (h (Finset.mem_univ x)).elim)
    refine ⟨{ mass := fun _ _ => 1, nonneg := fun _ _ => zero_le_one,
              left := ?_, right := ?_, ordered := ?_ }⟩
    · intro x
      exact (hone (fun _ => 1) x).trans (hμt.symm.trans (hone μ x))
    · intro y
      exact (hone (fun _ => 1) y).trans (hνt.symm.trans (hone ν y))
    · intro x y h
      exact (h (le_of_eq (Subsingleton.elim x y))).elim
  | succ n ih =>
    let m := headCoupling (headMass μ) (headMass ν)
    have hm (a b : Bool) : 0 ≤ m a b := by
      have h := headMass_ordered hμ hν (hμt.trans hνt.symm) cross
      cases a <;> cases b <;> simp [m, headCoupling, (headMass_pos hν false).le,
        (headMass_pos hμ true).le, sub_nonneg.mpr h]
    have hrow (a : Bool) : ∑ b, m a b = headMass μ a := by
      have h₁ := headMass_total hμt
      have h₂ := headMass_total hνt
      cases a
      · simp [m, headCoupling]
        linarith
      · simp [m, headCoupling]
    have hcol (b : Bool) : ∑ a, m a b = headMass ν b := by
      cases b <;> simp [m, headCoupling]
    have hz (a b : Bool) (h : ¬ a ≤ b) : m a b = 0 := by
      cases a <;> cases b <;> simp_all [m, headCoupling]
    have hC (a b : Bool) (hab : a ≤ b) : Nonempty (OrderedCoupling (tailLaw μ a) (tailLaw ν b)) := by
      apply ih _ _
        (fun x => div_pos (hμ _) (headMass_pos hμ a))
        (fun y => div_pos (hν _) (headMass_pos hν b))
        (tailLaw_sum hμ a) (tailLaw_sum hν b)
      intro x y
      have h := cross (Fin.cons a x) (Fin.cons b y)
      rw [cons_inf, cons_sup, inf_eq_left.mpr hab, sup_eq_right.mpr hab] at h
      simp only [div_mul_div_comm]
      exact div_le_div_of_nonneg_right h (mul_pos (headMass_pos hμ a) (headMass_pos hν b)).le
    let C a b (hab : a ≤ b) := Classical.choice (hC a b hab)
    let M (x y : Cube (n + 1)) : ℝ :=
      if hab : x 0 ≤ y 0 then m (x 0) (y 0) * (C _ _ hab).mass (Fin.tail x) (Fin.tail y) else 0
    refine ⟨{ mass := M, nonneg := ?_, left := ?_, right := ?_, ordered := ?_ }⟩
    · intro x y
      unfold M
      split
      · rename_i h
        exact mul_nonneg (hm ..) ((C _ _ h).nonneg ..)
      · exact le_rfl
    · intro x
      calc
        ∑ y, M x y = ∑ b : Bool, ∑ t : Cube n, M x (Fin.cons b t) := sum_cons _
        _ = ∑ b : Bool, m (x 0) b * tailLaw μ (x 0) (Fin.tail x) := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases h : x 0 ≤ b
          · simp only [M, Fin.cons_zero, Fin.tail_cons, dite_eq_left h, ← Finset.mul_sum]
            change m (x 0) b * (∑ t, (C (x 0) b h).mass (Fin.tail x) t) = _
            rw [(C _ _ h).left]
          · simp [M, h, hz _ _ h]
        _ = μ x := by
          rw [← Finset.sum_mul, hrow, tailLaw, Fin.cons_self_tail,
            mul_div_cancel₀ _ (headMass_pos hμ (x 0)).ne']
    · intro y
      calc
        ∑ x, M x y = ∑ a : Bool, ∑ t : Cube n, M (Fin.cons a t) y := sum_cons _
        _ = ∑ a : Bool, m a (y 0) * tailLaw ν (y 0) (Fin.tail y) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : a ≤ y 0
          · simp only [M, Fin.cons_zero, Fin.tail_cons, dite_eq_left h, ← Finset.mul_sum]
            change m a (y 0) * (∑ t, (C a (y 0) h).mass t (Fin.tail y)) = _
            rw [(C _ _ h).right]
          · simp [M, h, hz _ _ h]
        _ = ν y := by
          rw [← Finset.sum_mul, hcol, tailLaw, Fin.cons_self_tail,
            mul_div_cancel₀ _ (headMass_pos hν (y 0)).ne']
    · intro x y hxy
      unfold M
      split
      · rename_i h
        have ht : ¬ Fin.tail x ≤ Fin.tail y := by
          intro ht
          apply hxy
          intro i
          exact Fin.cases h ht i
        rw [(C _ _ h).ordered _ _ ht, mul_zero]
      · rfl

private def cubeOrderIso (E : Type*) [Fintype E] : Cube (Fintype.card E) ≃o Finset E := by
  let i := Fintype.equivFin E
  refine
    { toFun := fun x => Finset.univ.filter fun e => x (i e) = true
      invFun := fun s j => decide (i.symm j ∈ s)
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · intro x
    funext j
    simp
  · intro s
    ext e
    simp
  · intro x y
    constructor
    · intro h j
      have hj : x j = true → y j = true := by
        intro hx
        have hmem : i.symm j ∈ Finset.univ.filter (fun e => x (i e) = true) := by simp [hx]
        simpa using h hmem
      cases h₁ : x j <;> cases h₂ : y j <;> simp_all
    · intro h e he
      have hx : x (i e) = true := by simpa using he
      have hxy := h (i e)
      have hy : y (i e) = true := by
        cases hy : y (i e)
        · rw [hx, hy] at hxy
          exact ((by decide : ¬ true ≤ false) hxy).elim
        · rfl
      simpa using hy

/-- Full-support finite laws on edge sets satisfying the Holley inequality
have an ordered coupling. No separate stochastic coupling theorem is assumed. -/
theorem orderedCoupling_of_holley {E : Type*} [Fintype E] (μ ν : Finset E → ℝ)
    (hμ : ∀ x, 0 < μ x) (hν : ∀ x, 0 < ν x) (hμt : ∑ x, μ x = 1) (hνt : ∑ x, ν x = 1)
    (cross : ∀ x y, μ x * ν y ≤ μ (x ∩ y) * ν (x ∪ y)) :
    Nonempty (OrderedCoupling μ ν) := by
  let i := cubeOrderIso E
  have hμ' : ∑ x, μ (i x) = 1 :=
    (Fintype.sum_equiv i.toEquiv _ _ (fun _ => rfl)).trans hμt
  have hν' : ∑ x, ν (i x) = 1 :=
    (Fintype.sum_equiv i.toEquiv _ _ (fun _ => rfl)).trans hνt
  obtain ⟨C⟩ := cube_coupling _ (μ ∘ i) (ν ∘ i) (fun _ => hμ _) (fun _ => hν _) hμ' hν'
    (fun x y => by simpa only [Function.comp_apply, i.map_inf, i.map_sup] using cross (i x) (i y))
  refine ⟨{ mass := fun x y => C.mass (i.symm x) (i.symm y),
            nonneg := fun _ _ => C.nonneg _ _, left := ?_, right := ?_, ordered := ?_ }⟩
  · intro x
    rw [Fintype.sum_equiv i.symm.toEquiv (fun y => C.mass (i.symm x) (i.symm y))
      (C.mass (i.symm x)) (fun _ => rfl), C.left]
    simp
  · intro y
    rw [Fintype.sum_equiv i.symm.toEquiv (fun x => C.mass (i.symm x) (i.symm y))
      (fun x => C.mass x (i.symm y)) (fun _ => rfl), C.right]
    simp
  · intro x y h
    exact C.ordered _ _ (fun h' => h (by simpa using i.monotone h'))

end
end PaperA.FK
-/
-- P1 END PaperA.FKOrderedCoupling

-- P1 SOURCE PaperA.FKSurfaceResponse block
/-
module

public import PaperA.FKDecreasingTilt
public import PaperA.FKSubgraph
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Finite FK response when the parameters on a selected set of bonds
are varied together. This applies to the face bonds in the surface comparison. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical

variable {V E : Type*} [Fintype E]

/-- Common parameter on the marked bonds, fixed parameters on the others. -/
def markedParameter (B : Finset E) (p : E → ℝ) (t : ℝ) (e : E) : ℝ :=
  if e ∈ B then t else p e

omit [Fintype E] in
theorem markedParameter_admissible (B : Finset E) {p : E → ℝ} (hp : admissible p)
    {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) : admissible (markedParameter B p t) := by
  intro e
  by_cases he : e ∈ B
  · simpa only [markedParameter,he,ite_true] using ht
  · simpa only [markedParameter,he,ite_false] using hp e

def graphConditionalOccupied (G : Graph V E) (p : E → ℝ)
    (A : Finset E → Prop) (e : E) : ℝ :=
  graphEvent G p (fun ω => A ω ∧ e ∈ ω) / graphEvent G p A

private def weightedEvent (G : Graph V E) (p : E → ℝ) (A : Finset E → Prop) : ℝ :=
  ∑ ω, if A ω then weight G p ω else 0

private theorem graphEvent_eq_weightedEvent (G : Graph V E) (p : E → ℝ) (A : Finset E → Prop) :
    graphEvent G p A = weightedEvent G p A / partition G p := by
  unfold graphEvent weightedEvent
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : A ω <;> simp [h,graphLaw]

private def markedScore (B : Finset E) (t : ℝ) (ω : Finset E) : ℝ :=
  ∑ e ∈ B, if e ∈ ω then 1/t else -(1/(1-t))

private theorem hasDerivAt_markedWeight (G : Graph V E) (B : Finset E) (p : E → ℝ)
    (ω : Finset E) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    HasDerivAt (fun x => weight G (markedParameter B p x) ω)
      (weight G (markedParameter B p t) ω * markedScore B t ω) t := by
  let factor (e : E) (x : ℝ) := bondFactor (markedParameter B p x) ω e
  let score (e : E) := if e ∈ B then (if e ∈ ω then 1/t else -(1/(1-t))) else 0
  have localDeriv (e : E) : HasDerivAt (factor e) (factor e t * score e) t := by
    by_cases active : e ∈ B
    · by_cases openBond : e ∈ ω
      · simp only [factor,score,bondFactor,markedParameter,active,openBond,ite_true,
          one_div,mul_inv_cancel₀ ht.ne']
        exact hasDerivAt_id t
      · have notOne : 1-t ≠ 0 := sub_ne_zero.mpr ht₁.ne'
        simp only [factor,score,bondFactor,markedParameter,active,openBond,ite_true,ite_false,
          one_div,mul_neg,mul_inv_cancel₀ notOne]
        exact (hasDerivAt_id t).const_sub 1
    · simpa [factor,score,markedParameter,active,bondFactor] using
        hasDerivAt_const t (bondFactor p ω e)
  have productDeriv (S : Finset E) :
      HasDerivAt (fun x => ∏ e ∈ S, factor e x)
        ((∏ e ∈ S, factor e t) * (∑ e ∈ S, score e)) t := by
    induction S using Finset.induction_on with
    | empty => simpa using hasDerivAt_const t (1 : ℝ)
    | @insert e S he ih =>
      simp only [Finset.prod_insert he, Finset.sum_insert he]
      convert (localDeriv e).mul ih using 1
      ring
  have univScore : (∑ e, score e) = markedScore B t ω := by
    unfold markedScore
    simp only [score, ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun e => e ∈ B) = B by ext e; simp]
  have h := (productDeriv Finset.univ).const_mul ((2 : ℝ)^clusters G ω)
  rw [univScore] at h
  simpa only [weight,factor,mul_assoc] using h

private theorem hasDerivAt_weighted_markedEvent (G : Graph V E) (B : Finset E) (p : E → ℝ)
    (A : Finset E → Prop) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    HasDerivAt (fun x => weightedEvent G (markedParameter B p x) A)
      (∑ ω, (if A ω then weight G (markedParameter B p t) ω else 0)*markedScore B t ω) t := by
  apply HasDerivAt.fun_sum
  intro ω _
  by_cases h : A ω
  · simpa only [h,ite_true] using hasDerivAt_markedWeight G B p ω ht ht₁
  · simpa only [h,ite_false,zero_mul] using hasDerivAt_const t (0 : ℝ)

private theorem weighted_markedScore_sum (G : Graph V E) (B : Finset E) (p : E → ℝ)
    (A : Finset E → Prop) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    (∑ ω, (if A ω then weight G (markedParameter B p t) ω else 0)*markedScore B t ω) =
      ∑ e ∈ B, (weightedEvent G (markedParameter B p t) (fun ω => A ω ∧ e ∈ ω) -
        t * weightedEvent G (markedParameter B p t) A)/(t*(1-t)) := by
  unfold markedScore
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  unfold weightedEvent
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases ha : A ω <;> by_cases he : e ∈ ω <;>
    simp only [ha,he,ite_true,ite_false,true_and,false_and,mul_zero,zero_mul,sub_zero,zero_sub,zero_div]
  all_goals field_simp

private theorem weightedResponse_eq (G : Graph V E) (B : Finset E) (p : E → ℝ)
    (A : Finset E → Prop) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hZ : partition G (markedParameter B p t) ≠ 0) (hA : weightedEvent G (markedParameter B p t) A ≠ 0) :
    (∑ ω, (if A ω then weight G (markedParameter B p t) ω else 0)*markedScore B t ω) /
        weightedEvent G (markedParameter B p t) A =
      (∑ e ∈ B, (graphConditionalOccupied G (markedParameter B p t) A e - t)) / (t*(1-t)) := by
  rw [weighted_markedScore_sum G B p A ht ht₁]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  unfold graphConditionalOccupied
  rw [graphEvent_eq_weightedEvent, graphEvent_eq_weightedEvent]
  field_simp

private theorem weightedEvent_true (G : Graph V E) (p : E → ℝ) :
    weightedEvent G p (fun _ => True) = partition G p := by
  simp only [weightedEvent,partition,ite_true]

set_option maxHeartbeats 1300000 in
/-- The logarithmic response is a sum of conditional minus unconditional
occupation probabilities divided by the Bernoulli variance `t*(1-t)`. -/
theorem hasDerivAt_log_graphEvent_marked (G : Graph V E) (B : Finset E) (p : E → ℝ)
    (hp : admissible p) (D : Finset E → Prop) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hD : 0 < graphEvent G (markedParameter B p t) D) :
    HasDerivAt (fun x => Real.log (graphEvent G (markedParameter B p x) D))
      ((∑ e ∈ B, (graphConditionalOccupied G (markedParameter B p t) D e -
        graphEvent G (markedParameter B p t) (fun ω => e ∈ ω))) / (t*(1-t))) t := by
  let Q := markedParameter B p t
  let N (x : ℝ) := weightedEvent G (markedParameter B p x) D
  let Z (x : ℝ) := weightedEvent G (markedParameter B p x) (fun _ => True)
  let dN := ∑ ω, (if D ω then weight G Q ω else 0)*markedScore B t ω
  let dZ := ∑ ω, weight G Q ω * markedScore B t ω
  have hQ : admissible Q := markedParameter_admissible B hp ⟨ht.le,ht₁.le⟩
  have Zne : Z t ≠ 0 := by
    rw [show Z t = partition G Q from weightedEvent_true ..]
    exact (partition_pos G hQ).ne'
  have prob (x : ℝ) : graphEvent G (markedParameter B p x) D = N x/Z x := by
    rw [graphEvent_eq_weightedEvent]
    simp only [Z,N,weightedEvent_true]
  have Nne : N t ≠ 0 := fun h => by
    rw [prob, h, zero_div] at hD
    exact lt_irrefl _ hD
  have Nderiv : HasDerivAt N dN t := hasDerivAt_weighted_markedEvent G B p D ht ht₁
  have Zderiv : HasDerivAt Z dZ t := by
    simpa only [Z,dZ,Q,ite_true] using hasDerivAt_weighted_markedEvent G B p (fun _ => True) ht ht₁
  have form := (Nderiv.div Zderiv Zne).log (div_ne_zero Nne Zne)
  change HasDerivAt (fun y => Real.log (N y/Z y))
    (((dN*Z t - N t*dZ)/(Z t)^2)/(N t/Z t)) t at form
  have cancel : ((dN*Z t - N t*dZ)/(Z t)^2)/(N t/Z t) = dN/N t-dZ/Z t := by
    field_simp
  rw [cancel] at form
  have Nscore := weightedResponse_eq G B p D ht ht₁ (partition_pos G hQ).ne' Nne
  have Zscore := weightedResponse_eq G B p (fun _ => True) ht ht₁ (partition_pos G hQ).ne' Zne
  change dN/N t = (∑ e ∈ B, (graphConditionalOccupied G Q D e - t))/(t*(1-t)) at Nscore
  simp only [ite_true] at Zscore
  change dZ/Z t = (∑ e ∈ B, (graphConditionalOccupied G Q (fun _ => True) e - t))/(t*(1-t)) at Zscore
  have unconditioned (e : E) :
      graphConditionalOccupied G Q (fun _ => True) e = graphEvent G Q (fun ω => e ∈ ω) := by
    simp only [graphConditionalOccupied, true_and, graphEvent, ite_true, graphLaw_sum G hQ, div_one]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : e ∈ ω <;> simp only [h,ite_true,ite_false]
  simp_rw [unconditioned] at Zscore
  rw [Nscore,Zscore,← sub_div,← Finset.sum_sub_distrib] at form
  have summand (e : E) :
      graphConditionalOccupied G Q D e - t - (graphEvent G Q (fun ω => e ∈ ω) - t) =
        graphConditionalOccupied G Q D e - graphEvent G Q (fun ω => e ∈ ω) := by ring
  simp_rw [summand] at form
  simpa only [prob] using form

private theorem continuous_weightedEvent_marked (G : Graph V E) (B : Finset E) (p : E → ℝ)
    (D : Finset E → Prop) : Continuous (fun t => weightedEvent G (markedParameter B p t) D) := by
  have hWeight (ω : Finset E) : Continuous (fun t => weight G (markedParameter B p t) ω) := by
    unfold weight
    apply continuous_const.mul
    have hProd (S : Finset E) :
        Continuous (fun t => ∏ e ∈ S, bondFactor (markedParameter B p t) ω e) := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using continuous_const
      | @insert e S he ih =>
        simp only [Finset.prod_insert he]
        apply Continuous.mul _ ih
        by_cases h : e ∈ B
        · by_cases openBond : e ∈ ω
          · simp only [markedParameter,bondFactor,h,openBond,ite_true]
            exact continuous_id
          · simp only [markedParameter,bondFactor,h,openBond,ite_true,ite_false]
            exact continuous_const.sub continuous_id
        · simpa only [markedParameter,h,bondFactor,ite_false] using continuous_const
    exact hProd Finset.univ
  have hSum (S : Finset (Finset E)) :
      Continuous (fun t => ∑ ω ∈ S, if D ω then weight G (markedParameter B p t) ω else 0) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert ω S h ih =>
      simp only [Finset.sum_insert h]
      apply Continuous.add _ ih
      by_cases good : D ω
      · simpa only [good,ite_true] using hWeight ω
      · simpa only [good,ite_false] using continuous_const
  exact hSum Finset.univ

/-- Varying the common parameter of the marked bonds gives a measurable
finite-event probability on the real parameter line. -/
theorem measurable_graphEvent_marked (G : Graph V E) (B : Finset E) (p : E → ℝ)
    (D : Finset E → Prop) : Measurable (fun t => graphEvent G (markedParameter B p t) D) := by
  have hZ : Continuous (fun t => partition G (markedParameter B p t)) := by
    simpa only [weightedEvent_true] using continuous_weightedEvent_marked G B p (fun _ => True)
  simp_rw [graphEvent_eq_weightedEvent]
  exact (continuous_weightedEvent_marked G B p D).measurable.div hZ.measurable

/-- Continuity of log event mass at a valid parameter, also when the
marked bonds are deterministically closed. -/
theorem continuousAt_log_graphEvent_marked (G : Graph V E) (B : Finset E) (p : E → ℝ)
    (D : Finset E → Prop) {t : ℝ} (hp : admissible (markedParameter B p t))
    (hD : 0 < graphEvent G (markedParameter B p t) D) :
    ContinuousAt (fun x => Real.log (graphEvent G (markedParameter B p x) D)) t := by
  have hZ : Continuous (fun x => partition G (markedParameter B p x)) := by
    simpa only [weightedEvent_true] using continuous_weightedEvent_marked G B p (fun _ => True)
  have cont := (continuous_weightedEvent_marked G B p D).continuousAt.div hZ.continuousAt
    (partition_pos G hp).ne'
  rw [graphEvent_eq_weightedEvent] at hD
  simp_rw [graphEvent_eq_weightedEvent]
  exact cont.log hD.ne'

end
end PaperA.FK
-/
-- P1 END PaperA.FKSurfaceResponse

-- P1 SOURCE PaperA.FKSurfaceTransfer block
/-
module

public import PaperA.FKSurfaceResponse
public import PaperA.FKFiniteEnergyUpper
public import PaperA.FKWiringCost
public import PaperA.FiniteBadEvents
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrated finite FK comparison for the selected face bonds. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open MeasureTheory Set Filter
open PaperA.FiniteBadEvents
open scoped Topology

variable {V E : Type*} [Fintype V] [Fintype E]

/-- How much conditioning on a decreasing event lowers the occupation
probability of an edge. -/
def occupationDrop (G : Graph V E) (p : E → ℝ) (D : Finset E → Prop) (e : E) : ℝ :=
  graphEvent G p (fun ω => e ∈ ω) - graphConditionalOccupied G p D e

private theorem eventMass_split_inter {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (A B : Ω → Prop) :
    eventMass μ (fun ω => A ω ∧ B ω) + eventMass μ (fun ω => ¬ A ω ∧ B ω) = eventMass μ B := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha,hb]

omit [Fintype V] in
/-- Conditioning on an exterior event can change a bond marginal by
at most the width of the bounds valid on each exterior fiber. -/
theorem occupationDrop_le_of_fiber {X : Type*} [Fintype X] (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (e : E) (observe : Finset E → X) (D : X → Prop)
    (positive : 0 < graphEvent G p (fun ω => D (observe ω))) (lo hi : ℝ)
    (bounds : ∀ x,
      lo * graphEvent G p (fun ω => observe ω = x) ≤
        graphEvent G p (fun ω => e ∈ ω ∧ observe ω = x) ∧
      graphEvent G p (fun ω => e ∈ ω ∧ observe ω = x) ≤
        hi * graphEvent G p (fun ω => observe ω = x)) :
    occupationDrop G p (fun ω => D (observe ω)) e ≤ hi-lo := by
  let μ := graphLaw G p
  let isOpen (ω : Finset E) := e ∈ ω
  have upper := eventMass_inter_le_of_fiber μ observe isOpen (fun _ => True) hi (fun x => (bounds x).2)
  have total : eventMass μ (fun _ => True) = 1 := by
    simp only [eventMass,ite_true,μ,graphLaw_sum G hp]
  simp only [and_true,total,mul_one] at upper
  have lowerFiber (x : X) :
      eventMass μ (fun ω => ¬ isOpen ω ∧ observe ω = x) ≤
        (1-lo)*eventMass μ (fun ω => observe ω = x) := by
    have h := (bounds x).1
    change lo * eventMass μ (fun ω => observe ω = x) ≤
      eventMass μ (fun ω => isOpen ω ∧ observe ω = x) at h
    have split := eventMass_split_inter μ isOpen (fun ω => observe ω = x)
    linarith only [h,split]
  have lowerComp := eventMass_inter_le_of_fiber μ observe (fun ω => ¬ isOpen ω) D (1-lo) lowerFiber
  have lower : lo ≤ graphConditionalOccupied G p (fun ω => D (observe ω)) e := by
    apply (le_div_iff₀ positive).mpr
    have split := eventMass_split_inter μ isOpen (fun ω => D (observe ω))
    have openFirst : (fun ω => D (observe ω) ∧ e ∈ ω) = (fun ω => isOpen ω ∧ D (observe ω)) := by
      funext ω
      exact propext and_comm
    rw [openFirst]
    change lo*eventMass μ (fun ω => D (observe ω)) ≤ eventMass μ (fun ω => isOpen ω ∧ D (observe ω))
    linarith only [split,lowerComp]
  exact sub_le_sub upper lower

private theorem occupationDrop_bounds (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (D : Finset E → Prop) (dec : ∀ a b, a ⊆ b → D b → D a)
    (hD : 0 < graphEvent G p D) (e : E) :
    0 ≤ occupationDrop G p D e ∧ occupationDrop G p D e ≤ p e := by
  have compare := graphEvent_decreasing_occupied_le_mul G hp D dec e
  have cond : graphConditionalOccupied G p D e ≤ graphEvent G p (fun ω => e ∈ ω) :=
    (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using compare)
  have nonneg : 0 ≤ graphConditionalOccupied G p D e := by
    unfold graphConditionalOccupied
    apply div_nonneg _ hD.le
    apply Finset.sum_nonneg
    intro ω _
    split
    · exact graphLaw_nonneg G hp ω
    · exact le_rfl
  exact ⟨sub_nonneg.mpr cond, (sub_le_self _ nonneg).trans (graphEvent_occupied_le_parameter G hp e)⟩

private theorem divided_occupation_bounds {u t x : ℝ} (hu : u < 1)
    (ht : t ∈ Ioc (0:ℝ) u) (hx : 0 ≤ x ∧ x ≤ t) :
    0 ≤ x/(t*(1-t)) ∧ x/(t*(1-t)) ≤ 1/(1-u) := by
  have ht₁ : t < 1 := ht.2.trans_lt hu
  have denom : 0 < t*(1-t) := mul_pos ht.1 (sub_pos.mpr ht₁)
  refine ⟨div_nonneg hx.1 denom.le,?_⟩
  calc
    x/(t*(1-t)) ≤ t/(t*(1-t)) := div_le_div_of_nonneg_right hx.2 denom.le
    _ = 1/(1-t) := by field_simp [ht.1.ne',sub_ne_zero.mpr ht₁.ne']
    _ ≤ 1/(1-u) := one_div_le_one_div_of_le (sub_pos.mpr hu) (by linarith [ht.2])

omit [Fintype V] in
private theorem graphEvent_marked_pos (G : Graph V E) (B : Finset E) (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e < 1) (D : Finset E → Prop) (closed : D ∅)
    {t : ℝ} (ht : 0 ≤ t ∧ t < 1) :
    0 < graphEvent G (markedParameter B p t) D := by
  apply graphEvent_pos_of_empty _ _ D closed
  intro e
  by_cases he : e ∈ B
  · simpa only [markedParameter,he,ite_true] using ht
  · simpa only [markedParameter,he,ite_false] using hp e

set_option maxHeartbeats 1700000 in
/-- Compare the decreasing event with the marked edges closed and with
parameter `u` on those edges. For the edges in `S` only finite energy is
used. The other edges use an integrated bound on the occupation drop. -/
theorem log_graphEvent_marked_zero_sub_le (G : Graph V E) (B S : Finset E) (hS : S ⊆ B)
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (D : Finset E → Prop) (dec : ∀ a b, a ⊆ b → D b → D a) (closed : D ∅)
    {u : ℝ} (hu : 0 < u) (hu₁ : u < 1) (g : ℝ → ℝ)
    (integrable : IntervalIntegrable (fun t => g t/(t*(1-t))) volume 0 u)
    (gap : ∀ t ∈ Ioo (0:ℝ) u, ∀ e ∈ B \ S,
      occupationDrop G (markedParameter B p t) D e ≤ g t) :
    Real.log (graphEvent G (markedParameter B p 0) D) -
        Real.log (graphEvent G (markedParameter B p u) D) ≤
      (S.card : ℝ)*u/(1-u) + ((B \ S).card : ℝ)*(∫ t in (0:ℝ)..u, g t/(t*(1-t))) := by
  let F (t : ℝ) := Real.log (graphEvent G (markedParameter B p t) D)
  let H (t : ℝ) (e : E) := occupationDrop G (markedParameter B p t) D e
  have pUnit : admissible p := fun e => ⟨(hp e).1,(hp e).2.le⟩
  have parameter (t : ℝ) (ht : t ∈ Icc (0:ℝ) u) : admissible (markedParameter B p t) :=
    markedParameter_admissible B pUnit ⟨ht.1,ht.2.trans hu₁.le⟩
  have positive (t : ℝ) (ht : t ∈ Icc (0:ℝ) u) :
      0 < graphEvent G (markedParameter B p t) D :=
    graphEvent_marked_pos G B p hp D closed ⟨ht.1,ht.2.trans_lt hu₁⟩
  have cont : ContinuousOn F (Icc (0:ℝ) u) := fun t ht =>
    (continuousAt_log_graphEvent_marked G B p D (parameter t ht) (positive t ht)).continuousWithinAt
  have diff (t : ℝ) (ht : t ∈ Ioc (0:ℝ) u) :=
    hasDerivAt_log_graphEvent_marked G B p pUnit D ht.1 (ht.2.trans_lt hu₁)
      (positive t ⟨ht.1.le,ht.2⟩)
  have response (t : ℝ) (ht : t ∈ Ioc (0:ℝ) u) :
      -deriv F t = ∑ e ∈ B, H t e/(t*(1-t)) := by
    rw [(diff t ht).deriv, ← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    simp only [H,occupationDrop,neg_sub]
  have bond (t : ℝ) (ht : t ∈ Ioc (0:ℝ) u) (e : E) (he : e ∈ B) :
      0 ≤ H t e/(t*(1-t)) ∧ H t e/(t*(1-t)) ≤ 1/(1-u) := by
    have range := occupationDrop_bounds G (parameter t ⟨ht.1.le,ht.2⟩) D dec
      (positive t ⟨ht.1.le,ht.2⟩) e
    have upper : H t e ≤ t := by simpa only [H,markedParameter,he,ite_true] using range.2
    exact divided_occupation_bounds hu₁ ht ⟨range.1,upper⟩
  have bound (t : ℝ) (ht : t ∈ Ioc (0:ℝ) u) :
      0 ≤ -deriv F t ∧ -deriv F t ≤ (B.card : ℝ)/(1-u) := by
    rw [response t ht]
    refine ⟨Finset.sum_nonneg (fun e he => (bond t ht e he).1),?_⟩
    calc
      _ ≤ ∑ _e ∈ B, 1/(1-u) := Finset.sum_le_sum (fun e he => (bond t ht e he).2)
      _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]
  have dIntegral : IntervalIntegrable (fun t => -deriv F t) volume (0:ℝ) u := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).2
    have constInt : IntegrableOn (fun _ : ℝ => (B.card : ℝ)/(1-u)) (Ioc (0:ℝ) u) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    refine constInt.mono' (measurable_deriv F).neg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (bound t ht).1]
    exact (bound t ht).2
  have dIntegrable : IntervalIntegrable (deriv F) volume 0 u := by
    have eq : -(fun t => -deriv F t) = deriv F := by funext t; exact neg_neg _
    rw [← eq]
    exact dIntegral.neg
  have formula : (∫ t in (0:ℝ)..u, -deriv F t) = F 0-F u := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_deriv_eq_sub_uIoo
        (by simpa only [uIcc_of_le hu.le] using cont) ?_ dIntegrable]
    · ring
    · intro t ht
      rw [uIoo_of_le hu.le] at ht
      exact (diff t ⟨ht.1,ht.2.le⟩).differentiableAt
  have constInt : IntervalIntegrable (fun _ : ℝ => (S.card : ℝ)/(1-u)) volume (0:ℝ) u :=
    intervalIntegrable_const
  have gapInt : IntervalIntegrable
      (fun t => ((B \ S).card : ℝ)*(g t/(t*(1-t)))) volume (0:ℝ) u :=
    integrable.const_mul _
  change F 0-F u ≤ _
  calc
    _ = ∫ t in (0:ℝ)..u, -deriv F t := formula.symm
    _ ≤ ∫ t in (0:ℝ)..u, (S.card : ℝ)/(1-u) + ((B \ S).card : ℝ)*(g t/(t*(1-t))) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hu.le dIntegral (constInt.add gapInt)
      intro t ht
      rw [response t ⟨ht.1,ht.2.le⟩]
      have split : B = S ∪ (B \ S) := (Finset.union_sdiff_of_subset hS).symm
      nth_rw 1 [split]
      rw [Finset.sum_union (Finset.disjoint_sdiff)]
      apply add_le_add
      · calc
          _ ≤ ∑ _e ∈ S, 1/(1-u) := Finset.sum_le_sum (fun e he => (bond t ⟨ht.1,ht.2.le⟩ e (hS he)).2)
          _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]
      · calc
          _ ≤ ∑ _e ∈ B \ S, g t/(t*(1-t)) := Finset.sum_le_sum (fun e he =>
            div_le_div_of_nonneg_right (gap t ht e he)
              (mul_nonneg ht.1.le (sub_nonneg.mpr (ht.2.trans hu₁).le)))
          _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by
      rw [intervalIntegral.integral_add constInt gapInt, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul]
      simp only [sub_zero,smul_eq_mul]
      ring

omit [Fintype V] [Fintype E] in
/-- The integrated response vanishes for occupation differences that
vanish pointwise. The upper finite-energy bound controls division by
the parameter even arbitrarily close to zero. -/
theorem integral_occupationDifference_tendsto_zero {u : ℝ} (hu : 0 < u) (hu₁ : u < 1)
    (g : ℕ → ℝ → ℝ) (measurable : ∀ n, Measurable (g n))
    (bounded : ∀ n t, t ∈ Ioc (0:ℝ) u → 0 ≤ g n t ∧ g n t ≤ t)
    (pointwise : ∀ t ∈ Ioc (0:ℝ) u, Tendsto (fun n => g n t) atTop (𝓝 0)) :
    (∀ n, IntervalIntegrable (fun t => g n t/(t*(1-t))) volume (0:ℝ) u) ∧
      Tendsto (fun n => ∫ t in (0:ℝ)..u, g n t/(t*(1-t))) atTop (𝓝 0) := by
  have measDiv (n : ℕ) : Measurable (fun t => g n t/(t*(1-t))) :=
    (measurable n).div (measurable_id.mul (measurable_const.sub measurable_id))
  have normBound (n : ℕ) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) u) :
      ‖g n t/(t*(1-t))‖ ≤ 1/(1-u) := by
    have bounds := divided_occupation_bounds hu₁ ht (bounded n t ht)
    simpa only [Real.norm_eq_abs,abs_of_nonneg bounds.1] using bounds.2
  constructor
  · intro n
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).2
    have constInt : IntegrableOn (fun _ : ℝ => 1/(1-u)) (Ioc (0:ℝ) u) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    refine constInt.mono' (measDiv n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using normBound n t ht
  · have limit := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (F := fun n t => g n t/(t*(1-t))) (f := fun _ => (0:ℝ))
        (μ := volume) (a := 0) (b := u)
        (fun _ => 1/(1-u))
        (Eventually.of_forall (fun n => (measDiv n).aestronglyMeasurable))
        (Eventually.of_forall (fun n => ae_of_all _ (fun t ht =>
          normBound n t (by rwa [uIoc_of_le hu.le] at ht))))
        intervalIntegrable_const
        (ae_of_all _ (fun t ht => by
          rw [uIoc_of_le hu.le] at ht
          simpa only [zero_div] using (pointwise t ht).div_const (t*(1-t))))
    simpa only [intervalIntegral.integral_zero] using limit

variable {W : Type*} [Fintype W]

set_option maxHeartbeats 1300000 in
/-- Combine removal of the extra deterministic wires with closing the
marked face bonds. The exponent displays all three comparison costs. -/
theorem graphEvent_marked_zero_le_exp_of_wired (G : Graph V E) (w : W → V × V)
    (B S : Finset E) (hS : S ⊆ B) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (D : Finset E → Prop) (dec : ∀ a b, a ⊆ b → D b → D a) (closed : D ∅)
    {u : ℝ} (hu : 0 < u) (hu₁ : u < 1) (g : ℝ → ℝ)
    (integrable : IntervalIntegrable (fun t => g t/(t*(1-t))) volume 0 u)
    (gap : ∀ t ∈ Ioo (0:ℝ) u, ∀ e ∈ B \ S,
      occupationDrop G (markedParameter B p t) D e ≤ g t)
    (exponent : ℝ)
    (wired : graphEvent (G.addWires w) (Sum.elim (markedParameter B p u) (fun _ => 1))
      (fun ω => D ω.toLeft) ≤ Real.exp exponent) :
    graphEvent G (markedParameter B p 0) D ≤
      Real.exp (exponent + (Fintype.card W : ℝ)*Real.log 2 +
        (S.card : ℝ)*u/(1-u) + ((B \ S).card : ℝ)*(∫ t in (0:ℝ)..u, g t/(t*(1-t)))) := by
  let cost := (S.card : ℝ)*u/(1-u) + ((B \ S).card : ℝ)*(∫ t in (0:ℝ)..u, g t/(t*(1-t)))
  have hpu : admissible (markedParameter B p u) :=
    markedParameter_admissible B (fun e => ⟨(hp e).1,(hp e).2.le⟩) ⟨hu.le,hu₁.le⟩
  have response := log_graphEvent_marked_zero_sub_le G B S hS p hp D dec closed hu hu₁ g integrable gap
  have response' : Real.log (graphEvent G (markedParameter B p 0) D) ≤
      cost + Real.log (graphEvent G (markedParameter B p u) D) := by
    change _ - _ ≤ cost at response
    linarith only [response]
  have expBound := Real.exp_le_exp.mpr response'
  rw [Real.exp_log (graphEvent_marked_pos G B p hp D closed ⟨le_rfl,hu.trans hu₁⟩), Real.exp_add,
    Real.exp_log (graphEvent_marked_pos G B p hp D closed ⟨hu.le,hu₁⟩)] at expBound
  have forcing := graphEvent_le_of_forceWires G w hpu D
  have powExp : (2 : ℝ)^Fintype.card W =
      Real.exp ((Fintype.card W : ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ Real.exp cost * graphEvent G (markedParameter B p u) D := expBound
    _ ≤ Real.exp cost * ((2 : ℝ)^Fintype.card W * Real.exp exponent) :=
      mul_le_mul_of_nonneg_left
        (forcing.trans (mul_le_mul_of_nonneg_left wired (by positivity))) (Real.exp_pos cost).le
    _ = _ := by
      rw [powExp, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [cost]
      ring

end
end PaperA.FK
-/
-- P1 END PaperA.FKSurfaceTransfer

-- P1 SOURCE PaperA.IsingCertificateEmbedding block
/-
module

public import PaperA.IsingCertificateTranslate

/-! A free internal correlation and its crossing coefficient are unchanged
under a graph embedding that retains every edge incident to the set. -/

@[expose] public section
namespace PaperA.FK.Graph.Embedding
noncomputable section
open scoped Classical BigOperators
open PaperA.Ising

variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
  {G : Graph V E} {H : Graph W F} (i : G.Embedding H)

omit [Fintype V] [Fintype W] in
private theorem boundary_at_image (A : Finset E) (u : V) :
    (incident H).mulVecLin (edgeBits (A.map i.edge)) (i.vertex u) =
      (incident G).mulVecLin (edgeBits A) u := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  symm
  apply Fintype.sum_of_injective i.edge i.edge.injective
  · intro f hf
    have hn : f ∉ A.map i.edge := fun h =>
      let ⟨e, _, he⟩ := Finset.mem_map.mp h
      hf ⟨e, he⟩
    simp [edgeBits, hn]
  · intro e
    simp [edgeBits, incident, i.src_eq, i.dst_eq, Finset.mem_map, i.edge.injective.eq_iff,
      i.vertex.injective.eq_iff]

omit [Fintype V] [Fintype W] [Fintype E] in
private theorem boundary_zero_off_image (A : Finset E) (w : W) (hw : w ∉ Set.range i.vertex) :
    (incident H).mulVecLin (edgeBits (A.map i.edge)) w = 0 := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro f _
  by_cases hf : f ∈ A.map i.edge
  · obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hf
    have hs : w ≠ (H.src (i.edge e)) := fun h => hw ⟨G.src e, (i.src_eq e).symm.trans h.symm⟩
    have hd : w ≠ (H.dst (i.edge e)) := fun h => hw ⟨G.dst e, (i.dst_eq e).symm.trans h.symm⟩
    simp [incident, hs, hd]
  · simp [edgeBits, hf]

omit [Fintype V] [Fintype W] in
private theorem boundary_equiv_of_supported (A : Finset E) (ξ : Bits W)
    (hξ : ∀ w ∉ Set.range i.vertex, ξ w = 0) :
    (incident H).mulVecLin (edgeBits (A.map i.edge)) = ξ ↔
      (incident G).mulVecLin (edgeBits A) = ξ ∘ i.vertex := by
  constructor
  · intro h
    funext u
    rw [← i.boundary_at_image A u, h]
    rfl
  · intro h
    funext w
    by_cases hw : w ∈ Set.range i.vertex
    · obtain ⟨u, rfl⟩ := hw
      rw [i.boundary_at_image, h]
      rfl
    · rw [i.boundary_zero_off_image A w hw, hξ w hw]

theorem sourceSumOn_map (x : F → ℝ) (P : Finset E) (ξ : Bits W)
    (hξ : ∀ w ∉ Set.range i.vertex, ξ w = 0) :
    sourceSumOn H x (P.map i.edge) ξ = sourceSumOn G (x ∘ i.edge) P (ξ ∘ i.vertex) := by
  unfold sourceSumOn
  symm
  apply Fintype.sum_of_injective (Finset.map i.edge) (Finset.map_injective i.edge)
  · intro B hB
    have hn : ¬B ⊆ P.map i.edge := by
      intro hsub
      apply hB
      refine ⟨i.restrict B, ?_⟩
      ext f
      constructor
      · rintro hf
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hf
        exact (i.mem_restrict _ _).1 he
      · intro hf
        obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp (hsub hf)
        exact Finset.mem_map_of_mem i.edge ((i.mem_restrict _ _).2 hf)
    simp [hn]
  · intro A
    simp only [Finset.map_subset_map, i.boundary_equiv_of_supported A ξ hξ,
      sourceWeight, Finset.prod_map, Function.comp_apply]

theorem sourceCorrelationOn_map (x : F → ℝ) (P : Finset E) (u v : V) :
    sourceCorrelationOn H x (P.map i.edge) (i.vertex u) (i.vertex v) =
      sourceCorrelationOn G (x ∘ i.edge) P u v := by
  have hξ : ∀ w ∉ Set.range i.vertex, twoSource (i.vertex u) (i.vertex v) w = 0 := by
    intro w hw
    have hu : w ≠ i.vertex u := fun h => hw ⟨u, h.symm⟩
    have hv : w ≠ i.vertex v := fun h => hw ⟨v, h.symm⟩
    simp [twoSource, Pi.single_apply, hu, hv]
  have hc : twoSource (i.vertex u) (i.vertex v) ∘ i.vertex = twoSource u v := by
    funext a
    simp [twoSource, Pi.single_apply, i.vertex.injective.eq_iff]
  unfold sourceCorrelationOn
  rw [i.sourceSumOn_map x P _ hξ, i.sourceSumOn_map x P 0 (fun _ _ => rfl), hc]
  rfl

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] in
theorem crosses_map_iff (S : Finset V) (e : E) (a b : V) :
    Crosses H (S.map i.vertex) (i.edge e) (i.vertex a) (i.vertex b) ↔ Crosses G S e a b := by
  simp [Crosses, i.src_eq, i.dst_eq, i.vertex.injective.eq_iff]

theorem internalEdges_map (S : Finset V)
    (hcover : ∀ e, H.src e ∈ S.map i.vertex → e ∈ Set.range i.edge) :
    internalEdges H (S.map i.vertex) = (internalEdges G S).map i.edge := by
  ext e
  constructor
  · intro he
    have hEnds := (Finset.mem_filter.mp he).2
    obtain ⟨a, rfl⟩ := hcover e hEnds.1
    apply Finset.mem_map_of_mem
    simpa [internalEdges, i.src_eq, i.dst_eq] using hEnds
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    simpa [internalEdges, i.src_eq, i.dst_eq] using ha

theorem sum_exitWeight_map (x : F → ℝ) (S : Finset V) (u : V)
    (hcover : ∀ e, H.src e ∈ S.map i.vertex ∨ H.dst e ∈ S.map i.vertex →
      e ∈ Set.range i.edge) :
    (∑ j, exitWeight H x (S.map i.vertex) (i.vertex u) j) =
      ∑ j, exitWeight G (x ∘ i.edge) S u j := by
  let embed := i.edge.prodMap (i.vertex.prodMap i.vertex)
  symm
  apply Fintype.sum_of_injective embed embed.injective
  · rintro ⟨e,a,b⟩ hn
    have hNot : ¬Crosses H (S.map i.vertex) e a b := by
      intro h
      have hm : H.src e ∈ S.map i.vertex ∨ H.dst e ∈ S.map i.vertex := by
        rcases h.2.2 with he | he
        · exact Or.inl (he.1.symm ▸ h.1)
        · exact Or.inr (he.2.symm ▸ h.1)
      obtain ⟨f, rfl⟩ := hcover e hm
      apply hn
      rcases h.2.2 with he | he
      · exact ⟨(f,G.src f,G.dst f), by simp [embed, ← he.1, ← he.2, i.src_eq, i.dst_eq]⟩
      · exact ⟨(f,G.dst f,G.src f), by simp [embed, ← he.1, ← he.2, i.src_eq, i.dst_eq]⟩
    simp [exitWeight, hNot]
  · rintro ⟨e,a,b⟩
    have hProd : embed (e, a, b) = (i.edge e, i.vertex a, i.vertex b) := rfl
    simp only [hProd, exitWeight, i.crosses_map_iff, Function.comp_apply,
      i.internalEdges_map S (fun f hf => hcover f (Or.inl hf)), i.sourceCorrelationOn_map]

end
end PaperA.FK.Graph.Embedding
-/
-- P1 END PaperA.IsingCertificateEmbedding

-- P1 SOURCE PaperA.IsingCertificateTranslate block
/-
module

public import PaperA.IsingTorusIsometries
public import PaperA.IsingOrderedMemory

/-! Transport of the free internal correlations and the oriented crossing
coefficient to every translate of one finite periodic neighbourhood. -/

@[expose] public section
namespace PaperA.Ising.GraphRelabel
noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V W E D : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype D]
  {G : Graph V E} {H : Graph W D} (f : GraphRelabel G H)

theorem sourceSumOn_map (x : D → ℝ) (allowed : Finset E) (ξ : Bits W) :
    sourceSumOn H x (allowed.map f.edge.toEmbedding) ξ =
      sourceSumOn G (x ∘ f.edge) allowed (ξ ∘ f.vertex) := by
  rw [sourceSumOn_eq_zero_extension, sourceSumOn_eq_zero_extension, f.sourceSum_map]
  congr 1
  funext e
  change (if f.edge e ∈ allowed.map f.edge.toEmbedding then x (f.edge e) else 0) = _
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Function.comp_apply]

theorem sourceCorrelationOn_map (x : D → ℝ) (allowed : Finset E) (u v : V) :
    sourceCorrelationOn H x (allowed.map f.edge.toEmbedding) (f.vertex u) (f.vertex v) =
      sourceCorrelationOn G (x ∘ f.edge) allowed u v := by
  simp only [sourceCorrelationOn, f.sourceSumOn_map, f.twoSource_comp]
  rfl

theorem internalEdges_map (S : Finset V) :
    internalEdges H (S.map f.vertex.toEmbedding) =
      (internalEdges G S).map f.edge.toEmbedding := by
  ext e
  obtain ⟨a, rfl⟩ := f.edge.surjective e
  simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map_equiv, Equiv.symm_apply_apply]
  rcases f.ends a with h | h
  · simp [h.1, h.2]
  · simp [h.1, h.2, and_comm]

omit [Fintype V] [Fintype W] [Fintype E] [Fintype D] in
theorem crosses_map_iff (S : Finset V) (e : E) (a b : V) :
    Crosses H (S.map f.vertex.toEmbedding) (f.edge e) (f.vertex a) (f.vertex b) ↔
      Crosses G S e a b := by
  simp only [Crosses, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  rcases f.ends e with h | h
  · simp [h.1, h.2]
  · simp only [h.1, h.2, Equiv.apply_eq_iff_eq]
    tauto

theorem exitWeight_map (x : D → ℝ) (S : Finset V) (u : V) (j : E × V × V) :
    exitWeight H x (S.map f.vertex.toEmbedding) (f.vertex u)
        ((f.edge.prodCongr (f.vertex.prodCongr f.vertex)) j) =
      exitWeight G (x ∘ f.edge) S u j := by
  rcases j with ⟨e, a, b⟩
  simp only [exitWeight, Equiv.prodCongr_apply, Prod.map_apply, f.crosses_map_iff,
    f.internalEdges_map, f.sourceCorrelationOn_map, Function.comp_apply]

theorem sum_exitWeight_map (x : D → ℝ) (S : Finset V) (u : V) :
    (∑ j, exitWeight H x (S.map f.vertex.toEmbedding) (f.vertex u) j) =
      ∑ j, exitWeight G (x ∘ f.edge) S u j := by
  rw [← Equiv.sum_comp (f.edge.prodCongr (f.vertex.prodCongr f.vertex))]
  exact Finset.sum_congr rfl fun j _ => f.exitWeight_map x S u j

end
end PaperA.Ising.GraphRelabel

@[expose] public section
namespace PaperA.Ising.Torus
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical

variable {L : ℕ} [NeZero L]

theorem distance_translate (u v s : Vertex L) : distance (u + s) (v + s) = distance u v := by
  unfold distance
  apply Finset.sum_congr rfl
  intro i _
  change cycleNorm (v i + s i - (u i + s i)) = cycleNorm (v i - u i)
  congr 1
  abel

/-- In the homogeneous coefficient calculation, one actual periodic
neighbourhood at the origin supplies the certificate for every root. -/
def FiniteCertificate.of_origin (hL : 5 ≤ L) {w α : ℝ} {R : ℕ} (S : Finset (Vertex L))
    (hroot : 0 ∈ S) (hnear : ∀ v ∈ S, distance 0 v < R)
    (hsum : (∑ j, exitWeight (graph L) (fun _ => Real.exp (-w)) S 0 j) ≤ α) :
    FiniteCertificate L w R α where
  neighbourhood u := S.map (translateVertex u).toEmbedding
  root_mem u := by
    exact Finset.mem_map.mpr ⟨0, hroot, by simp⟩
  within_radius u v hv := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
    simpa only [Equiv.toEmbedding_apply, translateVertex_apply, zero_add] using
      (distance_translate 0 a u).trans_lt (hnear a ha)
  crossing_sum u := by
    have h := (translationRelabel hL u).sum_exitWeight_map (fun _ => Real.exp (-w)) S 0
    change (∑ j, exitWeight (graph L) (fun _ => Real.exp (-w))
      (S.map (translateVertex u).toEmbedding) (0 + u) j) =
        ∑ j, exitWeight (graph L) (fun _ => Real.exp (-w)) S 0 j at h
    rw [zero_add] at h
    exact h.trans_le hsum

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingCertificateTranslate

-- P1 SOURCE PaperA.IsingFiniteLatticeCertificate block
/-
module

public import PaperA.IsingFreeLatticeBox
public import PaperA.IsingTorusPaths

/-! Appendix B with a single free-lattice coefficient as explicit input.
The finite-to-periodic transfer, including every incident edge, is internal
to the proof. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Cubical PaperA.Ising.Torus

/-- The finite data supplied by infinite-lattice Ising sharpness. The free
correlations entering the coefficient use only edges internal to the set. -/
structure FreeCertificate (activity : ℝ) (R : ℕ) (α : ℝ) where
  neighbourhood : Finset (BoxVertex R)
  root_mem : center R ∈ neighbourhood
  within_radius : ∀ v ∈ neighbourhood, radialDistance R v < R
  crossing_sum : (∑ j, exitWeight (boxGraph R) (fun _ => activity)
    neighbourhood (center R) j) ≤ α

def LatticeSharpnessInput (K : ℝ) : Prop :=
  ∃ (R : ℕ) (α : ℝ), 0 < R ∧ 0 < α ∧ α < 1 ∧
    Nonempty (FreeCertificate (Real.tanh K) R α)

variable {L R : ℕ} [NeZero L] {activity α : ℝ}

theorem FreeCertificate.torus_data (C : FreeCertificate activity R α)
    (hL : 5 ≤ L) (hsize : 4*R + 4 ≤ L) :
    ∃ neighbourhood : Vertex L → Finset (Vertex L),
      (∀ u, u ∈ neighbourhood u) ∧
      (∀ u v, v ∈ neighbourhood u → distance u v < R) ∧
      (∀ u, (∑ j, exitWeight (graph L) (fun _ => activity) (neighbourhood u) u j) ≤ α) := by
  let hbox : 2*R + 1 ≤ L := by omega
  let i := boxEmbedding hL hbox
  let c := i.vertex (center R)
  let S := C.neighbourhood.map i.vertex
  let move (u : Vertex L) := translateVertex (u - c)
  have hcenter (u : Vertex L) : move u c = u := by simp [move, add_comm c]
  have hinc (e : Bond L) : (graph L).src e ∈ S ∨ (graph L).dst e ∈ S →
      e ∈ Set.range i.edge :=
    boxEmbedding_covers_incident hL hbox C.neighbourhood C.within_radius e
  have hcross : (∑ j, exitWeight (graph L) (fun _ => activity) S c j) ≤ α :=
    (i.sum_exitWeight_map (fun _ => activity) C.neighbourhood (center R) hinc).trans_le C.crossing_sum
  refine ⟨fun u => S.map (move u).toEmbedding, ?_, ?_, ?_⟩
  · intro u
    exact Finset.mem_map.mpr ⟨c, Finset.mem_map_of_mem i.vertex C.root_mem, hcenter u⟩
  · intro u v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    have hloc : distance c (i.vertex b) < R :=
      (distance_center_box_embedding hsize hbox b).trans_lt (C.within_radius b hb)
    calc
      _ = distance (move u c) (move u (i.vertex b)) := by rw [hcenter, Equiv.toEmbedding_apply]
      _ = distance c (i.vertex b) := distance_translate _ _ _
      _ < R := hloc
  · intro u
    have ht := (translationRelabel hL (u - c)).sum_exitWeight_map (fun _ => activity) S c
    change (∑ j, exitWeight (graph L) (fun _ => activity) (S.map (move u).toEmbedding)
      (move u c) j) = ∑ j, exitWeight (graph L) (fun _ => activity) S c j at ht
    rw [hcenter] at ht
    exact ht.trans_le hcross

def FreeCertificate.toFiniteCertificate {w : ℝ}
    (C : FreeCertificate (Real.exp (-w)) R α) (hL : 5 ≤ L) (hsize : 4*R + 4 ≤ L) :
    FiniteCertificate L w R α where
  neighbourhood := (C.torus_data hL hsize).choose
  root_mem := (C.torus_data hL hsize).choose_spec.1
  within_radius := (C.torus_data hL hsize).choose_spec.2.1
  crossing_sum := (C.torus_data hL hsize).choose_spec.2.2

theorem torus_source_correlation_of_free_certificate (hL : 5 ≤ L) (hsize : 4*R + 4 ≤ L)
    (C : FreeCertificate activity R α) (hR : 0 < R) (hα : 0 < α) (hα1 : α < 1)
    (ha : activity ≤ 1) (x : Bond L → ℝ) (hx : ∀ e, 0 ≤ x e) (hxa : ∀ e, x e ≤ activity) :
    ∀ u v : Vertex L, sourceCorrelation (graph L) x u v ≤ α ^ (distance u v / R) ∧
      sourceCorrelation (graph L) x u v ≤
        α⁻¹ * Real.exp (-(GibbsRegional.isingDecay α R) * distance u v) := by
  obtain ⟨N, hroot, hnear, hcert⟩ := C.torus_data hL hsize
  apply finite_set_correlation_bound (graph L) hx (fun _ => ha) hxa distance distance_triangle
    N hR hroot hnear _ hα hα1 hcert
  intro u e a b h
  have hra := hnear u a h.1
  have hab : Step (graph L) Finset.univ a b := ⟨e, Finset.mem_univ _, h.2.2⟩
  have h1 := step_distance_le_one hL hab
  have h2 := distance_triangle u a b
  omega

private theorem tanh_monotone : Monotone Real.tanh := by
  intro a b hab
  apply (Real.artanh_le_artanh_iff
    (Set.mem_Ioo.mpr ⟨Real.neg_one_lt_tanh a, Real.tanh_lt_one a⟩)
    (Set.mem_Ioo.mpr ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩)).mp
  simpa only [Real.artanh_tanh] using hab

private theorem tanh_nonnegative {K : ℝ} (hK : 0 ≤ K) : 0 ≤ Real.tanh K := by
  simpa only [Real.tanh_zero] using tanh_monotone hK

/-- The two torus correlation estimates in `lem:finite-Ising`. -/
theorem ising_torus_correlation_of_free_certificate (hL : 5 ≤ L) (hsize : 4*R + 4 ≤ L)
    {K : ℝ} (C : FreeCertificate (Real.tanh K) R α) (hR : 0 < R) (hα : 0 < α) (hα1 : α < 1)
    (Kedge : Bond L → ℝ) (hKedge : ∀ e, 0 ≤ Kedge e) (hdom : ∀ e, Kedge e ≤ K)
    (u v : Vertex L) :
    isingCorrelation (graph L) Kedge u v ≤ α ^ (distance u v / R) ∧
      isingCorrelation (graph L) Kedge u v ≤
        α⁻¹ * Real.exp (-(GibbsRegional.isingDecay α R) * distance u v) := by
  rw [isingCorrelation_eq_source (graph L) Kedge hKedge u v]
  exact torus_source_correlation_of_free_certificate hL hsize C hR hα hα1 (Real.tanh_lt_one K).le
    _ (fun e => tanh_nonnegative (hKedge e)) (fun e => tanh_monotone (hdom e)) u v

/-- The high-temperature shell sum in `lem:finite-Ising`. -/
theorem ising_torus_high_temperature_tail (hL : 5 ≤ L)
    {K : ℝ} (hK : 0 ≤ K) (hsmall : 7 * Real.tanh K < 1)
    (Kedge : Bond L → ℝ) (hKedge : ∀ e, 0 ≤ Kedge e) (hdom : ∀ e, Kedge e ≤ K)
    (u : Vertex L) {k : ℕ} (hk : 1 ≤ k) :
    (∑ v ∈ (Finset.univ.filter fun v : Vertex L => k ≤ distance u v),
        isingCorrelation (graph L) Kedge u v) ≤
      (8 / 7 : ℝ) * (7 * Real.tanh K) ^ k / (1 - 7 * Real.tanh K) := by
  simp_rw [isingCorrelation_eq_source (graph L) Kedge hKedge]
  exact torus_source_path_sum hL _ (fun e => tanh_nonnegative (hKedge e)) (tanh_nonnegative hK)
    (fun e => tanh_monotone (hdom e)) hsmall u hk

/-- Reaching sup-radius at least `k` in the free periodic FK law. -/
theorem fk_reaches_radius_of_free_certificate (hL : 5 ≤ L) (hsize : 4*R + 4 ≤ L)
    {K : ℝ} (C : FreeCertificate (Real.tanh K) R α) (hR : 0 < R) (hα : 0 < α) (hα1 : α < 1)
    (Kedge : Bond L → ℝ) (hKedge : ∀ e, 0 ≤ Kedge e) (hdom : ∀ e, Kedge e ≤ K)
    (u : Vertex L) {k : ℕ} (hk : 1 ≤ k) (hsmall : 2*k < L) :
    graphEvent (graph L) (bondFromActivity fun e => Real.tanh (Kedge e))
      (fun A => ∃ v, v ∉ supBall u (k - 1) ∧ Reach (graph L) A u v) ≤
      GibbsRegional.shell k * α ^ (k / R) := by
  let x (e : Bond L) := Real.tanh (Kedge e)
  have hx (e : Bond L) : 0 ≤ x e ∧ x e ≤ 1 :=
    ⟨tanh_nonnegative (hKedge e), (Real.tanh_lt_one _).le⟩
  refine (graphEvent_mono_event (graph L) (bondFromActivity_mem x hx)
    (B := fun A => ∃ v ∈ supShell u k, Reach (graph L) A u v) ?_).trans ?_
  · rintro A ⟨v, hFar, hp⟩
    exact first_hit_supShell hL hk hp hFar
  · have hb := fk_shell_bound (graph L) x hx distance u (supShell u k) (R := R)
      hα.le hα1.le (fun _ hv => supShell_distance hv)
      (fun v => (torus_source_correlation_of_free_certificate hL hsize C hR hα hα1
        (Real.tanh_lt_one K).le x (fun e => (hx e).1) (fun e => tanh_monotone (hdom e)) u v).1)
    rw [supShell_card_real u hk hsmall] at hb
    exact hb

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.IsingFiniteLatticeCertificate

-- P1 SOURCE PaperA.IsingFreeLatticeBox block
/-
module

public import PaperA.IsingCertificateEmbedding

/-! A free box in the nearest-neighbour lattice, with integer coordinates
shifted by its radius. Its interior and all incident edges fit into the
physical periodic bond graph. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Cubical
open PaperA.Ising.Torus

abbrev BoxVertex (R : ℕ) := Axis → Fin (2*R + 1)

abbrev BoxBond (R : ℕ) := {a : Axis × BoxVertex R // (a.2 a.1).val < 2*R}

instance (R : ℕ) : Fintype (BoxBond R) :=
  Fintype.ofFinite _

def boxGraph (R : ℕ) : Graph (BoxVertex R) (BoxBond R) where
  src b := b.val.2
  dst b := Function.update b.val.2 b.val.1 ⟨(b.val.2 b.val.1).val + 1, by have := b.property; omega⟩

def center (R : ℕ) : BoxVertex R := fun _ => ⟨R, by omega⟩

def radialDistance (R : ℕ) (v : BoxVertex R) : ℕ :=
  ∑ i, (((v i).val - R) + (R - (v i).val))

theorem radialDistance_lt_interior {R : ℕ} (v : BoxVertex R)
    (hv : radialDistance R v < R) (i : Axis) : 0 < (v i).val ∧ (v i).val < 2*R := by
  have hi : ((v i).val - R) + (R - (v i).val) ≤ radialDistance R v :=
    Finset.single_le_sum (f := fun j => ((v j).val - R) + (R - (v j).val))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

variable {L R : ℕ} [NeZero L]

def boxVertexEmbedding (hsize : 2*R + 1 ≤ L) : BoxVertex R ↪ Vertex L where
  toFun v i := (v i).castLE hsize
  inj' := by
    intro u v huv
    funext j
    exact Fin.castLE_injective _ (congrFun huv j)

private theorem boxVertexEmbedding_apply (hsize : 2*R + 1 ≤ L) (v : BoxVertex R) (i : Axis) :
    boxVertexEmbedding hsize v i = (v i).castLE hsize := rfl

private theorem forward_box_dst (hsize : 2*R + 1 ≤ L) (b : BoxBond R) :
    forwardVertex b.val.1 (boxVertexEmbedding hsize b.val.2) =
      boxVertexEmbedding hsize ((boxGraph R).dst b) := by
  funext j
  by_cases hj : j = b.val.1
  · subst j
    simp only [forwardVertex, boxGraph, boxVertexEmbedding_apply, Function.update_self]
    apply Fin.ext
    rw [Fin.val_add_one_of_lt']
    · rfl
    · have h := b.property
      simpa only [Fin.val_castLE] using (show (b.val.2 b.val.1).val + 1 < L by omega)
  · simp [forwardVertex, boxGraph, boxVertexEmbedding_apply, Function.update_of_ne hj]

private theorem box_anchor_le_forward (hsize : 2*R + 1 ≤ L) (b : BoxBond R) :
    (boxVertexEmbedding hsize b.val.2) b.val.1 ≤
      (boxVertexEmbedding hsize b.val.2) b.val.1 + 1 := by
  change ((b.val.2 b.val.1).castLE hsize).val ≤ (((b.val.2 b.val.1).castLE hsize) + 1).val
  rw [Fin.val_add_one_of_lt']
  · omega
  · have h := b.property
    simpa only [Fin.val_castLE] using (show (b.val.2 b.val.1).val + 1 < L by omega)

/-- The shift by the radius leaves the displayed box in a seam-free coordinate
chart. The codomain is the actual graph with all periodic edges retained. -/
def boxEmbedding (hL : 5 ≤ L) (hsize : 2*R + 1 ≤ L) : (boxGraph R).Embedding (graph L) where
  vertex := boxVertexEmbedding hsize
  edge :=
    ⟨fun b => bondOfAnchor hL b.val.1 (boxVertexEmbedding hsize b.val.2), by
      intro a b hab
      have h := bondOfAnchor_injective hL
        (a₁ := (a.val.1, boxVertexEmbedding hsize a.val.2))
        (a₂ := (b.val.1, boxVertexEmbedding hsize b.val.2)) hab
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun p : Axis × Vertex L => p.1) h
      · exact (boxVertexEmbedding hsize).injective (congrArg (fun p : Axis × Vertex L => p.2) h)⟩
  src_eq b := by
    change (graph L).src (bondOfAnchor hL b.val.1 (boxVertexEmbedding hsize b.val.2)) = _
    rw [graph_src_bondOfAnchor, min_eq_left (box_anchor_le_forward hsize b), Function.update_eq_self]
    rfl
  dst_eq b := by
    change (graph L).dst (bondOfAnchor hL b.val.1 (boxVertexEmbedding hsize b.val.2)) = _
    rw [graph_dst_bondOfAnchor, max_eq_right (box_anchor_le_forward hsize b)]
    exact forward_box_dst hsize b

private theorem forwardVertex_injective (d : Axis) :
    Function.Injective (forwardVertex (L := L) d) := by
  intro u v huv
  funext i
  by_cases h : i = d
  · subst i
    have h' := congrFun huv d
    simp only [forwardVertex, Function.update_self] at h'
    exact add_right_cancel h'
  · simpa only [forwardVertex, Function.update_of_ne h] using congrFun huv i

private theorem box_predecessor (hsize : 2*R + 1 ≤ L) (v : BoxVertex R) (d : Axis)
    (hv : 0 < (v d).val) :
    ∃ b : BoxBond R, b.val.1 = d ∧
      forwardVertex d (boxVertexEmbedding hsize b.val.2) = boxVertexEmbedding hsize v := by
  let pre : BoxVertex R := Function.update v d ⟨(v d).val - 1, by have := (v d).isLt; omega⟩
  have hpre : (pre d).val < 2*R := by
    have h := (v d).isLt
    simp only [pre, Function.update_self]
    omega
  refine ⟨⟨(d, pre), hpre⟩, rfl, ?_⟩
  have h := forward_box_dst hsize (⟨(d, pre), hpre⟩ : BoxBond R)
  refine h.trans (congrArg (boxVertexEmbedding hsize) ?_)
  funext i
  by_cases hi : i = d
  · subst i
    apply Fin.ext
    simp only [boxGraph, Function.update_self, pre]
    omega
  · simp [boxGraph, pre, Function.update_of_ne hi]

theorem boxEmbedding_covers_incident (hL : 5 ≤ L) (hsize : 2*R + 1 ≤ L)
    (S : Finset (BoxVertex R)) (hnear : ∀ v ∈ S, radialDistance R v < R) (e : Bond L)
    (he : (graph L).src e ∈ S.map (boxEmbedding hL hsize).vertex ∨
      (graph L).dst e ∈ S.map (boxEmbedding hL hsize).vertex) :
    e ∈ Set.range (boxEmbedding hL hsize).edge := by
  obtain ⟨⟨d,x⟩, rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  rw [show (bondAnchorEquiv hL).symm (d, x) = bondOfAnchor hL d x from rfl] at he ⊢
  change (graph L).src (bondOfAnchor hL d x) ∈ S.map (boxVertexEmbedding hsize) ∨
      (graph L).dst (bondOfAnchor hL d x) ∈ S.map (boxVertexEmbedding hsize) at he
  have hmem : ∃ v ∈ S, boxVertexEmbedding hsize v ∈
      ({(graph L).src (bondOfAnchor hL d x), (graph L).dst (bondOfAnchor hL d x)} : Finset (Vertex L)) := by
    rcases he with he | he <;> obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp he
    · exact ⟨v, hv, by rw [heq]; simp⟩
    · exact ⟨v, hv, by rw [heq]; simp⟩
  obtain ⟨v, hv, hm⟩ := hmem
  rw [graph_endpoints_bondOfAnchor] at hm
  change boxVertexEmbedding hsize v ∈ ({x, forwardVertex d x} : Finset (Vertex L)) at hm
  have hi := radialDistance_lt_interior v (hnear v hv) d
  rcases Finset.mem_insert.mp hm with hx | hx
  · refine ⟨⟨(d, v), hi.2⟩, ?_⟩
    exact congrArg (bondOfAnchor hL d) hx
  · have hx' := Finset.mem_singleton.mp hx
    obtain ⟨b, hb, hprev⟩ := box_predecessor hsize v d hi.1
    refine ⟨b, ?_⟩
    change bondOfAnchor hL b.val.1 (boxVertexEmbedding hsize b.val.2) = bondOfAnchor hL d x
    rw [hb]
    exact congrArg (bondOfAnchor hL d) (forwardVertex_injective d (hprev.trans hx'))

private theorem coordDistance_of_model_le (a b : Fin L)
    (hab : a ≤ b) (hshort : 2 * (b.val - a.val) < L) :
    coordDistance a b = b.val - a.val := by
  by_cases hEq : a = b
  · subst b
    simp
  · have hlt : a.val < b.val := lt_of_le_of_ne hab (fun h => hEq (Fin.ext h))
    unfold coordDistance cycleNorm
    rw [neg_sub, Fin.sub_val_of_le hab, Fin.val_sub]
    have hmod : (L - b.val + a.val) % L = L - b.val + a.val := by
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod, min_eq_left (by omega)]

theorem distance_center_box_embedding (hsize : 4*R + 4 ≤ L)
    (hbox : 2*R + 1 ≤ L) (v : BoxVertex R) :
    distance (boxVertexEmbedding hbox (center R))
      (boxVertexEmbedding hbox v) = radialDistance R v := by
  unfold distance radialDistance
  apply Finset.sum_congr rfl
  intro i _
  let c := boxVertexEmbedding hbox (center R) i
  let a := boxVertexEmbedding hbox v i
  change coordDistance c a = (v i).val - R + (R - (v i).val)
  have hc : c.val = R := rfl
  have ha : a.val = (v i).val := rfl
  have hi := (v i).isLt
  rcases le_total c a with h | h
  · rw [coordDistance_of_model_le c a h (by omega)]
    omega
  · rw [coordDistance_symm, coordDistance_of_model_le a c h (by omega)]
    omega

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.IsingFreeLatticeBox

-- P1 SOURCE PaperA.IsingStaticBoundaryGibbs block
/-
module

public import PaperA.IsingStaticBoundaryResponse

/-! Conditioning exterior spins on a fixed configuration gives the
finite Gibbs law on the induced graph with exactly the crossing-edge
field. All-plus exterior spins maximize this field pointwise. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

abbrev InteriorBond (G : Graph V E) (B : Finset V) :=
  {e : E // G.src e ∈ B ∧ G.dst e ∈ B}

def interiorGraph (G : Graph V E) (B : Finset V) : Graph (↥B) (InteriorBond G B) :=
  ⟨fun e => ⟨G.src e.val,e.property.1⟩,fun e => ⟨G.dst e.val,e.property.2⟩⟩

def fillInteriorSpins (B : Finset V) (out : Bits V) (s : Bits (↥B)) : Bits V :=
  fun v => if h : v ∈ B then s ⟨v,h⟩ else out v

def crossingFieldContribution (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (out : Bits V) (e : E) : ↥B → ℝ :=
  if hs : G.src e ∈ B then
    if G.dst e ∈ B then 0 else Pi.single ⟨G.src e,hs⟩ (K e*spinSign (out (G.dst e)))
  else if hd : G.dst e ∈ B then Pi.single ⟨G.dst e,hd⟩ (K e*spinSign (out (G.src e))) else 0

def exteriorSpinField (G : Graph V E) (B : Finset V) (K : E → ℝ) (out : Bits V) : ↥B → ℝ :=
  ∑ e, crossingFieldContribution G B K out e

def exteriorSpinEnergy (G : Graph V E) (B : Finset V) (K : E → ℝ) (out : Bits V) : ℝ :=
  ∑ e, if G.src e ∉ B ∧ G.dst e ∉ B then K e*spinSign (out (G.src e)+out (G.dst e)) else 0

private theorem crossingFieldContribution_score (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (out : Bits V) (s : Bits (↥B)) (e : E) :
    (∑ u : ↥B, crossingFieldContribution G B K out e u*spinSign (s u)) =
      if hs : G.src e ∈ B then
        if G.dst e ∈ B then 0 else K e*spinSign (out (G.dst e))*spinSign (s ⟨G.src e,hs⟩)
      else if hd : G.dst e ∈ B then K e*spinSign (out (G.src e))*spinSign (s ⟨G.dst e,hd⟩) else 0 := by
  by_cases hs : G.src e ∈ B <;> by_cases hd : G.dst e ∈ B <;>
    simp [crossingFieldContribution,hs,hd,Pi.single_apply,ite_mul]

theorem exteriorSpinField_ising_energy (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (out : Bits V) (s : Bits (↥B)) :
    (∑ e, K e*spinSign (fillInteriorSpins B out s (G.src e)+fillInteriorSpins B out s (G.dst e))) =
      (∑ e : InteriorBond G B, K e.val*
        spinSign (s ((interiorGraph G B).src e)+s ((interiorGraph G B).dst e))) +
      fieldSpinScore (exteriorSpinField G B K out) s + exteriorSpinEnergy G B K out := by
  let W (e : E) := K e*spinSign (fillInteriorSpins B out s (G.src e)+fillInteriorSpins B out s (G.dst e))
  have hInside :
      (∑ e : InteriorBond G B, K e.val*
        spinSign (s ((interiorGraph G B).src e)+s ((interiorGraph G B).dst e))) =
      ∑ e : E, if G.src e ∈ B ∧ G.dst e ∈ B then W e else 0 := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_subtype (p := fun e => G.src e ∈ B ∧ G.dst e ∈ B) _ (fun _ => by simp) W]
    apply Finset.sum_congr rfl
    intro e _
    simp [W,fillInteriorSpins,interiorGraph,e.property.1,e.property.2]
  rw [hInside]
  unfold fieldSpinScore exteriorSpinField exteriorSpinEnergy
  simp_rw [Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun u e => crossingFieldContribution G B K out e u*spinSign (s u)),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [crossingFieldContribution_score]
  by_cases hs : G.src e ∈ B <;> by_cases hd : G.dst e ∈ B <;>
    simp [W,fillInteriorSpins,hs,hd,spinSign_add,mul_assoc,mul_left_comm,mul_comm]

def fieldIsingSpinMass (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (t : ℝ) (s : Bits V) : ℝ :=
  fieldIsingWeight G K b t s / fieldIsingPartition G K b t

def exteriorConditionalSpinMass (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (out : Bits V) (s : Bits (↥B)) : ℝ :=
  isingWeight G K (fillInteriorSpins B out s) /
    (∑ t : Bits (↥B), isingWeight G K (fillInteriorSpins B out t))

theorem exterior_conditional_eq_field_spin_mass (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (out : Bits V) (s : Bits (↥B)) :
    exteriorConditionalSpinMass G B K out s =
      fieldIsingSpinMass (interiorGraph G B) (fun e => K e.val) (exteriorSpinField G B K out) 1 s := by
  let c := Real.exp (exteriorSpinEnergy G B K out)
  let W (t : Bits (↥B)) :=
    fieldIsingWeight (interiorGraph G B) (fun e => K e.val) (exteriorSpinField G B K out) 1 t
  have hW (t : Bits (↥B)) : isingWeight G K (fillInteriorSpins B out t) = c*W t := by
    rw [isingWeight,exteriorSpinField_ising_energy,Real.exp_add,Real.exp_add]
    unfold c W fieldIsingWeight isingWeight
    rw [one_mul]
    ring
  have hZ : fieldIsingPartition (interiorGraph G B) (fun e => K e.val) (exteriorSpinField G B K out) 1 =
      ∑ t : Bits (↥B), W t := by
    unfold fieldIsingPartition
    exact Finset.sum_congr (by ext t; simp) fun _ _ => rfl
  unfold exteriorConditionalSpinMass fieldIsingSpinMass
  simp_rw [hW,← Finset.mul_sum]
  rw [hZ]
  change c*W s/(c*∑ i, W i) = W s/(∑ i, W i)
  exact mul_div_mul_left _ _ (show c ≠ 0 from (Real.exp_pos _).ne')

theorem exteriorSpinField_all_plus_nonneg (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (u : ↥B) : 0 ≤ exteriorSpinField G B K 0 u := by
  unfold exteriorSpinField
  rw [Finset.sum_apply]
  apply Finset.sum_nonneg
  intro e _
  by_cases hs : G.src e ∈ B <;> by_cases hd : G.dst e ∈ B <;>
    simp [crossingFieldContribution,hs,hd,Pi.single_apply,apply_ite,hK]

theorem exteriorSpinField_le_all_plus (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (out : Bits V) (u : ↥B) :
    exteriorSpinField G B K out u ≤ exteriorSpinField G B K 0 u := by
  have hs (b : Bit) : spinSign b ≤ 1 := by unfold spinSign; split <;> norm_num
  unfold exteriorSpinField
  simp only [Finset.sum_apply]
  apply Finset.sum_le_sum
  intro e _
  by_cases hsrc : G.src e ∈ B <;> by_cases hdst : G.dst e ∈ B
  · simp [crossingFieldContribution,hsrc,hdst]
  · by_cases hu : u = (⟨G.src e,hsrc⟩ : ↥B)
    · simpa [crossingFieldContribution,hsrc,hdst,hu] using
        mul_le_mul_of_nonneg_left (hs (out (G.dst e))) (hK e)
    · simp [crossingFieldContribution,hsrc,hdst,hu]
  · by_cases hu : u = (⟨G.dst e,hdst⟩ : ↥B)
    · simpa [crossingFieldContribution,hsrc,hdst,hu] using
        mul_le_mul_of_nonneg_left (hs (out (G.src e))) (hK e)
    · simp [crossingFieldContribution,hsrc,hdst,hu]
  · simp [crossingFieldContribution,hsrc,hdst]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticBoundaryGibbs

-- P1 SOURCE PaperA.IsingStaticBoundaryMarginals block
/-
module

public import PaperA.IsingStaticBoundaryGibbs

/-! Average the exact exterior-conditional law over the true exterior
marginal. This gives the original bond marginal as a finite mixture of
field-tilted interior bond marginals. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def fieldIsingBondMarginal (G : Graph V E) (K : E → ℝ) (b : V → ℝ) (t : ℝ)
    (u v : V) (p : BondSpins) : ℝ :=
  ∑ s : Bits V, if (s u,s v) = p then fieldIsingSpinMass G K b t s else 0

theorem spinPairExpectation_fieldIsingBondMarginal (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (t : ℝ) (u v : V) (f : BondSpins → ℝ) :
    spinPairExpectation (fieldIsingBondMarginal G K b t u v) f =
      ∑ s : Bits V, f (s u,s v) * fieldIsingSpinMass G K b t s := by
  unfold spinPairExpectation fieldIsingBondMarginal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [mul_ite,mul_zero]
  simp

theorem fieldIsingBondMarginal_first_mean (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (t : ℝ) (u v : V) :
    spinPairExpectation (fieldIsingBondMarginal G K b t u v) (fun p => spinSign p.1) =
      fieldIsingMagnetization G K b u t := by
  rw [spinPairExpectation_fieldIsingBondMarginal]
  simp_rw [fieldIsingSpinMass,← mul_div_assoc,← Finset.sum_div]
  rfl

theorem fieldIsingBondMarginal_second_mean (G : Graph V E) (K : E → ℝ) (b : V → ℝ)
    (t : ℝ) (u v : V) :
    spinPairExpectation (fieldIsingBondMarginal G K b t u v) (fun p => spinSign p.2) =
      fieldIsingMagnetization G K b v t := by
  rw [spinPairExpectation_fieldIsingBondMarginal]
  simp_rw [fieldIsingSpinMass,← mul_div_assoc,← Finset.sum_div]
  rfl

abbrev ExteriorSpins (B : Finset V) := Bits {v : V // v ∉ B}

def extendExteriorSpins (B : Finset V) (ξ : ExteriorSpins B) : Bits V :=
  fun v => if h : v ∈ B then 0 else ξ ⟨v,h⟩

def exteriorInteriorSpinEquiv (B : Finset V) : (ExteriorSpins B × Bits (↥B)) ≃ Bits V where
  toFun p := fillInteriorSpins B (extendExteriorSpins B p.1) p.2
  invFun s := (fun z => s z.val,fun z => s z.val)
  left_inv p := by
    apply Prod.ext
    · funext z
      simp [fillInteriorSpins,extendExteriorSpins,z.property]
    · funext z
      simp [fillInteriorSpins,z.property]
  right_inv s := by
    funext z
    by_cases hz : z ∈ B <;> simp [fillInteriorSpins,extendExteriorSpins,hz]

theorem exteriorInteriorSpinEquiv_inside (B : Finset V) (ξ : ExteriorSpins B) (s : Bits (↥B))
    (u : ↥B) : exteriorInteriorSpinEquiv B (ξ,s) u.val = s u := by
  simp [exteriorInteriorSpinEquiv,fillInteriorSpins,u.property]

def exteriorFiberWeight (G : Graph V E) (B : Finset V) (K : E → ℝ) (ξ : ExteriorSpins B) : ℝ :=
  ∑ s : Bits (↥B), isingWeight G K (exteriorInteriorSpinEquiv B (ξ,s))

theorem exteriorFiberWeight_pos (G : Graph V E) (B : Finset V) (K : E → ℝ) (ξ : ExteriorSpins B) :
    0 < exteriorFiberWeight G B K ξ := by
  unfold exteriorFiberWeight
  apply Finset.sum_pos' (fun s _ => by unfold isingWeight; positivity)
  exact ⟨0,Finset.mem_univ _,by unfold isingWeight; positivity⟩

def exteriorSpinLaw (G : Graph V E) (B : Finset V) (K : E → ℝ) (ξ : ExteriorSpins B) : ℝ :=
  exteriorFiberWeight G B K ξ / ∑ s : Bits V, isingWeight G K s

private theorem ising_partition_pos (G : Graph V E) (K : E → ℝ) :
    0 < ∑ s : Bits V, isingWeight G K s := by
  apply Finset.sum_pos' (fun s _ => by unfold isingWeight; positivity)
  exact ⟨0,Finset.mem_univ _,by unfold isingWeight; positivity⟩

theorem exteriorSpinLaw_nonneg (G : Graph V E) (B : Finset V) (K : E → ℝ) (ξ : ExteriorSpins B) :
    0 ≤ exteriorSpinLaw G B K ξ :=
  div_nonneg (exteriorFiberWeight_pos G B K ξ).le (ising_partition_pos G K).le

theorem exteriorSpinLaw_sum (G : Graph V E) (B : Finset V) (K : E → ℝ) :
    ∑ ξ : ExteriorSpins B, exteriorSpinLaw G B K ξ = 1 := by
  have h : (∑ ξ, exteriorFiberWeight G B K ξ) = ∑ s : Bits V, isingWeight G K s := by
    rw [← Equiv.sum_comp (exteriorInteriorSpinEquiv B) (isingWeight G K),Fintype.sum_prod_type]
    rfl
  unfold exteriorSpinLaw
  rw [← Finset.sum_div,h,div_self (ising_partition_pos G K).ne']

theorem isingBondMarginal_eq_exterior_mixture (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (u v : ↥B) (p : BondSpins) :
    isingBondMarginal G K u.val v.val p =
      ∑ ξ : ExteriorSpins B, exteriorSpinLaw G B K ξ *
        fieldIsingBondMarginal (interiorGraph G B) (fun e => K e.val)
          (exteriorSpinField G B K (extendExteriorSpins B ξ)) 1 u v p := by
  unfold isingBondMarginal
  rw [← Equiv.sum_comp (exteriorInteriorSpinEquiv B),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ξ _
  unfold fieldIsingBondMarginal
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext s; simp) ?_
  intro s _
  rw [exteriorInteriorSpinEquiv_inside,exteriorInteriorSpinEquiv_inside,
    ← exterior_conditional_eq_field_spin_mass (G := G) (B := B) (K := K) (extendExteriorSpins B ξ) s]
  by_cases hp : (s u,s v) = p
  · simp only [hp,ite_true]
    unfold isingSpinMass exteriorSpinLaw exteriorConditionalSpinMass
    change isingWeight G K (exteriorInteriorSpinEquiv B (ξ,s)) / _ =
      (exteriorFiberWeight G B K ξ / _) *
        (isingWeight G K (exteriorInteriorSpinEquiv B (ξ,s)) / exteriorFiberWeight G B K ξ)
    field_simp [(exteriorFiberWeight_pos G B K ξ).ne',(ising_partition_pos G K).ne']
    <;> ring
  · simp only [hp,ite_false,mul_zero]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticBoundaryMarginals

-- P1 SOURCE PaperA.IsingStaticClosingBond block
/-
module

public import PaperA.IsingStaticWinding
public import PaperA.IsingSourcePaths

/-! The exact FK factor for opening a missing bond whose endpoints are
already connected in a finite subgraph. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
private theorem spin_eq_of_reach (G : Graph V E) {A : Finset E}
    {u v : V} (h : Reach G A u v) (s : spins G A) : s.val u = s.val v := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨e, he, hend⟩ := hstep
    rcases hend with h | h
    · exact ih.trans (by rw [← h.1, ← h.2]; exact s.property e he)
    · exact ih.trans (by rw [← h.2, ← h.1]; exact (s.property e he).symm)

omit [Fintype E] in
private theorem clusters_insert_of_reach (G : Graph V E) (A : Finset E) (b : E)
    (h : Reach G A (G.src b) (G.dst b)) : clusters G (insert b A) = clusters G A := by
  have he : spins G (insert b A) = spins G A := by
    ext s
    constructor
    · intro hs e he
      exact hs e (Finset.mem_insert_of_mem he)
    · intro hs e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact spin_eq_of_reach G h ⟨s, hs⟩
      · exact hs e he
  rw [← spin_dimension, ← spin_dimension, he]

private theorem graphLaw_close_open_pair (G : Graph V E) (p : E → ℝ)
    (A : Finset E) (b : E) (hb : b ∉ A) (h : Reach G A (G.src b) (G.dst b)) :
    graphLaw G p (insert b A) = p b * (graphLaw G p A + graphLaw G p (insert b A)) := by
  have hprod :
      (∏ e ∈ Finset.univ.erase b, bondFactor p (insert b A) e) =
        ∏ e ∈ Finset.univ.erase b, bondFactor p A e := by
    apply Finset.prod_congr rfl
    intro e he
    have hne := (Finset.mem_erase.mp he).1
    simp [bondFactor, Finset.mem_insert, hne]
  have hclosed : (∏ e, bondFactor p A e) =
      (1-p b) * ∏ e ∈ Finset.univ.erase b, bondFactor p A e := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), bondFactor, ite_eq_right hb]
  have hopen : (∏ e, bondFactor p (insert b A) e) =
      p b * ∏ e ∈ Finset.univ.erase b, bondFactor p A e := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), hprod]
    simp [bondFactor]
  rw [graphLaw, graphLaw, weight, weight, clusters_insert_of_reach G A b h, hclosed, hopen]
  ring

theorem closing_bond_probability_eq (G : Graph V E) (p : E → ℝ)
    (b : E) (B : Finset E → Prop)
    (hconnect : ∀ A, b ∉ A → B A → Reach G A (G.src b) (G.dst b)) :
    graphEvent G p (fun A => B (A.erase b) ∧ b ∈ A) =
      p b * graphEvent G p (fun A => B (A.erase b)) := by
  let toggle (A : Finset E) := if b ∈ A then A.erase b else insert b A
  have hinv : Function.Involutive toggle := by
    intro A
    by_cases h : b ∈ A <;> simp [toggle, h]
  let χ := hinv.toPerm toggle
  let f (A : Finset E) := @ite ℝ (B (A.erase b) ∧ b ∈ A)
    (Classical.propDecidable _) (graphLaw G p A) 0
  let g (A : Finset E) := @ite ℝ (B (A.erase b))
    (Classical.propDecidable _) (graphLaw G p A) 0
  have hpair (A : Finset E) (h : b ∉ A) :
      f A + f (insert b A) = p b * (g A + g (insert b A)) := by
    by_cases hf : B A
    · simpa [f, g, Finset.erase_eq_of_notMem h, Finset.erase_insert h, h, hf] using
        graphLaw_close_open_pair G p A b h (hconnect A h hf)
    · simp [f, g, Finset.erase_insert h, h, hf]
  have hpoint (A : Finset E) : f A + f (χ A) = p b * (g A + g (χ A)) := by
    change f A + f (toggle A) = p b * (g A + g (toggle A))
    by_cases h : b ∈ A
    · simp only [toggle, h, ite_true]
      rw [add_comm (f A), add_comm (g A)]
      simpa only [Finset.insert_erase h] using hpair (A.erase b) (Finset.notMem_erase b A)
    · simpa only [toggle, h, ite_false] using hpair A h
  have hsum : (∑ A, (f A + f (χ A))) = ∑ A, p b * (g A + g (χ A)) :=
    Finset.sum_congr rfl fun A _ => hpoint A
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp χ f, Equiv.sum_comp χ g] at hsum
  change (∑ A, f A) = p b * ∑ A, g A
  linarith only [hsum]

variable {W F : Type*} [Fintype W] [Fintype F]
  {G : Graph V E} {H : Graph W F}

omit [Fintype V] [Fintype W] [Fintype F] in
theorem reach_restrict_image (i : G.Embedding H) (A : Finset F) {u v : V}
    (h : Reach G (i.restrict A) u v) : Reach H A (i.vertex u) (i.vertex v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨e, he, hend⟩ := hstep
    refine ih.tail ⟨i.edge e, (i.mem_restrict A e).mp he, ?_⟩
    rw [i.src_eq, i.dst_eq]
    rcases hend with h | h
    · exact Or.inl ⟨congrArg i.vertex h.1, congrArg i.vertex h.2⟩
    · exact Or.inr ⟨congrArg i.vertex h.1, congrArg i.vertex h.2⟩

/-- The finite forward comparison in Appendix T from an embedded channel
and its supported winding witness. All other torus bonds are left in the
free FK law. -/
theorem winding_ratio_ge_free_channel (i : G.Embedding H)
    (w : ℝ) (hw : 0 ≤ w) (M : Bits F →ₗ[Bit] Bits (Fin 4))
    (b : Bits (Fin 4)) (u v : V) (closing : F) (hOutside : closing ∉ Set.range i.edge)
    (hs : H.src closing = i.vertex u) (hd : H.dst closing = i.vertex v)
    (hWind : ∀ A : Finset F, Reach G (i.restrict A) u v → closing ∈ A →
      admissibleClass H M b A) :
    parameter (fun _ : F => w) closing / 16 *
      graphEvent G (parameter (fun _ => w)) (fun A => Reach G A u v) ≤
      classPartition H (fun _ => w) M b / classPartition H (fun _ => w) M 0 := by
  let p := parameter (fun _ : F => w)
  let C (A : Finset F) := Reach G (i.restrict A) u v
  have hp := parameter_mem (w := fun _ : F => w) (fun _ => hw)
  have herase (A : Finset F) : i.restrict (A.erase closing) = i.restrict A := by
    ext e
    have hne : i.edge e ≠ closing := fun h => hOutside ⟨e, h⟩
    simp [Finset.mem_erase, hne]
  have hclose : graphEvent H p (fun A => C A ∧ closing ∈ A) =
      p closing * graphEvent H p C := by
    have h := closing_bond_probability_eq H p closing C (by
      intro A _ hA
      rw [hs, hd]
      exact reach_restrict_image i A hA)
    simpa only [C, herase] using h
  have hmon : graphEvent G (parameter (fun _ => w)) (fun A => Reach G A u v) ≤
      graphEvent H p C :=
    graphEvent_restrict_ge i hp _ (fun A B hab h => reach_mono G hab h)
  have hwit := graphEvent_mono_event H hp (A := fun A => C A ∧ closing ∈ A)
    (B := admissibleClass H M b) (fun A h => hWind A h.1 h.2)
  have hratio := (class_partition_ratio_bracket H (fun _ => w) (fun _ => hw) M b).1
  rw [hclose] at hwit
  calc
    _ = (p closing * graphEvent G (parameter (fun _ => w)) (fun A => Reach G A u v)) / 16 := by ring
    _ ≤ (p closing * graphEvent H p C) / 16 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmon (hp closing).1) (by positivity)
    _ ≤ _ := (div_le_div_of_nonneg_right hwit (by positivity)).trans hratio

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticClosingBond

-- P1 SOURCE PaperA.IsingStaticFieldOrder block
/-
module

public import PaperA.IsingStaticBoundaryMixtureCoupling
public import PaperA.FKOrderedCoupling
public import PaperA.RelayCavityNullLaw

/-! Finite ferromagnetic field monotonicity via the existing ordered Holley
coupling, projected to the pair of endpoint spins. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

private def plusSetSpins : Finset V ≃ Bits V :=
  edgeBitsEquiv.trans (Equiv.addRight (fun _ => 1))

private theorem spinSign_plusSetSpins (A : Finset V) (z : V) :
    spinSign (plusSetSpins A z) = if z ∈ A then 1 else -1 := by
  change spinSign (edgeBits A z + 1) = _
  by_cases h : z ∈ A
  · rw [show edgeBits A z = 1 by simp [edgeBits,h],show (1 : Bit)+1=0 by decide]
    simp [h]
  · simp [edgeBits,h]

private theorem ising_pair_energy_holley (K : ℝ) (hK : 0 ≤ K) (A B : Finset V) (u v : V) :
    K * spinSign (plusSetSpins A u) * spinSign (plusSetSpins A v) +
      K * spinSign (plusSetSpins B u) * spinSign (plusSetSpins B v) ≤
    K * spinSign (plusSetSpins (A ∩ B) u) * spinSign (plusSetSpins (A ∩ B) v) +
      K * spinSign (plusSetSpins (A ∪ B) u) * spinSign (plusSetSpins (A ∪ B) v) := by
  simp only [spinSign_plusSetSpins,Finset.mem_inter,Finset.mem_union]
  by_cases hAu : u ∈ A <;> by_cases hAv : v ∈ A <;>
    by_cases hBu : u ∈ B <;> by_cases hBv : v ∈ B <;>
    simp [hAu,hAv,hBu,hBv] <;> linarith

private theorem ising_field_energy_holley (a b : ℝ) (hab : a ≤ b) (A B : Finset V) (z : V) :
    a * spinSign (plusSetSpins A z) + b * spinSign (plusSetSpins B z) ≤
    a * spinSign (plusSetSpins (A ∩ B) z) + b * spinSign (plusSetSpins (A ∪ B) z) := by
  simp only [spinSign_plusSetSpins,Finset.mem_inter,Finset.mem_union]
  by_cases hA : z ∈ A <;> by_cases hB : z ∈ B <;> simp [hA,hB] <;> linarith

private theorem ising_field_mass_holley (G : Graph V E) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (b₁ b₂ : V → ℝ) (hField : ∀ z, b₁ z ≤ b₂ z)
    (A B : Finset V) :
    fieldIsingSpinMass G K b₁ 1 (plusSetSpins A) * fieldIsingSpinMass G K b₂ 1 (plusSetSpins B) ≤
    fieldIsingSpinMass G K b₁ 1 (plusSetSpins (A ∩ B)) *
      fieldIsingSpinMass G K b₂ 1 (plusSetSpins (A ∪ B)) := by
  simp only [fieldIsingSpinMass,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (fieldIsingPartition_pos _ _ _ _).le
    (fieldIsingPartition_pos _ _ _ _).le)
  simp only [fieldIsingWeight,isingWeight,one_mul,← Real.exp_add,Real.exp_le_exp]
  have hEdge : (∑ e, K e * spinSign (plusSetSpins A (G.src e) + plusSetSpins A (G.dst e))) +
      (∑ e, K e * spinSign (plusSetSpins B (G.src e) + plusSetSpins B (G.dst e))) ≤
      (∑ e, K e * spinSign (plusSetSpins (A ∩ B) (G.src e) + plusSetSpins (A ∩ B) (G.dst e))) +
        (∑ e, K e * spinSign (plusSetSpins (A ∪ B) (G.src e) + plusSetSpins (A ∪ B) (G.dst e))) := by
    simp_rw [← Finset.sum_add_distrib,spinSign_add,← mul_assoc]
    exact Finset.sum_le_sum fun e _ => ising_pair_energy_holley (K e) (hK e) A B (G.src e) (G.dst e)
  have hSite : fieldSpinScore b₁ (plusSetSpins A) + fieldSpinScore b₂ (plusSetSpins B) ≤
      fieldSpinScore b₁ (plusSetSpins (A ∩ B)) + fieldSpinScore b₂ (plusSetSpins (A ∪ B)) := by
    simp only [fieldSpinScore,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => ising_field_energy_holley (b₁ z) (b₂ z) (hField z) A B z
  linarith only [hEdge,hSite]

theorem fieldOrderedBondCouplings_of_nonneg (G : Graph V E) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) : FieldOrderedBondCouplings G K := by
  intro b₁ b₂ u v hField
  let μ (b : V → ℝ) (A : Finset V) := fieldIsingSpinMass G K b 1 (plusSetSpins A)
  have hPos (b : V → ℝ) (A : Finset V) : 0 < μ b A := by
    have hz := fieldIsingPartition_pos G K b 1
    unfold μ fieldIsingSpinMass fieldIsingWeight isingWeight
    positivity
  have hSum (b : V → ℝ) : ∑ A, μ b A = 1 := by
    calc
      _ = ∑ s, fieldIsingSpinMass G K b 1 s := Equiv.sum_comp plusSetSpins _
      _ = 1 := by
        simp only [fieldIsingSpinMass,← Finset.sum_div]
        exact div_self (fieldIsingPartition_pos G K b 1).ne'
  obtain ⟨C⟩ := orderedCoupling_of_holley (μ b₁) (μ b₂) (hPos b₁) (hPos b₂) (hSum b₁) (hSum b₂)
    (ising_field_mass_holley G K hK b₁ b₂ hField)
  let pair (A : Finset V) : BondSpins := (plusSetSpins A u,plusSetSpins A v)
  let joint (a b : BondSpins) := ∑ A, ∑ B, if pair A=a ∧ pair B=b then C.mass A B else 0
  have hPush (b : V → ℝ) (a : BondSpins) :
      (∑ A, if pair A=a then μ b A else 0) = fieldIsingBondMarginal G K b 1 u v a :=
    Equiv.sum_comp plusSetSpins (fun s => if (s u,s v)=a then fieldIsingSpinMass G K b 1 s else 0)
  refine ⟨joint,?_⟩
  constructor
  · intro a b
    exact Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ =>
      ite_nonneg (C.nonneg A B) le_rfl
  · intro a
    unfold joint
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun A _ => ?_).trans (hPush b₁ a)
    rw [Finset.sum_comm]
    simp only [ite_and]
    by_cases ha : pair A=a
    · simp [ha,C.left]
    · simp [ha]
  · intro b
    unfold joint
    rw [Finset.sum_comm]
    calc
      _ = ∑ A, ∑ B, ∑ a, if pair A=a ∧ pair B=b then C.mass A B else 0 := by
        exact Finset.sum_congr rfl fun A _ => Finset.sum_comm
      _ = ∑ B, ∑ A, ∑ a, if pair A=a ∧ pair B=b then C.mass A B else 0 := Finset.sum_comm
      _ = _ := by
        refine (Finset.sum_congr rfl fun B _ => ?_).trans (hPush b₂ b)
        by_cases hb : pair B=b
        · simp [hb,C.right]
        · simp [hb]
  · intro a b hPositive
    have hAB : ∃ A B, 0 < (if pair A=a ∧ pair B=b then C.mass A B else 0) := by
      by_contra! h
      exact (not_le_of_gt hPositive)
        (Finset.sum_nonpos fun A _ => Finset.sum_nonpos fun B _ => h A B)
    obtain ⟨A,B,hAB⟩ := hAB
    by_cases hPair : pair A=a ∧ pair B=b
    · rw [ite_eq_left hPair] at hAB
      have hSub : A ⊆ B := by
        by_contra h
        rw [C.ordered A B h] at hAB
        exact (lt_irrefl 0) hAB
      have hPoint (z : V) : spinSign (plusSetSpins A z) ≤ spinSign (plusSetSpins B z) := by
        rw [spinSign_plusSetSpins,spinSign_plusSetSpins]
        by_cases hz : z ∈ A
        · simp [hz,hSub hz]
        · by_cases hb : z ∈ B <;> norm_num [hz,hb]
      exact hPair.1 ▸ hPair.2 ▸ ⟨hPoint u,hPoint v⟩
    · simp [hPair] at hAB

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticFieldOrder

-- P1 SOURCE PaperA.IsingStaticWinding block
/-
module

public import PaperA.FKHomology
public import PaperA.FKAffineJoint
public import PaperA.FKSubgraph

/-! The exact four-bit homology rank tilt and its finite graph bounds in
Appendix T. The argument applies to punctured graphs and isolated vertices. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus

variable {V E : Type*} [Fintype V] [Fintype E]

def classPartition (G : Graph V E) (w : E → ℝ)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) : ℝ :=
  ∑ s : Bits E, if even G s ∧ H s = b then gibbsWeight w s else 0

def evenPartition (G : Graph V E) (w : E → ℝ) : ℝ :=
  ∑ s : Bits E, if even G s then gibbsWeight w s else 0

def admissibleClass (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    (b : Bits (Fin 4)) (η : Finset E) : Prop :=
  ∃ s : cycles G η, H s.val = b

omit [Fintype V] in
theorem uniform_class_eq (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    (b : Bits (Fin 4)) (η : Finset E) :
    uniform (fun s : cycles G η => H s.val = b) =
      if admissibleClass G H b η then 1 / (2 : ℝ) ^ windRank G H η else 0 := by
  by_cases hb : admissibleClass G H b η
  · obtain ⟨s₀, hs₀⟩ := hb
    let f := restricted G H η
    change f s₀ = b at hs₀
    let e : {s : cycles G η // f s = b} ≃ {s : cycles G η // f s = 0} :=
      { toFun s := ⟨s.val - s₀, by rw [map_sub, s.property, hs₀, sub_self]⟩
        invFun s := ⟨s.val + s₀, by rw [map_add, s.property, hs₀, zero_add]⟩
        left_inv s := Subtype.ext (sub_add_cancel _ _)
        right_inv s := Subtype.ext (add_sub_cancel_right _ _) }
    have hc : uniform (fun s : cycles G η => H s.val = b) = nullRate G H η := by
      change (Nat.card {s : cycles G η // f s = b} : ℝ) / Nat.card (cycles G η) =
        (Nat.card {s : cycles G η // f s = 0} : ℝ) / Nat.card (cycles G η)
      rw [Nat.card_congr e]
    rw [hc, nullRate_eq, ite_eq_left ⟨s₀, hs₀⟩]
  · have : IsEmpty {s : cycles G η // H s.val = b} := ⟨fun s => hb ⟨s.val, s.property⟩⟩
    simp [uniform, hb]

theorem class_partition_eq_joint (G : Graph V E) (w : E → ℝ)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) :
    (∑ η, graphLaw G (parameter w) η * uniform (fun s : cycles G η => H s.val = b)) =
      prefactor G (parameter w) * classPartition G w H b := by
  rw [joint_event G (parameter w) (fun s => H s = b), classPartition, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases he : even G s <;> by_cases hh : H s = b <;> simp [gibbs_marginal, he, hh]

theorem even_partition_normalized (G : Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    prefactor G (parameter w) * evenPartition G w = 1 := by
  have h := joint_event G (parameter w) (fun _ => True)
  have hu (η : Finset E) : uniform (fun _ : cycles G η => True) = 1 := by
    let e : {s : cycles G η // True} ≃ cycles G η := Equiv.subtypeUnivEquiv (fun _ => trivial)
    unfold uniform
    rw [Nat.card_congr e]
    have hcard : (0 : ℝ) < Nat.card (cycles G η) := by
      exact_mod_cast (Nat.card_pos : 0 < Nat.card (cycles G η))
    exact div_self hcard.ne'
  simp only [hu, mul_one, graphLaw_sum G (parameter_mem hw), ite_true, gibbs_marginal] at h
  unfold evenPartition
  rw [Finset.mul_sum, h]
  apply Finset.sum_congr rfl
  intro s _
  by_cases he : even G s <;> simp [he]

theorem zero_class_partition_ge_even_div_sixteen (G : Graph V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (H : Bits E →ₗ[Bit] Bits (Fin 4)) :
    evenPartition G w / 16 ≤ classPartition G w H 0 := by
  have h := (rank_normalizer G (parameter_mem hw) H).2
  change 1 / 16 ≤ ∑ η, graphLaw G (parameter w) η *
    uniform (fun s : cycles G η => H s.val = 0) at h
  rw [class_partition_eq_joint] at h
  apply (mul_le_mul_iff_right₀ (prefactor_pos G (parameter_mem hw))).mp
  rw [← mul_div_assoc, even_partition_normalized G w hw]
  exact h

/-- Exact rank-normalized ratio (Z_b / Z_0) for the physical winding map
or any binary homology map with four coordinates. -/
theorem class_partition_ratio_eq_rank_tilt (G : Graph V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) :
    classPartition G w H b / classPartition G w H 0 =
      (∑ η, if admissibleClass G H b η then
        graphLaw G (parameter w) η / (2 : ℝ)^windRank G H η else 0) /
      normalizer G (parameter w) H := by
  have hnum := class_partition_eq_joint G w H b
  simp only [uniform_class_eq, mul_ite, mul_zero, mul_one_div] at hnum
  have hden : normalizer G (parameter w) H = prefactor G (parameter w) * classPartition G w H 0 :=
    class_partition_eq_joint G w H 0
  rw [hnum, hden, mul_div_mul_left _ _ (prefactor_pos G (parameter_mem hw)).ne']

omit [Fintype V] in
private theorem normalizer_le_one (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (H : Bits E →ₗ[Bit] Bits (Fin 4)) :
    normalizer G p H ≤ 1 := by
  rw [← graphLaw_sum G hp]
  exact Finset.sum_le_sum fun η _ => mul_le_of_le_one_right (graphLaw_nonneg G hp η) (uniform_le_one _)

theorem class_partition_ratio_bracket (G : Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) :
    let mass := graphEvent G (parameter w) (admissibleClass G H b)
    mass / 16 ≤ classPartition G w H b / classPartition G w H 0 ∧
      classPartition G w H b / classPartition G w H 0 ≤ 16 * mass := by
  intro mass
  let μ := graphLaw G (parameter w)
  let z := normalizer G (parameter w) H
  let q := ∑ η, if admissibleClass G H b η then μ η / (2 : ℝ)^windRank G H η else 0
  have hp := parameter_mem hw
  have hzn : 1 / 16 ≤ z := (rank_normalizer G hp H).2
  have hz : 0 < z := (by norm_num : (0 : ℝ) < 1 / 16).trans_le hzn
  have hmass : 0 ≤ mass := by
    apply Finset.sum_nonneg
    intro η _
    split
    · exact graphLaw_nonneg G hp η
    · rfl
  have hLower : mass / 16 ≤ q := by
    rw [show mass = ∑ η, if admissibleClass G H b η then μ η else 0 from rfl, Finset.sum_div]
    apply Finset.sum_le_sum
    intro η _
    by_cases h : admissibleClass G H b η
    · simp only [h, ite_true]
      apply div_le_div_of_nonneg_left (graphLaw_nonneg G hp η) (by positivity)
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (rank_le_four G H η)).trans (by norm_num)
    · simp [h]
  have hUpper : q ≤ mass := by
    apply Finset.sum_le_sum
    intro η _
    by_cases h : admissibleClass G H b η
    · simp only [h, ite_true]
      exact div_le_self (graphLaw_nonneg G hp η) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    · simp [h]
  rw [class_partition_ratio_eq_rank_tilt G w hw H b]
  change mass / 16 ≤ q / z ∧ q / z ≤ 16 * mass
  constructor
  · apply (le_div_iff₀ hz).mpr
    exact (mul_le_of_le_one_right (div_nonneg hmass (by norm_num)) (normalizer_le_one G hp H)).trans hLower
  · calc
      _ ≤ mass / z := div_le_div_of_nonneg_right hUpper hz.le
      _ ≤ mass / (1 / 16) := div_le_div_of_nonneg_left hmass (by norm_num) hzn
      _ = _ := by ring

omit [Fintype V] in
theorem gibbsWeight_const_pow (w : ℝ) (s : Bits E) :
    gibbsWeight (fun _ => w) s =
      Real.exp (-w) ^ (Finset.univ.filter fun e => s e ≠ 0).card := by
  rw [gibbsWeight, ← Finset.prod_const]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  by_cases h : s e = 0 <;> simp [h]

variable {L : ℕ} [NeZero L]

def nativeWindingRatio (w : ℝ) (axis : Fin 4) : ℝ :=
  classPartition (graph L) (fun _ => w) h (Pi.single axis 1) /
    classPartition (graph L) (fun _ => w) h 0

theorem native_winding_ratio_eq_rank_tilt (w : ℝ) (hw : 0 ≤ w) (axis : Fin 4) :
    nativeWindingRatio (L := L) w axis =
      (∑ η, if admissibleClass (graph L) h (Pi.single axis 1) η then
        graphLaw (graph L) (parameter (fun _ => w)) η / (2 : ℝ)^windRank (graph L) h η else 0) /
      normalizer (graph L) (parameter (fun _ => w)) h :=
  class_partition_ratio_eq_rank_tilt (graph L) _ (fun _ => hw) h _

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticWinding

-- P1 SOURCE PaperA.IsingTorusShell block
/-
module

public import PaperA.IsingSourcePaths
public import PaperA.IsingTorusBondAnchors

/-! Distances and first-hit shells on the actual seam-inclusive torus bonds. -/

@[expose] public section
namespace PaperA.Ising.Torus
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.Cubical PaperA.Cubical.Grid

variable {L : ℕ} [NeZero L]

def cycleNorm (a : Fin L) : ℕ := min a.val (-a).val

def coordDistance (a b : Fin L) : ℕ := cycleNorm (b - a)

def distance (u v : Vertex L) : ℕ := ∑ i, coordDistance (u i) (v i)

omit [NeZero L] in
private theorem cycleNorm_neg (a : Fin L) : cycleNorm (-a) = cycleNorm a := by
  simp [cycleNorm, min_comm]

omit [NeZero L] in
private theorem cycleNorm_add_le_vals (a b : Fin L) :
    cycleNorm (a + b) ≤ a.val + b.val := by
  apply (min_le_left _ _).trans
  rw [Fin.val_add]
  exact Nat.mod_le _ _

private theorem cycleNorm_sub_le_vals (a b : Fin L) :
    cycleNorm (a - b) ≤ a.val + b.val := by
  rcases le_total b a with h | h
  · apply (min_le_left _ _).trans
    rw [Fin.sub_val_of_le h]
    omega
  · apply (min_le_right _ _).trans
    rw [neg_sub, Fin.sub_val_of_le h]
    omega

theorem cycleNorm_add (a b : Fin L) : cycleNorm (a + b) ≤ cycleNorm a + cycleNorm b := by
  change cycleNorm (a + b) ≤ min a.val (-a).val + min b.val (-b).val
  by_cases ha : a.val ≤ (-a).val <;> by_cases hb : b.val ≤ (-b).val
  · simpa only [min_eq_left ha, min_eq_left hb] using cycleNorm_add_le_vals a b
  · rw [min_eq_left ha, min_eq_right (Nat.le_of_not_ge hb)]
    simpa only [sub_neg_eq_add] using cycleNorm_sub_le_vals a (-b)
  · rw [min_eq_right (Nat.le_of_not_ge ha), min_eq_left hb]
    simpa only [sub_neg_eq_add, add_comm b a, Nat.add_comm] using cycleNorm_sub_le_vals b (-a)
  · rw [min_eq_right (Nat.le_of_not_ge ha), min_eq_right (Nat.le_of_not_ge hb)]
    have h := cycleNorm_add_le_vals (-a) (-b)
    rw [← neg_add, cycleNorm_neg] at h
    exact h

theorem coordDistance_symm (a b : Fin L) : coordDistance a b = coordDistance b a := by
  rw [coordDistance, coordDistance, ← neg_sub, cycleNorm_neg]

theorem coordDistance_triangle (a b c : Fin L) :
    coordDistance a c ≤ coordDistance a b + coordDistance b c := by
  unfold coordDistance
  rw [show c - a = (b - a) + (c - b) by abel]
  exact cycleNorm_add _ _

theorem distance_triangle (u v w : Vertex L) :
    distance u w ≤ distance u v + distance v w := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => coordDistance_triangle _ _ _

@[simp] theorem coordDistance_self (a : Fin L) : coordDistance a a = 0 := by
  simp [coordDistance, cycleNorm]

theorem coordDistance_of_neighbor (hL : 5 ≤ L) {a b : Fin L} (h : neighbors a b) :
    coordDistance a b ≤ 1 := by
  have hstep (a : Fin L) : coordDistance a (a + 1) ≤ 1 := by
    rw [coordDistance, add_sub_cancel_left]
    exact (min_le_left _ _).trans (by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)])
  rcases h with rfl | h
  · exact hstep _
  · rw [coordDistance_symm, ← h]
    exact hstep _

theorem bond_coord_step (e : Bond L) (i : Axis) :
    (graph L).src e i = (graph L).dst e i ∨ neighbors ((graph L).src e i) ((graph L).dst e i) := by
  change (e.val.shape i).1 = (e.val.shape i).2 ∨ neighbors (e.val.shape i).1 (e.val.shape i).2
  by_cases h : i = e.val.axis
  · exact Or.inr ((e.property i).2.1 h).2
  · exact Or.inl ((e.property i).2.2 h)

theorem step_distance_le_one (hL : 5 ≤ L) {ω : Finset (Bond L)} {u v : Vertex L}
    (h : Step (graph L) ω u v) : distance u v ≤ 1 := by
  obtain ⟨e, he, ends⟩ := h
  have hbond : distance ((graph L).src e) ((graph L).dst e) ≤ 1 := by
    unfold distance
    calc
      _ ≤ ∑ i : Axis, if i = e.val.axis then (1 : ℕ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i = e.val.axis
        · rcases bond_coord_step e i with h | h
          · rw [h, coordDistance_self, ite_eq_left hi]
            decide
          · simpa [hi] using coordDistance_of_neighbor hL h
        · have hz := (e.property i).2.2 hi
          change (e.val.shape i).1 = (e.val.shape i).2 at hz
          simp [hi, graph, hz]
      _ = 1 := by simp
  rcases ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · simpa only [hs, hd] using hbond
  · unfold distance at *
    simp_rw [coordDistance_symm (u _) (v _)]
    simpa only [hs, hd] using hbond

omit [NeZero L] in
theorem coordDistance_le_distance (u v : Vertex L) (i : Axis) :
    coordDistance (u i) (v i) ≤ distance u v :=
  Finset.single_le_sum (f := fun j => coordDistance (u j) (v j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

private theorem val_nat_of_lt {a : ℕ} (h : a < L) : (a : Fin L).val = a := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt h]

theorem coordDistance_le_iff_offset (a b : Fin L) {k : ℕ} (hk : 2 * k < L) :
    coordDistance a b ≤ k ↔ (b - (a - (k : Fin L))).val ≤ 2 * k := by
  let t := b - a
  have he : b - (a - (k : Fin L)) = t + (k : Fin L) := by dsimp [t]; abel
  rw [he]
  change min t.val (-t).val ≤ k ↔ (t + (k : Fin L)).val ≤ 2 * k
  constructor
  · intro h
    rcases min_le_iff.mp h with hp | hm
    · rw [Fin.val_add_eq_of_add_lt (by rw [val_nat_of_lt (by omega : k < L)]; omega),
        val_nat_of_lt (by omega : k < L)]
      omega
    · have hrep : t = -(((-t).val : ℕ) : Fin L) := by simp
      rw [hrep, neg_add_eq_sub, ← Arc.cast_diff hm]
      exact (Nat.mod_le _ _).trans (by omega)
  · intro h
    let m := (t + (k : Fin L)).val
    have hrep : t = (m : Fin L) - (k : Fin L) := by simp [m]
    by_cases hm : k ≤ m
    · apply (min_le_left _ _).trans
      rw [hrep, ← Arc.cast_diff hm, Fin.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    · apply (min_le_right _ _).trans
      rw [hrep, neg_sub, ← Arc.cast_diff (by omega : m ≤ k), Fin.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)

def supBall (u : Vertex L) (k : ℕ) : Finset (Vertex L) :=
  Finset.univ.filter fun v => ∀ i, coordDistance (u i) (v i) ≤ k

omit [NeZero L] in
theorem mem_supBall {u v : Vertex L} {k : ℕ} :
    v ∈ supBall u k ↔ ∀ i, coordDistance (u i) (v i) ≤ k := by
  simp [supBall]

theorem supBall_card (u : Vertex L) {k : ℕ} (hk : 2 * k < L) :
    (supBall u k).card = (2 * k + 1) ^ 4 := by
  let e : (supBall u k) ≃ (Axis → Fin (2 * k + 1)) :=
    { toFun := fun v i => ⟨(v.val i - (u i - (k : Fin L))).val,
        Nat.lt_succ_iff.mpr ((coordDistance_le_iff_offset _ _ hk).mp (mem_supBall.mp v.property i))⟩
      invFun := fun a => ⟨fun i => (u i - (k : Fin L)) + ((a i).val : Fin L),
        mem_supBall.mpr fun i => (coordDistance_le_iff_offset _ _ hk).mpr (by
          rw [add_sub_cancel_left, val_nat_of_lt (by have := (a i).isLt; omega)]
          exact Nat.le_of_lt_succ (a i).isLt)⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        change (u i - (k : Fin L)) + (((v.val i - (u i - (k : Fin L))).val : ℕ) : Fin L) = _
        simp
      right_inv := by
        intro a
        funext i
        apply Fin.ext
        change (((u i - (k : Fin L)) + ((a i).val : Fin L)) - (u i - (k : Fin L))).val = _
        rw [add_sub_cancel_left, val_nat_of_lt (by have := (a i).isLt; omega)] }
  rw [← Fintype.card_coe, Fintype.card_congr e]
  simp [Axis]

def supShell (u : Vertex L) (k : ℕ) : Finset (Vertex L) := supBall u k \ supBall u (k - 1)

theorem supShell_card (u : Vertex L) {k : ℕ} (hk : 2 * k < L) :
    (supShell u k).card = (2 * k + 1) ^ 4 - (2 * (k - 1) + 1) ^ 4 := by
  have hsub : supBall u (k - 1) ⊆ supBall u k := by
    intro v hv
    exact mem_supBall.mpr fun i => (mem_supBall.mp hv i).trans (Nat.sub_le _ _)
  rw [supShell, Finset.card_sdiff_of_subset hsub, supBall_card u hk, supBall_card u (by omega)]

omit [NeZero L] in
theorem supShell_distance {u v : Vertex L} {k : ℕ} (hv : v ∈ supShell u k) :
    k ≤ distance u v := by
  by_cases hk : k = 0
  · simp [hk]
  · have hn := (Finset.mem_sdiff.mp hv).2
    rw [mem_supBall] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    exact (show k ≤ coordDistance (u i) (v i) by omega).trans (coordDistance_le_distance u v i)

theorem first_hit_supShell (hL : 5 ≤ L) {ω : Finset (Bond L)} {u v : Vertex L}
    {k : ℕ} (hk : 0 < k) (p : Reach (graph L) ω u v)
    (hFar : v ∉ supBall u (k - 1)) : ∃ w ∈ supShell u k, Reach (graph L) ω u w := by
  induction p with
  | refl => exact (hFar (mem_supBall.mpr fun i => by simp)).elim
  | @tail x y px step ih =>
    by_cases hx : x ∈ supBall u (k - 1)
    · have hstep := step_distance_le_one hL step
      have hy : y ∈ supBall u k := mem_supBall.mpr fun i => by
        have hdist := coordDistance_triangle (u i) (x i) (y i)
        have hx' := mem_supBall.mp hx i
        have hy' := (coordDistance_le_distance x y i).trans hstep
        omega
      exact ⟨y, Finset.mem_sdiff.mpr ⟨hy, hFar⟩, px.tail step⟩
    · exact ih hx

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingTorusShell

-- P1 SOURCE PaperA.IsingXiFiniteCriterion block
/-
module

public import PaperA.IsingXiExplicitDecay

/-! A finite free cube with a strict exit contraction certifies
exponential decay of the actual free infinite-volume function. Together
with the first-crossing construction this is a finite-set equivalence. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.FreeLatticeBox

theorem cube_coefficient_pos {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (r : ℕ) :
    0 < cubeCoefficient x r := by
  induction r with
  | zero =>
    rw [cube_coefficient_zero x hx.le]
    positivity
  | succ r ih => exact (mul_pos hx ih).trans_le (cube_coefficient_growth hx.le hx1 r)

theorem freeVolume_axis_le_exp_of_cube_contraction {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (r₀ : ℕ) (hα : cubeCoefficient x r₀ < 1) (r n : ℕ) (d : Axis) :
    freeVolumePair x r 0 (latticeAxisPoint d (n : ℤ)) ≤
      (cubeCoefficient x r₀)⁻¹ *
        Real.exp (-(GibbsRegional.isingDecay (cubeCoefficient x r₀) (radiusParameter r₀) * (n : ℝ))) := by
  have ha := cube_coefficient_pos hx hx1 r₀
  let R := radiusParameter r₀
  have hR : 0 < R := by unfold R radiusParameter; omega
  have h0 : InFreeCube r (0 : LatticeVertex) := by intro j; simp
  by_cases hn : InFreeCube r (latticeAxisPoint d (n : ℤ))
  · have hc : vertexOfLatticePoint h0 = center r := by
      apply cubeLatticePoint_injective r
      rw [cubeLatticePoint_vertexOfLatticePoint, cubeLatticePoint_center]
    rw [freeVolumePair_eq h0 hn, hc]
    let L := max (4*r+5) (4*R+4)
    have hL : 5 ≤ L := (by omega : 5 ≤ 4*r+5).trans (le_max_left _ _)
    letI : NeZero L := ⟨by omega⟩
    have hsize : 4*r+4 ≤ L := (by omega : 4*r+4 ≤ 4*r+5).trans (le_max_left _ _)
    have hbox : 2*r+1 ≤ L := by omega
    let i := boxEmbedding hL hbox
    let u := i.vertex (center r)
    let v := i.vertex (vertexOfLatticePoint hn)
    have hdist : Torus.distance u v = n :=
      (distance_center_box_embedding hsize hbox _).trans (radialDistance_vertexOf_axis r n d hn)
    have hmon : cubeCorrelation x r (center r) (vertexOfLatticePoint hn) ≤
        sourceCorrelation (graph L) (fun _ => x) u v :=
      sourceCorrelation_le_embedding i (fun _ => x) (fun _ => ⟨hx.le,hx1⟩) _ _
    have hh := torus_source_correlation_of_free_certificate hL (le_max_right _ _)
      (cubeFreeCertificate x r₀) hR ha hα hx1 (fun _ => x) (fun _ => hx.le) (fun _ => le_rfl) u v
    exact hmon.trans (by simpa only [R, hdist, neg_mul] using hh.2)
  · unfold freeVolumePair
    rw [dite_eq_right (fun h => hn h.2)]
    positivity

theorem freeLimitSubcriticalDecay_of_cube_contraction {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (r₀ : ℕ) (hα : cubeCoefficient x r₀ < 1) : FreeLimitSubcriticalDecay x := by
  have ha := cube_coefficient_pos hx hx1 r₀
  have hR : 0 < radiusParameter r₀ := by unfold radiusParameter; omega
  refine ⟨GibbsRegional.isingDecay (cubeCoefficient x r₀) (radiusParameter r₀),
    GibbsRegional.isingDecay_pos ha hα hR, (cubeCoefficient x r₀)⁻¹, inv_pos.mpr ha, ?_⟩
  intro n
  unfold freeLimitCorrelation freeLimitPair
  exact ciSup_le fun r => freeVolume_axis_le_exp_of_cube_contraction hx hx1 r₀ hα r n 0

/-- On the physical activity interval, the decay input can equivalently
be discharged by any actual finite cube with exit coefficient below one. -/
theorem freeLimitSubcriticalDecay_iff_cube_contraction {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    FreeLimitSubcriticalDecay x ↔ ∃ r : ℕ, cubeCoefficient x r < 1 := by
  constructor
  · intro hDecay
    obtain ⟨C⟩ := canonical_cube_first_crossing hx le_rfl hx1 hDecay
    exact ⟨C.radius,C.alpha_high.trans_lt (by norm_num)⟩
  · rintro ⟨r,hr⟩
    exact freeLimitSubcriticalDecay_of_cube_contraction hx hx1 r hr

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiFiniteCriterion

-- P1 SOURCE PaperA.IsingXiFiniteIsing block
/-
module

public import PaperA.IsingXiExplicitDecay

/-! Instantiate the torus correlation and FK radius estimates of Appendix B
at the first crossing of the actual free-cube exit coefficient. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus

def finiteIsingFirstCrossing {K : ℝ} (hx : 0 < Real.tanh K)
    (hDecay : FreeLimitSubcriticalDecay (Real.tanh K)) :
    FirstCrossing (canonicalFreeIsingLimit hx (Real.tanh_lt_one K).le hDecay).correlationLength
      (Real.tanh K) (cubeCoefficient (Real.tanh K)) :=
  Classical.choice (canonical_cube_first_crossing hx le_rfl (Real.tanh_lt_one K).le hDecay)

theorem finite_ising_of_free_decay {K : ℝ} (hx : 0 < Real.tanh K)
    (hDecay : FreeLimitSubcriticalDecay (Real.tanh K)) {L : ℕ} [NeZero L]
    (hsize : 4 * radiusParameter (finiteIsingFirstCrossing hx hDecay).radius + 4 ≤ L)
    (Kedge : Bond L → ℝ) (hKedge : ∀ e, 0 ≤ Kedge e) (hdom : ∀ e, Kedge e ≤ K) :
    let r := (finiteIsingFirstCrossing hx hDecay).radius
    let R := radiusParameter r
    let α := cubeCoefficient (Real.tanh K) r
    (∀ u v : Vertex L, isingCorrelation (graph L) Kedge u v ≤ α ^ (distance u v / R) ∧
      isingCorrelation (graph L) Kedge u v ≤
        α⁻¹ * Real.exp (-(GibbsRegional.isingDecay α R) * distance u v)) ∧
    (∀ (u : Vertex L) (k : ℕ), 1 ≤ k → 2*k < L →
      graphEvent (graph L) (bondFromActivity fun e => Real.tanh (Kedge e))
        (fun A => ∃ v, v ∉ supBall u (k - 1) ∧ Reach (graph L) A u v) ≤
          GibbsRegional.shell k * α ^ (k / R)) := by
  let C := finiteIsingFirstCrossing hx hDecay
  let R := radiusParameter C.radius
  let α := cubeCoefficient (Real.tanh K) C.radius
  have hR : 0 < R := by unfold R radiusParameter; omega
  have hsize' : 4 * R + 4 ≤ L := hsize
  have hL : 5 ≤ L := by omega
  have hα : 0 < α := (by positivity : 0 < Real.tanh K / 2).trans_le C.alpha_low
  have hα1 : α < 1 := C.alpha_high.trans_lt (by norm_num)
  let cert := cubeFreeCertificate (Real.tanh K) C.radius
  exact ⟨ising_torus_correlation_of_free_certificate hL hsize cert hR hα hα1
      Kedge hKedge hdom,
    fun u _ hk hsmall => fk_reaches_radius_of_free_certificate hL hsize cert hR hα hα1
      Kedge hKedge hdom u hk hsmall⟩

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiFiniteIsing

-- P1 SOURCE PaperA.NativeFiniteIsingPaper block
/-
module

public import PaperA.IsingFiniteLatticeCertificate
public import PaperA.RelayLatticePlusSharpness
public import PaperA.IsingXiExplicitDecay

/-! Appendix B's source-path and torus estimates at the standard
plus-magnetization critical coupling. The lower-temperature certificate
uses an actual finite lattice set and transfers to the periodic graph. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus

theorem paper_ising_source_path_bound {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (K : E → ℝ) (ferro : ∀ e, 0 ≤ K e) (u v : V) :
    isingCorrelation G K u v ≤ ∑ P : Finset E,
      if ∃ S, SimplePath G u v P S then ∏ e ∈ P, Real.tanh (K e) else 0 := by
  rw [isingCorrelation_eq_source G K ferro]
  have activity (e : E) : 0 ≤ Real.tanh (K e) := by
    rw [Real.tanh_eq]
    exact div_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [ferro e])))
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
  exact sourceCorrelation_le_simplePaths G (fun e => Real.tanh (K e)) activity u v

theorem paper_ising_torus_high_temperature_tail {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    {K : ℝ} (hK : 0 ≤ K) (small : 7*Real.tanh K < 1)
    (Kedge : Bond L → ℝ) (ferro : ∀ e, 0 ≤ Kedge e) (dom : ∀ e, Kedge e ≤ K)
    (u : Vertex L) {k : ℕ} (hk : 1 ≤ k) :
    (∑ v ∈ (Finset.univ.filter fun v : Vertex L => k ≤ distance u v),
        isingCorrelation (graph L) Kedge u v) ≤
      (8/7 : ℝ) * (7*Real.tanh K)^k/(1-7*Real.tanh K) :=
  ising_torus_high_temperature_tail hL hK small Kedge ferro dom u hk

theorem paper_ising_torus_certificate {K : ℝ} (hK : 0 < K) (cold : K < plusCriticalCoupling) :
    ∃ (r : ℕ), let R := radiusParameter r
      let α := cubeCoefficient (Real.tanh K) r
      0 < R ∧ 0 < α ∧ α < 1 ∧
      Nonempty (FreeCertificate (Real.tanh K) R α) ∧
      ∀ (L : ℕ) [NeZero L], 4*R+4 ≤ L →
        ∀ (Kedge : Bond L → ℝ), (∀ e, 0 ≤ Kedge e) → (∀ e, Kedge e ≤ K) →
          (∀ u v : Vertex L,
            isingCorrelation (graph L) Kedge u v ≤ α^(distance u v/R) ∧
            isingCorrelation (graph L) Kedge u v ≤
              α⁻¹ * Real.exp (-(GibbsRegional.isingDecay α R) * (distance u v : ℝ))) ∧
          (∀ (u : Vertex L) (k : ℕ), 1 ≤ k → 2*k < L →
            graphEvent (graph L) (bondFromActivity fun e => Real.tanh (Kedge e))
              (fun A => ∃ v, v ∉ supBall u (k-1) ∧ Reach (graph L) A u v) ≤
              GibbsRegional.shell k * α^(k/R)) := by
  have hx : 0 < Real.tanh K := by
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have decay := freeLimitSubcriticalDecay_of_lt_plusCriticalCoupling hK cold
  obtain ⟨choice⟩ := canonical_cube_first_crossing hx le_rfl (Real.tanh_lt_one K).le decay
  have hR : 0 < radiusParameter choice.radius := by unfold radiusParameter; omega
  have hα : 0 < cubeCoefficient (Real.tanh K) choice.radius := (by positivity : 0 < Real.tanh K/2).trans_le choice.alpha_low
  have hα1 : cubeCoefficient (Real.tanh K) choice.radius < 1 := choice.alpha_high.trans_lt (by norm_num)
  let C := cubeFreeCertificate (Real.tanh K) choice.radius
  refine ⟨choice.radius,hR,hα,hα1,⟨C⟩,?_⟩
  intro L _ size Kedge ferro dom
  have hL : 5 ≤ L := by omega
  exact ⟨ising_torus_correlation_of_free_certificate hL size C hR hα hα1 Kedge ferro dom,
    fun u _ hk hkL => fk_reaches_radius_of_free_certificate hL size C hR hα hα1 Kedge ferro dom u hk hkL⟩

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeFiniteIsingPaper

-- P1 SOURCE PaperA.RelayCriticalProtectionAtLatticeBox block
/-
module

public import PaperA.RelayCriticalIncidentEmbedding
public import PaperA.RelayCriticalProtectionAtPlusBox
public import PaperA.IsingFreeLatticeBox

/-! The plus-boundary box is a finite nearest-neighbour lattice cube
with a fixed exterior. Extra frozen bonds outside the variable cube
cancel in its conditioned law. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical NNReal Fin.NatCast Matrix
open Matrix PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox
open PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.DiamondNorm

def latticePlusInterior (r : ℕ) : Finset (BoxVertex (4*r+1)) :=
  Finset.univ.filter fun v => ∀ a, 3*r+1 ≤ (v a).val ∧ (v a).val ≤ 5*r+1

def latticePlusCenter (r : ℕ) : ↥(latticePlusInterior r) :=
  ⟨center _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => by
    change 3*r+1 ≤ 4*r+1 ∧ 4*r+1 ≤ 5*r+1
    omega⟩⟩

/-- Center magnetization on the four-dimensional variable-spin cube of
supremum radius r, with all spins on its exterior fixed to plus. -/
def latticeBoxPlus (K : ℝ≥0) (r : ℕ) : ℝ :=
  conditionalCenterMean (boxGraph (4*r+1)) (latticePlusInterior r)
    (fun _ => (K : ℝ)) (latticePlusCenter r) 0

private theorem latticePlusInterior_radial {r : ℕ} (x : BoxVertex (4*r+1))
    (hx : x ∈ latticePlusInterior r) : radialDistance (4*r+1) x < 4*r+1 := by
  have cap := (Finset.mem_filter.mp hx).2
  have h : radialDistance (4*r+1) x ≤ ∑ _a : Axis, r := by
    apply Finset.sum_le_sum
    intro a _
    have h := cap a
    omega
  have eq : (∑ _a : Axis, r) = 4*r := by simp [Axis]
  omega

variable {L : ℕ} [NeZero L]

theorem criticalBoxPlus_eq_latticeBoxPlus (hL : 5 ≤ L) (K : ℝ≥0) (u : Vertex L) :
    criticalBoxPlus K u = latticeBoxPlus K (criticalBoxRadius L) := by
  let r := criticalBoxRadius L
  let R := 4*r+1
  let S := latticePlusInterior r
  have size : 2*R+1 ≤ L := by dsimp [R,r,criticalBoxRadius]; omega
  have short : 2*r < L := by dsimp [r,criticalBoxRadius]; omega
  let b := boxEmbedding hL size
  let tr := translationRelabel hL (u - b.vertex (center R))
  let i := b.vertex.trans tr.vertex.toEmbedding
  let j := b.edge.trans tr.edge.toEmbedding
  have coord (v : BoxVertex R) (a : Axis) :
      i v a = ((v a).val : Fin L) + (u a - (R : Fin L)) := by
    change (v a).castLE size + (u a - ((center R a).castLE size)) = _
    have cast (z : Fin (2*R+1)) : z.castLE size = (z.val : Fin L) := by
      apply Fin.ext
      rw [Fin.val_castLE,Fin.val_natCast,Nat.mod_eq_of_lt (by have := z.isLt; omega)]
    rw [cast,cast]
    rfl
  have center_image : i (center R) = u := by
    funext a
    rw [coord]
    change (R : Fin L) + (u a - (R : Fin L)) = _
    abel
  have off (v : BoxVertex R) (a : Axis) :
      i v a - (u a - (r : Fin L)) = ((v a).val : Fin L) - ((3*r+1 : ℕ) : Fin L) := by
    rw [coord]
    have eq : (R : Fin L) = ((3*r+1 : ℕ) : Fin L) + (r : Fin L) := by
      rw [← Nat.cast_add]
      congr 1
      dsimp [R]
      omega
    rw [eq]
    abel
  have map_eq : S.map i = supBall u r := by
    ext x
    rw [Finset.mem_map,mem_supBall]
    constructor
    · rintro ⟨v,hv,rfl⟩ a
      have ⟨lo,hi⟩ := (Finset.mem_filter.mp hv).2 a
      apply (coordDistance_le_iff_offset _ _ short).mpr
      rw [off,← Arc.cast_diff lo,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      omega
    · intro hx
      have offset_le (a : Axis) : (x a - (u a - (r : Fin L))).val ≤ 2*r :=
        (coordDistance_le_iff_offset _ _ short).mp (hx a)
      let v : BoxVertex R := fun a =>
        ⟨(x a - (u a - (r : Fin L))).val + (3*r+1),by have := offset_le a; dsimp [R]; omega⟩
      have hv : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a => by
        have := offset_le a
        change 3*r+1 ≤ (x a - (u a - (r : Fin L))).val + (3*r+1) ∧
          (x a - (u a - (r : Fin L))).val + (3*r+1) ≤ 5*r+1
        omega⟩
      refine ⟨v,hv,?_⟩
      funext a
      have hSub : i v a - (u a - (r : Fin L)) = x a - (u a - (r : Fin L)) := by
        rw [off]
        change (((x a - (u a - (r : Fin L))).val + (3*r+1) : ℕ) : Fin L) -
          ((3*r+1 : ℕ) : Fin L) = _
        rw [Nat.cast_add,add_sub_cancel_right]
        apply Fin.ext
        rw [Fin.val_natCast,Nat.mod_eq_of_lt (Fin.isLt _)]
      exact sub_left_inj.mp hSub
  have ends (e : BoxBond R) :
      ((graph L).src (j e) = i ((boxGraph R).src e) ∧
        (graph L).dst (j e) = i ((boxGraph R).dst e)) ∨
      ((graph L).src (j e) = i ((boxGraph R).dst e) ∧
        (graph L).dst (j e) = i ((boxGraph R).src e)) := by
    simpa only [i,j,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,b.src_eq,b.dst_eq]
      using tr.ends (b.edge e)
  have covers (f : Bond L) (hf : (graph L).src f ∈ S.map i ∨ (graph L).dst f ∈ S.map i) :
      f ∈ Set.range j := by
    let g := tr.edge.symm f
    have hg : tr.edge g = f := tr.edge.apply_symm_apply f
    have pull {z : Vertex L} (hz : tr.vertex z ∈ S.map i) : z ∈ S.map b.vertex := by
      obtain ⟨v,hv,hz⟩ := Finset.mem_map.mp hz
      exact Finset.mem_map.mpr ⟨v,hv,tr.vertex.injective hz⟩
    have hHit : (graph L).src g ∈ S.map b.vertex ∨ (graph L).dst g ∈ S.map b.vertex := by
      rcases tr.ends g with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [hg] at h₁ h₂
      · rw [h₁,h₂] at hf
        exact hf.imp pull pull
      · rw [h₁,h₂] at hf
        exact (hf.imp pull pull).symm
    obtain ⟨e,he⟩ := boxEmbedding_covers_incident hL size S latticePlusInterior_radial g hHit
    exact ⟨e,by change tr.edge (b.edge e) = f; rw [he,hg]⟩
  have mean := conditionalCenterMean_allPlus_of_incident_embedding (boxGraph R) (graph L) S i j
    (fun _ => (K : ℝ)) (fun _ => (K : ℝ)) (fun _ => rfl) ends covers (latticePlusCenter r)
  have transport (B : Finset (Vertex L)) (hB : S.map i = B) (v : ↥B) (hv : v.val = u) :
      conditionalCenterMean (graph L) B (fun _ => (K : ℝ)) v 0 = latticeBoxPlus K r := by
    subst B
    have eq : v = mapInteriorVerts i S (latticePlusCenter r) := Subtype.ext (hv.trans center_image.symm)
    rw [eq]
    exact mean
  exact transport _ map_eq (criticalBoxCenter u) rfl

/-- The only extra analytic input is the critical plus-boundary
magnetization cap on the four-dimensional lattice cube. -/
theorem native_critical_protection_of_lattice_plus_estimate (hL : 5 ≤ L) {r₀ : ℕ}
    (large : max 96 (48*r₀) ≤ L)
    {w : ℝ} {Kc : ℝ≥0} (hK : 0 < (Kc : ℝ)) (cold : -Real.log (Real.tanh (Kc : ℝ)) ≤ w)
    (rates : SingleFaceKMSRates (L := L)) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (A : ℝ) (hA : 0 ≤ A)
    (plusEstimate : ∀ r : ℕ, r₀ ≤ r →
      latticeBoxPlus Kc r ≤ A * Real.sqrt ((Real.log (r : ℝ))^5) / (r : ℝ))
    (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    let W := (fun _ : Edge (Fin L) => w)
    let E := encodedEvolution hL W W rates.rate HLS R V t
    let cap := min 2 ((12288*(96*A)^2)*rates.gamma0*t*(L : ℝ)^2*(Real.log L)^5)
    diamondNorm (E - thermalEncoder hL R W W V) ≤ cap ∧
      diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp E - LinearMap.id) ≤ cap := by
  have hSize : 96 ≤ L := (le_max_left 96 (48*r₀)).trans large
  have hRadius : r₀ ≤ criticalBoxRadius L := by
    have hrs := (le_max_right 96 (48*r₀)).trans large
    unfold criticalBoxRadius
    omega
  exact native_critical_protection_of_plus_box_cap hL hSize hK cold rates HLS ha hs V hV hCode A hA
    (fun u => (criticalBoxPlus_eq_latticeBoxPlus hL Kc u).trans_le (plusEstimate _ hRadius)) t ht

end
end PaperA.CompletePauliLift




-/
-- P1 END PaperA.RelayCriticalProtectionAtLatticeBox

-- P1 SOURCE PaperA.RelayCriticalProtectionBound block
/-
module

public import PaperA.RelayCriticalFaceArmMass
public import PaperA.RelayPhysicalWarmDrift

/-! Conditional critical protection of the original thermal encoder
and of the original geometric readout. The only inputs specific to
criticality are the incoming local decoder criterion and the axial
two-point estimate. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators Matrix
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.LogicalFiber
open PaperA.DiamondNorm PaperA.Relay PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

theorem native_gaugeActivity_le_uniform_incoming_mass (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (rates : SingleFaceKMSRates (L := L)) (K : SyndromeSection hL)
    (bad : SingleFaceLabel L → Syndrome (L := L) → Prop) (q : ℝ)
    (support : ∀ s a, ¬bad a s → sectionIncrement hL K s a = 0)
    (mass : ∀ a, syndromeEventMass wX wZ (bad a) ≤ q) :
    gaugeActivity hL wX wZ rates.rate K ≤ 12*rates.gamma0*(L : ℝ)^4*q := by
  unfold gaugeActivity gaugeActivityRate
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _a : SingleFaceLabel L, rates.gamma0*q := by
      apply Finset.sum_le_sum
      intro a _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass a) rates.gamma0_pos.le)
      unfold syndromeEventMass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      let π := syndromeGibbsWeight wX wZ s
      have hπ : 0 ≤ π := (syndromeGibbsLaw wX wZ).weight_nonneg s
      by_cases good : bad a s
      · rw [ite_eq_left good,mul_one,mul_comm rates.gamma0]
        apply mul_le_mul_of_nonneg_left _ hπ
        split
        · exact rates.gamma0_pos.le
        · exact rates.rate_cap _ _
      · rw [ite_eq_left (support s a good),ite_eq_right good,mul_zero,mul_zero]
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,native_singleFaceLabel_card hL]
      push_cast
      ring

/-- Incoming locality and the folded arm mass suffice for a finite
channel bound at every nonnegative time, with the explicit axial pair. -/
theorem native_critical_errors_le_axial_pair (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    (rates : SingleFaceKMSRates (L := L)) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (locality : ∀ s a, ¬criticalLabelArm hL a s →
      sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    let W := (fun _ : Edge (Fin L) => w)
    let E := encodedEvolution hL W W rates.rate HLS R V t
    let cap := min 2 (12288*rates.gamma0*(L : ℝ)^4*t*criticalAxialPair L (currentCoupling w))
    diamondNorm (E - thermalEncoder hL R W W V) ≤ cap ∧
      diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp E - LinearMap.id) ≤ cap := by
  intro R W E cap
  let D := correctionRepresentative hL R
  let q := criticalAxialPair L (currentCoupling w)
  have activity := native_gaugeActivity_le_uniform_incoming_mass hL W W rates D (criticalLabelArm hL)
    (512*q) locality (critical_label_arm_mass_le_512_pair hL hw)
  have mismatch : syndromeEventMass W W (sectionMismatch hL D D) = 0 := by
    simp [syndromeEventMass,sectionMismatch]
  have hmass := warm_original_logical_mass_le_endpoints_and_activity hL W W rates R D t ht
  change _ ≤ 2*syndromeEventMass W W (sectionMismatch hL D D) +
    t*gaugeActivity hL W W rates.rate D at hmass
  rw [mismatch,mul_zero,zero_add] at hmass
  have times : 2*warmLogicalErrorMass hL W W rates.rate R t ≤ 12288*rates.gamma0*(L : ℝ)^4*t*q := by
    calc
      _ ≤ 2*(t*gaugeActivity hL W W rates.rate D) := mul_le_mul_of_nonneg_left hmass (by norm_num)
      _ ≤ 2*(t*(12*rates.gamma0*(L : ℝ)^4*(512*q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left activity ht) (by norm_num)
      _ = _ := by ring
  have hPhys := native_physical_error_le_twice_logical_mass hL W W rates HLS ha hs R V hV hCode t ht
  have hDec := native_prescribed_error_le_min_two_logical_mass hL W W rates.rate rates.rate_nonneg
    HLS ha hs R V hV hCode t ht
  exact ⟨hPhys.trans (min_le_min le_rfl times),hDec.trans (min_le_min le_rfl times)⟩

/-- The finite critical scaling from the axial input
`q ≤ C (log L)^5 / L^2`. Uniform choices of the two inputs give exactly
the uniform constants of the critical-protection estimate. -/
theorem native_critical_errors_le_log_fifth (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    (rates : SingleFaceKMSRates (L := L)) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (locality : ∀ s a, ¬criticalLabelArm hL a s →
      sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a = 0)
    (C : ℝ) (pair : criticalAxialPair L (currentCoupling w) ≤ C*(Real.log L)^5/(L : ℝ)^2)
    (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    let W := (fun _ : Edge (Fin L) => w)
    let E := encodedEvolution hL W W rates.rate HLS R V t
    let cap := min 2 ((12288*C)*rates.gamma0*t*(L : ℝ)^2*(Real.log L)^5)
    diamondNorm (E - thermalEncoder hL R W W V) ≤ cap ∧
      diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp E - LinearMap.id) ≤ cap := by
  intro R W E cap
  obtain ⟨physical,decoded⟩ := native_critical_errors_le_axial_pair hL hw rates HLS ha hs V hV hCode locality t ht
  have pos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have compare : 12288*rates.gamma0*(L : ℝ)^4*t*criticalAxialPair L (currentCoupling w) ≤
      (12288*C)*rates.gamma0*t*(L : ℝ)^2*(Real.log L)^5 := by
    calc
      _ ≤ 12288*rates.gamma0*(L : ℝ)^4*t*(C*(Real.log L)^5/(L : ℝ)^2) :=
        mul_le_mul_of_nonneg_left pair (by positivity [rates.gamma0_pos])
      _ = _ := by field_simp [pos.ne']
  exact ⟨physical.trans (min_le_min le_rfl compare),decoded.trans (min_le_min le_rfl compare)⟩

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayCriticalProtectionBound

-- P1 SOURCE PaperA.RelayShortIncidentDecoder block
/-
module

public import PaperA.RelayPaperFillingCompatibility

/-! If all changing components have short boxes, the original
minimum-area singleton fillings have the same classes as the
integer-cover fillings. The untouched decoder terms cancel. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.NativePauli PaperA.PauliQuotient
open PaperA.Relay PaperA.Relay.Scan PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics
open PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

theorem rawComponentLiftable_of_short_cover (hL : 5 ≤ L) {u : EC L} (fill : FillableSector u)
    {C : Finset (Edge (Fin L))} (part : C ∈ allParts meet u.support) (B : ShortBox L) (cover : covers B C) :
    RawComponentLiftable C := by
  let A := readBondSupport C
  have valid := rawComponent_legal fill part
  have inside : bondMaskChain A ∈ localChains B.arc 1 := by
    intro w hw
    rw [bondMaskChain_support hL] at hw
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hw
    have mem : e.val ∈ C := (mem_readBondSupport _ _).mp he
    simpa [physicalBondWord,edgeKey] using word_local hL B {e.val.axis} e.val.shape
      (by simpa [legal,legalEdge] using valid e.val mem) (cover e.val mem)
  exact ⟨boxLiftSheets B.arc,boxLift_consistent hL _ A inside⟩

theorem r1bIntegerComponentOffset_eq_zero_of_cover (hL : 5 ≤ L) (kind : PauliKind)
    {u : EC L} (fill : FillableSector u) {C : Finset (Edge (Fin L))}
    (part : C ∈ allParts meet u.support) (B : ShortBox L) (cover : covers B C) :
    r1bIntegerComponentOffset hL kind C = 0 := by
  have lift := rawComponentLiftable_of_short_cover hL fill part B cover
  let ord := r1bSectorFaceOrder hL kind
  obtain ⟨U,hU,_,exactFill⟩ := r1bSingletonFill_exact_intrinsic hL ord fill part ⟨B,cover⟩
  have inside := ((exactFill _).mp rfl).1
  have same := rawIntegerComponentClass_eq_localFill hL fill part lift U hU _ inside
  apply Subtype.ext
  rw [r1bIntegerComponentOffset_of_part hL kind fill part lift,
    r1bIntegerComponentClass_of_part hL fill part lift,same,ZModModule.add_self,map_zero]
  rfl

theorem canonicalR1B_increment_zero_of_incident_short_boxes (hL : 5 ≤ L) (s : Syndrome (L := L))
    (a : SingleFaceLabel L)
    (before : ∀ C ∈ faceIncidentRawComponents (selectedRawSyndrome a.kind s) (selectedPhysicalFace hL a).val,
      ∃ B : ShortBox L, covers B C)
    (after : ∀ C ∈ faceIncidentRawComponents (selectedRawSyndrome a.kind (updateSyndrome hL a s))
      (selectedPhysicalFace hL a).val, ∃ B : ShortBox L, covers B C) :
    sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a = 0 := by
  let t := updateSyndrome hL a s
  let f := (selectedPhysicalFace hL a).val
  have liftOf (r : Syndrome (L := L)) (cover : ∀ C ∈ faceIncidentRawComponents (selectedRawSyndrome a.kind r) f,
      ∃ B : ShortBox L, covers B C) : NativeIncidentLiftable hL a r := by
    intro C hc
    obtain ⟨B,hB⟩ := cover C hc
    exact rawComponentLiftable_of_short_cover hL (selectedRawSyndrome_fillable _ _)
      (Finset.mem_filter.mp hc).1 B hB
  have vanish := nativeIntegerFilling_local_compatibility_of_oddTrails hL (nativeOddTrailComparison_proved hL)
    s a (liftOf s before) (liftOf t after)
  let S (kind : PauliKind) (u : EC L) :=
    ∑ C ∈ liftableRawComponents u, r1bIntegerComponentOffset hL kind C
  have exterior (u : EC L) (fill : FillableSector u)
      (cover : ∀ C ∈ faceIncidentRawComponents u f, ∃ B : ShortBox L, covers B C) :
      S a.kind u =
        ∑ C ∈ (faceExteriorRawComponents u f).filter RawComponentLiftable, r1bIntegerComponentOffset hL a.kind C := by
    symm
    apply Finset.sum_subset
    · intro C hC
      obtain ⟨outside,lift⟩ := Finset.mem_filter.mp hC
      have h : C ∈ (allParts meet u.support).filter (fun C => ¬ meetsFace f C) := outside
      have part := (Finset.mem_filter.mp h).1
      exact Finset.mem_filter.mpr ⟨part,lift⟩
    · intro C hC notExt
      obtain ⟨part,lift⟩ := Finset.mem_filter.mp hC
      have hit : meetsFace f C := by
        by_contra absent
        exact notExt (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨part,absent⟩,lift⟩)
      obtain ⟨B,hB⟩ := cover C (Finset.mem_filter.mpr ⟨part,hit⟩)
      exact r1bIntegerComponentOffset_eq_zero_of_cover hL a.kind fill part B hB
  have eq : S a.kind (selectedRawSyndrome a.kind s) = S a.kind (selectedRawSyndrome a.kind t) := by
    rw [exterior _ (selectedRawSyndrome_fillable _ s) before,
      exterior _ (selectedRawSyndrome_fillable _ t) after,
      show selectedRawSyndrome a.kind t = _ from selectedRawSyndrome_update hL s a,
      faceExteriorRawComponents_invariant (selectedRawSyndrome a.kind s) f]
  let b (r : Syndrome (L := L)) := S .z r.val.1 + S .x r.val.2
  have canceled : b s = b t := by
    cases kind : a.kind with
    | z =>
      have inactive : s.val.2 = t.val.2 := by simp [t,updateSyndrome,singleFaceSyndromeDelta,kind]
      rw [kind] at eq
      change S .z s.val.1 = S .z t.val.1 at eq
      exact congrArg₂ (·+·) eq (congrArg (S .x) inactive)
    | x =>
      have inactive : s.val.1 = t.val.1 := by simp [t,updateSyndrome,singleFaceSyndromeDelta,kind]
      rw [kind] at eq
      change S .x s.val.2 = S .x t.val.2 at eq
      exact congrArg₂ (·+·) (congrArg (S .z) inactive) eq
  change sectionIncrement hL (shiftSection hL (correctionRepresentative hL (canonicalR1BFullData hL)) b) s a = 0
    at vanish
  rw [sectionIncrement_shift,show b (updateSyndrome hL a s) = b s from canceled.symm,add_assoc,
    ZModModule.add_self,add_zero] at vanish
  exact vanish

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayShortIncidentDecoder
