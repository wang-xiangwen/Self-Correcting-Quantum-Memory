module

public import PaperA.DeepColdAxialTilt
public import PaperA.DeepColdNonbacktrackingLower
public import PaperA.DeepColdQuadraticLog
public import PaperA.DeepColdExpansion

/-!
# 16.3 · Deep-cold bounds on the axial rate

Paper label: sr:prop:deep-cold.

Checked Lean declarations:
- `PaperA.Ising.StaticWinding.axialTiltWord_eq_exp`
- `PaperA.Ising.StaticWinding.axialTilt_partial_sum_le_resolvent`
- `PaperA.Ising.StaticWinding.cubeCorrelation_le_nonbacktracking_tilt`
- `PaperA.Ising.StaticWinding.freeLimit_axis_le_nonbacktracking_tilt`
- `PaperA.Ising.StaticWinding.native_deepCold_nonbacktracking_lower`
- `PaperA.Ising.StaticWinding.log_quadratic_of_cubic_factor`
- `PaperA.Ising.StaticWinding.log_scaledMonotoneWeight_expansion`
- `PaperA.Ising.StaticWinding.log_scaledNonbacktrackingWeight_expansion`
- `PaperA.Ising.StaticWinding.native_paper_deepCold_rate_bounds`
- `PaperA.Ising.StaticWinding.native_deepCold_axial_rate_expansion`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.DeepColdAxialTilt block
/-
module

public import PaperA.DeepColdReferenceTilt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The variable-activity nonbacktracking comparison. The continuation
weights solve a finite system indexed by the last direction. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical

private def directionProduct (p : WindingDirection → ℝ) (word : List WindingDirection) : ℝ :=
  (word.map p).prod

private theorem sum_prefixed_direction_products (p : WindingDirection → ℝ)
    (ds : Finset WindingDirection) (words : WindingDirection → Finset (List WindingDirection)) :
    ∑ w ∈ ds.biUnion (fun a => (words a).map (dirConsEmbedding a)), directionProduct p w =
      ∑ a ∈ ds, p a * ∑ w ∈ words a, directionProduct p w := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_map, Finset.mul_sum]
    rfl
  · intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro w ha hb
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, _, h⟩ := Finset.mem_map.mp hb
    exact ne (List.cons.inj (show b :: v = a :: u from h)).1.symm

private theorem nonbacktracking_sum_le_resolvent (p : WindingDirection → ℝ) (r : ℝ)
    (nonneg : ∀ a, 0 ≤ p a) (lt_one : ∀ a, p a < 1)
    (pair : ∀ a, p a * p (reverseDirection a) = r)
    (positive : 0 < 1 - (∑ a, p a) + 7*r) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), ∑ w ∈ nonbacktrackingWordsOfLength n, directionProduct p w) ≤
      (1-r)/(1 - (∑ a, p a) + 7*r) := by
  let D : ℝ := 1 - (∑ a, p a) + 7*r
  let C (a : WindingDirection) := (1-p (reverseDirection a))/D
  have C_nonneg (a) : 0 ≤ C a := div_nonneg (sub_nonneg.mpr (lt_one _).le) positive.le
  have card : Fintype.card WindingDirection = 8 := by decide
  have total : ∑ a, p a * C a = ((∑ a, p a) - 8*r)/D := by
    simp only [C, ← mul_div_assoc, mul_sub, mul_one, pair, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card, Nat.cast_ofNat]
  have fixed (a) : 1 + ∑ b ∈ Finset.univ.filter (fun b => b ≠ reverseDirection a), p b * C b = C a := by
    have allowed : (Finset.univ.filter (fun b => b ≠ reverseDirection a)) =
        Finset.univ.erase (reverseDirection a) := by ext b; simp
    rw [allowed, Finset.sum_erase_eq_sub (Finset.mem_univ _), total]
    dsimp only [C]
    have opposite : p (reverseDirection a) * p a = r := by simpa using pair (reverseDirection a)
    rw [reverseDirection_reverse, ← mul_div_assoc, mul_sub, mul_one, opposite]
    field_simp [show D ≠ 0 from positive.ne']
    dsimp only [D]
    ring
  have tail (k : ℕ) (a : WindingDirection) :
      (∑ n ∈ Finset.range (k+1), ∑ w ∈ windingShortWords a n, directionProduct p w) ≤ C a := by
    induction k generalizing a with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, windingShortWords,
        directionProduct, List.map_nil, List.prod_nil]
      rw [← fixed a]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => mul_nonneg (nonneg b) (C_nonneg b))
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have empty : directionProduct p [] = 1 := rfl
      simp only [windingShortWords, Finset.sum_singleton, empty]
      simp_rw [sum_prefixed_direction_products p]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [add_comm, ← fixed a]
      exact add_le_add le_rfl (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih b) (nonneg b))
  have bound : 1 + (∑ a, p a * C a) = (1-r)/D := by
    rw [total]
    field_simp [show D ≠ 0 from positive.ne']
    dsimp only [D]
    ring
  rw [← bound]
  cases N with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, nonbacktrackingWordsOfLength,
      directionProduct, List.map_nil, List.prod_nil]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => mul_nonneg (nonneg a) (C_nonneg a))
  | succ N =>
    rw [Finset.sum_range_succ']
    have empty : directionProduct p [] = 1 := rfl
    simp only [nonbacktrackingWordsOfLength, Finset.sum_singleton, empty]
    simp_rw [sum_prefixed_direction_products p]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [add_comm]
    exact add_le_add le_rfl (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (tail N a) (nonneg a))

/-- The boundary of convergence of the axial tilt at activity `x`. -/
def nonbacktrackingAxialRate (x : ℝ) : ℝ := Real.arcosh ((x⁻¹ + 7*x - 6)/2)

def axialTiltDenominator (x z : ℝ) : ℝ := 1 - x*(6+2*Real.cosh z) + 7*x^2

def axialTiltLetter (x z : ℝ) (a : WindingDirection) : ℝ :=
  x * Real.exp (z * (windingDirectionProjection a : ℝ))

def axialTiltWord (x z : ℝ) (w : List WindingDirection) : ℝ :=
  (w.map (axialTiltLetter x z)).prod

theorem axialTiltWord_eq_exp (x z : ℝ) (w : List WindingDirection) :
    axialTiltWord x z w = x^w.length * Real.exp (z * (windingWordDisplacement w 0 : ℝ)) := by
  induction w with
  | nil => simp [axialTiltWord, windingWordDisplacement]
  | cons a w ih =>
    change axialTiltLetter x z a * axialTiltWord x z w =
      x^(w.length+1) * Real.exp (z * ((windingDirectionVector a 0 + windingWordDisplacement w 0 : ℤ) : ℝ))
    rw [ih, axialTiltLetter, windingDirectionVector_axis_zero, Int.cast_add, mul_add, Real.exp_add, pow_succ]
    ring

private theorem axialTiltLetter_reverse (x z : ℝ) (a : WindingDirection) :
    axialTiltLetter x z a * axialTiltLetter x z (reverseDirection a) = x^2 := by
  have reverse : windingDirectionProjection (reverseDirection a) = -windingDirectionProjection a := by
    rw [← windingDirectionVector_axis_zero, ← windingDirectionVector_axis_zero, windingDirectionVector_reverse]
    rfl
  unfold axialTiltLetter
  rw [reverse, Int.cast_neg, mul_neg]
  calc
    _ = x^2 * Real.exp (z * (windingDirectionProjection a : ℝ) +
        -(z * (windingDirectionProjection a : ℝ))) := by rw [Real.exp_add]; ring
    _ = _ := by simp

private theorem sum_axialTiltLetter (x z : ℝ) :
    ∑ a, axialTiltLetter x z a = x*(6+2*Real.cosh z) := by
  let a : WindingDirection := (0, true)
  let b : WindingDirection := (0, false)
  have distinct : b ≠ a := by decide
  have ma : a ∈ (Finset.univ : Finset WindingDirection) := Finset.mem_univ _
  have mb : b ∈ (Finset.univ.erase a : Finset WindingDirection) := Finset.mem_erase.mpr ⟨distinct,Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ _ ma, ← Finset.sum_erase_add _ _ mb]
  have count : ((Finset.univ.erase a).erase b).card = 6 := by
    rw [Finset.card_erase_of_mem mb, Finset.card_erase_of_mem ma, Finset.card_univ]
    decide
  have rest : (∑ j ∈ (Finset.univ.erase a).erase b, axialTiltLetter x z j) =
      ∑ _j ∈ (Finset.univ.erase a).erase b, x := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have ha := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    have hb := Finset.ne_of_mem_erase hj
    obtain ⟨i,s⟩ := j
    have axis : i ≠ 0 := by
      intro eq
      subst i
      cases s
      · exact hb rfl
      · exact ha rfl
    simp [axialTiltLetter, windingDirectionProjection, axis]
  rw [rest, Finset.sum_const, nsmul_eq_mul, count, Real.cosh_eq]
  norm_num [axialTiltLetter, windingDirectionProjection, a, b]
  ring

private theorem arcosh_argument_gt_one {x : ℝ} (hx : 0 < x) (small : x ≤ 1/8) :
    1 < (x⁻¹ + 7*x - 6)/2 := by
  have identity : x⁻¹ + 7*x - 8 = (1-x)*(1-7*x)/x := by field_simp [hx.ne']; ring
  have positive : 0 < (1-x)*(1-7*x)/x := div_pos (mul_pos (by linarith) (by linarith)) hx
  linarith only [identity, positive]

theorem nonbacktrackingAxialRate_pos {x : ℝ} (hx : 0 < x) (small : x ≤ 1/8) :
    0 < nonbacktrackingAxialRate x := Real.arcosh_pos (arcosh_argument_gt_one hx small)

theorem cosh_nonbacktrackingAxialRate {x : ℝ} (hx : 0 < x) (small : x ≤ 1/8) :
    Real.cosh (nonbacktrackingAxialRate x) = (x⁻¹ + 7*x - 6)/2 :=
  Real.cosh_arcosh (arcosh_argument_gt_one hx small).le

theorem axialTiltDenominator_pos {x z : ℝ} (hx : 0 < x) (small : x ≤ 1/8)
    (hz : 0 ≤ z) (below : z < nonbacktrackingAxialRate x) : 0 < axialTiltDenominator x z := by
  have cosh_bound : Real.cosh z < (x⁻¹ + 7*x - 6)/2 := by
    rw [← cosh_nonbacktrackingAxialRate hx small]
    exact Real.cosh_strictMonoOn hz (nonbacktrackingAxialRate_pos hx small).le below
  unfold axialTiltDenominator
  have h := mul_lt_mul_of_pos_left cosh_bound (show 0 < 2*x by positivity)
  have cancel : x*x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  nlinarith only [h, cancel]

/-- For a tilt strictly below the nonbacktracking rate, all finite
cutoffs satisfy the paper's resolvent bound. -/
theorem axialTilt_partial_sum_le_resolvent {x z : ℝ} (hx : 0 < x) (small : x ≤ 1/8)
    (hz : 0 ≤ z) (below : z < nonbacktrackingAxialRate x) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), ∑ w ∈ nonbacktrackingWordsOfLength n, axialTiltWord x z w) ≤
      (1-x^2)/axialTiltDenominator x z := by
  let p := axialTiltLetter x z
  have positive := axialTiltDenominator_pos hx small hz below
  have sum : ∑ a, p a = x*(6+2*Real.cosh z) := sum_axialTiltLetter x z
  have nonneg (a) : 0 ≤ p a := mul_nonneg hx.le (Real.exp_pos _).le
  have lt_one (a : WindingDirection) : p a < 1 := by
    have larger : p a ≤ x * Real.exp z := by
      apply mul_le_mul_of_nonneg_left _ hx.le
      apply Real.exp_le_exp.mpr
      have projection : (windingDirectionProjection a : ℝ) ≤ 1 := by
        unfold windingDirectionProjection; split_ifs <;> norm_num
      nlinarith only [mul_le_mul_of_nonneg_left projection hz]
    have eq : x*(6+2*Real.cosh z) = 6*x + x*Real.exp z + x*Real.exp (-z) := by
      rw [Real.cosh_eq]; ring
    have nonnegOpp : 0 ≤ x*Real.exp (-z) := by positivity
    have xsquare : 7*x^2 ≤ (7/8)*x := by nlinarith only [mul_le_mul_of_nonneg_left small hx.le]
    unfold axialTiltDenominator at positive
    linarith only [larger, eq, nonnegOpp, xsquare, positive, hx]
  change _ ≤ (1-x^2)/(1 - x*(6+2*Real.cosh z) + 7*x^2)
  rw [← sum]
  exact nonbacktracking_sum_le_resolvent p (x^2) nonneg lt_one (axialTiltLetter_reverse x z)
    (by simpa only [sum, axialTiltDenominator] using positive) N

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdAxialTilt

-- P1 SOURCE PaperA.DeepColdNonbacktrackingLower block
/-
module

public import PaperA.DeepColdAxialTilt
public import PaperA.DeepColdStaticMonotoneBound

/-! Comparison of the free Ising two-point function with tilted
nonbacktracking words and the resulting lower bound on the axial mass. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox

private theorem chain_of_good_word {word : List WindingDirection} (good : WindingWordGood word) :
    word.IsChain nonbacktrackingRelation := by
  induction word with
  | nil => simp
  | cons a word ih =>
    cases word with
    | nil => simp
    | cons b tail =>
      exact List.isChain_cons_cons.mpr
        ⟨good.1 [] a b tail rfl, ih (windingWordGood_of_suffix [a] (b::tail) good)⟩

/-- Source paths in a free cube satisfy the nonbacktracking tilted bound,
uniformly in the size of the cube. -/
theorem cubeCorrelation_le_nonbacktracking_tilt {x z : ℝ} (hx : 0 < x) (small : x ≤ 1/8)
    (hz : 0 ≤ z) (below : z < nonbacktrackingAxialRate x) {R m : ℕ} (u v : BoxVertex R)
    (sep : cubeLatticePoint R v (0 : Axis) - cubeLatticePoint R u (0 : Axis) = (m : ℤ)) :
    cubeCorrelation x R u v ≤ (1-x^2)/axialTiltDenominator x z * Real.exp (-(z*(m : ℝ))) := by
  let P := (Finset.univ : Finset (Finset (BoxBond R))).filter (fun A => ∃ S, SimplePath (boxGraph R) u v A S)
  let N := Fintype.card (BoxBond R)
  let Q := (Finset.range (N+1)).biUnion nonbacktrackingWordsOfLength
  let e := Real.exp (-(z*(m : ℝ)))
  have hasWord (A : P) : ∃ as : List WindingDirection, as.length = A.val.card ∧
      windingReadBoxEdges R (cubeLatticePoint R u) as = A.val ∧
      as.IsChain nonbacktrackingRelation ∧ windingWordDisplacement as 0 = (m : ℤ) := by
    obtain ⟨S,hS⟩ := (Finset.mem_filter.mp A.property).2
    obtain ⟨as,len,edges,nd,_,delta⟩ := box_simple_path_has_winding_word hS
    exact ⟨as,len,edges,chain_of_good_word (windingWordGood_of_trace_nodup _ _ nd),(delta 0).trans sep⟩
  let word (A : P) := Classical.choose (hasWord A)
  have spec (A : P) := Classical.choose_spec (hasWord A)
  have inj : Function.Injective word := by
    intro A B eq
    apply Subtype.ext
    rw [← (spec A).2.1, ← (spec B).2.1]
    exact congrArg (windingReadBoxEdges R (cubeLatticePoint R u)) eq
  have inside (A : P) : word A ∈ Q := by
    apply Finset.mem_biUnion.mpr
    refine ⟨A.val.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A.val)), ?_⟩
    exact (mem_nonbacktrackingWordsOfLength _ _).mpr ⟨(spec A).1,(spec A).2.2.1⟩
  have weights (A : P) : x^A.val.card = e * axialTiltWord x z (word A) := by
    rw [axialTiltWord_eq_exp, (spec A).1, (spec A).2.2.2, Int.cast_natCast]
    dsimp only [e]
    rw [← mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have total : (∑ as ∈ Q, axialTiltWord x z as) =
      ∑ n ∈ Finset.range (N+1), ∑ as ∈ nonbacktrackingWordsOfLength n, axialTiltWord x z as := by
    apply Finset.sum_biUnion
    intro i _ j _ neq
    apply Finset.disjoint_left.mpr
    intro as hi hj
    exact neq (((mem_nonbacktrackingWordsOfLength _ _).mp hi).1.symm.trans
      ((mem_nonbacktrackingWordsOfLength _ _).mp hj).1)
  calc
    _ ≤ ∑ A ∈ P, x^A.card := by
      unfold cubeCorrelation
      simpa only [P,Finset.sum_filter,sourceWeight,Finset.prod_const] using
        sourceCorrelation_le_simplePaths (boxGraph R) (fun _ => x) (fun _ => hx.le) u v
    _ = ∑ A ∈ P.attach, x^A.val.card := (Finset.sum_attach P _).symm
    _ ≤ ∑ as ∈ Q, e * axialTiltWord x z as := by
      apply Finset.sum_le_sum_of_injOn word (fun _ _ _ _ he => inj he)
      · rintro _ h
        obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp h
        exact inside A
      · exact fun A _ => (weights A).le
      · intro as _ _
        rw [axialTiltWord_eq_exp]
        positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum, total, mul_comm ((1-x^2)/axialTiltDenominator x z)]
      exact mul_le_mul_of_nonneg_left (axialTilt_partial_sum_le_resolvent hx small hz below N) (Real.exp_pos _).le

theorem freeLimit_axis_le_nonbacktracking_tilt {x z : ℝ} (hx : 0 < x) (small : x ≤ 1/8)
    (hz : 0 ≤ z) (below : z < nonbacktrackingAxialRate x) (m : ℕ) :
    freeLimitCorrelation x (latticeAxisPoint 0 (m : ℤ)) ≤
      (1-x^2)/axialTiltDenominator x z * Real.exp (-(z*(m : ℝ))) := by
  unfold freeLimitCorrelation freeLimitPair
  apply ciSup_le
  intro R
  have h0 : InFreeCube R (0 : LatticeVertex) := by intro i; simp
  by_cases h : InFreeCube R (latticeAxisPoint 0 (m : ℤ))
  · rw [freeVolumePair_eq h0 h]
    apply cubeCorrelation_le_nonbacktracking_tilt hx small hz below
    rw [cubeLatticePoint_vertexOfLatticePoint,cubeLatticePoint_vertexOfLatticePoint]
    simp [latticeAxisPoint]
  · unfold freeVolumePair
    rw [dite_eq_right (fun hs => h hs.2)]
    have denominator := axialTiltDenominator_pos hx small hz below
    have numerator : 0 < 1-x^2 := by nlinarith only [sq_nonneg x, mul_le_mul_of_nonneg_left small hx.le, small]
    positivity

/-- Proposition 16.3's exact nonbacktracking lower bound on the physical
inverse correlation length. The cold condition follows from the activity. -/
theorem native_deepCold_nonbacktracking_lower {w : ℝ} (deep : Real.exp (-w) ≤ 1/8) :
    let cold := plusCritical_penalty_lt_of_deepCold deep
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    nonbacktrackingAxialRate (Real.exp (-w)) ≤ ξ⁻¹ := by
  intro cold hw decay ξ
  let x := Real.exp (-w)
  have hx : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  let D := canonicalFreeIsingLimit hx hx1 decay
  change nonbacktrackingAxialRate x ≤ D.correlationLength⁻¹
  have rate : Tendsto (fun n : ℕ => -Real.log (freeLimitCorrelation x (latticeAxisPoint 0 (n : ℤ)))/(n : ℝ))
      atTop (𝓝 (D.correlationLength⁻¹)) := D.axisCost_div_tendsto
  have mass_pos : 0 < D.correlationLength⁻¹ := inv_pos.mpr D.correlationLength_pos
  apply le_of_forall_lt_imp_le_of_dense
  intro z below
  by_cases hz : 0 ≤ z
  · let C := (1-x^2)/axialTiltDenominator x z
    have Cp : 0 < C := by
      have denominator := axialTiltDenominator_pos hx deep hz below
      have numerator : 0 < 1-x^2 := by nlinarith only [sq_nonneg x, mul_le_mul_of_nonneg_left deep hx.le, deep]
      exact div_pos numerator denominator
    have vanishes : Tendsto (fun n : ℕ => Real.log C/(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have comes_from : Tendsto (fun n : ℕ => z-Real.log C/(n : ℝ)) atTop (𝓝 z) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub vanishes
    apply le_of_tendsto_of_tendsto comes_from rate
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have npos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
    have hlog := Real.log_le_log (D.axial_positive n) (freeLimit_axis_le_nonbacktracking_tilt hx deep hz below n)
    change Real.log (freeLimitCorrelation x (latticeAxisPoint 0 (n : ℤ))) ≤
      Real.log (C * Real.exp (-(z*(n : ℝ)))) at hlog
    rw [Real.log_mul Cp.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [le_div_iff₀ npos]
    have rearrange : (z-Real.log C/(n : ℝ))*(n : ℝ) = z*(n : ℝ)-Real.log C := by
      rw [sub_mul, div_mul_cancel₀ _ npos.ne']
    rw [rearrange]
    linarith only [hlog]
  · exact (le_of_not_ge hz).trans mass_pos.le

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdNonbacktrackingLower

-- P1 SOURCE PaperA.DeepColdQuadraticLog block
/-
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Asymptotics.Lemmas

/-! A quadratic logarithm expansion with a bounded cubic remainder. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open Filter Asymptotics
open scoped Topology BigOperators

private theorem log_remainder_two {t : ℝ} (small : |t| < 1) :
    |Real.log (1+t) - (t-t^2/2)| ≤ |t|^3/(1-|t|) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rwa [abs_neg]) 2
  rw [abs_neg, show 1 - -t = 1+t by ring] at h
  have sum : (∑ i ∈ Finset.range 2, (-t)^(i+1)/((i : ℝ)+1)) = -t+t^2/2 := by
    norm_num [Finset.sum_range_succ]
  rw [sum, show -t+t^2/2+Real.log (1+t) = Real.log (1+t)-(t-t^2/2) by ring] at h
  exact h

private theorem cubic_mul_continuousAt {F : ℝ → ℝ} (continuous : ContinuousAt F 0) :
    (fun x : ℝ => x^3*F x) =O[𝓝 0] fun x => x^3 := by
  have bound : F =O[𝓝 0] fun _ => (1 : ℝ) :=
    isBigO_const_of_tendsto continuous.tendsto one_ne_zero
  simpa only [mul_one] using (isBigO_refl (fun x : ℝ => x^3) (𝓝 0)).mul bound

/-- If the weight admits a quadratic expansion with a continuous cubic
remainder factor, its logarithm has the stated second-order coefficient. -/
theorem log_quadratic_of_cubic_factor {f r : ℝ → ℝ} (a b : ℝ) (continuous : ContinuousAt r 0)
    (factor : ∀ᶠ x in 𝓝 0, f x = 1+a*x+b*x^2+x^3*r x) :
    (fun x => Real.log (f x) - (a*x + (b-a^2/2)*x^2)) =O[𝓝 0] fun x => x^3 := by
  let g (x : ℝ) := a+b*x+x^2*r x
  have gcont : ContinuousAt g 0 := by
    unfold g
    fun_prop
  have tcont : ContinuousAt (fun x => x*g x) 0 := continuousAt_id.mul gcont
  have tlimit : Tendsto (fun x => |x*g x|) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul, abs_zero] using tcont.abs.tendsto
  have tsmall : ∀ᶠ x in 𝓝 0, |x*g x| < 1 := tlimit.eventually (gt_mem_nhds zero_lt_one)
  let M (x : ℝ) := |g x|^3 / (1-|x*g x|)
  have Mcont : ContinuousAt M 0 := by
    apply (gcont.abs.pow 3).div (continuousAt_const.sub tcont.abs)
    simp
  have taylor : (fun x => Real.log (f x) - ((f x-1) - (f x-1)^2/2)) =O[𝓝 0] fun x => x^3 := by
    apply IsBigO.trans _ (cubic_mul_continuousAt Mcont)
    apply IsBigO.of_bound'
    filter_upwards [factor, tsmall] with x hf small
    have t : f x-1 = x*g x := by rw [hf]; dsimp only [g]; ring
    have value : f x = 1+x*g x := by linarith only [t]
    have Mnonneg : 0 ≤ M x := div_nonneg (pow_nonneg (abs_nonneg _) _) (by linarith only [small])
    simp only [Real.norm_eq_abs, abs_mul (x^3), abs_pow x, abs_of_nonneg Mnonneg]
    rw [t, value]
    refine (log_remainder_two small).trans (le_of_eq ?_)
    simp only [M, abs_mul, mul_pow]
    ring
  let H (x : ℝ) := r x - (g x + a)*(b+x*r x)/2
  have Hcont : ContinuousAt H 0 := by
    unfold H
    fun_prop
  have polynomial : (fun x => ((f x-1) - (f x-1)^2/2) - (a*x + (b-a^2/2)*x^2)) =O[𝓝 0]
      fun x => x^3 := by
    apply (cubic_mul_continuousAt Hcont).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [factor] with x hx
    rw [hx]
    dsimp only [H,g]
    ring
  exact (taylor.add polynomial).congr_left (by intro x; ring)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdQuadraticLog

-- P1 SOURCE PaperA.DeepColdExpansion block
/-
module

public import PaperA.DeepColdNonbacktrackingLower
public import PaperA.DeepColdQuadraticLog

/-! Expand both rate certificates about zero activity and sandwich the
physical axial rate between their cubic remainders. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open Filter Asymptotics PaperA.Ising.Xi
open scoped Topology BigOperators

private def insertionInverse (x : ℝ) : ℝ := ((deepColdInsertionLimit x)^7)⁻¹

private def insertionInverseTail (x : ℝ) : ℝ :=
  -24 * (∑ i ∈ Finset.range 7, (deepColdInsertionLimit x)^i) / (deepColdInsertionLimit x)^7

private theorem insertionInverse_sub_one (x : ℝ) :
    insertionInverse x - 1 = x^4*insertionInverseTail x := by
  let d := deepColdInsertionLimit x
  have dpos : 0 < d := by dsimp [d,deepColdInsertionLimit]; positivity
  have dshift : d-1 = 24*x^4 := by dsimp [d,deepColdInsertionLimit]; ring
  have geometric : d^7-1 = (d-1)*(∑ i ∈ Finset.range 7, d^i) := by
    norm_num [Finset.sum_range_succ]
    ring
  rw [dshift] at geometric
  change (d^7)⁻¹ - 1 = x^4 * (-24 * (∑ i ∈ Finset.range 7, d^i) / d^7)
  field_simp [dpos.ne']
  linear_combination -geometric

private def transverseCubicTail (y : ℝ) : ℝ := 216/(1-3*y)-96/(1-2*y)+6/(1-y)

private theorem transverseGenerating_eq_quadratic {y : ℝ} (hy : |y| < 1/4) :
    transverseMonotoneGenerating y = 1+6*y+30*y^2+y^3*transverseCubicTail y := by
  have yupper := (abs_lt.mp hy).2
  have d₁ : 1-y ≠ 0 := by linarith
  have d₂ : 1-2*y ≠ 0 := by linarith
  have d₃ : 1-3*y ≠ 0 := by linarith
  have d₂' : 1-y*2 ≠ 0 := by linarith
  unfold transverseMonotoneGenerating transverseCubicTail
  field_simp [d₁,d₂,d₃,d₂']
  ring

/-- The monotone certificate weight divided by its leading factor `x`.
This expression extends continuously to zero. -/
def scaledMonotoneWeight (x : ℝ) : ℝ :=
  ((deepColdInsertionLimit x)^7)⁻¹ * transverseMonotoneGenerating (deepColdEffectiveActivity x)

theorem log_scaledMonotoneWeight_expansion :
    (fun x => Real.log (scaledMonotoneWeight x) - (6*x+12*x^2)) =O[𝓝 0] fun x => x^3 := by
  let R := insertionInverse
  let y (x : ℝ) := x*R x
  let C := insertionInverseTail
  let H (x : ℝ) := x*C x*(1+6*x*(R x+1)+30*x^2*((R x)^2+R x+1)) +
    (R x)^4*transverseCubicTail (y x)
  have Rcont : ContinuousAt R 0 := by
    unfold R insertionInverse deepColdInsertionLimit
    fun_prop (disch := norm_num)
  have ycont : ContinuousAt y 0 := continuousAt_id.mul Rcont
  have y0 : y 0 = 0 := zero_mul _
  have Ccont : ContinuousAt C 0 := by
    unfold C insertionInverseTail deepColdInsertionLimit
    fun_prop (disch := norm_num)
  have tailCont : ContinuousAt (fun x => transverseCubicTail (y x)) 0 := by
    unfold transverseCubicTail
    fun_prop (disch := simp [y0])
  have Hcont : ContinuousAt H 0 := by
    unfold H
    fun_prop
  have small : ∀ᶠ x in 𝓝 0, |y x| < 1/4 :=
    ycont.abs.eventually (gt_mem_nhds (by change |y 0| < 1/4; rw [y0,abs_zero]; norm_num))
  have factor : ∀ᶠ x in 𝓝 0, scaledMonotoneWeight x = 1+6*x+30*x^2+x^3*H x := by
    filter_upwards [small] with x hx
    have activity : deepColdEffectiveActivity x = y x := by
      simp only [deepColdEffectiveActivity, y, R, insertionInverse, div_eq_mul_inv]
    have difference : scaledMonotoneWeight x - (1+6*x+30*x^2) =
        (R x-1)*(1+6*x*(R x+1)+30*x^2*((R x)^2+R x+1)) +
        x^3*(R x)^4*transverseCubicTail (y x) := by
      change R x * transverseMonotoneGenerating (deepColdEffectiveActivity x) - _ = _
      rw [activity,transverseGenerating_eq_quadratic hx]
      dsimp only [y]
      ring
    rw [show R x-1 = x^4*C x from insertionInverse_sub_one x] at difference
    dsimp only [H]
    linear_combination difference
  have result := log_quadratic_of_cubic_factor 6 30 Hcont factor
  norm_num at result
  exact result

private def axialQuadraticCoefficient (x : ℝ) : ℝ := 1-6*x+7*x^2

/-- The nonbacktracking exponential weight with its leading `x` factor.
The positive quadratic root makes the extension to zero explicit. -/
def scaledNonbacktrackingWeight (x : ℝ) : ℝ :=
  ((1-6*x+7*x^2) + Real.sqrt ((1-6*x+7*x^2)^2-4*x^2))/2

theorem scaledNonbacktrackingWeight_eq {x : ℝ} (hx : 0 < x) (small : x ≤ 1/8) :
    scaledNonbacktrackingWeight x = x * Real.exp (nonbacktrackingAxialRate x) := by
  let z := nonbacktrackingAxialRate x
  let A := axialQuadraticCoefficient x
  let B := x*(Real.exp z - Real.exp (-z))
  have hz : 0 ≤ z := (nonbacktrackingAxialRate_pos hx small).le
  have hB : 0 ≤ B := mul_nonneg hx.le (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  have hA : x*(Real.exp z + Real.exp (-z)) = A := by
    have hc : Real.cosh z = (x⁻¹+7*x-6)/2 := cosh_nonbacktrackingAxialRate hx small
    rw [Real.cosh_eq] at hc
    have eq := congrArg (fun t : ℝ => (2*x)*t) hc
    have inv : x*x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    dsimp only [A,axialQuadraticCoefficient]
    nlinarith only [eq,inv]
  have product : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have sq : A^2-4*x^2 = B^2 := by
    rw [← hA]
    dsimp only [B]
    linear_combination (4*x^2)*product
  change (A+Real.sqrt (A^2-4*x^2))/2 = x*Real.exp z
  rw [sq, Real.sqrt_sq hB, ← hA]
  dsimp only [B]
  ring

theorem log_scaledNonbacktrackingWeight_expansion :
    (fun x => Real.log (scaledNonbacktrackingWeight x) - (-6*x-12*x^2)) =O[𝓝 0] fun x => x^3 := by
  let A := axialQuadraticCoefficient
  let V := scaledNonbacktrackingWeight
  let P (x : ℝ) := 1-6*x+6*x^2
  let D (x : ℝ) := V x+P x-A x
  let H (x : ℝ) := -(6-6*x)/D x
  have Vcont : ContinuousAt V 0 := by unfold V scaledNonbacktrackingWeight; fun_prop
  have Dcont : ContinuousAt D 0 := by unfold D P A axialQuadraticCoefficient; fun_prop
  have D0 : D 0 = 1 := by norm_num [D, V, P, A, axialQuadraticCoefficient, scaledNonbacktrackingWeight]
  have Hcont : ContinuousAt H 0 := by unfold H; fun_prop (disch := simp [D0])
  have Dpos : ∀ᶠ x in 𝓝 0, 0 < D x := Dcont.eventually (lt_mem_nhds (by rw [D0]; norm_num))
  have discrCont : ContinuousAt (fun x : ℝ => (A x)^2-4*x^2) 0 := by
    unfold A axialQuadraticCoefficient
    fun_prop
  have discrPos : ∀ᶠ x in 𝓝 0, 0 < (A x)^2-4*x^2 :=
    discrCont.eventually (lt_mem_nhds (by norm_num [A,axialQuadraticCoefficient]))
  have factor : ∀ᶠ x in 𝓝 0, V x = 1+(-6)*x+6*x^2+x^3*H x := by
    filter_upwards [Dpos,discrPos] with x hd hx
    have root : (V x)^2-A x*V x+x^2 = 0 := by
      change ((A x+Real.sqrt ((A x)^2-4*x^2))/2)^2 -
        A x*((A x+Real.sqrt ((A x)^2-4*x^2))/2)+x^2 = 0
      nlinarith only [Real.sq_sqrt hx.le]
    have trial : (P x)^2-A x*P x+x^2 = x^3*(6-6*x) := by
      dsimp only [P,A,axialQuadraticCoefficient]
      ring
    have difference : (V x-P x)*D x = -(x^3*(6-6*x)) := by
      dsimp only [D]
      linear_combination root-trial
    have quotient : V x-P x = x^3*H x := by
      dsimp only [H]
      rw [← mul_div_assoc, eq_div_iff hd.ne']
      linear_combination difference
    dsimp only [P] at quotient
    linear_combination quotient
  have result := log_quadratic_of_cubic_factor (-6) 6 Hcont factor
  norm_num at result
  exact result.congr_left (by intro x; ring)

/-- Both certificates for Proposition 16.3, on the same axial rate. -/
theorem native_paper_deepCold_rate_bounds {w : ℝ} (deep : Real.exp (-w) ≤ 1/8) :
    let cold := plusCritical_penalty_lt_of_deepCold deep
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    nonbacktrackingAxialRate (Real.exp (-w)) ≤ ξ⁻¹ ∧
      2*ξ⁻¹ ≤ deepColdStaticUpperCertificate (Real.exp (-w)) ∧
      deepColdStaticUpperCertificate (Real.exp (-w)) < 2*w :=
  ⟨native_deepCold_nonbacktracking_lower deep, native_deepCold_static_monotone_upper deep⟩

/-- The deep-cold expansion in Proposition 16.3 with a uniform constant
multiplying `exp (-3*w)` for all sufficiently large penalties. -/
theorem native_deepCold_axial_rate_expansion :
    ∃ C > (0 : ℝ), ∃ w₀ : ℝ, ∀ w ≥ w₀,
      ∃ cold : plusCriticalPenalty < w,
        let hw := (paper_ordered_coupling cold).1
        let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
        let ξ := nativeCorrelationLength hw decay
        |2*ξ⁻¹ - (2*w-12*Real.exp (-w)-24*(Real.exp (-w))^2)| ≤ C * Real.exp (-3*w) := by
  obtain ⟨cu, upperError⟩ := log_scaledMonotoneWeight_expansion.bound
  obtain ⟨cl, lowerError⟩ := log_scaledNonbacktrackingWeight_expansion.bound
  let M := max 1 (max cu cl)
  have Mpos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have cuM : cu ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have clM : cl ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have activity : Tendsto (fun w : ℝ => Real.exp (-w)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have small : ∀ᶠ x : ℝ in 𝓝 0, x < 1/8 := gt_mem_nhds (by norm_num)
  have eventual := activity.eventually ((upperError.and lowerError).and small)
  obtain ⟨w₀,h₀⟩ := eventually_atTop.mp eventual
  refine ⟨2*M, by positivity, w₀, ?_⟩
  intro w hw₀
  obtain ⟨⟨hu,hl⟩,deep⟩ := h₀ w hw₀
  let x := Real.exp (-w)
  have hx : 0 < x := Real.exp_pos _
  let cold := plusCritical_penalty_lt_of_deepCold deep.le
  refine ⟨cold, ?_⟩
  dsimp only
  let ξ := nativeCorrelationLength (paper_ordered_coupling cold).1
    (ordered_coupling_free_decay (paper_ordered_coupling cold).1 (paper_ordered_coupling cold).2)
  change |2*ξ⁻¹ - (2*w-12*x-24*x^2)| ≤ (2*M) * Real.exp (-3*w)
  obtain ⟨lower,upper,_⟩ := native_paper_deepCold_rate_bounds deep.le
  change nonbacktrackingAxialRate x ≤ ξ⁻¹ at lower
  change 2*ξ⁻¹ ≤ deepColdStaticUpperCertificate x at upper
  have upperWeight : deepColdEffectiveActivity x * transverseMonotoneGenerating (deepColdEffectiveActivity x) =
      x * scaledMonotoneWeight x := by
    simp only [scaledMonotoneWeight]
    rw [show deepColdEffectiveActivity x = x*((deepColdInsertionLimit x)^7)⁻¹ by
      simp only [deepColdEffectiveActivity,div_eq_mul_inv]]
    rw [mul_assoc]
  have upos : 0 < scaledMonotoneWeight x := by
    have big := deepColdStaticUpperCertificate_weight_gt hx deep.le
    rw [upperWeight] at big
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hx.le h)) (hx.trans big)
  have xlog : Real.log x = -w := Real.log_exp _
  have upperLog : 2*ξ⁻¹ ≤ 2*w-2*Real.log (scaledMonotoneWeight x) := by
    rw [deepColdStaticUpperCertificate,upperWeight,Real.log_mul hx.ne' upos.ne',xlog] at upper
    linarith only [upper]
  have lowerLog : 2*w+2*Real.log (scaledNonbacktrackingWeight x) ≤ 2*ξ⁻¹ := by
    rw [scaledNonbacktrackingWeight_eq hx deep.le, Real.log_mul hx.ne' (Real.exp_pos _).ne',
      xlog, Real.log_exp]
    linarith only [lower]
  change ‖Real.log (scaledMonotoneWeight x) - (6*x+12*x^2)‖ ≤ cu*‖x^3‖ at hu
  change ‖Real.log (scaledNonbacktrackingWeight x) - (-6*x-12*x^2)‖ ≤ cl*‖x^3‖ at hl
  have cube_nonneg : 0 ≤ x^3 := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg cube_nonneg] at hu hl
  have hu' := (abs_le.mp (hu.trans (mul_le_mul_of_nonneg_right cuM cube_nonneg))).1
  have hl' := (abs_le.mp (hl.trans (mul_le_mul_of_nonneg_right clM cube_nonneg))).1
  have shift : Real.exp (-3*w) = x^3 := by
    rw [show -3*w = 3*(-w) by ring]
    exact Real.exp_nat_mul (-w) 3
  rw [shift, abs_le]
  constructor <;> linarith only [hu',hl',upperLog,lowerLog]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdExpansion
