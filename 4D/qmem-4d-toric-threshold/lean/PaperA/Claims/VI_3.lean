module

public import PaperA.NativeStrictHotEncodingLoss

/-!
# VI.3 · Encoder-independent loss for heat-bath rates

Paper label: ae:thm:arbitrary-encoding.

Checked Lean declarations:
- `PaperA.NativeCellGap.native_strict_hot_encoder_independent_loss`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.BernoulliConnectorPaths block
/-
module

public import PaperA.FiniteBernoulliFields

/-! The reserved-field connector estimate of Appendix U, for a fixed family
of pairwise edge-disjoint candidate paths selected before sampling. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

universe v
variable {I : Type*} {E : Type v} [Fintype I] [Fintype E] (path : I → Finset E)

local instance pathIndexDecidableEq : DecidableEq (Option I) := Classical.decEq _

private abbrev pathEdgePart : Option I → Type v
  | none => { a : E // ∀ i, a ∉ path i }
  | some i => ↥(path i)

private instance pathEdgePartFintype (i : Option I) : Fintype (pathEdgePart path i) := by
  cases i <;> dsimp only [pathEdgePart] <;> infer_instance

private def pathEdgeEmbedding (i : Option I) : pathEdgePart path i ↪ E := by
  cases i <;> exact ⟨Subtype.val, Subtype.val_injective⟩

private def pathEdgePartition (hdis : Pairwise fun i j => Disjoint (path i) (path j)) :
    (Σ i, pathEdgePart path i) ≃ E :=
  Equiv.ofBijective (fun p => pathEdgeEmbedding path p.1 p.2) (by
    constructor
    · rintro ⟨i, a⟩ ⟨j, b⟩ h
      have he : i = j := by
        cases i with
        | none =>
          cases j with
          | none => rfl
          | some j =>
            change a.val = b.val at h
            exact False.elim (a.property j (h.symm ▸ b.property))
        | some i =>
          cases j with
          | none =>
            change a.val = b.val at h
            exact False.elim (b.property i (h ▸ a.property))
          | some j =>
            change a.val = b.val at h
            congr 1
            by_contra hij
            exact Finset.disjoint_left.mp (hdis hij) a.property (h.symm ▸ b.property)
      subst j
      exact congrArg (Sigma.mk i) ((pathEdgeEmbedding path i).injective h)
    · intro a
      by_cases h : ∃ i, a ∈ path i
      · obtain ⟨i, hi⟩ := h
        exact ⟨⟨some i, ⟨a, hi⟩⟩, rfl⟩
      · exact ⟨⟨none, ⟨a, fun i ha => h ⟨i, ha⟩⟩⟩, rfl⟩)

private theorem productEvent_all {J : Type*} [Fintype J] {X : J → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, X i → ℝ) (P : ∀ i, X i → Prop) :
    eventMass (fun x : ∀ i, X i => ∏ i, μ i (x i)) (fun x => ∀ i, P i (x i)) =
      ∏ i, eventMass (μ i) (P i) := by
  unfold eventMass
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, P i (x i)
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- Independence gives the exact failure probability for the fixed
edge-disjoint path family. -/
theorem bernoulli_all_connectors_fail
    (hdis : Pairwise fun i j => Disjoint (path i) (path j)) (ζ : ℝ) :
    eventMass (bernoulliMass ζ) (fun ω => ∀ i, ¬ path i ⊆ ω) = ∏ i, (1 - ζ ^ (path i).card) := by
  let e := pathEdgePartition path hdis
  let d := edgeFieldsEquiv e
  let P : (i : Option I) → Finset (pathEdgePart path i) → Prop
    | none, _ => True
    | some _, ω => ω ≠ Finset.univ
  have hfull (x : ∀ i : Option I, Finset (pathEdgePart path i)) (i : I) :
      path i ⊆ assembleEdges e x ↔ x (some i) = Finset.univ := by
    constructor
    · intro h
      apply Finset.eq_univ_of_forall
      intro a
      exact (mem_assembleEdges e x (some i) a).mp (h a.property)
    · intro h a ha
      let a' : pathEdgePart path (some i) := ⟨a, ha⟩
      have ha' : a' ∈ x (some i) := h.symm ▸ Finset.mem_univ a'
      exact (mem_assembleEdges e x (some i) a').mpr ha'
  have hP (x : ∀ i : Option I, Finset (pathEdgePart path i)) :
      (∀ i, ¬ path i ⊆ assembleEdges e x) ↔ ∀ i, P i (x i) := by
    constructor
    · intro h i
      cases i with
      | none => trivial
      | some i => exact fun hi => h i ((hfull x i).mpr hi)
    · intro h i hi
      exact h (some i) ((hfull x i).mp hi)
  have hp (i : I) : eventMass (bernoulliMass ζ) (P (some i)) = 1 - ζ ^ (path i).card := by
    let M := (bernoulliMass ζ : Finset (pathEdgePart path (some i)) → ℝ)
    have hon : eventMass M (fun x => x = Finset.univ) = ζ ^ (path i).card := by
      unfold eventMass
      rw [Finset.sum_eq_single Finset.univ]
      · simp [M, bernoulliMass_eq_pow, pathEdgePart]
      · intro x _ hx
        exact ite_eq_right hx
      · simp
    have hc := eventMass_compl M (fun x => x = Finset.univ)
    rw [hon, bernoulliMass_sum] at hc
    change eventMass M (fun x => x ≠ Finset.univ) = _
    linarith
  calc
    _ = eventMass (fun x : ∀ i : Option I, Finset (pathEdgePart path i) => ∏ i, bernoulliMass ζ (x i))
        (fun x => ∀ i, P i (x i)) := by
      unfold eventMass
      rw [← Equiv.sum_comp d]
      apply Finset.sum_congr rfl
      intro x _
      have hd : d x = assembleEdges e x := rfl
      rw [hd, bernoulliMass_assembleEdges]
      exact @ite_cond_congr ℝ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ (propext (hP x))
    _ = _ := by
      rw [productEvent_all, Fintype.prod_option]
      have hnone : eventMass (bernoulliMass ζ) (P none) = 1 := by
        simp only [P, eventMass, ite_true, bernoulliMass_sum]
      rw [hnone, one_mul]
      exact Finset.prod_congr rfl (fun i _ => hp i)

/-- With at most `D` edges per candidate path, the failure probability is
at most exp(-number_of_paths * ζ^D), as in Appendix U. -/
theorem bernoulli_connector_failure_le_exp (hdis : Pairwise fun i j => Disjoint (path i) (path j))
    (ζ : ℝ) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (D : ℕ) (hD : ∀ i, (path i).card ≤ D) :
    eventMass (bernoulliMass ζ) (fun ω => ∀ i, ¬ path i ⊆ ω) ≤
      Real.exp (-(Fintype.card I : ℝ) * ζ ^ D) := by
  rw [bernoulli_all_connectors_fail path hdis]
  calc
    _ ≤ ∏ _ : I, Real.exp (-(ζ ^ D)) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact sub_nonneg.mpr (pow_le_one₀ hζ₀ hζ₁)
      · intro i _
        have hle : ζ ^ D ≤ ζ ^ (path i).card := pow_le_pow_of_le_one hζ₀ hζ₁ (hD i)
        exact (sub_le_sub_left hle 1).trans (by
          simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(ζ ^ D)))
    _ = _ := by rw [← Real.exp_sum]; simp [nsmul_eq_mul, neg_mul]

/-- Tests whose outcome depends only on pairwise disjoint edge sets are
independent under the same Bernoulli field. Here each test is a predicate
on the restriction to its own edge set. -/
theorem bernoulli_eventMass_forall_restrictions
    (hdis : Pairwise fun i j => Disjoint (path i) (path j)) (ζ : ℝ)
    (P : ∀ i, Finset ↥(path i) → Prop) :
    eventMass (bernoulliMass ζ)
      (fun ω => ∀ i, P i (restrictEdges ⟨Subtype.val, Subtype.val_injective⟩ ω)) =
        ∏ i, eventMass (bernoulliMass ζ) (P i) := by
  let e := pathEdgePartition path hdis
  let d := edgeFieldsEquiv e
  let Q : (i : Option I) → Finset (pathEdgePart path i) → Prop
    | none, _ => True
    | some i, ω => P i ω
  have hr (x : ∀ i : Option I, Finset (pathEdgePart path i)) (i : I) :
      restrictEdges ⟨Subtype.val, Subtype.val_injective⟩ (assembleEdges e x) = x (some i) := by
    ext a
    exact (mem_restrictEdges _ _ _).trans (mem_assembleEdges e x (some i) a)
  have hevents (x : ∀ i : Option I, Finset (pathEdgePart path i)) :
      (∀ i, P i (restrictEdges ⟨Subtype.val, Subtype.val_injective⟩ (assembleEdges e x))) ↔
        ∀ i, Q i (x i) := by
    simp_rw [hr x]
    constructor
    · intro h i
      cases i with
      | none => trivial
      | some i => exact h i
    · intro h i
      exact h (some i)
  calc
    _ = eventMass (fun x : ∀ i : Option I, Finset (pathEdgePart path i) =>
        ∏ i, bernoulliMass ζ (x i)) (fun x => ∀ i, Q i (x i)) := by
      unfold eventMass
      rw [← Equiv.sum_comp d]
      apply Finset.sum_congr rfl
      intro x _
      have hd : d x = assembleEdges e x := rfl
      rw [hd, bernoulliMass_assembleEdges]
      exact @ite_cond_congr ℝ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _
        (propext (hevents x))
    _ = _ := by
      rw [productEvent_all, Fintype.prod_option]
      have hnone : eventMass (bernoulliMass ζ) (Q none) = 1 := by
        simp only [Q, eventMass, ite_true, bernoulliMass_sum]
      rw [hnone, one_mul]

/-- The Bernoulli marginal on the subtype of a finite edge support. -/
theorem bernoulli_eventMass_for_restriction (A : Finset E) (ζ : ℝ) (P : Finset ↥A → Prop) :
    eventMass (bernoulliMass ζ) (fun ω => P (restrictEdges ⟨Subtype.val, Subtype.val_injective⟩ ω)) =
      eventMass (bernoulliMass ζ) P := by
  let support : Unit → Finset E := fun _ => A
  have hunit : Pairwise fun i j => Disjoint (support i) (support j) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  have hsingle := bernoulli_eventMass_forall_restrictions support hunit ζ (fun _ => P)
  rw [Fintype.prod_unique] at hsingle
  refine (congrArg (eventMass (bernoulliMass ζ)) ?_).trans hsingle
  funext ω
  exact propext ⟨fun h _ => h, fun h => h ()⟩

/-- Independence for predicates on the whole configuration that depend only
on the indicated, pairwise disjoint supports. -/
theorem bernoulli_eventMass_forall_supported [DecidableEq E]
    (hdis : Pairwise fun i j => Disjoint (path i) (path j)) (ζ : ℝ)
    (P : I → Finset E → Prop)
    (hP : ∀ i ω, P i ω ↔ P i (ω ∩ path i)) :
    eventMass (bernoulliMass ζ) (fun ω => ∀ i, P i ω) =
      ∏ i, eventMass (bernoulliMass ζ) (P i) := by
  let emb (i : I) : ↥(path i) ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  let Q (i : I) (ω : Finset ↥(path i)) : Prop := P i (ω.map (emb i))
  have hr (i : I) (ω : Finset E) : (restrictEdges (emb i) ω).map (emb i) = ω ∩ path i := by
    ext e
    simp only [Finset.mem_map, mem_restrictEdges, Finset.mem_inter]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ha, a.property⟩
    · intro he
      exact ⟨⟨e, he.2⟩, he.1, rfl⟩
  have he (i : I) : P i = fun ω => Q i (restrictEdges (emb i) ω) := by
    funext ω
    dsimp only [Q]
    rw [hr]
    exact propext (hP i ω)
  calc
    _ = eventMass (bernoulliMass ζ) (fun ω => ∀ i, Q i (restrictEdges (emb i) ω)) := by
      apply congrArg (eventMass (bernoulliMass ζ))
      funext ω
      exact propext (forall_congr' (fun i => Iff.of_eq (congrFun (he i) ω)))
    _ = ∏ i, eventMass (bernoulliMass ζ) (Q i) :=
      bernoulli_eventMass_forall_restrictions path hdis ζ Q
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [he i]
      exact (bernoulli_eventMass_for_restriction (path i) ζ (Q i)).symm


end
end PaperA.FK
-/
-- P1 END PaperA.BernoulliConnectorPaths

-- P1 SOURCE PaperA.FKFreeBoxArmScale block
/-
module

public import PaperA.FKFreeBoxArmCover
public import PaperA.FKFreeBoxIncidentLaw
public import PaperA.FKSlabCoarseGlue

/-! From the surface-order disconnection estimate to Appendix I's
uniform free-box arm input and the original finite-slab tail. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical
open PaperA.Ising.FreeLatticeBox

/-- The finite-box consequence of positive free surface tension in four
dimensions. The exponent and aspect ratio may be chosen separately. -/
def FreeSurfaceOrder (p : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ α > 0, ∃ b > 0,
    ∀ L₀ : ℕ, ∃ L ≥ L₀,
      graphEvent (boxGraph ⌊C*(L : ℝ)⌋₊) (fun _ => p)
        (fun ω => ¬ FreeTransverseCrossing ⌊C*(L : ℝ)⌋₊ L ⌊α*(L : ℝ)⌋₊ ω) ≤
      Real.exp (-(b*(L : ℝ)^3))

theorem FreeSurfaceOrder.mono {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    (surface : FreeSurfaceOrder p) : FreeSurfaceOrder q := by
  obtain ⟨C,hC,α,hα,b,hb,estimate⟩ := surface
  refine ⟨C,hC,α,hα,b,hb,fun L₀ => ?_⟩
  obtain ⟨L,hL,h⟩ := estimate L₀
  refine ⟨L,hL,?_⟩
  let T := ⌊C*(L : ℝ)⌋₊
  let A := FreeTransverseCrossing T L ⌊α*(L : ℝ)⌋₊
  have pUnit := fun _ : BoxBond T => (⟨hp,hpq.trans hq⟩ : 0 ≤ p ∧ p ≤ 1)
  have qUnit := fun _ : BoxBond T => (⟨hp.trans hpq,hq⟩ : 0 ≤ q ∧ q ≤ 1)
  have monotone := fk_monotone (boxGraph T) pUnit qUnit (fun _ => hpq) A
    (fun _ _ sub => FreeTransverseCrossing.mono sub)
  have comp : graphEvent (boxGraph T) (fun _ => q) (fun ω => ¬ A ω) ≤
      graphEvent (boxGraph T) (fun _ => p) (fun ω => ¬ A ω) := by
    rw [graphEvent_compl _ qUnit, graphEvent_compl _ pUnit]
    exact sub_le_sub_left monotone 1
  exact comp.trans h

/-- Severo's free incident-edge convention gives the same surface-order
input, with all crossings read as paths internal to the rectangle. -/
theorem freeSurfaceOrder_of_incident {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (surface : ∃ C : ℝ, 1 ≤ C ∧ ∃ α > 0, ∃ b > 0,
      ∀ L₀ : ℕ, ∃ L ≥ L₀,
        let T := ⌊C*(L : ℝ)⌋₊
        graphEvent (boxGraph (T+1)) (boxIncidentParameter T p)
          (fun ω => ¬ FreeTransverseCrossing T L ⌊α*(L : ℝ)⌋₊ ((boxInner T).restrict ω)) ≤
          Real.exp (-(b*(L : ℝ)^3))) :
    FreeSurfaceOrder p := by
  obtain ⟨C,hC,α,hα,b,hb,estimate⟩ := surface
  refine ⟨C,hC,α,hα,b,hb,fun L₀ => ?_⟩
  obtain ⟨L,hL,h⟩ := estimate L₀
  let T := ⌊C*(L : ℝ)⌋₊
  have marginal := graphEvent_freeIncident_eq_box hp T
    (fun η => ¬ FreeTransverseCrossing T L ⌊α*(L : ℝ)⌋₊ η)
  exact ⟨L,hL,marginal.symm.trans_le h⟩

set_option maxHeartbeats 1500000 in
/-- The same arm constant works for every inner radius at each suitable
scale. The outer cube radii remain unbounded after doubling. -/
theorem exists_uniform_free_arm_of_surfaceOrder {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (surface : FreeSurfaceOrder p) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ t₀ : ℕ, ∃ t ≥ t₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ a*(t : ℝ) →
        1 - Real.exp (-(a*(m : ℝ)^3)) ≤ graphEvent (boxGraph t) (fun _ => p)
          (FreeArm t m ⌊a * (t : ℝ)⌋₊) := by
  obtain ⟨C,hC,α,hα,b,hb,estimate⟩ := surface
  have Cpos : 0 < C := by linarith
  let rate := b/C^3
  have ratePos : 0 < rate := by dsimp [rate]; positivity
  let a := min (1/2 : ℝ) (min (α/(2*C)) (rate/27))
  have ha : 0 < a := by dsimp [a]; positivity
  have half : a ≤ 1/2 := min_le_left _ _
  have depth : a ≤ α/(2*C) := (min_le_right _ _).trans (min_le_left _ _)
  have decay : a ≤ rate/27 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a,ha,by linarith,?_⟩
  intro t₀
  obtain ⟨L,hL,bound⟩ := estimate t₀
  let T := ⌊C*(L : ℝ)⌋₊
  have lowerT : L ≤ T := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    exact le_mul_of_one_le_left (Nat.cast_nonneg L) hC
  have upperT : (T : ℝ) ≤ C*(L : ℝ) := Nat.floor_le (by positivity)
  have rateBound : rate*(T : ℝ)^3 ≤ b*(L : ℝ)^3 := calc
    _ ≤ rate*(C*(L : ℝ))^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg T) upperT _) ratePos.le
    _ = _ := by dsimp [rate]; rw [mul_pow]; field_simp
  have surfaceT : graphEvent (boxGraph T) (fun _ => p)
        (fun ω => ¬ FreeTransverseCrossing T L ⌊α*(L : ℝ)⌋₊ ω) ≤
      Real.exp (-(rate*(T : ℝ)^3)) :=
    bound.trans (Real.exp_le_exp.mpr (neg_le_neg rateBound))
  refine ⟨2*T,by omega,?_⟩
  intro m hm hmA
  let d := ⌊a*((2*T : ℕ) : ℝ)⌋₊
  have mD : m ≤ d := (Nat.le_floor_iff (by positivity)).mpr hmA
  have mT : m ≤ T := by
    have boundR : (m : ℝ) ≤ (T : ℝ) := calc
      (m : ℝ) ≤ a*((2*T : ℕ) : ℝ) := hmA
      _ ≤ (1/2 : ℝ)*((2*T : ℕ) : ℝ) := mul_le_mul_of_nonneg_right half (by positivity)
      _ = T := by push_cast; ring
    exact_mod_cast boundR
  have dD : d ≤ ⌊α*(L : ℝ)⌋₊ := by
    apply Nat.floor_mono
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hα' := (le_div_iff₀ (by positivity : 0 < 2*C)).mp depth
    calc
      a*(2*(T : ℝ)) ≤ a*(2*(C*(L : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upperT (by norm_num)) ha.le
      _ = (a*(2*C))*(L : ℝ) := by ring
      _ ≤ α*(L : ℝ) := mul_le_mul_of_nonneg_right hα' (Nat.cast_nonneg L)
  have hFail := freeArm_failure_le_of_transverse_disconnection hp ratePos.le hm mT mD dD surfaceT
  rw [graphEvent_compl _ (fun _ => hp)] at hFail
  have scale := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right decay (by positivity : 0 ≤ (m : ℝ)^3)))
  linarith only [hFail,scale]

end
end PaperA.FK.LocalArmDensity

namespace PaperA.FK.SlabEnlargement

open PaperA.FK.LocalArmDensity

/-- The original tail with a free surface-order bound at a strictly lower
parameter. The thickness and the two tail constants are independent of `L`. -/
theorem exists_admissibleTriple_of_free_surfaceOrder {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hq : q < 1) (surface : FreeSurfaceOrder p) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ := by
  obtain ⟨a,ha,ha₁,free⟩ := exists_uniform_free_arm_of_surfaceOrder ⟨hp.le,(hpq.trans hq).le⟩ surface
  exact exists_admissibleTriple_of_uniform_free_arm ha ha₁ hp hpq hq free

end PaperA.FK.SlabEnlargement

end
-/
-- P1 END PaperA.FKFreeBoxArmScale

-- P1 SOURCE PaperA.FKHalfBoxWettingClosure block
/-
module

public import PaperA.IsingWettingRectBoundary

/-! The finite-layer pressure comparison for the actual half-space
limits, and the resulting strict-hot killed-form bound. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Ising PaperA.FK PaperA.Cubical PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox

variable {top : Axis → ℕ}

private def atPlusRoot (s : Bits (RectVertex top)) : Bits (Unit ⊕ RectVertex top) :=
  Sum.elim (fun _ => 0) s

private theorem rectRootWeight_eq_siteField (full : Bool) (β h : ℝ) (s : Bits (RectVertex top)) :
    isingWeight (rectRootGraph top) (rectIncidentCouplings full β h) (atPlusRoot s) =
      fieldIsingWeight (rectGraph top) (fun _ => β) (rectIncidentField full β h) 1 s := by
  unfold fieldIsingWeight isingWeight
  rw [Fintype.sum_sum_type,one_mul,← Real.exp_add]
  congr 1
  congr 1
  unfold fieldSpinScore rectIncidentField
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  cases ha : a.lower <;> simp [rectRootGraph,atPlusRoot,ha]

theorem rectRootSpin_eq_siteField (full : Bool) (u : RectVertex top) (β h : ℝ) :
    rectRootSpin full u β h =
      fieldIsingMagnetization (rectGraph top) (fun _ => β) (rectIncidentField full β h) u 1 := by
  letI : DecidableEq (Unit ⊕ RectVertex top) := Classical.decEq _
  letI : DecidableEq (RectVertex top) := Classical.decEq _
  let read (s : Bits (Unit ⊕ RectVertex top)) : Bits (RectVertex top) := fun v => s (.inr v)
  have read_eq {s : Bits (Unit ⊕ RectVertex top)} (hs : s (.inl ()) = 0) : atPlusRoot (read s) = s := by
    funext v
    rcases v with v | v
    · cases v
      exact hs.symm
    · rfl
  have restrict_sum (f : Bits (Unit ⊕ RectVertex top) → ℝ) :
      (∑ s, if s (.inl ()) = 0 then f s else 0) = ∑ t, f (atPlusRoot t) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun s _ => read s)
    · intro s hs
      exact Finset.mem_univ _
    · intro s hs t ht eq
      rw [← read_eq (Finset.mem_filter.mp hs).2,← read_eq (Finset.mem_filter.mp ht).2,eq]
    · intro t _
      exact ⟨atPlusRoot t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
    · intro s hs
      rw [read_eq (Finset.mem_filter.mp hs).2]
  rw [rectRootSpin,isingCorrelation_eq_fixedSpinMagnetization]
  unfold isingFixedSpinMagnetization fieldIsingMagnetization fieldIsingPartition
  rw [restrict_sum,restrict_sum]
  simp_rw [rectRootWeight_eq_siteField]
  rfl

theorem rectRootSpin_eq_layeredField (full : Bool) (w m : ℕ)
    (v : LayeredInteriorVertex (WettingBaseVertex w) m) (β h : ℝ) :
    rectRootSpin full (wettingRectSite w m v) β h =
      fieldIsingMagnetization (layeredInteriorGraph (wettingBaseGraph w) m) (fun _ => β)
        (layeredSiteField (wettingSideVertex w) m β h (if full then 1 else 0)) v 1 := by
  rw [rectRootSpin_eq_siteField]
  let R := wettingRectRelabel w m
  let b := layeredSiteField (wettingSideVertex w) m β h (if full then 1 else 0)
  let c := rectIncidentField full (top := wettingRectWidth w m) β h
  change fieldIsingMagnetization _ _ c (R.vertex v) 1 = fieldIsingMagnetization _ _ b v 1
  rw [← fieldIsingBondMarginal_first_mean (rectGraph (wettingRectWidth w m)) (fun _ => β)
    c 1 (R.vertex v) (R.vertex v),
    fieldIsingBondMarginal_relabel R (fun _ => β) (fun _ => β) b c (fun _ => rfl)
      (wettingRect_field full w m β h) 1 v v,fieldIsingBondMarginal_first_mean]

private theorem rectangular_exhaustion_size (top : Axis → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ j, top j+3 ≤ n+1 := by
  let K := (∑ j, top j)+3
  filter_upwards [eventually_ge_atTop K] with n hn j
  have le : top j ≤ ∑ j, top j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
  dsimp [K] at hn
  omega

private theorem graphEvent_fintype_congr {V E : Type*} (G : Graph V E) (p : E → ℝ)
    (B : Finset E → Prop) (f g : Fintype E) :
    @graphEvent V E f G p B = @graphEvent V E g G p B := by
  cases Subsingleton.elim f g
  rfl

set_option maxHeartbeats 1400000 in
theorem rectRootSpin_false_le_halfBoxLimit (u : RectVertex top) (hu : (u (Fin.last 3)).val = 0)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    rectRootSpin false u β h ≤ halfBoxContactSpinLimit false β h := by
  apply ge_of_tendsto (tendsto_halfBoxContactSpin false hβ hh)
  filter_upwards [rectangular_exhaustion_size top] with n hn
  have compare := rectIncidentMixed_contactOpen_le_halfBox u hu hn (Nat.succ_pos n) hβ hh
  have contact :
      graphEvent (halfBoxMixedGraph (n+1)) (halfBoxParameter (n+1) (isingBondIntens β) (isingBondIntens (β*h)))
          (fun ω => halfBoxContact (Nat.succ_pos n) ∈ ω) =
        halfBoxContactOpenProbability false n (isingBondIntens β) (isingBondIntens (β*h)) := by
    unfold halfBoxContactOpenProbability
    simp only [Bool.false_eq_true,ite_false]
    apply graphEvent_fintype_congr
  rw [rectIncidentMixed_contactOpen_eq_rootSpin u hu hβ.le hh.le,contact,
    halfBoxContactOpenProbability_eq_spin false n hβ.le hh.le] at compare
  have cancel := (mul_le_mul_iff_of_pos_left (isingBondIntens_mem (mul_pos hβ hh)).1).mp compare
  linarith

set_option maxHeartbeats 1400000 in
theorem halfBoxLimit_le_rectRootSpin_true (u : RectVertex top) (hu : (u (Fin.last 3)).val = 0)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    halfBoxContactSpinLimit true β h ≤ rectRootSpin true u β h := by
  apply le_of_tendsto (tendsto_halfBoxContactSpin true hβ hh)
  filter_upwards [rectangular_exhaustion_size top] with n hn
  have compare := halfBoxWired_contactOpen_le_rectIncident u hu hn (Nat.succ_pos n) hβ hh
  have contact :
      graphEvent (halfBoxWiredGraph (n+1)) (halfBoxParameter (n+1) (isingBondIntens β) (isingBondIntens (β*h)))
          (fun ω => halfBoxContact (Nat.succ_pos n) ∈ ω) =
        halfBoxContactOpenProbability true n (isingBondIntens β) (isingBondIntens (β*h)) := by
    unfold halfBoxContactOpenProbability
    simp only [ite_true]
    apply graphEvent_fintype_congr
  rw [rectIncidentWired_contactOpen_eq_rootSpin u hu hβ.le hh.le,contact,
    halfBoxContactOpenProbability_eq_spin true n hβ.le hh.le] at compare
  have cancel := (mul_le_mul_iff_of_pos_left (isingBondIntens_mem (mul_pos hβ hh)).1).mp compare
  linarith

/-- Domain comparison for the actual infinite-volume wired and mixed
exhaustions of the four-dimensional lattice half-space. -/
theorem halfBoxWettingDomainComparison {β : ℝ} (hβ : 0 < β) : HalfBoxWettingDomainComparison β := by
  intro w m h hh x
  have hpos : 0 < h := zero_lt_one.trans hh
  let v : LayeredInteriorVertex (WettingBaseVertex w) (m+1) := (0,x)
  let u := wettingRectSite w (m+1) v
  have hu : (u (Fin.last 3)).val = 0 := wettingRectSite_last w (m+1) v
  constructor
  · have bound := halfBoxLimit_le_rectRootSpin_true u hu hβ hpos
    rw [rectRootSpin_eq_layeredField true w (m+1) v β h] at bound
    rw [layeredBottomMagnetization_eq_siteField,spinSign_zero]
    exact bound
  · have bound := rectRootSpin_false_le_halfBoxLimit u hu hβ hpos
    rw [rectRootSpin_eq_layeredField false w (m+1) v β h] at bound
    exact bound

theorem halfBoxContactSpinLimit_eq {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h :=
  halfBoxContactSpinLimit_eq_of_wetting_siteComparison hβ
    ((halfBoxWettingDomainComparison hβ).siteComparison hβ.le) hh

theorem freeSurfaceThreshold_le_wired : freeSurfaceThreshold ≤ wiredInfiniteCriticalProbability :=
  freeSurfaceThreshold_le_wired_of_wetting_domainComparison fun _ => halfBoxWettingDomainComparison

end
end PaperA.FK.LocalArmDensity
-/
-- P1 END PaperA.FKHalfBoxWettingClosure

-- P1 SOURCE PaperA.FKHalfBoxWettingPressure block
/-
module

public import PaperA.FKHalfBoxAnalyticLimit
public import PaperA.IsingLayeredWettingFields
public import PaperA.IsingSurfaceWettingPressure

/-! The three-dimensional base of the four-dimensional half-space. The
boundary cost per unit area is exactly twelve divided by the side length. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical Topology BigOperators
open Filter Set PaperA.Ising PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding

abbrev WettingBaseVertex (w : ℕ) := Fin 3 → Fin (w+1)

abbrev WettingBaseBond (w : ℕ) :=
  {e : Fin 3 × WettingBaseVertex w // (e.2 e.1).val < w}

/-- Assign independent labels to the six oriented boundary faces, including
their separate incidences at edges and corners. -/
abbrev WettingSideBond (w : ℕ) := (Fin 3 × Bool) × (Fin 2 → Fin (w+1))

def wettingBaseGraph (w : ℕ) : Graph (WettingBaseVertex w) (WettingBaseBond w) where
  src e := e.val.2
  dst e := Function.update e.val.2 e.val.1 ⟨(e.val.2 e.val.1).val+1,by
    exact Nat.succ_lt_succ e.property⟩

def wettingSideVertex (w : ℕ) (e : WettingSideBond w) : WettingBaseVertex w :=
  Fin.insertNth e.1.1 (if e.1.2 then Fin.last w else 0) e.2

private theorem wettingBaseVertex_card (w : ℕ) : Fintype.card (WettingBaseVertex w) = (w+1)^3 := by
  simp [WettingBaseVertex]

private theorem wettingSideBond_card (w : ℕ) : Fintype.card (WettingSideBond w) = 6 * (w+1)^2 := by
  simp [WettingSideBond]

private theorem wettingSideAreaRatio (w : ℕ) :
    2 * (Fintype.card (WettingSideBond w) : ℝ) / Fintype.card (WettingBaseVertex w) =
      12/((w : ℝ)+1) := by
  rw [wettingBaseVertex_card,wettingSideBond_card]
  push_cast
  field_simp
  ring

private theorem halfBoxContactSpinLimit_gap_nonneg {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    0 ≤ halfBoxContactSpinLimit true β h - halfBoxContactSpinLimit false β h := by
  apply ge_of_tendsto' ((tendsto_halfBoxContactSpin true hβ hh).sub
    (tendsto_halfBoxContactSpin false hβ hh))
  intro n
  have hp := isingBondIntens_mem hβ
  have ht := isingBondIntens_mem (mul_pos hβ hh)
  have nonneg := (halfBoxOccupationGap_bounds n ⟨hp.1.le,hp.2.le⟩ ⟨ht.1.le,ht.2.le⟩).1
  rw [halfBoxOccupationGap_eq_contactSpin n hβ.le hh.le] at nonneg
  exact nonneg_of_mul_nonneg_right nonneg (div_pos ht.1 (by norm_num))

private def halfBoxWettingPressure (w m : ℕ) (β h : ℝ) : ℝ :=
  layeredLogRatio (wettingBaseGraph w) (wettingSideVertex w) m β h /
    (β * Fintype.card (WettingBaseVertex w))

/-- The finite comparison to establish on the layered boxes: the difference
between their positive and negative outer boundary magnetizations bounds
the actual wired versus free-side half-space difference at every base site. -/
def HalfBoxWettingSiteComparison (β : ℝ) : Prop :=
  ∀ (w m : ℕ) (h : ℝ), 1 < h → ∀ x : WettingBaseVertex w,
    halfBoxContactSpinLimit true β h - halfBoxContactSpinLimit false β h ≤
      layeredBottomMagnetization (wettingBaseGraph w) (wettingSideVertex w) (m+1) β h 0 x -
        layeredBottomMagnetization (wettingBaseGraph w) (wettingSideVertex w) (m+1) β h 1 x

/-- Only fields strictly above one are needed for the pressure argument.
Analyticity then propagates agreement to every positive field. -/
theorem halfBoxContactSpinLimit_eq_of_wetting_siteComparison {β : ℝ} (hβ : 0 < β)
    (comparison : HalfBoxWettingSiteComparison β) :
    EqOn (halfBoxContactSpinLimit true β) (halfBoxContactSpinLimit false β) (Ioi 0) := by
  let gap (h : ℝ) := halfBoxContactSpinLimit true β h - halfBoxContactSpinLimit false β h
  let area (w : ℕ) : ℝ := Fintype.card (WettingBaseVertex w)
  have area_pos (w : ℕ) : 0 < area w := by
    dsimp [area]
    rw [wettingBaseVertex_card]
    positivity
  have denom (w : ℕ) : 0 < β*area w := mul_pos hβ (area_pos w)
  have side_limit : Tendsto (fun w : ℕ => 12/((w : ℝ)+1)) atTop (𝓝 0) := by
    have grow : Tendsto (fun w : ℕ => ((w+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [Nat.cast_add,Nat.cast_one,Function.comp_apply] using
      (tendsto_const_nhds (x := (12:ℝ))).div_atTop grow
  have analytic_gap : ContinuousOn gap (Ioi 1) :=
    ((halfBoxContactSpinLimit_analytic true hβ).continuousOn.sub
      (halfBoxContactSpinLimit_analytic false hβ).continuousOn).mono
        (fun _ hx => (by norm_num : (0:ℝ) < 1).trans hx)
  have mon (w m : ℕ) : MonotoneOn (halfBoxWettingPressure w m β) (Ici 1) := by
    intro a ha b hb hab
    unfold halfBoxWettingPressure
    exact div_le_div_of_nonneg_right (layeredLogRatio_monotoneOn (wettingBaseGraph w)
      (wettingSideVertex w) m hβ.le (zero_le_one.trans (show 1 ≤ a from ha))
      (zero_le_one.trans (show 1 ≤ b from hb)) hab) (denom w).le
  have baseline (w m : ℕ) : 0 ≤ halfBoxWettingPressure w m β 1 :=
    div_nonneg (layeredLogRatio_nonneg (wettingBaseGraph w) (wettingSideVertex w) m hβ.le zero_le_one) (denom w).le
  have pin (w m : ℕ) (h : ℝ) (hh : 1 ≤ h) :
      halfBoxWettingPressure w (m+1) β h ≤ halfBoxWettingPressure w m β 1 + 12/((w : ℝ)+1) := by
    have step := div_le_div_of_nonneg_right (layeredLogRatio_le_remove_bottom (wettingBaseGraph w)
      (wettingSideVertex w) m hβ (by linarith : 0 ≤ h)) (denom w).le
    have correction : 2 * β * (Fintype.card (WettingSideBond w) : ℝ) / (β * area w) =
        12 / ((w : ℝ)+1) := by
      rw [← wettingSideAreaRatio w]
      change _ = _ / area w
      field_simp [(area_pos w).ne',hβ.ne']
    rw [add_div, correction] at step
    exact step
  have slope (w m : ℕ) (h : ℝ) (hh : 1 < h) :
      ∃ d, gap h ≤ d ∧ HasDerivAt (halfBoxWettingPressure w (m+1) β) d h := by
    let response (x : WettingBaseVertex w) :=
      layeredBottomMagnetization (wettingBaseGraph w) (wettingSideVertex w) (m+1) β h 0 x -
        layeredBottomMagnetization (wettingBaseGraph w) (wettingSideVertex w) (m+1) β h 1 x
    refine ⟨(β * ∑ x, response x)/(β * area w),?_,
      (hasDerivAt_layeredLogRatio (wettingBaseGraph w) (wettingSideVertex w) (m+1) β h).div_const _⟩
    rw [le_div_iff₀ (denom w)]
    have each := Finset.sum_le_sum (s := Finset.univ) fun x _ => comparison w m h hh x
    have average : gap h * area w ≤ ∑ x, response x := by
      simpa only [gap, response, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, area, mul_comm] using each
    calc
      gap h * (β * area w) = β * (gap h * area w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left average hβ.le
  have agree (h : ℝ) (hh : 1 < h) : halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h := by
    apply sub_eq_zero.mp
    exact surfaceGap_eq_zero_of_pressure_step gap (fun w m => halfBoxWettingPressure w m β) _
      side_limit analytic_gap
      (fun _ hh => halfBoxContactSpinLimit_gap_nonneg hβ ((by norm_num : (0:ℝ) < 1).trans hh))
      baseline mon pin slope hh
  have local_eq : halfBoxContactSpinLimit true β =ᶠ[𝓝 (2:ℝ)] halfBoxContactSpinLimit false β :=
    Filter.eventually_of_mem (Ioi_mem_nhds (show (1:ℝ) < 2 by norm_num)) (fun h hh => agree h hh)
  exact (halfBoxContactSpinLimit_analytic true hβ).eqOn_of_preconnected_of_eventuallyEq
    (halfBoxContactSpinLimit_analytic false hβ) (convex_Ioi (0:ℝ)).isPreconnected
    (show (2:ℝ) ∈ Ioi 0 by norm_num) local_eq

theorem freeSurfaceThreshold_le_wired_of_wetting_siteComparison
    (comparison : ∀ β > 0, HalfBoxWettingSiteComparison β) :
    freeSurfaceThreshold ≤ wiredInfiniteCriticalProbability := by
  apply freeSurfaceThreshold_le_wired_of_high_field
  intro β hβ h hh
  exact halfBoxContactSpinLimit_eq_of_wetting_siteComparison hβ (comparison β hβ)
    ((by norm_num : (0:ℝ) < 1).trans_le hh)

/-- The two domain comparisons for the actual half-space exhaustion.
The lower bound uses a cylinder with a free top and free lateral boundary. -/
def HalfBoxWettingDomainComparison (β : ℝ) : Prop :=
  ∀ (w m : ℕ) (h : ℝ), 1 < h → ∀ x : WettingBaseVertex w,
    halfBoxContactSpinLimit true β h ≤
      layeredBottomMagnetization (wettingBaseGraph w) (wettingSideVertex w) (m+1) β h 0 x ∧
    fieldIsingMagnetization (layeredInteriorGraph (wettingBaseGraph w) (m+1)) (fun _ => β)
      (layeredSiteField (wettingSideVertex w) (m+1) β h 0) (0,x) 1 ≤ halfBoxContactSpinLimit false β h

theorem HalfBoxWettingDomainComparison.siteComparison {β : ℝ} (hβ : 0 ≤ β)
    (domains : HalfBoxWettingDomainComparison β) : HalfBoxWettingSiteComparison β := by
  intro w m h hh x
  obtain ⟨wired,free⟩ := domains w m h hh x
  exact sub_le_sub wired ((layeredBottomMagnetization_bounds_free (wettingBaseGraph w)
    (wettingSideVertex w) (m+1) hβ h x).1.trans free)

theorem freeSurfaceThreshold_le_wired_of_wetting_domainComparison
    (domains : ∀ β > 0, HalfBoxWettingDomainComparison β) :
    freeSurfaceThreshold ≤ wiredInfiniteCriticalProbability :=
  freeSurfaceThreshold_le_wired_of_wetting_siteComparison fun β hβ =>
    (domains β hβ).siteComparison hβ.le

end
end PaperA.FK.LocalArmDensity
-/
-- P1 END PaperA.FKHalfBoxWettingPressure

-- P1 SOURCE PaperA.FKInducedHaloPair block
/-
module

public import PaperA.FKHaloQuotient
public import PaperA.FKPairedHaloConditioning

/-! Conditional independence of the retained sprinkling and ordinary FK
with the actual exterior-induced partition, for any local test. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

private theorem eventMass_graph_bernoulli {V E F : Type*} [Fintype E] [Fintype F]
    (G : Graph V E) (p : E → ℝ) (σ : ℝ) (A : Finset E → Finset F → Prop) :
    eventMass (fun x : Finset E × Finset F => graphLaw G p x.1 * bernoulliMass σ x.2)
      (fun x => A x.1 x.2) = ∑ γ, graphEvent G p (fun ω => A ω γ) * bernoulliMass σ γ := by
  simp only [eventMass, graphEvent, Fintype.sum_prod_type, Finset.sum_mul, ite_mul, zero_mul]
  exact Finset.sum_comm

private theorem eventMass_graph_bernoulli_one {V E F : Type*} [Fintype E] [Fintype F]
    (G : Graph V E) (p : E → ℝ) (hp : admissible p) (σ : ℝ) :
    eventMass (fun x : Finset E × Finset F => graphLaw G p x.1 * bernoulliMass σ x.2)
      (fun _ => True) = 1 := by
  simp only [eventMass, Fintype.sum_prod_type, ite_true, ← Finset.mul_sum, bernoulliMass_sum, mul_one, graphLaw_sum _ hp]

variable {V E W F : Type*} [Fintype E] [Fintype F]
variable {G : Graph V E} {H : Graph W F}

set_option maxHeartbeats 650000 in
/-- The conditional mass factorization on the edges of the halo itself.
All exterior effects on the FK sample are inside the induced partition. -/
theorem paired_inducedHalo_exterior_factor (i : G.Embedding H) {p : F → ℝ}
    (hp : ∀ f, 0 < p f ∧ p f < 1) (σ : ℝ) (fixed : Finset F)
    (C : Finset {f // f ∉ Set.range i.edge} → Prop)
    (A : Finset {f // f ∈ Set.range i.edge} → Finset {f // f ∈ Set.range i.edge} → Prop) :
    let inside := (· ∈ Set.range i.edge)
    eventMass (fun x : Finset F × Finset F => graphLaw H p x.1 * bernoulliMass σ x.2)
      (fun x => i.agreesOutside fixed x.1 ∧ C (restrictTo (fun f => ¬inside f) x.2) ∧
        A (restrictTo inside x.1) (restrictTo inside x.2)) =
      (graphEvent H p (i.agreesOutside fixed) * eventMass (bernoulliMass σ) C) *
        eventMass (fun x : Finset {f // inside f} × Finset {f // inside f} =>
          graphLaw (inducedHaloGraph H inside fixed) (p ∘ Subtype.val) x.1 * bernoulliMass σ x.2)
            (fun x => A x.1 x.2) := by
  let inside := (· ∈ Set.range i.edge)
  let q := i.exteriorParameter p fixed
  let J := inducedHaloGraph H inside fixed
  let m := graphEvent H p (i.agreesOutside fixed) * eventMass (bernoulliMass σ) C
  dsimp only
  calc
    _ = m * eventMass (fun x : Finset F × Finset {f // inside f} => graphLaw H q x.1 * bernoulliMass σ x.2)
        (fun x => A (restrictTo inside x.1) x.2) :=
      paired_halo_exterior_factor i hp σ fixed C (fun ω γ => A (restrictTo inside ω) γ)
    _ = _ := by
      apply congrArg (m * ·)
      rw [eventMass_graph_bernoulli H q σ (fun ω γ => A (restrictTo inside ω) γ),
        eventMass_graph_bernoulli J (p ∘ Subtype.val) σ A]
      apply Finset.sum_congr rfl
      intro γ _
      exact congrArg (· * bernoulliMass σ γ) (graphEvent_pinned_eq_on_induced_halo i p fixed (fun ω => A ω γ))

/-- A bound for the actual induced local law gives the exterior-fibre
mass inequality used when successively exposing separated fine halos. -/
theorem paired_inducedHalo_exterior_le (i : G.Embedding H) {p : F → ℝ}
    (hp : ∀ f, 0 < p f ∧ p f < 1) (σ : ℝ) (hσ : 0 ≤ σ ∧ σ ≤ 1) (fixed : Finset F)
    (C : Finset {f // f ∉ Set.range i.edge} → Prop)
    (A : Finset {f // f ∈ Set.range i.edge} → Finset {f // f ∈ Set.range i.edge} → Prop) (a : ℝ)
    (hLocal : let inside := (· ∈ Set.range i.edge)
      eventMass (fun x : Finset {f // inside f} × Finset {f // inside f} =>
        graphLaw (inducedHaloGraph H inside fixed) (p ∘ Subtype.val) x.1 * bernoulliMass σ x.2)
        (fun x => A x.1 x.2) ≤ a) :
    let μ (x : Finset F × Finset F) := graphLaw H p x.1 * bernoulliMass σ x.2
    let inside := (· ∈ Set.range i.edge)
    let exterior (x : Finset F × Finset F) := i.agreesOutside fixed x.1 ∧ C (restrictTo (fun f => ¬inside f) x.2)
    eventMass μ (fun x => i.agreesOutside fixed x.1 ∧ C (restrictTo (fun f => ¬inside f) x.2) ∧
      A (restrictTo inside x.1) (restrictTo inside x.2)) ≤ a * eventMass μ exterior := by
  let inside := (· ∈ Set.range i.edge)
  let μ (x : Finset F × Finset F) := graphLaw H p x.1 * bernoulliMass σ x.2
  let m := graphEvent H p (i.agreesOutside fixed) * eventMass (bernoulliMass σ) C
  let exterior (x : Finset F × Finset F) := i.agreesOutside fixed x.1 ∧ C (restrictTo (fun f => ¬inside f) x.2)
  have hp' : admissible (p ∘ (Subtype.val : {f // inside f} → F)) :=
    fun f => ⟨(hp f.val).1.le, (hp f.val).2.le⟩
  have houter := paired_inducedHalo_exterior_factor i hp σ fixed C (fun _ _ => True)
  have hout : eventMass μ exterior = m := by
    dsimp only at houter
    rw [eventMass_graph_bernoulli_one (F := {f // f ∈ Set.range i.edge})
      (inducedHaloGraph H inside fixed) (p ∘ Subtype.val) hp' σ, mul_one] at houter
    simpa only [and_true] using houter
  have hn : 0 ≤ m := by
    rw [← hout]
    exact Finset.sum_nonneg (fun x _ => by
      split
      · exact mul_nonneg (graphLaw_nonneg _ (fun f => ⟨(hp f).1.le, (hp f).2.le⟩) _)
          (bernoulliMass_nonneg hσ.1 hσ.2 _)
      · exact le_rfl)
  dsimp only
  rw [paired_inducedHalo_exterior_factor i hp σ fixed C A, show _ = m from hout, mul_comm a m]
  exact mul_le_mul_of_nonneg_left hLocal hn

end
end PaperA.FK
-/
-- P1 END PaperA.FKInducedHaloPair

-- P1 SOURCE PaperA.FKRectHalfBoxContact block
/-
module

public import PaperA.FKRectIncident
public import PaperA.FKHalfSpaceSpinLimit

/-! A padded rectangle can be centered at any bottom contact of the
canonical half-box. The padding contains the whole one-edge neighborhood
of every interior vertex. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising PaperA.FK.LocalArmDensity

/-- The only leaves on the plane of the surface field. -/
def rectBottomLeaf {top : Axis → ℕ} (a : RectIncidentLeaf top) : Prop :=
  a.axis = Fin.last 3 ∧ a.lower = true

def rectIncidentBase {top : Axis → ℕ} : RectVertex top ⊕ RectIncidentLeaf top → Prop :=
  Sum.elim (fun _ => False) rectBottomLeaf

def rectIncidentMixed (top : Axis → ℕ) :=
  (rectIncidentGraph top).collapseBoundary rectIncidentBase

def rectIncidentBoundary {top : Axis → ℕ} : BoundaryVertex (rectIncidentBase (top := top)) → Prop
  | .inl _ => True
  | .inr ⟨.inl _,_⟩ => False
  | .inr ⟨.inr _,_⟩ => True

def rectIncidentWired (top : Axis → ℕ) :=
  (rectIncidentMixed top).collapseBoundary rectIncidentBoundary

/-- A free side or top bond has coupling zero, while a bottom contact has
the same coupling in both boundary laws. -/
def rectIncidentCouplings (full : Bool) {top : Axis → ℕ} (β h : ℝ) :
    RectBond top ⊕ RectIncidentLeaf top → ℝ
  | .inl _ => β
  | .inr a => if rectBottomLeaf a then β*h else if full then β else 0

def rectBottomContact {top : Axis → ℕ} (u : RectVertex top) (hu : (u (Fin.last 3)).val = 0) :
    RectBond top ⊕ RectIncidentLeaf top :=
  .inr ⟨Fin.last 3,true,u,by simpa only [ite_true] using hu⟩

section Geometry
variable {top : Axis → ℕ} {u : RectVertex top} {k : ℕ}

def rectHalfBoxOffset (u : RectVertex top) (k : ℕ) (j : Axis) : ℕ :=
  if j = Fin.last 3 then 0 else k - ((u j).val + 1)

theorem rectHalfBox_fits (u : RectVertex top) {k : ℕ}
    (size : ∀ j, top j + 3 ≤ k) (j : Axis) :
    rectHalfBoxOffset u k j + paddedRect top j ≤ halfBoxWidth k j := by
  have fit := size j
  have valid := (u j).isLt
  by_cases hn : j = Fin.last 3
  · subst j
    simp only [rectHalfBoxOffset,paddedRect,halfBoxWidth,ite_true,Nat.zero_add]
    omega
  · simp only [rectHalfBoxOffset,paddedRect,halfBoxWidth,hn,ite_false]
    omega

/-- The padded rectangle in ambient half-box coordinates. -/
def rectPaddedIntoHalfBox (u : RectVertex top) {k : ℕ} (size : ∀ j, top j + 3 ≤ k) :
    (rectGraph (paddedRect top)).Embedding (halfBoxGraph k) :=
  rectEmbedding (rectHalfBoxOffset u k) (rectHalfBox_fits u size)

def rectIncidentIntoHalfBox (u : RectVertex top) {k : ℕ} (size : ∀ j, top j + 3 ≤ k) :
    (rectIncidentGraph top).Embedding (halfBoxGraph k) where
  vertex := (rectIncidentIntoNext top).vertex.trans (rectPaddedIntoHalfBox u size).vertex
  edge := (rectIncidentIntoNext top).edge.trans (rectPaddedIntoHalfBox u size).edge
  src_eq e := ((rectPaddedIntoHalfBox u size).src_eq _).trans
    (congrArg (rectPaddedIntoHalfBox u size).vertex ((rectIncidentIntoNext top).src_eq e))
  dst_eq e := ((rectPaddedIntoHalfBox u size).dst_eq _).trans
    (congrArg (rectPaddedIntoHalfBox u size).vertex ((rectIncidentIntoNext top).dst_eq e))

@[simp] theorem rectPaddedIntoHalfBox_val (u : RectVertex top) {k : ℕ}
    (size : ∀ j, top j + 3 ≤ k) (v : RectVertex (paddedRect top)) (j : Axis) :
    ((rectPaddedIntoHalfBox u size).vertex v j).val = (v j).val + rectHalfBoxOffset u k j := rfl

theorem rectIncidentIntoHalfBox_base (u : RectVertex top) {k : ℕ}
    (size : ∀ j, top j + 3 ≤ k) (v : RectVertex top ⊕ RectIncidentLeaf top) :
    halfBoxBase k ((rectIncidentIntoHalfBox u size).vertex v) ↔ rectIncidentBase v := by
  rcases v with v | a
  · change ((rectPaddedIntoHalfBox u size).vertex ((rectInner top).vertex v) (Fin.last 3)).val = 0 ↔ False
    simp [rectPaddedIntoHalfBox_val,rectHalfBoxOffset]
  · change ((rectPaddedIntoHalfBox u size).vertex (rectLeafVertex a) (Fin.last 3)).val = 0 ↔ rectBottomLeaf a
    rw [rectPaddedIntoHalfBox_val,rectLeafVertex_val]
    simp only [rectHalfBoxOffset,ite_true,Nat.add_zero]
    by_cases ax : a.axis = Fin.last 3
    · rw [ite_eq_left ax.symm]
      cases ha : a.lower <;> simp [rectBottomLeaf,ax,ha]
    · rw [ite_eq_right (Ne.symm ax)]
      exact ⟨fun h => (Nat.succ_ne_zero _ h).elim, fun h => (ax h.1).elim⟩

theorem rectPaddedIntoHalfBox_core (u : RectVertex top) {k : ℕ}
    (size : ∀ j, top j + 3 ≤ k) (v : RectVertex (paddedRect top)) :
    halfBoxCore k ((rectPaddedIntoHalfBox u size).vertex v) := by
  constructor
  · intro j
    rw [rectPaddedIntoHalfBox_val]
    simp only [rectHalfBoxOffset,Fin.castSucc_ne_last,ite_false]
    have fit := size j.castSucc
    have hu := (u j.castSucc).isLt
    have hv := (v j.castSucc).isLt
    change (v j.castSucc).val < top j.castSucc + 2 + 1 at hv
    omega
  · rw [rectPaddedIntoHalfBox_val]
    simp only [rectHalfBoxOffset,ite_true,Nat.add_zero]
    have fit := size (Fin.last 3)
    have hv := (v (Fin.last 3)).isLt
    change (v (Fin.last 3)).val < top (Fin.last 3) + 2 + 1 at hv
    omega

theorem rectIncidentIntoHalfBox_contact (u : RectVertex top) (hu : (u (Fin.last 3)).val = 0)
    {k : ℕ} (size : ∀ j, top j + 3 ≤ k) (hk : 0 < k) :
    (rectIncidentIntoHalfBox u size).edge (rectBottomContact u hu) = halfBoxContact hk := by
  let a : RectIncidentLeaf top := ⟨Fin.last 3,true,u,by simpa only [ite_true] using hu⟩
  apply Subtype.ext
  change (Fin.last 3,(rectPaddedIntoHalfBox u size).vertex (rectLeafVertex a)) =
    (Fin.last 3,halfBoxBaseCenter k)
  refine Prod.ext rfl ?_
  funext j
  apply Fin.ext
  change ((rectPaddedIntoHalfBox u size).vertex (rectLeafVertex a) j).val =
    (halfBoxBaseCenter k j).val
  rw [rectPaddedIntoHalfBox_val,rectLeafVertex_val]
  have fit := size j
  have coord := (u j).isLt
  by_cases hj : j = Fin.last 3 <;>
    simp only [a,rectHalfBoxOffset,halfBoxBaseCenter,hj,ite_true,ite_false] <;> omega

/-- Membership of the padded rectangle is coordinatewise. -/
private theorem mem_rectPaddedIntoHalfBox_range (u : RectVertex top)
    (size : ∀ j, top j + 3 ≤ k) (v : HalfBoxVertex k) :
    v ∈ Set.range (rectPaddedIntoHalfBox u size).vertex ↔
      ∀ j, rectHalfBoxOffset u k j ≤ (v j).val ∧
        (v j).val ≤ rectHalfBoxOffset u k j + paddedRect top j := by
  constructor
  · rintro ⟨v,rfl⟩ j
    rw [rectPaddedIntoHalfBox_val]
    have := (v j).isLt
    omega
  · intro bound
    let x (j : Axis) : Fin (paddedRect top j + 1) :=
      ⟨(v j).val - rectHalfBoxOffset u k j,by have := (bound j).2; omega⟩
    refine ⟨x,?_⟩
    funext j
    apply Fin.ext
    rw [rectPaddedIntoHalfBox_val]
    exact Nat.sub_add_cancel (bound j).1

private theorem rectPaddedIntoHalfBox_edge_range (u : RectVertex top)
    (size : ∀ j, top j + 3 ≤ k) (e : HalfBoxBond k)
    (src : (halfBoxGraph k).src e ∈ Set.range (rectPaddedIntoHalfBox u size).vertex)
    (dst : (halfBoxGraph k).dst e ∈ Set.range (rectPaddedIntoHalfBox u size).vertex) :
    e ∈ Set.range (rectPaddedIntoHalfBox u size).edge := by
  obtain ⟨a,hs⟩ := src
  obtain ⟨b,ht⟩ := dst
  have move (j : Axis) : (b j).val = (a j).val + if j = e.val.1 then 1 else 0 := by
    have s := congrArg (fun v : HalfBoxVertex k => (v j).val) hs
    have t := congrArg (fun v : HalfBoxVertex k => (v j).val) ht
    rw [rectPaddedIntoHalfBox_val] at s t
    have step := halfBoxGraph_step e j
    omega
  let f : RectBond (paddedRect top) := ⟨(e.val.1,a),by
    have h := move e.val.1
    rw [ite_eq_left rfl] at h
    have upper := (b e.val.1).isLt
    change (a e.val.1).val < paddedRect top e.val.1
    omega⟩
  exact ⟨f, Subtype.ext (Prod.ext rfl hs)⟩

theorem rectIncidentIntoHalfBox_range_of_endpoint (u : RectVertex top)
    (size : ∀ j, top j + 3 ≤ k) (e : HalfBoxBond k) (x : RectVertex top)
    (hit : (rectIncidentIntoHalfBox u size).vertex (.inl x) = (halfBoxGraph k).src e ∨
      (rectIncidentIntoHalfBox u size).vertex (.inl x) = (halfBoxGraph k).dst e) :
    e ∈ Set.range (rectIncidentIntoHalfBox u size).edge := by
  let i := rectPaddedIntoHalfBox u size
  have center : (rectIncidentIntoHalfBox u size).vertex (.inl x) = i.vertex ((rectInner top).vertex x) := rfl
  have unit (j : Axis) : ((halfBoxGraph k).dst e j).val ≤ ((halfBoxGraph k).src e j).val+1 ∧
      ((halfBoxGraph k).src e j).val ≤ ((halfBoxGraph k).dst e j).val+1 := by
    have step := halfBoxGraph_step e j
    split at step <;> omega
  have neighbor (v : HalfBoxVertex k) (close : ∀ j,
      (v j).val ≤ (i.vertex ((rectInner top).vertex x) j).val+1 ∧
        (i.vertex ((rectInner top).vertex x) j).val ≤ (v j).val+1) :
      v ∈ Set.range i.vertex := by
    apply (mem_rectPaddedIntoHalfBox_range u size v).2
    intro j
    have fit := (x j).isLt
    have step := close j
    change (v j).val ≤ ((rectPaddedIntoHalfBox u size).vertex ((rectInner top).vertex x) j).val + 1 ∧
      ((rectPaddedIntoHalfBox u size).vertex ((rectInner top).vertex x) j).val ≤ (v j).val+1 at step
    simp only [rectPaddedIntoHalfBox_val,rectInner_val] at step
    change _ ≤ _ ∧ _ ≤ _ + (top j + 2)
    omega
  rw [center] at hit
  have pairs : (halfBoxGraph k).src e ∈ Set.range i.vertex ∧ (halfBoxGraph k).dst e ∈ Set.range i.vertex := by
    rcases hit with s | t
    · exact ⟨⟨_,s⟩, neighbor _ (fun j => by simpa only [s] using unit j)⟩
    · exact ⟨neighbor _ (fun j => by simpa only [t] using (unit j).symm),⟨_,t⟩⟩
  obtain ⟨a,ha⟩ := rectPaddedIntoHalfBox_edge_range u size e pairs.1 pairs.2
  have aIncident : a ∈ Set.range (rectIncidentIntoNext top).edge := by
    apply (mem_rectIncident_range_iff a).2
    rcases hit with s | t
    · exact Or.inl ⟨x,i.vertex.injective (s.trans ((congrArg (halfBoxGraph k).src ha).symm.trans (i.src_eq a)))⟩
    · exact Or.inr ⟨x,i.vertex.injective (t.trans ((congrArg (halfBoxGraph k).dst ha).symm.trans (i.dst_eq a)))⟩
  obtain ⟨b,hb⟩ := aIncident
  exact ⟨b,(congrArg i.edge hb).trans ha⟩

end Geometry
end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKRectHalfBoxContact

-- P1 SOURCE PaperA.FKSlabCoarseMarkContainment block
/-
module

public import PaperA.FKSlabCoarseRectangles
public import PaperA.FKSlabFineMarkWalks

/-! Full microscopic marks stay inside the paper's original coarse zones and tubes. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.SlabNetworkFilms PaperA.FiniteBadEvents

variable {L h r s R : ℕ} [NeZero L] [NeZero (L/h)]

private theorem castSmall {n m : ℕ} [NeZero m] (hm : n ≤ m) (z : Fin n) :
    Fin.castLE hm z = (z.val : Fin m) := by
  apply Fin.ext
  exact (Fin.val_cast_of_lt (z.isLt.trans_le hm)).symm

private theorem fineCenter_project (i j : ℕ) {w : ℕ} (width : w ≤ L/h) (u : Fin w)
    (hj : u.val = j) :
    ((h*((i : Fin (L/h)) + Fin.castLE width u).val : ℕ) : Fin L) = (fineLift L h (i+j) : Fin L) := by
  rw [fineLift_project, Nat.cast_add, castSmall, hj]

/-- At every site in the actual rectangle the two physical coordinates are projections
of the selected lifted centers, also when the rectangle straddles the seam. -/
theorem coarseFineRectangle_centers (hh : 0 < h) (sizes : 100*h ≤ r) (mesh : 6*r < L)
    (u v : Fin (L/r)) {gx gy : ℕ} (hx : gx < 2*r) (hy : gy < 2*r)
    (z : RectangleSite (coarseFineCount L r hh u gx) (coarseFineCount L r hh v gy)) :
    let site := coarseFineRectangle hh sizes mesh u v hx hy z
    slabFineCenter site 0 = (fineLift L h (fineFirst L hh (coarseFineLeft L r u) + z.1.val) : Fin L) ∧
    slabFineCenter site 1 = (fineLift L h (fineFirst L hh (coarseFineLeft L r v) + z.2.val) : Fin L) := by
  exact ⟨fineCenter_project _ _ _ z.1 rfl, fineCenter_project _ _ _ z.2 rfl⟩

omit [NeZero (L/h)] in
private theorem mark_coordinate_bound (fit : 2*s+1 ≤ L) (hh : 0 < h) (hr : 0 < r)
    (mesh : 6*r < L) (hL : h ≤ L) (margin : (r/10)/2 + R ≤ r/10)
    (i : Fin (L/r)) (gap : ℕ) (j : Fin (coarseFineCount L r hh i gap))
    (d : Fin 2) (site : SlabFineSite L h) (x : SlabSamplingPair L s)
    (good : slabFineSiteGood fit R site x) {p : Vertex L (2*s+3)} (hp : p ∈ slabFineMark fit R site x)
    (centerEq : slabFineCenter site d =
      (fineLift L h (fineFirst L hh (coarseFineLeft L r i)+j.val) : Fin L)) :
    (p.1 d - ((ScanMesh.atSpacing L r hr mesh).circle.start i - (r/10 : ℕ))).val ≤ gap + 2*(r/10) := by
  obtain ⟨b, near, rfl⟩ := slabLocalMark_inside fit (slabFineCenter site) x good hp
  let base := L+i.val*r
  let z := fineLift L h (fineFirst L hh (coarseFineLeft L r i)+j.val)
  let t := (b (tangentCoord d)).val
  have inside := coarseFine_lift_mem hh hL i gap j
  change base-(r/10)/2 ≤ z ∧ z ≤ base+gap+(r/10)/2 at inside
  have near' : t ≤ s+R ∧ s ≤ t+R := near (tangentCoord d)
  let off := z+t+(r/10)-(base+s)
  have room : (r/10)/2 ≤ base := by dsimp [base]; omega
  have sum : off+(base+s) = z+t+(r/10) := by dsimp [off]; omega
  have small : off ≤ gap+2*(r/10) := by dsimp [off]; omega
  have startEq : (base : Fin L) = (ScanMesh.atSpacing L r hr mesh).circle.start i := by
    change ((L+i.val*r : ℕ) : Fin L) = ((if i.val < L/r then i.val*r else L : ℕ) : Fin L)
    rw [ite_eq_left i.isLt, Nat.cast_add, Fin.natCast_self, zero_add]
  have sumFin := congrArg (fun n : ℕ => (n : Fin L)) sum
  simp only [Nat.cast_add] at sumFin
  change ((slabFineCenter site d - (s:Fin L) + Fin.castLE fit (b (tangentCoord d))) -
    ((ScanMesh.atSpacing L r hr mesh).circle.start i - ((r/10 : ℕ) : Fin L))).val ≤ _
  rw [centerEq, castSmall, ← startEq]
  change (((z : Fin L)-s+t) - ((base : Fin L)-((r/10:ℕ):Fin L))).val ≤ _
  have eq : ((z : Fin L)-s+t) - ((base : Fin L)-((r/10:ℕ):Fin L)) = (off : Fin L) := by
    apply add_right_cancel (b := (base:Fin L)+(s:Fin L))
    rw [sumFin]
    abel
  rw [eq, Fin.val_natCast]
  exact (Nat.mod_le ..).trans small

/-- Coordinatewise containment of the entire mark on either axis of the rectangle. -/
theorem coarseFineMark_bounds (fit : 2*s+1 ≤ L) (hh : 0 < h) (hr : 0 < r)
    (sizes : 100*h ≤ r) (mesh : 6*r < L) (margin : (r/10)/2+R ≤ r/10)
    (u v : Fin (L/r)) {gx gy : ℕ} (hx : gx < 2*r) (hy : gy < 2*r)
    (z : RectangleSite (coarseFineCount L r hh u gx) (coarseFineCount L r hh v gy))
    (x : SlabSamplingPair L s) {p : Vertex L (2*s+3)}
    (good : slabFineSiteGood fit R (coarseFineRectangle hh sizes mesh u v hx hy z) x)
    (hp : p ∈ slabFineMark fit R (coarseFineRectangle hh sizes mesh u v hx hy z) x) :
    let m := ScanMesh.atSpacing L r hr mesh
    (p.1 0 - (m.circle.start u - ((r/10:ℕ):Fin L))).val ≤ gx+2*(r/10) ∧
    (p.1 1 - (m.circle.start v - ((r/10:ℕ):Fin L))).val ≤ gy+2*(r/10) := by
  have centers := coarseFineRectangle_centers hh sizes mesh u v hx hy z
  exact ⟨mark_coordinate_bound fit hh hr mesh (by omega) margin u gx z.1 0 _ x good hp centers.1,
         mark_coordinate_bound fit hh hr mesh (by omega) margin v gy z.2 1 _ x good hp centers.2⟩


/-- The good sites of a junction may contribute their entire components. -/
theorem coarseJunctionMark_inZone (fit : 2*s+1 ≤ L) (hh : 0 < h) (hr : 0 < r)
    (sizes : 100*h ≤ r) (mesh : 6*r < L) (margin : (r/10)/2+R ≤ r/10)
    (u v : Fin (L/r)) (z : RectangleSite (coarseFineCount L r hh u 0) (coarseFineCount L r hh v 0))
    (x : SlabSamplingPair L s) {p : Vertex L (2*s+3)}
    (good : slabFineSiteGood fit R (coarseFineRectangle hh sizes mesh u v (by omega : 0 < 2*r) (by omega : 0 < 2*r) z) x)
    (hp : p ∈ slabFineMark fit R (coarseFineRectangle hh sizes mesh u v (by omega : 0 < 2*r) (by omega : 0 < 2*r) z) x) :
    inZone (ScanMesh.atSpacing L r hr mesh) (u,v) p.1 := by
  have b := coarseFineMark_bounds fit hh hr sizes mesh margin u v _ _ z x good hp
  dsimp only at b
  simp only [Nat.zero_add] at b
  exact ⟨b.1, b.2⟩

/-- Containment in the original horizontal tube, including its closing coarse edge. -/
theorem coarseHorizontalMark_inTube (fit : 2*s+1 ≤ L) (hh : 0 < h) (hr : 0 < r)
    (sizes : 100*h ≤ r) (mesh : 6*r < L) (margin : (r/10)/2+R ≤ r/10)
    (u v : Fin (L/r))
    (z : RectangleSite (coarseFineCount L r hh u (coarseFineGap L r hr mesh u)) (coarseFineCount L r hh v 0))
    (x : SlabSamplingPair L s) {p : Vertex L (2*s+3)}
    (good : slabFineSiteGood fit R (coarseFineRectangle hh sizes mesh u v (coarseFineGap_lt hr mesh u) (by omega : 0 < 2*r) z) x)
    (hp : p ∈ slabFineMark fit R (coarseFineRectangle hh sizes mesh u v (coarseFineGap_lt hr mesh u) (by omega : 0 < 2*r) z) x) :
    inTube (ScanMesh.atSpacing L r hr mesh) (.inl (u,v)) p.1 := by
  have b := coarseFineMark_bounds fit hh hr sizes mesh margin u v _ _ z x good hp
  dsimp only at b
  simp only [Nat.zero_add] at b
  exact ⟨b.1, b.2⟩

/-- The same containment in the vertical tube. -/
theorem coarseVerticalMark_inTube (fit : 2*s+1 ≤ L) (hh : 0 < h) (hr : 0 < r)
    (sizes : 100*h ≤ r) (mesh : 6*r < L) (margin : (r/10)/2+R ≤ r/10)
    (u v : Fin (L/r))
    (z : RectangleSite (coarseFineCount L r hh u 0) (coarseFineCount L r hh v (coarseFineGap L r hr mesh v)))
    (x : SlabSamplingPair L s) {p : Vertex L (2*s+3)}
    (good : slabFineSiteGood fit R (coarseFineRectangle hh sizes mesh u v (by omega : 0 < 2*r) (coarseFineGap_lt hr mesh v) z) x)
    (hp : p ∈ slabFineMark fit R (coarseFineRectangle hh sizes mesh u v (by omega : 0 < 2*r) (coarseFineGap_lt hr mesh v) z) x) :
    inTube (ScanMesh.atSpacing L r hr mesh) (.inr (u,v)) p.1 := by
  have b := coarseFineMark_bounds fit hh hr sizes mesh margin u v _ _ z x good hp
  dsimp only at b
  simp only [Nat.zero_add] at b
  exact ⟨b.1, b.2⟩

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabCoarseMarkContainment

-- P1 SOURCE PaperA.FKSlabFineIntervals block
/-
module

public import PaperA.FKSlabFineRectangle

/-! Lifted fine-grid coordinates and exact index intervals, including the periodic seam. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

open scoped Fin.NatCast
variable {L h : ℕ}

/-- An increasing lift of the fine grid. Each full circuit contributes the leftover gap. -/
def fineLift (L h j : ℕ) : ℕ := j*h + (j/(L/h))*(L%h)

theorem fineLift_period (hh : 0 < h) (hL : h ≤ L) (j : ℕ) :
    fineLift L h (j + L/h) = fineLift L h j + L := by
  have hn := Nat.div_pos hL hh
  unfold fineLift
  rw [Nat.add_div_right _ hn, Nat.add_mul, Nat.add_mul, one_mul]
  have e := Nat.div_add_mod L h
  rw [Nat.mul_comm h] at e
  omega

theorem fineLift_project [NeZero L] [NeZero (L/h)] (j : ℕ) :
    ((fineLift L h j : ℕ) : Fin L) = ((h*(j : Fin (L/h)).val : ℕ) : Fin L) := by
  let n := L/h
  have e : fineLift L h j = (j/n)*L + h*(j%n) := by
    calc
      _ = ((j/n)*n+j%n)*h + (j/n)*(L%h) := by
        unfold fineLift
        rw [Nat.mul_comm (j/n) n, Nat.div_add_mod]
      _ = (j/n)*(h*n+L%h) + h*(j%n) := by ring
      _ = _ := by rw [show h*n+L%h = L from Nat.div_add_mod ..]
  apply Fin.ext
  change fineLift L h j % L = (h*(j%n)) % L
  rw [e, Nat.mul_add_mod']

theorem fineLift_step (hh : 0 < h) (hL : h ≤ L) (j : ℕ) :
    fineLift L h j + h ≤ fineLift L h (j+1) ∧
    fineLift L h (j+1) ≤ fineLift L h j + 2*h := by
  let n := L/h
  have hn : 0 < n := Nat.div_pos hL hh
  have low : j/n ≤ (j+1)/n := Nat.div_le_div_right (by omega)
  have high : (j+1)/n ≤ j/n+1 := by
    rw [← Nat.add_div_right j hn]
    exact Nat.div_le_div_right (by omega)
  have a := Nat.mul_le_mul_right (L%h) low
  have b := Nat.mul_le_mul_right (L%h) high
  rw [Nat.add_mul, one_mul] at b
  change j*h + j/n*(L%h) + h ≤ (j+1)*h + (j+1)/n*(L%h) ∧ _
  change _ ∧ (j+1)*h + (j+1)/n*(L%h) ≤ j*h + j/n*(L%h) + 2*h
  rw [Nat.add_mul, one_mul]
  have := Nat.mod_lt L hh
  omega

theorem fineLift_span (hh : 0 < h) (hL : h ≤ L) (i k : ℕ) :
    fineLift L h i + k*h ≤ fineLift L h (i+k) ∧
      fineLift L h (i+k) ≤ fineLift L h i + k*(2*h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := fineLift_step hh hL (i+k)
    change fineLift L h i + (k+1)*h ≤ fineLift L h (i+k+1) ∧
      fineLift L h (i+k+1) ≤ fineLift L h i + (k+1)*(2*h)
    simp only [Nat.add_mul, Nat.one_mul]
    omega

theorem fineLift_unbounded (L : ℕ) (hh : 0 < h) (a : ℕ) :
    ∃ j, a ≤ fineLift L h j := by
  refine ⟨a, ?_⟩
  have := Nat.mul_le_mul_left a (show 1 ≤ h from hh)
  unfold fineLift
  simp only [Nat.mul_one] at this
  omega

/-- First fine center on or to the right of a lift coordinate. -/
noncomputable def fineFirst (L : ℕ) (hh : 0 < h) (a : ℕ) : ℕ :=
  Nat.find (fineLift_unbounded L hh a)

theorem fineFirst_le_iff (hh : 0 < h) (hL : h ≤ L) (a j : ℕ) :
    fineFirst L hh a ≤ j ↔ a ≤ fineLift L h j := by
  constructor
  · intro le
    have hit := Nat.find_spec (fineLift_unbounded L hh a)
    change a ≤ fineLift L h (fineFirst L hh a) at hit
    have span := (fineLift_span hh hL (fineFirst L hh a) (j-fineFirst L hh a)).1
    rw [Nat.add_sub_of_le le] at span
    omega
  · intro hj
    exact Nat.find_min' (fineLift_unbounded L hh a) hj

theorem fineFirst_bracket (hh : 0 < h) (hL : h ≤ L) (a : ℕ) :
    a ≤ fineLift L h (fineFirst L hh a) ∧ fineLift L h (fineFirst L hh a) < a + 2*h := by
  refine ⟨(fineFirst_le_iff hh hL ..).mp le_rfl, ?_⟩
  cases eq : fineFirst L hh a with
  | zero => simp [fineLift]; omega
  | succ j =>
    have prev : ¬ a ≤ fineLift L h j := by
      rw [← fineFirst_le_iff hh hL, eq]
      omega
    have step := (fineLift_step hh hL j).2
    omega

/-- Number of centers in the closed interval [a,b]. -/
noncomputable def fineCount (L : ℕ) (hh : 0 < h) (a b : ℕ) : ℕ :=
  fineFirst L hh (b+1) - fineFirst L hh a

theorem fineFirst_add_count (hh : 0 < h) (hL : h ≤ L) {a b : ℕ} (hab : a ≤ b+1) :
    fineFirst L hh a + fineCount L hh a b = fineFirst L hh (b+1) := by
  apply Nat.add_sub_of_le
  exact (fineFirst_le_iff hh hL ..).mpr (hab.trans (fineFirst_bracket hh hL (b+1)).1)

theorem fineInterval_index_iff (hh : 0 < h) (hL : h ≤ L) {a b : ℕ} (hab : a ≤ b+1) (j : ℕ) :
    (fineFirst L hh a ≤ j ∧ j < fineFirst L hh a + fineCount L hh a b) ↔
      (a ≤ fineLift L h j ∧ fineLift L h j ≤ b) := by
  rw [fineFirst_add_count hh hL hab, fineFirst_le_iff hh hL, ← Nat.not_le,
    fineFirst_le_iff hh hL]
  omega

theorem fineCount_le_period (hh : 0 < h) (hL : h ≤ L) {a b : ℕ} (short : b < a+L) :
    fineCount L hh a b ≤ L/h := by
  have end_le : fineFirst L hh (b+1) ≤ fineFirst L hh a + L/h := by
    apply (fineFirst_le_iff hh hL ..).mpr
    rw [fineLift_period hh hL]
    have := (fineFirst_bracket hh hL a).1
    omega
  exact Nat.sub_le_iff_le_add.mpr (by simpa [Nat.add_comm] using end_le)

end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabFineIntervals

-- P1 SOURCE PaperA.FKSlabFineMarks block
/-
module

public import PaperA.FKSlabFineCharts

/-! Entire internal open components as reusable microscopic marks on the actual slab. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical
open PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity
open PaperA.FK.AnnularHalving PaperA.NativeCellGap

variable {L h s R : ℕ} [NeZero L]

abbrev SlabSamplingPair (L s : ℕ) := Finset (Edge L (2*s+3)) × Finset (Edge L (2*s+3))

def slabLocalBase (fit : 2*s+1 ≤ L) (c : Fin 2 → Fin L) (R : ℕ)
    (x : SlabSamplingPair L s) : Finset (BoxBond s) :=
  internalCubeBonds s R ((slabSamplingCube fit c).restrict x.1)

def slabLocalOpen (fit : 2*s+1 ≤ L) (c : Fin 2 → Fin L) (R : ℕ)
    (x : SlabSamplingPair L s) : Finset (BoxBond s) :=
  letI : DecidableEq (BoxBond s) := Classical.decEq _
  let cube := slabSamplingCube fit c
  internalCubeBonds s R (cube.restrict x.1 ∪ cube.restrict x.2)

/-- Choose the common internal component once from the pair of configurations. -/
def slabLocalMarkRoot (fit : 2*s+1 ≤ L) (c : Fin 2 → Fin L) (R : ℕ)
    (x : SlabSamplingPair L s) : BoxVertex s :=
  let cube := slabSamplingCube fit c
  if good : LocalUniqueness s R (cube.restrict x.1) (cube.restrict x.2) then
    Classical.choose good.2
  else center s

def slabLocalMark (fit : 2*s+1 ≤ L) (c : Fin 2 → Fin L) (R : ℕ)
    (x : SlabSamplingPair L s) : Set (Vertex L (2*s+3)) :=
  let cube := slabSamplingCube fit c
  {p | ∃ b : BoxVertex s, Reach (boxGraph s) (slabLocalOpen fit c R x) (slabLocalMarkRoot fit c R x) b ∧
    cube.vertex b = p}

def slabFineMark (fit : 2*s+1 ≤ L) (R : ℕ) (u : SlabFineSite L h)
    (x : SlabSamplingPair L s) : Set (Vertex L (2*s+3)) :=
  slabLocalMark fit (slabFineCenter u) R x

private theorem slabLocalMarkRoot_spec (fit : 2*s+1 ≤ L) (c : Fin 2 → Fin L)
    (x : SlabSamplingPair L s)
    (good : LocalUniqueness s R ((slabSamplingCube fit c).restrict x.1) ((slabSamplingCube fit c).restrict x.2)) :
    fineCube (fun _ => s) R (CubeCoord (slabLocalMarkRoot fit c R x)) ∧
      ∀ p : BoxVertex s, fineCube (fun _ => s) (R/4) (CubeCoord p) →
        componentOf (boxGraph s) (slabLocalBase fit c R x) p ∈ boundarySeeds s (R/2) (slabLocalBase fit c R x) →
        Reach (boxGraph s) (slabLocalOpen fit c R x) (slabLocalMarkRoot fit c R x) p := by
  simp only [slabLocalMarkRoot, dif_pos good]
  obtain ⟨inside, all⟩ := Classical.choose_spec good.2
  exact ⟨inside, fun p hp seed => all p p hp seed .refl⟩

theorem slabFineMark_nonempty (fit : 2*s+1 ≤ L) (R : ℕ) (u : SlabFineSite L h)
    (x : SlabSamplingPair L s) : (slabFineMark fit R u x).Nonempty :=
  ⟨_, _, .refl, rfl⟩

/-- Every vertex in the chosen component is in the full microscopic cube. -/
theorem slabLocalMark_inside (fit : 2*s+1 ≤ L) (c : Fin 2 → Fin L)
    (x : SlabSamplingPair L s)
    (good : LocalUniqueness s R ((slabSamplingCube fit c).restrict x.1) ((slabSamplingCube fit c).restrict x.2))
    {v : Vertex L (2*s+3)} (hv : v ∈ slabLocalMark fit c R x) :
    ∃ b : BoxVertex s, fineCube (fun _ => s) R (CubeCoord b) ∧ (slabSamplingCube fit c).vertex b = v := by
  obtain ⟨b, path, eq⟩ := hv
  refine ⟨b, ?_, eq⟩
  clear eq
  induction path with
  | refl => exact (slabLocalMarkRoot_spec fit c x good).1
  | @tail a b _ step _ =>
    obtain ⟨e,he,ends⟩ := step
    have inside : cubeBond s R e := (Finset.mem_filter.mp he).2
    rcases ends with ⟨_,hb⟩ | ⟨hb,_⟩
    · exact hb ▸ inside.2
    · exact hb ▸ inside.1

private theorem slabLocalOpen_step_to_slab (fit : 2*s+1 ≤ L) (c : Fin 2 → Fin L)
    (x : SlabSamplingPair L s) {a b : BoxVertex s}
    (step : Step (boxGraph s) (slabLocalOpen fit c R x) a b) :
    letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
    openBondStep (x.1∪x.2) ((slabSamplingCube fit c).vertex a) ((slabSamplingCube fit c).vertex b) := by
  letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
  letI : DecidableEq (BoxBond s) := Classical.decEq _
  let cube := slabSamplingCube fit c
  obtain ⟨e,he,ends⟩ := step
  have localMem := (Finset.mem_filter.mp he).1
  refine ⟨cube.edge e, ?_, ?_⟩
  · rcases Finset.mem_union.mp localMem with base | sprinkle
    · exact Finset.mem_union_left _ ((cube.mem_restrict _ _).mp base)
    · exact Finset.mem_union_right _ ((cube.mem_restrict _ _).mp sprinkle)
  · rw [cube.src_eq,cube.dst_eq]
    exact ends.imp (fun h => ⟨congrArg cube.vertex h.1, congrArg cube.vertex h.2⟩)
      (fun h => ⟨congrArg cube.vertex h.2, congrArg cube.vertex h.1⟩)

private theorem reverseSlabWalk {V : Type*} {r : V → V → Prop}
    (symm : ∀ a b, r a b → r b a) {a b : V} (path : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.head (symm _ _ step)

/-- Every mark is connected by actual open slab bonds within the mark. -/
theorem slabLocalMark_connected (fit : 2*s+1 ≤ L) (c : Fin 2 → Fin L) (R : ℕ)
    (x : SlabSamplingPair L s) :
    letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
    ConnectedIn (x.1∪x.2) (slabLocalMark fit c R x) := by
  letI : DecidableEq (Edge L (2*s+3)) := Classical.decEq _
  let cube := slabSamplingCube fit c
  let M := slabLocalMark fit c R x
  let root := slabLocalMarkRoot fit c R x
  let rel (a b : Vertex L (2*s+3)) := a ∈ M ∧ b ∈ M ∧ openBondStep (x.1∪x.2) a b
  have fromRoot {p : BoxVertex s} (path : Reach (boxGraph s) (slabLocalOpen fit c R x) root p) :
      Relation.ReflTransGen rel (cube.vertex root) (cube.vertex p) := by
    induction path with
    | refl => exact .refl
    | @tail a b old step ih =>
      exact ih.tail ⟨⟨a,old,rfl⟩,⟨b,old.tail step,rfl⟩,slabLocalOpen_step_to_slab fit c x step⟩
  rintro a ha b hb
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  have symm (p q : Vertex L (2*s+3)) (step : rel p q) : rel q p := by
    obtain ⟨hp,hq,e,he,ends⟩ := step
    exact ⟨hq,hp,e,he,ends.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩
  exact (reverseSlabWalk symm (fromRoot hu)).trans (fromRoot hv)

set_option maxHeartbeats 1300000 in
/-- An internal base step in the overlap reads the same physical edge
in the neighboring lattice chart. -/
private theorem recenter_base_step (fit : 2*s+1 < L) {c d : Fin 2 → Fin L}
    {q : LiftedVertex} (chart : SlabCenterInChart s c d q) (hR : R ≤ s)
    (x : SlabSamplingPair L s) {u v : BoxVertex s}
    (step : Step (boxGraph s) (slabLocalBase fit.le d R x) u v)
    (hu : fineCube q R (CubeCoord u)) (hv : fineCube q R (CubeCoord v)) :
    Step (boxGraph s) (slabLocalBase fit.le c R x) (recenterSlabBox q u) (recenterSlabBox q v) := by
  let a := slabSamplingCube fit.le c
  let b := slabSamplingCube fit.le d
  let G := slabGraph L (2*s+3)
  obtain ⟨e,he,ends⟩ := step
  have hs : fineCube q R (CubeCoord ((boxGraph s).src e)) :=
    ends.elim (fun h => h.1.symm ▸ hu) (fun h => h.1.symm ▸ hv)
  have hd : fineCube q R (CubeCoord ((boxGraph s).dst e)) :=
    ends.elim (fun h => h.2.symm ▸ hv) (fun h => h.2.symm ▸ hu)
  have sameSrc := slabSamplingVertex_recenter fit.le chart hR hs
  have sameDst := slabSamplingVertex_recenter fit.le chart hR hd
  have inCube := (slabSamplingCube_edge_mem_iff fit c (b.edge e)).mpr
    ⟨⟨recenterSlabBox q ((boxGraph s).src e), sameSrc.trans (b.src_eq e).symm⟩,
      ⟨recenterSlabBox q ((boxGraph s).dst e), sameDst.trans (b.dst_eq e).symm⟩⟩
  obtain ⟨f,link⟩ := inCube
  have src : (boxGraph s).src f = recenterSlabBox q ((boxGraph s).src e) := by
    apply a.vertex.injective
    exact (a.src_eq f).symm.trans ((congrArg G.src link).trans ((b.src_eq e).trans sameSrc.symm))
  have dst : (boxGraph s).dst f = recenterSlabBox q ((boxGraph s).dst e) := by
    apply a.vertex.injective
    exact (a.dst_eq f).symm.trans ((congrArg G.dst link).trans ((b.dst_eq e).trans sameDst.symm))
  have phys : b.edge e ∈ x.1 := (b.mem_restrict _ _).mp (Finset.mem_filter.mp he).1
  refine ⟨f, Finset.mem_filter.mpr ⟨(a.mem_restrict _ _).mpr (link.symm ▸ phys), ?_⟩, ?_⟩
  · exact ⟨src.symm ▸ recenterSlabBox_near hR hs, dst.symm ▸ recenterSlabBox_near hR hd⟩
  · exact ends.imp (fun h => ⟨src.trans (congrArg (recenterSlabBox q) h.1),
      dst.trans (congrArg (recenterSlabBox q) h.2)⟩)
      (fun h => ⟨src.trans (congrArg (recenterSlabBox q) h.1),
        dst.trans (congrArg (recenterSlabBox q) h.2)⟩)

set_option maxHeartbeats 1650000 in
/-- Stop one base arm at the other half-box boundary. Its initial
vertex belongs to both entire sprinkled components. -/
theorem slabLocalMark_intersects_of_chart (fit : 2*s+1 < L) {c d : Fin 2 → Fin L}
    {q : LiftedVertex} {gap : ℕ} (hR : R ≤ s) (hgap : 16*gap ≤ R)
    (chart : SlabCenterInChart s c d q) (near : fineCube q gap (fun _ => s)) (x : SlabSamplingPair L s)
    (gc : LocalUniqueness s R ((slabSamplingCube fit.le c).restrict x.1) ((slabSamplingCube fit.le c).restrict x.2))
    (gd : LocalUniqueness s R ((slabSamplingCube fit.le d).restrict x.1) ((slabSamplingCube fit.le d).restrict x.2)) :
    (slabLocalMark fit.le c R x ∩ slabLocalMark fit.le d R x).Nonempty := by
  let b := slabSamplingCube fit.le d
  obtain ⟨u,v,hu,hv,arm⟩ := gd.1
  have start : fineCube q (R/4) (CubeCoord u) :=
    fineCube_widen (by omega) (fineCube_triangle near hu)
  have exits : ∃ a, q a+R/2 ≤ (v a).val ∨ (v a).val+R/2 ≤ q a := by
    obtain ⟨a, edge⟩ := hv.2
    obtain ⟨lo,hi⟩ := near a
    change s ≤ q a+gap at lo
    change q a ≤ s+gap at hi
    change (v a).val = s+R ∨ s = (v a).val+R at edge
    exact ⟨a,by omega⟩
  let fromD := fineCubeStep CubeCoord (Step (boxGraph s) (slabLocalBase fit.le d R x)) (fun _ => s) R
  obtain ⟨z,hz,shortPath⟩ := fineCubeReach_boundary_of_exit (coord := CubeCoord)
    (step := fromD) (v := v) (fun _ _ h => boxStep_unit h.1)
    (fineCube_widen (by omega : R/4 ≤ R/2) start) exits arm
  have hc : fineCube q R (CubeCoord u) := fineCube_widen (by omega) start
  have translated : Reach (boxGraph s) (slabLocalBase fit.le c R x)
      (recenterSlabBox q u) (recenterSlabBox q z) :=
    Relation.ReflTransGen.lift (recenterSlabBox q)
      (fun _ _ h => recenter_base_step fit chart hR x h.1.1
        (fineCube_widen (by omega : R/2 ≤ R) h.2.1)
        (fineCube_widen (by omega : R/2 ≤ R) h.2.2)) _ _ shortPath
  have boundary := recenterSlabBox_boundary (by omega : R/2 ≤ s) hz
  have leftSeed : componentOf (boxGraph s) (slabLocalBase fit.le c R x) (recenterSlabBox q u) ∈
      boundarySeeds s (R/2) (slabLocalBase fit.le c R x) := by
    exact Finset.mem_image.mpr ⟨recenterSlabBox q z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,boundary⟩,
      ((componentOf_eq_iff_reach (boxGraph s) _ _ _).mpr translated).symm⟩
  have rightPath : Reach (boxGraph s) (slabLocalBase fit.le d R x) u v :=
    Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ arm
  have rightSeed := boundarySeed_of_arm (by omega : R/2 ≤ R)
    (fineCube_widen (by omega : R/8 ≤ R/2) hu) hv rightPath
  refine ⟨b.vertex u, ⟨recenterSlabBox q u, ?_, slabSamplingVertex_recenter fit.le chart hR hc⟩,
    ⟨u, ?_, rfl⟩⟩
  · exact (slabLocalMarkRoot_spec fit.le c x gc).2 _
      (recenterSlabBox_near (by omega : R/4 ≤ s) start) leftSeed
  · exact (slabLocalMarkRoot_spec fit.le d x gd).2 _ (fineCube_widen (by omega) hu) rightSeed

theorem slabFineMarks_intersect_of_nearest [NeZero (L/h)] (fit : 2*s+1 < L)
    (hh : 0 < h) (hR : R ≤ s) (step : 32*h ≤ R) {u v : SlabFineSite L h}
    (near : slabFineNearest u v) (x : SlabSamplingPair L s)
    (gu : slabFineSiteGood fit.le R u x) (gv : slabFineSiteGood fit.le R v x) :
    (slabFineMark fit.le R u x ∩ slabFineMark fit.le R v x).Nonempty := by
  obtain ⟨q,chart,close⟩ := slabFineNearest_has_chart fit hh (by omega) near
  exact slabLocalMark_intersects_of_chart fit hR (by omega) chart close x gu gv

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabFineMarks

-- P1 SOURCE PaperA.IsingHalfPlaneAnalyticLimit block
/-
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! Locally bounded holomorphic approximants give a real analytic limit
on the positive real axis. Only one compact disc is needed at each point. -/

@[expose] public section
namespace PaperA.Ising.LeeYang

noncomputable section
open scoped Classical Topology
open Complex Filter Metric Set BoundedContinuousFunction

theorem analyticOnNhd_realLimit_of_rightHalfPlane (F : ℕ → ℂ → ℂ) (m : ℝ → ℝ)
    (analytic : ∀ n z, 0 < z.re → AnalyticAt ℂ (F n) z)
    (bound : ∀ d > 0, ∃ M ≥ 0, ∀ n z, d ≤ z.re → ‖F n z‖ ≤ M)
    (pointwise : ∀ (x : ℝ), 0 < x → Tendsto (fun n => (F n (x : ℂ)).re) atTop (𝓝 (m x))) :
    AnalyticOnNhd ℝ m (Ioi 0) := by
  intro x hx
  have xpos : 0 < x := hx
  let c := (x : ℂ)
  let r := x/4
  have hr : 0 < r := by dsimp [r]; positivity
  let K := closedBall c r
  let U := ball c (2*r)
  have reLower (z : ℂ) (hz : z ∈ U) : x/2 ≤ z.re := by
    have low := neg_le_of_abs_le (abs_re_le_norm (z-c))
    simp only [sub_re, c, ofReal_re] at low
    change dist z c < 2*r at hz
    rw [dist_eq_norm] at hz
    dsimp only [r] at hz
    linarith
  obtain ⟨M,hM,bounded⟩ := bound (x/2) (by positivity)
  have H (n : ℕ) (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℂ (F n) z :=
    (analytic n z ((by positivity : 0 < x/2).trans_le (reLower z hz))).differentiableAt
  have subKU : K ⊆ U := by
    intro z hz
    change dist z c ≤ r at hz
    change dist z c < 2*r
    linarith
  have subBall (z : ℂ) (hz : z ∈ K) : ball z r ⊆ U := by
    intro w hw
    change dist w z < r at hw
    change dist z c ≤ r at hz
    change dist w c < 2*r
    linarith only [dist_triangle w z c, hw, hz]
  let C := (2*M)/r
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have dbound (n : ℕ) (z : ℂ) (hz : z ∈ K) : ‖deriv (F n) z‖ ≤ C := by
    apply Complex.norm_deriv_le_div_of_mapsTo_ball
      (fun w hw => (H n w (subBall z hz hw)).differentiableWithinAt) _ hr
    intro w hw
    rw [mem_closedBall]
    calc
      dist (F n w) (F n z) ≤ ‖F n w‖ + ‖F n z‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ 2*M := by
        have hw' := bounded n w (reLower w (subBall z hz hw))
        have hz' := bounded n z (reLower z (subKU hz))
        linarith
  let : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall c r)
  have cont (n : ℕ) : ContinuousOn (F n) K := fun z hz =>
    (H n z (subKU hz)).continuousAt.continuousWithinAt
  let f (n : ℕ) : K →ᵇ ℂ := mkOfCompact ⟨fun z => F n z.val, (cont n).domRestrict⟩
  let A := Set.range f
  have eqcont : Equicontinuous (fun i : A => (i.val : K → ℂ)) := by
    intro z
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/(C+1),by positivity,?_⟩
    intro w hw i
    obtain ⟨n,hn⟩ := i.property
    have lip := (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => H n u (subKU hu)) (dbound n) w.property z.property
    change dist (i.val z) (i.val w) < ε
    rw [← hn]
    change dist (F n z.val) (F n w.val) < ε
    rw [dist_eq_norm]
    have hdist : ‖z.val-w.val‖ < ε/(C+1) := by
      rw [← dist_eq_norm, dist_comm]
      exact hw
    calc
      _ ≤ C * ‖z.val-w.val‖ := lip
      _ ≤ (C+1)*‖z.val-w.val‖ := by gcongr; linarith
      _ < (C+1)*(ε/(C+1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by field_simp
  have comp : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0:ℂ) M) (isCompact_closedBall _ _) A _ eqcont
    intro a z ha
    obtain ⟨n,rfl⟩ := ha
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖F n z.val‖ ≤ M
    exact bounded n z.val (reLower z.val (subKU z.property))
  obtain ⟨g,_,j,hj,hconv⟩ := comp.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  let G (z : ℂ) : ℂ := if h : z ∈ K then g ⟨z,h⟩ else 0
  have unif : TendstoUniformlyOn (fun n => F (j n)) G atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hconv ε hε] with n hn z hz
    have h := (dist_coe_le_dist (f := f (j n)) (g := g) ⟨z,hz⟩).trans_lt hn
    rw [dist_comm] at h
    change dist (g ⟨z,hz⟩) (F (j n) z) < ε at h
    simpa only [G, dite_eq_left hz] using h
  have nearUniform : TendstoLocallyUniformlyOn (fun n => F (j n)) G atTop (ball c r) :=
    unif.tendstoLocallyUniformlyOn.mono Metric.ball_subset_closedBall
  have hol : DifferentiableOn ℂ G (ball c r) :=
    nearUniform.differentiableOn (Eventually.of_forall fun n z hz =>
      (H (j n) z (subKU (ball_subset_closedBall hz))).differentiableWithinAt) isOpen_ball
  have ag : AnalyticAt ℂ G c := hol.analyticOnNhd isOpen_ball c (mem_ball_self hr)
  have re : AnalyticAt ℝ (fun y : ℝ => (G (y : ℂ)).re) x := ag.re_ofReal
  apply (analyticAt_congr ?_).mp re
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hyC : (y : ℂ) ∈ ball c r := by
    change dist (y : ℂ) (x : ℂ) < r
    rw [dist_eq_norm, ← ofReal_sub, norm_real]
    have hd : dist y x < r := hy
    simpa only [dist_eq_norm] using hd
  have hypos := (by positivity : 0 < x/2).trans_le (reLower _ (subKU (ball_subset_closedBall hyC)))
  have convG := (Complex.continuous_re.tendsto _).comp (nearUniform.tendsto_at hyC)
  have convM := (pointwise y hypos).comp hj.tendsto_atTop
  exact tendsto_nhds_unique convG convM

end
end PaperA.Ising.LeeYang
-/
-- P1 END PaperA.IsingHalfPlaneAnalyticLimit

-- P1 SOURCE PaperA.IsingSurfaceWettingPressure block
/-
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.OrderClosed

/-! A surface-pressure argument using consecutive heights. If pinning the
bottom layer costs a lateral boundary error that vanishes per unit area,
a positive surface gap would force the pressures to decrease below zero. -/

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped Topology
open Filter Set

theorem surfaceGap_eq_zero_of_pressure_step (gap : ℝ → ℝ)
    (pressure : ℕ → ℕ → ℝ → ℝ) (sideError : ℕ → ℝ)
    (sideError_zero : Tendsto sideError atTop (𝓝 0))
    (continuous_gap : ContinuousOn gap (Ioi 1))
    (nonnegative_gap : ∀ h > 1, 0 ≤ gap h)
    (baseline : ∀ w m, 0 ≤ pressure w m 1)
    (monotone_pressure : ∀ w m, MonotoneOn (pressure w m) (Ici 1))
    (pin_layer : ∀ w m h, 1 ≤ h → pressure w (m+1) h ≤ pressure w m 1 + sideError w)
    (slope : ∀ w m h, 1 < h → ∃ d, gap h ≤ d ∧ HasDerivAt (pressure w (m+1)) d h)
    {h : ℝ} (hh : 1 < h) : gap h = 0 := by
  by_contra hne
  have positive : 0 < gap h := (nonnegative_gap h hh).lt_of_ne' hne
  let c := gap h / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have cont := continuous_gap.continuousAt (Ioi_mem_nhds hh)
  have neighborhood : {x : ℝ | c < gap x} ∈ 𝓝 h :=
    cont (Ioi_mem_nhds (by dsimp [c]; linarith))
  obtain ⟨r,hr,in_ball⟩ := Metric.mem_nhds_iff.mp neighborhood
  let b := h + r/2
  have hb : h < b := by dsimp [b]; linarith
  have interval (x : ℝ) (hx : x ∈ Icc h b) : c ≤ gap x := by
    have inside : x ∈ Metric.ball h r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have upper : x ≤ h + r/2 := hx.2
      linarith
    exact (in_ball inside).le
  let gain := c * (b-h)
  have gain_pos : 0 < gain := mul_pos hc (sub_pos.mpr hb)
  have small : ∀ᶠ w in atTop, sideError w < gain / 2 :=
    sideError_zero.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨w,hw⟩ := small.exists
  have growth (m : ℕ) : pressure w (m+1) h + gain ≤ pressure w (m+1) b := by
    let f (x : ℝ) := pressure w (m+1) x - c*x
    have deriv (x : ℝ) (hx : x ∈ Icc h b) :
        ∃ d, 0 ≤ d ∧ HasDerivAt f d x := by
      obtain ⟨d,hd,diff⟩ := slope w m x (hh.trans_le hx.1)
      refine ⟨d-c,sub_nonneg.mpr ((interval x hx).trans hd),?_⟩
      have linear : HasDerivAt (fun y : ℝ => c*y) c x := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul c
      exact diff.sub linear
    have mono : MonotoneOn f (Icc h b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc h b)
      · intro x hx
        obtain ⟨_,_,hd⟩ := deriv x hx
        exact hd.continuousAt.continuousWithinAt
      · intro x hx
        obtain ⟨_,_,hd⟩ := deriv x (interior_subset hx)
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx
        obtain ⟨_,hd,diff⟩ := deriv x (interior_subset hx)
        rwa [diff.deriv]
    have ends := mono ⟨le_rfl,hb.le⟩ ⟨hb.le,le_rfl⟩ hb.le
    dsimp [f,gain] at ends ⊢
    linarith
  let step := gain - sideError w
  have step_pos : 0 < step := by dsimp [step]; linarith
  have decrease (m : ℕ) : pressure w (m+1) 1 ≤ pressure w m 1 - step := by
    have lo := monotone_pressure w (m+1) (show (1:ℝ) ∈ Ici 1 from le_rfl) hh.le hh.le
    have top := pin_layer w m b (hh.le.trans hb.le)
    dsimp [step]
    linarith [growth m]
  have accumulated (m : ℕ) : pressure w m 1 ≤ pressure w 0 1 - (m : ℝ)*step := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [decrease m]
  obtain ⟨m,hm⟩ := exists_nat_gt (pressure w 0 1 / step)
  have exceeds := (div_lt_iff₀ step_pos).mp hm
  linarith [baseline w m, accumulated m]

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingSurfaceWettingPressure

-- P1 SOURCE PaperA.NativeStrictHotEncodingLoss block
/-
module

public import PaperA.NativeStrictHotFiberGap
import Mathlib.Analysis.Matrix.PosDef

/-! The strict-hot encoder-independent deadline for the actual physical
heat-bath evolution (VI.3). -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped ComplexOrder Matrix
open PaperA.FK.SlabEnlargement PaperA.Ising.Xi PaperA.PauliSlabScan PaperA.PauliCommonDeadline
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.ThermalFrameBridge
open PaperA.NativeSyndromeResolution
open PaperA.QuantumChannels PaperA.DiamondNorm PaperA.EntanglementWitness
open PaperA.MeasurePrepare PaperA.SyndromePreparation PaperA.DaviesComparison

/-- The native measure-and-prepare comparison is trace preserving and
positive with every reference, including on unnormalized positive inputs. -/
private theorem native_comparison_isChannel {L : ℕ} [NeZero L]
    (hL : 5 ≤ L) (w γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    IsChannel (nativeComparisonMap hL w γ t) := by
  classical
  refine ⟨measurePrepare_trace _ _ (nativeSyndromeProjectors_complete hL)
    (preparedState_trace hL w γ t), ?_⟩
  intro d Y hY
  by_cases hZero : Y = 0
  · rw [hZero, map_zero]
    exact .zero
  obtain ⟨mass, hm, hMass⟩ := (RCLike.nonneg_iff_exists_ofReal (K := ℂ)).mp hY.trace_nonneg
  change (mass : ℂ) = Matrix.trace Y at hMass
  have hMassNZ : mass ≠ 0 := by
    intro hz
    exact hZero (hY.trace_eq_zero_iff.mp (by simpa only [hz, Complex.ofReal_zero] using hMass.symm))
  let Z := ((mass⁻¹ : ℝ) : ℂ) • Y
  have hZ : Z.PosSemidef := hY.smul (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hm))
  have hZTrace : Matrix.trace Z = 1 := by
    dsimp only [Z]
    rw [Matrix.trace_smul, smul_eq_mul, ← hMass, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hMassNZ, Complex.ofReal_one]
  have hBack : (mass : ℂ) • Z = Y := by
    dsimp only [Z]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hMassNZ, Complex.ofReal_one, one_smul]
  rw [← hBack, map_smul]
  exact (separable_posSemidef
    (nativeComparisonMap_entanglementBreaking hL w γ t hγ ht d Z hZ hZTrace)).smul
      (RCLike.ofReal_nonneg.mpr hm)

/-- The physical comparison channel witnesses the diamond approximation
uniformly over all encoding and recovery dimensions. -/
theorem native_strict_hot_encoder_independent_loss {w : ℝ} (hw : 0 < w)
    (hot : w < plusCriticalPenalty) :
    ∃ (k ell rMin : ℕ) (c : ℝ),
      AdmissibleTriple (2 * Real.exp (-w) / (1 + Real.exp (-w))) k c rMin ∧
      ∃ L₀ : ℕ,
        let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell+1)^2 * k^2)
        let C := commonDeadlineConstant w A
        let p := filmGammaExponent k w c + 4
        0 < C ∧ 0 ≤ p ∧
        ∀ L ≥ L₀, ∀ [NeZero L], ∃ hL : 5 ≤ L,
          ∀ γ > 0, ∀ (HLS : NativeOperator L), HLS ∈ nativeStabilizerAlgebra hL → HLSᴴ = HLS →
            ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ t ≥ C * γ⁻¹ * (L : ℝ)^p * (1 + Real.log (2 / δ)),
              (IsChannel (nativeComparisonMap hL w γ t) ∧
                IsEntanglementBreaking (nativeComparisonMap hL w γ t) ∧
                diamondNorm (nativeEvolutionMap hL w γ HLS t - nativeComparisonMap hL w γ t) ≤ δ) ∧
              ∀ (m : ℕ), 2 ≤ m →
                ∀ (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] NativeOperator L), IsChannel E →
                  ∀ (D : NativeOperator L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ), IsChannel D →
                    2 * (1 - (m : ℝ)⁻¹) - δ ≤
                      diamondNorm (D.comp ((nativeEvolutionMap hL w γ HLS t).comp E) - LinearMap.id) := by
  obtain ⟨k, ell, rMin, c, triple, L₀, hA, hr, fiber⟩ := native_strict_hot_heat_bath_fiber_gap hw hot
  let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell+1)^2 * k^2)
  let C := commonDeadlineConstant w A
  let r := filmGammaExponent k w c
  have hLogW : 0 ≤ Real.log (1 + Real.exp w) := Real.log_nonneg (by linarith [Real.exp_pos w])
  have hC : 0 < C := by
    apply lt_of_lt_of_le _ (le_max_left _ _)
    positivity [hA, hLogW]
  refine ⟨k, ell, rMin, c, triple, L₀, hC, add_nonneg hr (by norm_num), ?_⟩
  intro L above inst
  obtain ⟨hL, gap⟩ := fiber L above
  refine ⟨hL, ?_⟩
  intro γ hγ HLS ha hs δ hδ0 hδ1 t ht
  have hSize : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hSizeOne : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hLog : 0 ≤ Real.log (2 / δ) := (Real.log_pos ((lt_div_iff₀ hδ0).mpr (by linarith))).le
  have hPoly : (L : ℝ)^4 + Real.log (2 / δ) ≤ (L : ℝ)^4 * (1 + Real.log (2 / δ)) := by
    rw [mul_add, mul_one]
    exact add_le_add (le_refl _) (le_mul_of_one_le_left hLog (one_le_pow₀ hSizeOne))
  have hPower : (L : ℝ)^(r+4) = (L : ℝ)^r * (L : ℝ)^4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_add hSize, Real.rpow_natCast]
  change C * γ⁻¹ * (L : ℝ)^(r+4) * (1 + Real.log (2 / δ)) ≤ t at ht
  have deadline : commonDeadline L w γ A r δ ≤ t := by
    calc
      _ ≤ C * γ⁻¹ * (L : ℝ)^r * ((L : ℝ)^4 + Real.log (2 / δ)) :=
        commonDeadline_le_polynomial L (by omega) w γ A r δ hγ hA hr hδ0 hδ1
      _ ≤ C * γ⁻¹ * (L : ℝ)^r * ((L : ℝ)^4 * (1 + Real.log (2 / δ))) :=
        mul_le_mul_of_nonneg_left hPoly (by positivity [hC])
      _ = C * γ⁻¹ * (L : ℝ)^(r+4) * (1 + Real.log (2 / δ)) := by rw [hPower]; ring
      _ ≤ t := ht
  have ht0 : 0 ≤ t := (by positivity [hC, hLog] : 0 ≤
    C * γ⁻¹ * (L : ℝ)^(r+4) * (1 + Real.log (2 / δ))).trans ht
  obtain ⟨V, hV, hCode⟩ := exists_nativeCodeIsometry hL
  obtain ⟨physical, recover⟩ := native_common_deadline_of_polynomial_gap hL w γ A r hw hγ hA
    (gap γ hγ).1 HLS ha hs V hV hCode (canonicalR1BFullData hL) δ hδ0 hδ1 t deadline
  exact ⟨⟨native_comparison_isChannel hL w γ t hγ.le ht0,
    nativeComparisonMap_entanglementBreaking hL w γ t hγ.le ht0, physical⟩,
    fun m hm => recover m (by omega)⟩

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.NativeStrictHotEncodingLoss

-- P1 SOURCE PaperA.SlabFineCellBad block
/-
module

public import PaperA.SlabFineSamplingEdges
public import PaperA.FKHaloJointBad

/-! Appendix U's joint bad-site estimate on a real balanced cell, from
uniform control of the local test with arbitrary exterior identifications. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical
open PaperA.FK PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.ContractibleCell

variable {L ell k s h : ℕ} [NeZero L]
variable (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (v : CoarseVertex (L / ell))
variable (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (hk : 0 < k) (hproper : k < L)

local notation "Cell" => gridCellArcs j hk hproper hℓ hsize (B, v)
local notation "Raw" => BoxEdge (slabKind j) Cell
local notation "CellGraph" => boxGraph hL (slabKind j) Cell
local notation "Site" => GridFineSite L ell s h v
local notation "Embed" => gridFineHaloEmbedding hL j B v hℓ hsize hk hproper

set_option maxHeartbeats 450000 in
/-- For the actual free-FK/sprinkling pair in one balanced cell, a local
failure bound `b^D` on every induced halo gives `b^|A|` for any prescribed
fine site set `A`, with the original `D = (2J+1)^2`. -/
theorem gridFineJointBad_of_local_estimates
    (htangent : 2 * s + 3 ≤ ell) (htrans : 2 * s + 3 ≤ k)
    (J : ℕ) (hs : 0 < s) (hh : 0 < h) (hJ : 4 * s ≤ h * J)
    (p₀ σ : ℝ) (hp : 0 < p₀ ∧ p₀ < 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (fails : ∀ u : Site, Finset {f // f ∈ Set.range (Embed u).edge} →
      Finset {f // f ∈ Set.range (Embed u).edge} → Prop)
    (hLocal : ∀ (u : Site) fixed, let inside := (· ∈ Set.range (Embed u).edge)
      eventMass (fun x : Finset {f // inside f} × Finset {f // inside f} =>
        graphLaw (inducedHaloGraph CellGraph inside fixed) (fun _ => p₀) x.1 * bernoulliMass σ x.2)
        (fun x => fails u x.1 x.2) ≤ b ^ ((2 * J + 1)^2))
    (A : Finset Site) :
    let bad (u : Site) (x : Finset Raw × Finset Raw) :=
      let inside := (· ∈ Set.range (Embed u).edge)
      fails u (restrictTo inside x.1) (restrictTo inside x.2)
    eventMass (fun x : Finset Raw × Finset Raw => graphLaw CellGraph (fun _ => p₀) x.1 * bernoulliMass σ x.2)
      (allBad bad A) ≤ b ^ A.card := by
  have hself (u : Site) : u ∈ fineHaloNeighbors J u :=
    (mem_fineHaloNeighbors J u u).mpr ⟨⟨Nat.le_add_right .., Nat.le_add_right ..⟩,
      ⟨Nat.le_add_right .., Nat.le_add_right ..⟩⟩
  have hsymm (u z : Site) (hu : u ∈ fineHaloNeighbors J z) : z ∈ fineHaloNeighbors J u := by
    obtain ⟨h₀, h₁⟩ := (mem_fineHaloNeighbors J z u).mp hu
    exact (mem_fineHaloNeighbors J u z).mpr ⟨⟨h₀.2, h₀.1⟩, ⟨h₁.2, h₁.1⟩⟩
  let Edge (u : Site) := {e : Raw // gridFineHaloHit hL j B v hℓ hsize hk hproper u e}
  let hEdge (u : Site) : Fintype (Edge u) := inferInstanceAs (Fintype {e : Raw // gridFineHaloHit hL j B v hℓ hsize hk hproper u e})
  have hbase := @paired_joint_bad_le_of_induced_halos (BoxVertex Cell) Raw inferInstance CellGraph
    Site inferInstance (fun _ => BoxVertex Cell) Edge hEdge
    (gridFineHaloGraph hL j B v hℓ hsize hk hproper) Embed (fun _ => p₀) (fun _ => hp) σ hσ fails
    (fineHaloNeighbors J) ((2 * J + 1)^2) b hb₀ hb₁ hself hsymm (fineHaloNeighbors_card_le J)
    (gridFineHalo_ranges_disjoint hL j B v hℓ hsize hk hproper htangent htrans J hs hh hJ)
  refine hbase ?_ A
  intro u fixed
  dsimp only [Function.comp_def]
  refine (le_of_eq ?_).trans (hLocal u fixed)
  let inside := (· ∈ Set.range (Embed u).edge)
  let LocalEdge := {f : Raw // inside f}
  exact congrArg₂ (fun (I : Fintype (Finset LocalEdge × Finset LocalEdge)) (J : Fintype LocalEdge) =>
    @eventMass _ I (fun x => @graphLaw _ _ J (inducedHaloGraph CellGraph inside fixed) (fun _ => p₀) x.1 *
      @bernoulliMass _ J σ x.2) (fun x => fails u x.1 x.2)) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineCellBad

-- P1 SOURCE PaperA.SlabFineHaloScale block
/-
module

public import PaperA.SlabFineHaloComparison
public import PaperA.SlabFineMicroscopicScale

/-! Select one microscopic scale for all balanced cells before fixing
the slab thickness, cell width, or period. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Topology
open Filter PaperA.FK PaperA.FK.AnnularHalving PaperA.FK.LocalArmDensity
open PaperA.Ising.FreeLatticeBox PaperA.PauliSlabPotential PaperA.PauliSlabScan

set_option maxHeartbeats 1800000 in
/-- The deletion degree fixes the target error first. The same chosen
suitable radius then works for all physical cells and all exterior
partitions of their sampling halos. -/
theorem exists_gridUniformFineHaloFailure_of_uniform_free_arm {a p σ : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hp : 0 < p ∧ p < 1) (hσ : 0 < σ ∧ σ ≤ 1)
    (free : ∀ t₀ : ℕ, ∃ t ≥ t₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ a * (t : ℝ) →
      1 - Real.exp (-(a * (m : ℝ)^3)) ≤ graphEvent (boxGraph t) (fun _ => p)
        (FreeArm t m ⌊a * (t : ℝ)⌋₊)) :
    ∃ (s R h J : ℕ), 0 < h ∧ R ≤ s ∧ 32 * h ≤ R ∧ 4 * s ≤ h * J ∧
      ∀ (k L ell r : ℕ) [NeZero L] (g : MacroScanGeometry L ell r)
          (hthick : 2 * s + 3 ≤ k) (hwidth : 2 * s + 3 ≤ ell)
          (hL : 5 ≤ L) (hproper : k < L) (j : SlabDirection),
        g.GridUniformFineHaloFailure hL (by omega : 0 < k) hproper j s R h J p σ := by
  let δ := a / 8
  let J := ⌈512 / δ⌉₊ + 20
  let ε := (1 / (2 : ℝ)^512) ^ ((2 * J + 1)^2)
  let C := 1 + 6/a
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := le_add_of_nonneg_right (div_nonneg (by norm_num) ha.le)
  have hcubed : C ≤ C^3 := by
    rw [show C^3 = C + C*(C-1)*(C+1) by ring]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hC₁)) (by positivity))
  have aC : a * C = a + 6 := by dsimp [C]; field_simp
  have hlarge : 6 ≤ a * C^3 := (by rw [aC]; linarith : 6 ≤ a * C).trans
    (mul_le_mul_of_nonneg_left hcubed ha.le)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have twice : Tendsto (fun t : ℕ => 2*t) atTop atTop :=
    tendsto_atTop_mono (f := fun t : ℕ => t) (by intro t; omega) tendsto_id
  have small : ∀ᶠ t : ℕ in atTop, suitableUniquenessBound C (2*t) < ε :=
    ((tendsto_suitableUniquenessBound_zero hC).comp twice).eventually (gt_mem_nhds hε)
  have estimate := eventually_suitableUniqueness_inducedHalo_le.{0} ha ha₁ hC hlarge hσ.1 hσ.2
  have spacing := twice.eventually (eventually_densitySpacing_le_eighth ha hC)
  obtain ⟨minimum, recent⟩ := eventually_atTop.mp (small.and (spacing.and estimate))
  obtain ⟨t, ht, arm⟩ := free (max minimum ⌈512 / δ⌉₊)
  obtain ⟨error, mesh, uniform⟩ := recent t ((le_max_left _ _).trans ht)
  let s := 2*t
  let R := ⌊δ * (s : ℝ)⌋₊
  let h := R/32
  let m := densitySpacing C s
  have hs : 512/δ ≤ (s : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans (ht.trans (by dsimp [s]; omega))))
  obtain ⟨_, _, hh, hJ, hR, hRh, _⟩ := fineMicroscopic_parameters δ hδ hδ₁ s hs 0
  have hmesh : 0 < m ∧ m ≤ R/8 := mesh
  have radius : 3*R ≤ ⌊a * (t : ℝ)⌋₊ := (doubledCube_radius_geometry ha.le ha₁ t).2
  have hsize : m ≤ ⌊a * (t : ℝ)⌋₊ := by omega
  have hsizeR : (m : ℝ) ≤ a * (t : ℝ) :=
    (Nat.cast_le.mpr hsize).trans (Nat.floor_le (by positivity))
  have bound := arm m hmesh.1 hsizeR
  refine ⟨s, R, h, J, hh, hR, hRh, hJ, ?_⟩
  intro k L ell r _ g hthick hwidth hL hproper j
  have hk : 0 < k := by omega
  refine g.gridUniformFineHaloFailure_of_induced_uniqueness hL hk hproper hwidth hthick
    hh hRh hR j ⟨hp.1.le, hp.2.le⟩ ⟨hσ.1.le, hσ.2⟩ ?_
  intro i z fixed
  dsimp only
  let halo := gridFineHaloEmbedding hL j i.1 i.2 g.cell_pos g.cell_size hk hproper z
  let host := fineLatticeEmbedding hL j i.1 i.2 g.cell_pos g.cell_size hk hproper hwidth hthick z
  exact (uniform halo host (fineLatticeEmbedding_edge_mem_halo hL j i.1 i.2 g.cell_pos g.cell_size
    hk hproper hwidth hthick z) ⟨hp.1.le, hp.2.le⟩ bound fixed).trans error.le

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineHaloScale

-- P1 SOURCE PaperA.SlabFineHotParameters block
/-
module

public import PaperA.FKWiredInfiniteLaw
public import PaperA.OrderedCriticalPlusExistence
public import PaperA.RelayPaperStrictCold
public import PaperA.SlabFineAllSizes

/-! The strict-hot FK parameter window and compatibility of the final
logarithmic killed-form mesh with an inherited Appendix I network triple. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open PaperA.FK PaperA.FK.SlabEnlargement PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi
open PaperA.PauliKilledReduction PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.ThermalFrame PaperA.ThermalDynamics

local notation "threshold[" w "]" => 2 * Real.exp (-w) / (1 + Real.exp (-w))

/-- The strict-hot penalty puts the physical FK intensity strictly above
the infinite wired critical probability and strictly below one. -/
theorem strict_hot_wired_intensity {w : ℝ} (hw : 0 < w) (hot : w < plusCriticalPenalty) :
    wiredInfiniteCriticalProbability < threshold[w] ∧ threshold[w] < 1 := by
  let β := plusCriticalCoupling
  let x := Real.tanh β
  have hβ : 0 < β := plusCriticalCoupling_pos
  have hx : 0 < x := by
    change 0 < Real.tanh β
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have activity : x < Real.exp (-w) := by
    change w < -Real.log x at hot
    exact (Real.exp_log hx).symm.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hu := Real.exp_pos (-w)
  have hu₁ := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hx₀ : 0 < 1 + x := by linarith
  have hu₀ : 0 < 1 + Real.exp (-w) := by linarith
  have hcritical : wiredInfiniteCriticalProbability = 2 * x / (1 + x) := by
    rw [wiredInfiniteCriticalProbability_eq_wiredCubeCriticalProbability,
      wiredCubeCriticalProbability_eq_isingBondIntens positivePlusCouplings_nonempty]
    exact (fk_parameter_tanh (fun _ : Unit => β) ()).symm
  refine ⟨?_, (div_lt_one hu₀).mpr (by linarith)⟩
  rw [hcritical, div_lt_div_iff₀ hx₀ hu₀]
  nlinarith only [activity]

set_option maxHeartbeats 1500000 in
/-- Enlarge the inherited slab to hold the selected fine cube, and
retain admissibility after fixing the final decay and minimum mesh size. -/
theorem exists_logarithmic_killed_with_admissible_triple
    (k₀ r₀ s R h J : ℕ) {w p₀ p₁ c₀ : ℝ} (hw : 0 < w)
    (hp₀ : 0 < p₀) (h₁ : p₀ < p₁) (h₂ : p₁ < threshold[w])
    (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R) (hJ : 4 * s ≤ h * J)
    (inherited : AdmissibleTriple threshold[w] k₀ c₀ r₀)
    (localBound : ∀ (L ell r : ℕ) [NeZero L] (g : MacroScanGeometry L ell r)
      (_ : 2 * s + 3 ≤ ell) (hL : 5 ≤ L) (hproper : max k₀ (2 * s + 3) < L) (j : SlabDirection),
        g.GridUniformFineHaloFailure hL (by omega : 0 < max k₀ (2 * s + 3)) hproper
          j s R h J p₀ ((p₁ - p₀) / 2)) :
    let k := max k₀ (2 * s + 3)
    ∃ (ell rMin : ℕ) (c : ℝ), r₀ ≤ rMin ∧ AdmissibleTriple threshold[w] k c rMin ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ [NeZero L],
        let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
        let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
        let p := filmGammaExponent k w c
        ∃ (g : MacroScanGeometry L ell r) (hL : 5 ≤ L) (hproper : k < L),
          rMin ≤ r ∧ 0 < A ∧ 0 ≤ p ∧ ∀ (j : SlabDirection) (γ : ℝ), 0 ≤ γ →
            ∀ f : Syndrome (L := L) → ℝ,
              (γ / (A * (L : ℝ) ^ p)) * syndromeWeightedNormSq w f ≤
                syndromeDirichletForm hL w γ f + filmGamma L k r w γ * syndromePotentialForm w
                  (physicalAveragedSlabPotential hL (by omega : 0 < k) hproper
                    r g.mesh_pos g.mesh_short w j) f := by
  let k := max k₀ (2 * s + 3)
  dsimp only
  have hthick : 2 * s + 3 ≤ k := le_max_right _ _
  obtain ⟨ell, c, hc, hcc, L₁, killed⟩ :=
    exists_logarithmic_killed_of_uniform_fine_halo k s R h J hthick hh hR hRh hJ
      w p₀ p₁ c₀ hw hp₀ h₁ h₂ inherited.2.1 localBound
  let rMin := max r₀ ⌈Real.log 2 / seamDecay ell⌉₊
  have hmin : r₀ ≤ rMin := le_max_left _ _
  have hu := Real.exp_pos (-w)
  have hu₁ := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hpstar : 0 ≤ threshold[w] ∧ threshold[w] ≤ 1 :=
    ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have admissible := admissibleTriple_enlarge hpstar inherited (le_max_left k₀ (2 * s + 3)) hc hcc hmin
  obtain ⟨L₂, mesh⟩ := exists_logarithmicMesh_sizes c hc rMin
  refine ⟨ell, rMin, c, hmin, admissible, max L₁ L₂, fun L hL _ => ?_⟩
  obtain ⟨g, hL₅, hproper, hA, hp, estimate⟩ := killed L ((le_max_left _ _).trans hL)
  have hreach := (le_max_right 20 rMin).trans (mesh L ((le_max_right _ _).trans hL)).1
  exact ⟨g, hL₅, hproper, hreach, hA, hp, estimate⟩

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineHotParameters

-- P1 SOURCE PaperA.SlabFineMicroscopicScale block
/-
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

/-! The microscopic spacing and the dependent-site degree are chosen
in the order used in Appendices I and U. -/

@[expose] public section
namespace PaperA.NativeCellGap

/-- The separation parameter and the degree depend only on `δ`.
Every sufficiently large suitable `s` then supplies the required radius,
fine spacing, and free transverse thickness. -/
theorem fineMicroscopic_parameters (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (s : ℕ)
    (hs : 512 / δ ≤ (s : ℝ)) (k₀ : ℕ) :
    let J := ⌈512 / δ⌉₊ + 20
    let R := ⌊δ * (s : ℝ)⌋₊
    let h := R / 32
    let k := max k₀ (2 * s + 3)
    511 ≤ R ∧ δ * (s : ℝ) / 128 ≤ (h : ℝ) ∧
      0 < h ∧ 4 * s ≤ h * J ∧ R ≤ s ∧ 32 * h ≤ R ∧ 2 * s + 3 ≤ k := by
  dsimp only
  let J := ⌈512 / δ⌉₊ + 20
  let R := ⌊δ * (s : ℝ)⌋₊
  let h := R / 32
  change 511 ≤ R ∧ δ * (s : ℝ) / 128 ≤ (h : ℝ) ∧
    0 < h ∧ 4 * s ≤ h * J ∧ R ≤ s ∧ 32 * h ≤ R ∧ 2 * s + 3 ≤ max k₀ (2 * s + 3)
  have size : 512 ≤ δ * (s : ℝ) := by
    have h := (div_le_iff₀ hδ).mp hs
    rwa [mul_comm] at h
  have floorUpper : δ * (s : ℝ) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  have floorLower : (R : ℝ) ≤ δ * (s : ℝ) := Nat.floor_le (by positivity)
  have hRlarge : 511 ≤ R := by
    exact_mod_cast (show (511 : ℝ) ≤ (R : ℝ) by linarith)
  have hRs : R ≤ s := by
    have bound := mul_le_mul_of_nonneg_right hδ₁ (Nat.cast_nonneg s)
    rw [one_mul] at bound
    exact_mod_cast floorLower.trans bound
  have hdivUpper : R < 32 * h + 32 := by dsimp [h]; omega
  have hdivLower : 32 * h ≤ R := by dsimp [h]; omega
  have hdivUpper' : (R : ℝ) < 32 * (h : ℝ) + 32 := by exact_mod_cast hdivUpper
  have hlower : δ * (s : ℝ) / 128 ≤ (h : ℝ) := by linarith
  have hJ : 512 / δ ≤ (J : ℝ) := by
    dsimp [J]
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by positivity))
  have separation : 4 * (s : ℝ) ≤ (h : ℝ) * (J : ℝ) := by
    calc
      4 * (s : ℝ) = (δ * (s : ℝ) / 128) * (512 / δ) := by field_simp; ring
      _ ≤ _ := mul_le_mul hlower hJ (by positivity) (by positivity)
  exact ⟨hRlarge, hlower, by dsimp [h]; omega, by exact_mod_cast separation,
    hRs, hdivLower, le_max_right _ _⟩

end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineMicroscopicScale

-- P1 SOURCE PaperA.SlabFineSamplingEdges block
/-
module

public import PaperA.SlabFineHaloGeometry
public import PaperA.ContractibleCellGeometry
public import PaperA.FKSubgraph

/-! Realise the fine sampling domains by the actual incident check edges
of a balanced cell. Disjoint separated halos expose disjoint labels. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.ContractibleCell PaperA.SlabNetworkFilms PaperA.PauliSlabPotential PaperA.PauliSlabScan

variable {L ell k s h : ℕ} [NeZero L]

private theorem nearPort_both_of_unit {r c a b : ℕ} (h₁ : a ≤ b + 1) (h₂ : b ≤ a + 1)
    (h : nearPort r c a ∨ nearPort r c b) : nearPort (r + 1) c a ∧ nearPort (r + 1) c b := by
  rcases h with ⟨ha, ha'⟩ | ⟨hb, hb'⟩ <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem nearPort_min_max_succ (hL : 5 ≤ L) (r c : ℕ) (u : Fin L)
    (hlo : r + 1 ≤ c) (hhi : c + r + 2 ≤ L)
    (hp : nearPort r c (min u (u + 1)).val ∨ nearPort r c (max u (u + 1)).val) :
    nearPort (r + 1) c (min u (u + 1)).val ∧ nearPort (r + 1) c (max u (u + 1)).val := by
  have hsum : (u + 1).val = (u.val + 1) % L := by
    have hone : (1 : Fin L).val = 1 := by
      change ((1 : ℕ) : Fin L).val = 1
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 1 < L)]
    rw [Fin.val_add, hone]
  by_cases hnext : u.val + 1 < L
  · rw [Nat.mod_eq_of_lt hnext] at hsum
    have hle : u ≤ u + 1 := by change u.val ≤ (u + 1).val; omega
    rw [min_eq_left hle, max_eq_right hle, hsum] at hp ⊢
    exact nearPort_both_of_unit (by omega) le_rfl hp
  · have hlast : u.val + 1 = L := by have := u.isLt; omega
    rw [hlast, Nat.mod_self] at hsum
    have hle : u + 1 ≤ u := by change (u + 1).val ≤ u.val; omega
    rw [min_eq_right hle, max_eq_left hle, hsum] at hp ⊢
    rcases hp with ⟨_, hzero⟩ | ⟨hfar, _⟩ <;> omega

private theorem nearPort_bond_endpoints (hL : 5 ≤ L) (e : Bond L) (a : Axis) (r c : ℕ)
    (hlo : r + 1 ≤ c) (hhi : c + r + 2 ≤ L)
    (hp : nearPort r c ((graph L).src e a).val ∨ nearPort r c ((graph L).dst e a).val) :
    nearPort (r + 1) c ((graph L).src e a).val ∧ nearPort (r + 1) c ((graph L).dst e a).val := by
  let d := (bondAnchor e).1
  let x := (bondAnchor e).2
  have he : bondOfAnchor hL d x = e := bondOfAnchor_bondAnchor hL e
  rw [← he, graph_src_bondOfAnchor, graph_dst_bondOfAnchor] at hp ⊢
  by_cases ha : a = d
  · subst a
    simp only [Function.update_self] at hp ⊢
    exact nearPort_min_max_succ hL r c _ hlo hhi hp
  · simp only [Function.update_of_ne ha, or_self] at hp ⊢
    exact nearPort_both_of_unit (by omega) (by omega) (Or.inl hp)

variable (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (v : CoarseVertex (L / ell))
variable (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (hk : 0 < k) (hproper : k < L)

local notation "Cell" => gridCellArcs j hk hproper hℓ hsize (B, v)
local notation "Raw" => BoxEdge (slabKind j) Cell
local notation "Site" => GridFineSite L ell s h v
local notation "G" => boxGraph hL (slabKind j) Cell

/-- A sample uses precisely the physical cell bonds with at least one
endpoint in the ordinary radius-`s` fine cube. -/
def gridFineHaloHit (z : Site) (e : Raw) : Prop :=
  (∀ a, nearPort s (gridFineCenter B v z a) (((G).src e).val (slabAxisFrame j a)).val) ∨
  (∀ a, nearPort s (gridFineCenter B v z a) (((G).dst e).val (slabAxisFrame j a)).val)

def gridFineHaloGraph (z : Site) : Graph (BoxVertex Cell) {e : Raw // gridFineHaloHit hL j B v hℓ hsize hk hproper z e} where
  src e := (G).src e.val
  dst e := (G).dst e.val

def gridFineHaloEmbedding (z : Site) :
    (gridFineHaloGraph hL j B v hℓ hsize hk hproper z).Embedding G where
  vertex := Function.Embedding.refl _
  edge := ⟨Subtype.val, Subtype.val_injective⟩
  src_eq _ := rfl
  dst_eq _ := rfl

theorem mem_gridFineHalo_range (z : Site) (e : Raw) :
    e ∈ Set.range (gridFineHaloEmbedding hL j B v hℓ hsize hk hproper z).edge ↔
      gridFineHaloHit hL j B v hℓ hsize hk hproper z e := by
  constructor
  · rintro ⟨⟨e', he⟩, rfl⟩
    exact he
  · intro he
    exact ⟨⟨e, he⟩, rfl⟩

/-- The incident-bond halo includes the extra endpoint, and both of its
endpoints obey the enlarged radius used for disjointness. -/
theorem gridFineHalo_endpoints (htangent : 2 * s + 3 ≤ ell) (htrans : 2 * s + 3 ≤ k)
    (z : Site) {e : Raw} (he : gridFineHaloHit hL j B v hℓ hsize hk hproper z e) (a : Axis) :
    nearPort (s + 1) (gridFineCenter B v z a) (((G).src e).val (slabAxisFrame j a)).val ∧
    nearPort (s + 1) (gridFineCenter B v z a) (((G).dst e).val (slabAxisFrame j a)).val := by
  have hm := gridFineCenter_margin j B v hℓ hsize hk hproper htangent htrans z a
  have hend := gridCellAxis_end_le_period j B v hℓ hsize hk hproper a
  dsimp only at hm hend
  obtain ⟨hlo, hhi⟩ := hm
  exact nearPort_bond_endpoints hL (boxEdgeBond e) (slabAxisFrame j a) s (gridFineCenter B v z a)
    (by omega) (hhi.trans hend) (he.elim (fun h => Or.inl (h a)) (fun h => Or.inr (h a)))

theorem gridFineHalo_ranges_disjoint (htangent : 2 * s + 3 ≤ ell) (htrans : 2 * s + 3 ≤ k)
    (J : ℕ) (hs : 0 < s) (hh : 0 < h) (hJ : 4 * s ≤ h * J) (z u : Site)
    (hsep : u ∉ fineHaloNeighbors J z) :
    Disjoint (Set.range (gridFineHaloEmbedding hL j B v hℓ hsize hk hproper z).edge)
      (Set.range (gridFineHaloEmbedding hL j B v hℓ hsize hk hproper u).edge) := by
  apply Set.disjoint_left.mpr
  intro e hz hu
  have hz' := (mem_gridFineHalo_range hL j B v hℓ hsize hk hproper z e).mp hz
  have hu' := (mem_gridFineHalo_range hL j B v hℓ hsize hk hproper u e).mp hu
  exact hsep (gridFineHalo_near_of_common_lift B v z u (fun a => (((G).src e).val (slabAxisFrame j a)).val)
    J hs hh hJ (fun a => (gridFineHalo_endpoints hL j B v hℓ hsize hk hproper htangent htrans z hz' a).1)
      (fun a => (gridFineHalo_endpoints hL j B v hℓ hsize hk hproper htangent htrans u hu' a).1))

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineSamplingEdges

-- P1 SOURCE PaperA.SlabFineSeamLifts block
/-
module

public import PaperA.SlabFineBoundarySites
public import PaperA.SlabFineHaloGeometry
public import PaperA.SlabMacroMarkGeometry

/-! Orient the original fine boundary rows in the physical seam frame.
At the closing seam lift just the first coordinate by one period. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabScan

variable {L ell k s h : ℕ} [NeZero L]

abbrev fineCellCount (L ell s h : ℕ) (i : Fin (L / ell)) : ℕ :=
  finePortRowCount (balancedCellWidth L ell i) s h

theorem fineCellCount_pos (L ell s h : ℕ) (i : Fin (L / ell)) : 0 < fineCellCount L ell s h i :=
  Nat.succ_pos _

/-- Put the crossing interval first and the common row interval second. -/
def seamCell {n : ℕ} (dir : Bool) (i q : Fin n) : CoarseVertex n := if dir then (q, i) else (i, q)

/-- The first coordinate's low/high sides are 0 and 1, and those of the
second coordinate are 2 and 3. -/
def seamFacingSide (dir high : Bool) : Fin 4 := if dir then (if high then 3 else 2) else (if high then 1 else 0)

abbrev FineCellSideRow (L ell s h : ℕ) (v : CoarseVertex (L / ell)) (side : Fin 4) :=
  Fin (fineSideRowCount (fineCellCount L ell s h v.1) (fineCellCount L ell s h v.2) side)

def fineCellSideSite (v : CoarseVertex (L / ell)) (side : Fin 4)
    (q : FineCellSideRow L ell s h v side) : GridFineSite L ell s h v :=
  fineSideEmbedding (fineCellCount_pos L ell s h v.1) (fineCellCount_pos L ell s h v.2) side q

omit [NeZero L] in
theorem seamFacingSide_count (d high : Bool) (i q : Fin (L / ell)) :
    fineSideRowCount (fineCellCount L ell s h (seamCell d i q).1)
      (fineCellCount L ell s h (seamCell d i q).2) (seamFacingSide d high) = fineCellCount L ell s h q := by
  cases d <;> cases high <;> rfl

def orientSeamLift (d : Bool) (x : LiftedVertex) : LiftedVertex :=
  if d then x ∘ Equiv.swap (0 : Axis) 1 else x

theorem orientSeamLift_transverse (d : Bool) (x : LiftedVertex) (t : Fin 2) :
    orientSeamLift d x (Fin.natAdd 2 t) = x (Fin.natAdd 2 t) := by
  cases d
  · rfl
  · have h₀ : Fin.natAdd 2 t ≠ (0 : Axis) := by fin_cases t <;> decide
    have h₁ : Fin.natAdd 2 t ≠ (1 : Axis) := by fin_cases t <;> decide
    change x ((Equiv.swap (0 : Axis) 1) (Fin.natAdd 2 t)) = _
    rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁]

theorem project_orientSeamLift (frame : Equiv.Perm Axis) (d : Bool) (x : LiftedVertex) :
    projectLiftedVertex (L := L) (connectorFrame frame d) (orientSeamLift d x) = projectLiftedVertex frame x := by
  cases d
  · rfl
  · funext a
    simp [projectLiftedVertex, connectorFrame, orientSeamLift, Equiv.symm_trans]

/-- The precise fine centre on the chosen facing side, after putting the
crossing coordinate first. The row centre is shared by the two cells. -/
theorem gridFineCenter_facing (B : SlabBlock L k) (d high : Bool) (i q : Fin (L / ell))
    (u : FineCellSideRow L ell s h (seamCell d i q) (seamFacingSide d high)) :
    let c := orientSeamLift d (gridFineCenter B (seamCell d i q)
      (fineCellSideSite (seamCell d i q) (seamFacingSide d high) u))
    c 0 = finePortCenter (balancedCut L ell i.val) s h (if high then fineCellCount L ell s h i - 1 else 0) ∧
      c 1 = finePortCenter (balancedCut L ell q.val) s h u.val ∧
      ∀ t : Fin 2, c (Fin.natAdd 2 t) = (B t).val * k + k / 2 := by
  dsimp only
  refine ⟨?_, ?_, fun t => ?_⟩
  · cases d <;> cases high <;>
      simp [orientSeamLift, gridFineCenter, seamCell, fineCellSideSite, seamFacingSide, fineSideEmbedding] <;> rfl
  · cases d <;> cases high <;>
      simp [orientSeamLift, gridFineCenter, seamCell, fineCellSideSite, seamFacingSide, fineSideEmbedding] <;> rfl
  · rw [orientSeamLift_transverse]
    fin_cases t <;> rfl

def seamPeriodShift (L ell : ℕ) (i : Fin (L / ell)) : ℕ := if i.val + 1 = L / ell then L else 0

/-- Translation at the closing seam takes the next chart's zero cut to
the physical period. Every other interface uses its unshifted next chart. -/
theorem nextBalancedCut_add_seamPeriodShift (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (i : Fin (L / ell)) :
    balancedCut L ell (nextBalancedCell i).val + seamPeriodShift L ell i = balancedCut L ell (i.val + 1) := by
  by_cases h : i.val + 1 = L / ell
  · have hz : (nextBalancedCell i).val = 0 := by
      change (i.val + 1) % (L / ell) = 0
      rw [h, Nat.mod_self]
    rw [seamPeriodShift, if_pos h, hz, h, balancedCut_end L ell hℓ hsize]
    simp [balancedCut]
  · have hi : i.val + 1 < L / ell := by have := i.isLt; omega
    have hz : (nextBalancedCell i).val = i.val + 1 := Nat.mod_eq_of_lt hi
    simp [seamPeriodShift, h, hz]

def shiftSeamLift (amount : ℕ) (x : LiftedVertex) : LiftedVertex := fun a => x a + if a = 0 then amount else 0

@[simp] theorem shiftSeamLift_zeroCoord (amount : ℕ) (x : LiftedVertex) : shiftSeamLift amount x 0 = x 0 + amount := by
  simp [shiftSeamLift]

@[simp] theorem shiftSeamLift_rowCoord (amount : ℕ) (x : LiftedVertex) : shiftSeamLift amount x 1 = x 1 := by
  simp [shiftSeamLift]

@[simp] theorem shiftSeamLift_transverse (amount : ℕ) (x : LiftedVertex) (t : Fin 2) :
    shiftSeamLift amount x (Fin.natAdd 2 t) = x (Fin.natAdd 2 t) := by
  have hn : Fin.natAdd 2 t ≠ (0 : Axis) := by fin_cases t <;> decide
  change x (Fin.natAdd 2 t) + (if Fin.natAdd 2 t = (0 : Axis) then amount else 0) = _
  rw [if_neg hn, Nat.add_zero]

theorem project_shiftSeamLift (frame : Equiv.Perm Axis) (i : Fin (L / ell)) (x : LiftedVertex) :
    projectLiftedVertex (L := L) frame (shiftSeamLift (seamPeriodShift L ell i) x) = projectLiftedVertex frame x := by
  funext a
  obtain ⟨b, rfl⟩ := frame.surjective a
  rw [projectLiftedVertex_frame, projectLiftedVertex_frame]
  by_cases h : i.val + 1 = L / ell <;> by_cases hb : b = 0 <;>
    simp [shiftSeamLift, seamPeriodShift, h, hb, Nat.cast_add]

variable [NeZero (L / ell)]

omit [NeZero L] [NeZero (L / ell)] in
theorem edgeStart_seamCell (e : CoarseEdge (L / ell)) :
    let key := coarseEdgeSeamKey L ell e
    edgeStart e = seamCell key.1 key.2.1 key.2.2 := by
  cases e <;> rfl

omit [NeZero L] in
private theorem nextBalancedCell_val_add (i : Fin (L / ell)) : nextBalancedCell i = i + 1 := by
  apply Fin.ext
  change (i.val + 1) % (L / ell) = (i + 1).val
  rw [Fin.val_add, Fin.val_one', Nat.add_mod i.val 1, Nat.mod_eq_of_lt i.isLt]

theorem edgeEnd_seamCell (e : CoarseEdge (L / ell)) :
    let key := coarseEdgeSeamKey L ell e
    edgeEnd e = seamCell key.1 (nextBalancedCell key.2.1) key.2.2 := by
  cases e <;> simp [coarseEdgeSeamKey, edgeEnd, seamCell, stepX, stepY, nextBalancedCell_val_add] <;> rfl

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineSeamLifts

-- P1 SOURCE PaperA.SlabFineStrictHot block
/-
module

public import PaperA.FKFreeSurfaceThreshold
public import PaperA.SlabFineHaloScale
public import PaperA.SlabFineHotParameters

/-! Appendix U's strict-hot result from the comparison between the
free surface threshold and the wired infinite-volume critical point. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open PaperA.FK.SlabEnlargement PaperA.FK.LocalArmDensity
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi
open PaperA.PauliKilledReduction PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.ThermalFrame PaperA.ThermalDynamics

local notation "threshold[" w "]" => 2 * Real.exp (-w) / (1 + Real.exp (-w))

set_option maxHeartbeats 2100000 in
/-- F.3 with the free-surface input stated as a single infinite-volume
threshold comparison. All scales, constants, and the final admissible
triple are constructed before the period (L) is chosen. -/
theorem exists_strictHot_killed_of_surfaceThreshold_le_wired {w : ℝ} (hw : 0 < w)
    (hot : w < plusCriticalPenalty)
    (surfaceThreshold : freeSurfaceThreshold ≤ wiredInfiniteCriticalProbability) :
    ∃ (k ell rMin : ℕ) (c : ℝ) (hk : 0 < k), AdmissibleTriple threshold[w] k c rMin ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ [NeZero L],
        let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
        let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
        let p := filmGammaExponent k w c
        ∃ (g : MacroScanGeometry L ell r) (hL : 5 ≤ L) (hproper : k < L),
          rMin ≤ r ∧ 0 < A ∧ 0 ≤ p ∧ ∀ (j : SlabDirection) (γ : ℝ), 0 ≤ γ →
            ∀ f : Syndrome (L := L) → ℝ,
              (γ / (A * (L : ℝ) ^ p)) * syndromeWeightedNormSq w f ≤
                syndromeDirichletForm hL w γ f + filmGamma L k r w γ * syndromePotentialForm w
                  (physicalAveragedSlabPotential hL hk hproper
                    r g.mesh_pos g.mesh_short w j) f := by
  let q := threshold[w]
  obtain ⟨hcrit, hq⟩ := strict_hot_wired_intensity hw hot
  change wiredInfiniteCriticalProbability < q at hcrit
  change q < 1 at hq
  obtain ⟨p, hp, hpq, surface⟩ := (freeSurfaceThreshold_lt_iff hq).mp (surfaceThreshold.trans_lt hcrit)
  let p₀ := (max p wiredInfiniteCriticalProbability + q) / 2
  let p₁ := (p₀ + q) / 2
  have hmax : max p wiredInfiniteCriticalProbability < q := max_lt hpq hcrit
  have hp0 : p < p₀ := by dsimp [p₀]; linarith [le_max_left p wiredInfiniteCriticalProbability]
  have h0q : p₀ < q := by dsimp [p₀]; linarith
  have h0 : 0 < p₀ := hp.trans hp0
  have h01 : p₀ < p₁ := by dsimp [p₁]; linarith
  have h1q : p₁ < q := by dsimp [p₁]; linarith
  have surface₀ := surface.mono hp.le (h0q.trans hq).le hp0.le
  obtain ⟨a, ha, ha₁, free⟩ := exists_uniform_free_arm_of_surfaceOrder
    ⟨h0.le, (h0q.trans hq).le⟩ surface₀
  obtain ⟨s, R, h, J, hh, hR, hRh, hJ, localBound⟩ :=
    exists_gridUniformFineHaloFailure_of_uniform_free_arm ha ha₁ ⟨h0, h0q.trans hq⟩
      (σ := (p₁ - p₀) / 2) ⟨by linarith, by linarith⟩ free
  obtain ⟨k₀, c₀, r₀, inherited⟩ :=
    exists_admissibleTriple_of_uniform_free_arm ha ha₁ h0 h0q hq free
  obtain ⟨ell, rMin, c, _, triple, final⟩ :=
    exists_logarithmic_killed_with_admissible_triple k₀ r₀ s R h J hw h0 h01 h1q hh hR hRh hJ
      inherited (fun L ell r _ g hwidth hL hproper j =>
        localBound (max k₀ (2 * s + 3)) L ell r g (le_max_right _ _) hwidth hL hproper j)
  exact ⟨max k₀ (2 * s + 3), ell, rMin, c, by omega, triple, final⟩

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineStrictHot

-- P1 SOURCE PaperA.SlabGridReachedPorts block
/-
module

public import PaperA.SlabMacroGridTail

/-! Choose the active interfaces and their candidates from the actual
first-stage sample. Positive lower coupling mass then supplies the
physical marked network used by the macro tail estimate. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L ell k s R h r : ℕ} [NeZero L] [NeZero (L / ell)]
variable {j : SlabDirection} {B : SlabBlock L k}

/-- Each selected lift really projects to a reached vertex of the
corresponding first-stage connected cell mark. -/
def ReachedPortsInMarks (key : SeamKey L ell) (left right : RootedSlabMark j B) : Prop :=
  ∃ p : ReachedSeamPorts B s R h key,
    ∀ row (hr : row ∈ commonPortRows p.leftRows p.rightRows (finePortTrim s R h)),
      let m := (p.marks row hr).val
      let frame := connectorFrame (slabAxisFrame j) key.1
      (∃ x, x.val = projectLiftedVertex frame m.left ∧ markContains left x) ∧
        (∃ y, y.val = projectLiftedVertex frame m.right ∧ markContains right y)

omit [NeZero (L / ell)] in
private theorem seamFamily_of_reachedPortsInMarks (hL : 5 ≤ L) (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (hw : 2 * s + 3 ≤ ell) (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R)
    (htrim : 32 * finePortTrim s R h ≤ finePortRowCount ell s h)
    (key : SeamKey L ell) (left right : RootedSlabMark j B)
    (hp : ReachedPortsInMarks (s := s) (R := R) (h := h) key left right) :
    ∃ f : SeamConnectorFamily j B s R h key,
      ∀ u : ↥f.rows, markContains left (f.leftEnd u) ∧ markContains right (f.rightEnd u) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨f, hf, he⟩ := exists_seamConnectorFamily hL hℓ hsize j B s R h hw hh hR hRh htrim key p
  refine ⟨f, fun u => ?_⟩
  obtain ⟨⟨x, hx, hmx⟩, ⟨y, hy, hmy⟩⟩ := hp u.val (hf u.property)
  have hl := Subtype.ext ((he u).1.trans hx.symm)
  have hr := Subtype.ext ((he u).2.trans hy.symm)
  exact ⟨hl ▸ hmx, hr ▸ hmy⟩

variable (g : MacroScanGeometry L ell r) (hL : 5 ≤ L) (hk : 0 < k) (hproper : k < L)

local notation "Grid" => GridCell L k ell
local notation "Pair" => GridFirstStagePair j hk hproper g.cell_pos g.cell_size

abbrev GridStageSample (j : SlabDirection) :=
  ∀ i : Option Grid, GridFirstStagePair j hk hproper g.cell_pos g.cell_size i

local notation "Stage" => GridStageSample g hk hproper j

/-- The local part of the proof supplies an open connected mark in each
cell and the reached ports between cells that pass their good tests.
Singleton marks may be used for cells that fail. -/
structure GridReachedMarks (B : SlabBlock L k) (s R h : ℕ) (good : (i : Option Grid) → Pair i → Bool) where
  cellMark : Stage → CoarseVertex (L / ell) → RootedSlabMark j B
  openEdges : ∀ a v, (cellMark a v).edges ⊆
    restrictEdges (slabEdgeEmbedding j B) (g.gridFirstStageChecks hL hk hproper j a)
  rootInCell : ∀ a v, vertexInBalancedCell g.cell_pos g.cell_size (slabAxisFrame j) (cellMark a v).root.val v
  edgesInCell : ∀ a v e, e ∈ (cellMark a v).edges → ∀ z : SlabVertex j B,
    (slabGraph j B).src e = z ∨ (slabGraph j B).dst e = z →
      vertexInBalancedCell g.cell_pos g.cell_size (slabAxisFrame j) z.val v
  ports : ∀ a (e : CoarseEdge (L / ell)),
    good (slabCellSiteEmbedding B (edgeStart e)) (a (slabCellSiteEmbedding B (edgeStart e))) = true →
    good (slabCellSiteEmbedding B (edgeEnd e)) (a (slabCellSiteEmbedding B (edgeEnd e))) = true →
      ReachedPortsInMarks (s := s) (R := R) (h := h) (coarseEdgeSeamKey L ell e)
        (cellMark a (edgeStart e)) (cellMark a (edgeEnd e))

set_option maxHeartbeats 850000 in
/-- From the local first-stage marks, choose all active physical seams
and connector families before the reserved field is revealed. -/
theorem exists_grid_connectors_of_reached_marks
    (hw : 2 * s + 3 ≤ ell) (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R)
    (htrim : 32 * finePortTrim s R h ≤ finePortRowCount ell s h)
    (hW : connectorBandWidth s R h < ell)
    (p₀ σ ζ δ : ℝ) (good : (i : Option Grid) → Pair i → Bool)
    (marks : g.GridReachedMarks hL hk hproper B s R h good) :
    ∃ (J : Stage → Finset (SeamKey L ell)) (f : ∀ a, ∀ i : ↥(J a), SeamConnectorFamily j B s R h i.val),
      ∀ a bad γ, slabSiteStageMass hL j hk hproper g.cell_pos g.cell_size B p₀ σ δ good a (siteFailures bad) *
          seamStageCoupling (J a) (f a) ζ δ (fun i => decide (i ∉ seamFailures L ell bad)) γ ≠ 0 →
        Nonempty (g.PhysicalMacroMarks
          (restrictEdges (slabEdgeEmbedding j B) (g.gridFirstStageChecks hL hk hproper j a ∪ γ))
          (goodMacroSite bad)) := by
  let isGood (a : Stage) (v : CoarseVertex (L / ell)) := good (slabCellSiteEmbedding B v) (a (slabCellSiteEmbedding B v)) = true
  let key := coarseEdgeSeamKey L ell
  let J (a : Stage) := Finset.univ.filter fun i => isGood a (edgeStart (key.symm i)) ∧ isGood a (edgeEnd (key.symm i))
  have hfamily (a : Stage) (i : ↥(J a)) : ∃ f : SeamConnectorFamily j B s R h i.val,
      ∀ u : ↥f.rows, markContains (marks.cellMark a (edgeStart (key.symm i.val))) (f.leftEnd u) ∧
        markContains (marks.cellMark a (edgeEnd (key.symm i.val))) (f.rightEnd u) := by
    have hgood := (Finset.mem_filter.mp i.property).2
    have hp := marks.ports a (key.symm i.val) hgood.1 hgood.2
    change ReachedPortsInMarks _ _ _ at hp
    rw [show coarseEdgeSeamKey L ell (key.symm i.val) = i.val from key.apply_symm_apply i.val] at hp
    exact seamFamily_of_reachedPortsInMarks hL g.cell_pos g.cell_size hw hh hR hRh htrim _ _ _ hp
  choose f hf using hfamily
  refine ⟨J, f, fun a bad γ hweight => ?_⟩
  have hsite {v} (hv : goodMacroSite bad v) : isGood a v := by
    by_contra hn
    have hbad : good (slabCellSiteEmbedding B v) (a (slabCellSiteEmbedding B v)) = false := by
      change ¬ good (slabCellSiteEmbedding B v) (a (slabCellSiteEmbedding B v)) = true at hn
      simpa using hn
    have hz := slabSiteStageMass_forbidden hL j hk hproper g.cell_pos g.cell_size B p₀ σ δ good a
      (siteFailures bad) v (goodMacroSite_has_lower_site bad hv) hbad
    exact hweight (by rw [hz, zero_mul])
  refine g.physicalMacroMarks_of_primitive_support hW (marks.cellMark a) _ γ (marks.openEdges a)
    (marks.rootInCell a) (marks.edgesInCell a) (J a) (f a) ?_ bad ?_ ζ δ (mul_ne_zero_iff.mp hweight).2
  · intro e he u
    have hu := hf a ⟨key e, he⟩ u
    simpa only [Equiv.symm_apply_apply] using hu
  · intro e hstart hend
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change isGood a (edgeStart (key.symm (key e))) ∧ isGood a (edgeEnd (key.symm (key e)))
    rw [Equiv.symm_apply_apply]
    exact ⟨hsite hstart, hsite hend⟩

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabGridReachedPorts

-- P1 SOURCE PaperA.SlabMacroScanGeometry block
/-
module

public import PaperA.SlabScanMacroWindows

/-! The exact one-dimensional windows of the original scan, with the
initial and terminal junctions nested in each long corridor window. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.SlabNetworkFilms

/-- Size conditions for the original scan and the balanced macro-cell grid. -/
structure MacroScanGeometry (L ell r : ℕ) where
  cell_pos : 0 < ell
  cell_size : ell ^ 2 ≤ L
  mesh_pos : 0 < r
  mesh_short : 6 * r < L
  spacing : 1000 * (3 * (ell + 1) + ell + 1) ≤ r

namespace MacroScanGeometry

variable {L ell r : ℕ} (g : MacroScanGeometry L ell r)

def scan : ScanMesh L (L / r) := ScanMesh.atSpacing L r g.mesh_pos g.mesh_short

/-- Start the local lift at the second copy of the physical circle. -/
def center (i : Fin (L / r)) : ℕ := L + g.scan.circle.cut i.val

def span (i : Fin (L / r)) (long : Bool) : ℕ := if long then g.scan.circle.width i else 0

def lower (i : Fin (L / r)) : ℕ := scanWindowLo (g.center i) r

def upper (i : Fin (L / r)) (long : Bool) : ℕ := scanWindowHi (g.center i) r (g.span i long)

def first (i : Fin (L / r)) : ℕ := firstBalancedCutAt g.cell_pos g.cell_size (g.lower i)

def count (i : Fin (L / r)) (long : Bool) : ℕ :=
  balancedWindowCount g.cell_pos g.cell_size (g.lower i) (g.upper i long)

theorem radius_le_center (i : Fin (L / r)) : r / 10 ≤ g.center i := by
  have hr := Nat.div_le_self r 10
  have hs := g.mesh_short
  unfold center
  omega

theorem span_le (i : Fin (L / r)) (long : Bool) : g.span i long ≤ 2 * r := by
  cases long
  · simp [span]
  · have hn : 0 < L / r := Nat.div_pos (by have := g.mesh_short; omega) g.mesh_pos
    exact (CirclePartition.atSpacing_width_bounds L r g.mesh_pos hn i).2.le

theorem window_counts (i : Fin (L / r)) (long : Bool) :
    0 < g.count i long ∧ g.count i long ≤ L / ell ∧
      (r : ℝ) / (100 * ell) ≤ g.count i long ∧ (g.count i long : ℝ) ≤ 10 * r / ell := by
  exact scan_lifted_window_counts g.cell_pos g.cell_size r (g.center i) (g.span i long) g.mesh_short
    (by have := g.spacing; omega) (g.radius_le_center i) (g.span_le i long)

theorem lower_le_upper (i : Fin (L / r)) (long : Bool) : g.lower i ≤ g.upper i long := by
  unfold lower upper scanWindowLo scanWindowHi
  omega

theorem lifted_start_in_window (i : Fin (L / r)) (long : Bool) (a : Fin (g.count i long)) :
    g.lower i ≤ liftedBalancedCut L ell (g.first i + a.val) ∧
      liftedBalancedCut L ell (g.first i + a.val) ≤ g.upper i long := by
  apply (liftedBalancedCut_in_window_iff g.cell_pos g.cell_size _ _ _).mpr
  have hc : g.first i + g.count i long = firstBalancedCutAt g.cell_pos g.cell_size (g.upper i long + 1) :=
    firstBalancedCutAt_add_windowCount g.cell_pos g.cell_size _ _ ((g.lower_le_upper i long).trans (Nat.le_succ _))
  exact ⟨Nat.le_add_right _ _, hc ▸ Nat.add_lt_add_left a.isLt _⟩

theorem first_window_count_le_long (i : Fin (L / r)) : g.count i false ≤ g.count i true := by
  have hh : g.upper i false ≤ g.upper i true := by
    simp [upper, scanWindowHi, span]
  have hr := firstBalancedCutAt_mono g.cell_pos g.cell_size (Nat.add_le_add_right hh 1)
  exact Nat.sub_le_sub_right hr _

variable [NeZero (L / ell)]

def index (i : Fin (L / r)) (long : Bool) (a : Fin (g.count i long)) : Fin (L / ell) :=
  (g.first i + a.val : ℕ)

/-- The initial junction and long corridor use the same local column
index up to the end of the junction. -/
theorem first_window_index_eq (i : Fin (L / r)) (a : Fin (g.count i false)) :
    g.index i true ⟨a.val, a.isLt.trans_le (g.first_window_count_le_long i)⟩ = g.index i false a := rfl

variable [NeZero L]

omit [NeZero (L / ell)] in
theorem center_project (i : Fin (L / r)) : (g.center i : Fin L) = g.scan.circle.start i := by
  simp [center, CirclePartition.start, Nat.cast_add]

omit [NeZero (L / ell)] [NeZero L] in
/-- The lifted next vertex is the canonical one except at the closing
scan interval, where it is shifted by one physical period. -/
theorem lifted_end_eq [NeZero (L / r)] (i : Fin (L / r)) :
    g.center i + g.span i true = g.center (i + 1) ∨
      g.center i + g.span i true = g.center (i + 1) + L := by
  let C := g.scan.circle
  have hl : C.cut i.val ≤ C.cut (i.val + 1) := C.cut_le_next _ i.isLt
  have he : g.center i + g.span i true = L + C.cut (i.val + 1) := by
    change L + C.cut i.val + (C.cut (i.val + 1) - C.cut i.val) = _
    omega
  rw [he]
  by_cases hi : i.val + 1 < L / r
  · left
    change L + C.cut (i.val + 1) = L + C.cut (i + 1).val
    rw [Fin.val_add_one_of_lt' hi]
  · right
    have hend : i.val + 1 = L / r := by have := i.isLt; omega
    have hwrap : i + 1 = 0 := by
      have hh := congrArg (fun z : ℕ => (z : Fin (L / r))) hend
      simpa using hh
    change L + C.cut (i.val + 1) = L + C.cut (i + 1).val + L
    rw [hwrap, Fin.val_zero, hend, C.cut_zero, C.cut_last, add_zero]

omit [NeZero L] in
private theorem end_window_shift [NeZero (L / r)] (i : Fin (L / r)) :
    let low := scanWindowLo (g.center i + g.span i true) r
    let high := scanWindowHi (g.center i + g.span i true) r 0
    balancedWindowCount g.cell_pos g.cell_size low high = g.count (i + 1) false ∧
      (firstBalancedCutAt g.cell_pos g.cell_size low : Fin (L / ell)) = (g.first (i + 1) : Fin (L / ell)) := by
  have hc : scanJunctionHalfWidth r ≤ g.center (i + 1) :=
    (Nat.div_le_self (r / 10) 2).trans (g.radius_le_center _)
  have hlo : scanWindowLo (g.center (i + 1) + L) r = g.lower (i + 1) + L := by
    unfold lower scanWindowLo
    omega
  have hhi : scanWindowHi (g.center (i + 1) + L) r 0 = g.upper (i + 1) false + L := by
    simp [scanWindowHi, upper, span, Nat.add_comm, Nat.add_left_comm]
  dsimp only
  rcases g.lifted_end_eq i with h | h
  · rw [h]
    exact ⟨rfl, rfl⟩
  · rw [h, hlo, hhi, balancedWindowCount_add_period g.cell_pos g.cell_size,
      firstBalancedCutAt_add_period g.cell_pos g.cell_size, Nat.cast_add, Fin.natCast_self, add_zero]
    exact ⟨rfl, rfl⟩

omit [NeZero L] in
/-- The terminal junction is an exact subinterval of the long corridor
columns, including at the closing seam. -/
theorem terminal_window_alignment [NeZero (L / r)] (i : Fin (L / r)) :
    ∃ (offset : ℕ) (hfit : offset + g.count (i + 1) false ≤ g.count i true),
      ∀ a : Fin (g.count (i + 1) false),
        g.index i true ⟨offset + a.val, (Nat.add_lt_add_left a.isLt _).trans_le hfit⟩ =
          g.index (i + 1) false a := by
  let c := g.center i + g.span i true
  let low := scanWindowLo c r
  let high := scanWindowHi c r 0
  have hlo : g.lower i ≤ low := by unfold lower low c scanWindowLo; omega
  have hhi : high ≤ g.upper i true := by dsimp [high, c, upper, scanWindowHi]; omega
  have hlh : low ≤ high + 1 := by dsimp [low, high, scanWindowLo, scanWindowHi]; omega
  obtain ⟨hc, hi⟩ := balancedWindow_subwindow g.cell_pos g.cell_size (g.lower i) (g.upper i true) low high hlo hhi hlh
  obtain ⟨hz, hf⟩ := g.end_window_shift i
  let offset := firstBalancedCutAt g.cell_pos g.cell_size low - g.first i
  change g.first i + offset = firstBalancedCutAt g.cell_pos g.cell_size low at hc
  change offset + balancedWindowCount g.cell_pos g.cell_size low high ≤ g.count i true at hi
  change balancedWindowCount g.cell_pos g.cell_size low high = g.count (i + 1) false at hz
  rw [hz] at hi
  refine ⟨offset, hi, fun a => ?_⟩
  change ((g.first i + (offset + a.val) : ℕ) : Fin (L / ell)) = ((g.first (i + 1) + a.val : ℕ) : Fin (L / ell))
  rw [← Nat.add_assoc, hc, Nat.cast_add, Nat.cast_add, hf]

def arc (i : Fin (L / r)) (long : Bool) : Arc L :=
  if long then g.scan.enlargedArc i else g.scan.vertexArc i

omit [NeZero (L / ell)] in
theorem arc_width (i : Fin (L / r)) (long : Bool) :
    (g.arc i long).width = g.span i long + 2 * (r / 10) := by
  cases long <;> simp [arc, scan, span, ScanMesh.vertexArc, ScanMesh.enlargedArc, ScanMesh.atSpacing]

omit [NeZero (L / ell)] in
theorem arc_start (i : Fin (L / r)) (long : Bool) :
    (g.arc i long).start = ((g.center i - r / 10 : ℕ) : Fin L) := by
  cases long <;>
    change g.scan.circle.start i - (r / 10 : ℕ) = ((g.center i - r / 10 : ℕ) : Fin L) <;>
    apply (sub_eq_iff_eq_add).mpr <;>
    rw [← Nat.cast_add, Nat.sub_add_cancel (g.radius_le_center i), g.center_project i]

/-- Full macro marks at the selected indices are contained in the
corresponding zone or tube of the physical scan. -/
theorem arc_contains_of_mark (i : Fin (L / r)) (long : Bool) (a : Fin (g.count i long)) {x : Fin L}
    (hx : withinCyclicRadius (3 * (ell + 1)) (balancedArc g.cell_pos g.cell_size (g.index i long a)).start x) :
    (g.arc i long).contains x := by
  have hc : (liftedBalancedCut L ell (g.first i + a.val) : Fin L) =
      (balancedArc g.cell_pos g.cell_size (g.index i long a)).start :=
    liftedBalancedCut_project g.cell_pos g.cell_size _
  exact paddedScanArc_contains_mark (g.arc i long) r (g.center i) (g.span i long) _
    (g.radius_le_center i) (scanJunction_radius_budget _ _ _ g.spacing)
    (g.arc_start i long) (g.arc_width i long) (g.lifted_start_in_window i long a) (hc.symm ▸ hx)

end MacroScanGeometry

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabMacroScanGeometry

-- P1 SOURCE PaperA.SlabSeamConnectorFamily block
/-
module

public import PaperA.SlabSeamConnectorGeometry

/-! Choose simultaneous physical connector candidates using only the two
first-stage sets of reached marks of each interface. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Slab
open PaperA.PauliSlabPotential PaperA.PauliSlabGibbs PaperA.PauliSlabScan PaperA.PauliSlabAuxiliary
open PaperA.ThermalDynamics
open PaperA.Ising

variable {L ell k : ℕ} [NeZero L]

abbrev SeamKey (L ell : ℕ) := Bool × Fin (L / ell) × Fin (L / ell)

abbrev SeamPortRow (s h : ℕ) (key : SeamKey L ell) :=
  Fin (finePortRowCount (balancedCellWidth L ell key.2.2) s h)

abbrev SeamPortMarks (s R h : ℕ) (key : SeamKey L ell) (r : SeamPortRow s h key) :=
  FacingPortMarks (balancedCut L ell (key.2.1.val + 1)) (balancedCellWidth L ell key.2.1)
    (finePortCenter (balancedCut L ell key.2.2.val) s h r.val) s R h

/-- Reached rows of the two first-stage components and one chosen lift of each
endpoint mark on every surviving common row. -/
structure ReachedSeamPorts (B : SlabBlock L k) (s R h : ℕ) (key : SeamKey L ell) where
  leftRows : Finset (SeamPortRow s h key)
  rightRows : Finset (SeamPortRow s h key)
  leftMiss : 32 * (Finset.univ \ leftRows).card ≤ 3 * finePortRowCount (balancedCellWidth L ell key.2.2) s h
  rightMiss : 32 * (Finset.univ \ rightRows).card ≤ 3 * finePortRowCount (balancedCellWidth L ell key.2.2) s h
  marks : ∀ r ∈ commonPortRows leftRows rightRows (finePortTrim s R h),
    {m : SeamPortMarks s R h key r // liftedInSlabBlock B m.left ∧ liftedInSlabBlock B m.right}

/-- Selected connector paths in the actual check-edge set of a slab. -/
structure SeamConnectorFamily (j : SlabDirection) (B : SlabBlock L k) (s R h : ℕ) (key : SeamKey L ell) where
  rows : Finset (SeamPortRow s h key)
  leftEnd : ↥rows → SlabVertex j B
  rightEnd : ↥rows → SlabVertex j B
  path : ↥rows → Finset (SlabInternalEdge k j B)
  count : finePortRowCount ell s h / (4 * portSeparationBudget R h) ≤ rows.card
  budget : ∀ u, (path u).card ≤ 32 * (s + 1)
  reach : ∀ u, Reach (slabGraph j B) (path u) (leftEnd u) (rightEnd u)
  disjoint : Pairwise fun u v => Disjoint (path u) (path v)
  inCorridor : ∀ u, ∀ e ∈ path u,
    ((slabGraph j B).src e).val ∈ seamCorridor (slabAxisFrame j) (connectorBandWidth s R h) key ∧
      ((slabGraph j B).dst e).val ∈ seamCorridor (slabAxisFrame j) (connectorBandWidth s R h) key

/-- Build candidate check-edge paths without inspecting the reserved field.
The returned endpoints are the given first-stage marks on the selected rows. -/
theorem exists_seamConnectorFamily (hL : 5 ≤ L) (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (j : SlabDirection) (B : SlabBlock L k) (s R h : ℕ)
    (hw : 2 * s + 3 ≤ ell) (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R)
    (htrim : 32 * finePortTrim s R h ≤ finePortRowCount ell s h)
    (key : SeamKey L ell) (p : ReachedSeamPorts B s R h key) :
    ∃ (f : SeamConnectorFamily j B s R h key) (hf : f.rows ⊆ commonPortRows p.leftRows p.rightRows (finePortTrim s R h)),
      ∀ u : ↥f.rows,
        let m := (p.marks u.val (hf u.property)).val
        (f.leftEnd u).val = projectLiftedVertex (connectorFrame (slabAxisFrame j) key.1) m.left ∧
          (f.rightEnd u).val = projectLiftedVertex (connectorFrame (slabAxisFrame j) key.1) m.right := by
  let st := balancedCut L ell key.2.2.val + s + 1
  obtain ⟨rows, hrows, hcount, hsep⟩ :=
    exists_separatedPortRows p.leftRows p.rightRows (finePortTrim s R h) (finePortRowCount ell s h) R h hh
      (finePortRowCount_mono s h (balancedCellWidth_bounds key.2.2).1) htrim p.leftMiss p.rightMiss st
  let frame := connectorFrame (slabAxisFrame j) key.1
  have hframe (t : Fin 2) : frame (Fin.natAdd 2 t) = transverseAxis (tangentDirection j) t :=
    (connectorFrame_transverse _ key.1 t).trans (slabAxisFrame_transverse j t)
  let m (u : ↥rows) := p.marks u.val (hrows u.property)
  let A (u : ↥rows) := coordinatePathBonds hL frame (m u).val.left (m u).val.right
  have hA (u : ↥rows) : ∀ e ∈ A u, shapeInSlab k j B e.val.shape :=
    fun _ he => coordinatePathBonds_shapesInSlab hL j B frame hframe (m u).property.1 (m u).property.2 he
  let leftEnd (u : ↥rows) : SlabVertex j B :=
    ⟨projectLiftedVertex frame (m u).val.left, projectLiftedVertex_inBlock j B frame hframe (m u).property.1⟩
  let rightEnd (u : ↥rows) : SlabVertex j B :=
    ⟨projectLiftedVertex frame (m u).val.right, projectLiftedVertex_inBlock j B frame hframe (m u).property.2⟩
  let path (u : ↥rows) := slabBondSet j B (A u) (hA u)
  have hbox (u : ↥rows) {z : LiftedVertex}
      (hz : ∀ a, min ((m u).val.left a) ((m u).val.right a) ≤ z a ∧
        z a ≤ max ((m u).val.left a) ((m u).val.right a)) :
      projectLiftedVertex frame z ∈ seamCorridor (slabAxisFrame j) (connectorBandWidth s R h) key ∧
        nearPort R (st + h * u.val.val) (z 1) ∧ z 1 < L := by
    obtain ⟨_, hl, hr⟩ := Finset.mem_filter.mp (hrows u.property)
    exact facingPortMarks_box_in_corridor hℓ hsize (slabAxisFrame j) key.1 key.2.1 key.2.2
      s R h hw hh hR u.val hl hr (m u).val hz
  have hbudget (u : ↥rows) : (path u).card ≤ 32 * (s + 1) := by
    change (slabBondSet j B (A u) (hA u)).card ≤ _
    rw [slabBondSet_card]
    exact (coordinatePathBonds_card_le hL frame _ _).trans
      (facingPortMarks_length_le (m u).val (hw.trans (balancedCellWidth_bounds key.2.1).1)
        (Nat.sub_le _ _) hh hR hRh)
  have hreach (u : ↥rows) : Reach (slabGraph j B) (path u) (leftEnd u) (rightEnd u) :=
    slabBondSet_reach j B (A u) (hA u) _ _ (coordinatePathBonds_reach hL frame _ _)
  have hdis : Pairwise fun u v => Disjoint (path u) (path v) := by
    intro u v huv
    apply slabBondSet_disjoint
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨x, _, hsrc, _, hx, _⟩ := coordinatePathBonds_lifted_endpoints hL frame _ _ he
    obtain ⟨y, _, hsrc', _, hy, _⟩ := coordinatePathBonds_lifted_endpoints hL frame _ _ hf
    obtain ⟨_, hxr, hxL⟩ := hbox u hx
    obtain ⟨_, hyr, hyL⟩ := hbox v hy
    exact no_common_lifted_port_source frame hxr hyr hxL hyL
      (hsep u.val u.property v.val v.property (fun e => huv (Subtype.ext e))) (hsrc.trans hsrc'.symm)
  have hcor (u : ↥rows) (e : SlabInternalEdge k j B) (he : e ∈ path u) :
      ((slabGraph j B).src e).val ∈ seamCorridor (slabAxisFrame j) (connectorBandWidth s R h) key ∧
        ((slabGraph j B).dst e).val ∈ seamCorridor (slabAxisFrame j) (connectorBandWidth s R h) key := by
    have he' := edgeBond_mem_of_mem_slabBondSet j B (A u) (hA u) he
    obtain ⟨x, y, hs, hd, hx, hy⟩ := coordinatePathBonds_lifted_endpoints hL frame _ _ he'
    change (graph L).src (edgeBond e) ∈ _ ∧ (graph L).dst (edgeBond e) ∈ _
    rw [← hs, ← hd]
    exact ⟨(hbox u hx).1, (hbox u hy).1⟩
  exact ⟨⟨rows, leftEnd, rightEnd, path, hcount, hbudget, hreach, hdis, hcor⟩, hrows,
    fun _ => ⟨rfl, rfl⟩⟩

/-- Path supports of different physical interfaces are disjoint, uniformly
over the row choices in the two first-stage components. -/
theorem seamConnectorFamily_disjoint_across (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (j : SlabDirection) (B : SlabBlock L k) (s R h : ℕ)
    (hW : 2 * connectorBandWidth s R h < ell)
    {a b : SeamKey L ell} (hab : a ≠ b)
    (f : SeamConnectorFamily j B s R h a) (g : SeamConnectorFamily j B s R h b)
    (u : ↥f.rows) (v : ↥g.rows) : Disjoint (f.path u) (g.path v) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact Set.disjoint_left.mp (seamCorridor_disjoint hℓ hsize _ hW (slabAxisFrame j) hab)
    (f.inCorridor u e he).1 (g.inCorridor v e hf).1

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabSeamConnectorFamily

-- P1 SOURCE PaperA.SlabSeamPortRows block
/-
module

public import PaperA.FiniteBadEvents
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! Appendix U's common facing rows, trimming, and separated port count. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical
open PaperA.FiniteBadEvents

variable {N : ℕ}

/-- A row is retained when it is reached from both sides and survives both cuts. -/
def commonPortRows (left right : Finset (Fin N)) (trim : ℕ) : Finset (Fin N) :=
  (left ∩ right).filter fun r => trim ≤ r.val ∧ r.val + trim < N

private theorem firstRows_card_le (trim : ℕ) :
    ((Finset.univ : Finset (Fin N)).filter fun r => r.val < trim).card ≤ trim := by
  let T := (Finset.univ : Finset (Fin N)).filter fun r => r.val < trim
  let f (r : ↥T) : Fin trim := ⟨r.val.val, (Finset.mem_filter.mp r.property).2⟩
  have hf : Function.Injective f := by
    intro a b h
    have he := congrArg (fun r : Fin trim => r.val) h
    exact Subtype.ext (Fin.ext he)
  simpa using Fintype.card_le_of_injective f hf

private theorem lastRows_card_le (trim : ℕ) :
    ((Finset.univ : Finset (Fin N)).filter fun r => N ≤ r.val + trim).card ≤ trim := by
  let T := (Finset.univ : Finset (Fin N)).filter fun r => N ≤ r.val + trim
  let f (r : ↥T) : Fin trim := ⟨N - 1 - r.val.val, by
    have hr := r.val.isLt
    have h := (Finset.mem_filter.mp r.property).2
    omega⟩
  have hf : Function.Injective f := by
    intro a b h
    have ha := a.val.isLt
    have hb := b.val.isLt
    have he := congrArg Fin.val h
    change N - 1 - a.val.val = N - 1 - b.val.val at he
    exact Subtype.ext (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective f hf

/-- Missing at most `3N/32` rows on each side and trimming at most `N/32`
rows at each end still leaves at least half the face rows. -/
theorem commonPortRows_card (left right : Finset (Fin N)) (trim : ℕ)
    (hl : 32 * (Finset.univ \ left).card ≤ 3 * N)
    (hr : 32 * (Finset.univ \ right).card ≤ 3 * N) (htrim : 32 * trim ≤ N) :
    N ≤ 2 * (commonPortRows left right trim).card := by
  let first := (Finset.univ : Finset (Fin N)).filter fun r => r.val < trim
  let last := (Finset.univ : Finset (Fin N)).filter fun r => N ≤ r.val + trim
  let missing := ((Finset.univ \ left) ∪ (Finset.univ \ right)) ∪ (first ∪ last)
  have hmissing : Finset.univ \ commonPortRows left right trim = missing := by
    ext r
    simp only [commonPortRows, missing, first, last, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_filter, Finset.mem_inter, Finset.mem_union, not_and_or, not_le, not_lt]
  have hc : missing.card ≤ (Finset.univ \ left).card + (Finset.univ \ right).card + (trim + trim) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (firstRows_card_le trim) (lastRows_card_le trim))))
  have htotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (commonPortRows left right trim))
  rw [hmissing, Finset.card_univ, Fintype.card_fin] at htotal
  omega

/-- Twice the rounded row-neighbourhood radius, with the paper's padding. -/
def portSeparationBudget (R h : ℕ) : ℕ := 2 * ⌈((4 * R + 4 : ℕ) : ℝ) / (h : ℝ)⌉₊ + 5

private def nearbyRows (q : ℕ) (u : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun v => u.val ≤ v.val + q ∧ v.val ≤ u.val + q

private theorem nearbyRows_card_le (q : ℕ) (u : Fin N) : (nearbyRows q u).card ≤ 2 * q + 1 := by
  let e : Fin N ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hs : (nearbyRows q u).map e ⊆ Finset.Icc (u.val - q) (u.val + q) := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr h₁, h₂⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_map, Nat.card_Icc] at hc
  omega

/-- Greedy selection gives the original `M*` bound and physical row spacing.
The centre of row `u` has coordinate `start + h * u`. -/
theorem exists_separatedPortRows (left right : Finset (Fin N)) (trim Nstar R h : ℕ)
    (hh : 0 < h) (hstar : Nstar ≤ N) (htrim : 32 * trim ≤ Nstar)
    (hl : 32 * (Finset.univ \ left).card ≤ 3 * N)
    (hr : 32 * (Finset.univ \ right).card ≤ 3 * N) (start : ℕ) :
    ∃ B ⊆ commonPortRows left right trim,
      Nstar / (4 * portSeparationBudget R h) ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
          start + h * u.val + (2 * R + 2) ≤ start + h * v.val ∨
          start + h * v.val + (2 * R + 2) ≤ start + h * u.val := by
  let q := ⌈((4 * R + 4 : ℕ) : ℝ) / (h : ℝ)⌉₊
  let D := portSeparationBudget R h
  have hD : 2 * q + 1 ≤ D := by dsimp [D, portSeparationBudget, q]; omega
  obtain ⟨B, hB, hcount, hsep⟩ := exists_separated_subset (nearbyRows q) D
    (fun u => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩)
    (fun u v hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hu).2).symm⟩)
    (fun u => (nearbyRows_card_le q u).trans hD) (commonPortRows left right trim)
  have hhalf := commonPortRows_card left right trim hl hr (htrim.trans hstar)
  have hcount' := Nat.mul_le_mul_left 2 hcount
  have hbudget : Nstar ≤ B.card * (4 * D) := by
    calc
      _ ≤ 2 * (D * B.card) := hstar.trans (hhalf.trans hcount')
      _ = 2 * (B.card * D) := by rw [Nat.mul_comm D B.card]
      _ ≤ 4 * (B.card * D) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  refine ⟨B, hB, Nat.div_le_of_le_mul (Nat.mul_comm B.card (4 * D) ▸ hbudget), ?_⟩
  have hq : 4 * R + 4 ≤ h * q := by
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    have he : ((4 * R + 4 : ℕ) : ℝ) ≤ (q : ℝ) * (h : ℝ) :=
      (div_le_iff₀ hh').mp (Nat.le_ceil _)
    have he' : ((4 * R + 4 : ℕ) : ℝ) ≤ ((h * q : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, mul_comm] using he
    exact_mod_cast he'
  intro u hu v hv hne
  have hs := hsep u hu v hv hne
  simp only [nearbyRows, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hs
  by_cases huv : u.val ≤ v.val + q
  · have hlt : u.val + q < v.val := hs huv
    have ha := Nat.mul_le_mul_left h hlt.le
    rw [Nat.mul_add] at ha
    exact Or.inl (by omega)
  · have hlt : v.val + q < u.val := Nat.lt_of_not_ge huv
    have ha := Nat.mul_le_mul_left h hlt.le
    rw [Nat.mul_add] at ha
    exact Or.inr (by omega)

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabSeamPortRows
