module

public import PaperA.NativeWarmSourceDefectDecay
public import PaperA.PhysicalSlabReferenceEvent

/-!
# E.4 · Decay of the initialized source

Paper label: sharp:prop:source-decay.

Checked Lean declarations:
- `PaperA.CompletePauliLift.centeredWarmDensity_evolve_bounds`
- `PaperA.CompletePauliLift.centeredWarmDensity_evolve_le_of_defective_form`
- `PaperA.CompletePauliLift.attemptScaledHeatBathForm_le`
- `PaperA.CompletePauliLift.native_warmSourceSlab_defective_form`
- `PaperA.CompletePauliLift.native_warmSourceSlab_decay`
- `PaperA.CompletePauliLift.warmSourceSlabFailureAverage_le_four`
- `PaperA.PauliSlabScan.slabGraph_relabel_intrinsic`
- `PaperA.PauliSlabScan.physicalSlabGraphGood_map_iff`
- `PaperA.PauliSlabScan.physicalSlabBadMass_eq_intrinsic`
- `PaperA.PauliSlabScan.native_warmSource_decay_with_reference`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKBoundaryCollapse block
/-
module

public import PaperA.FKWiringCost

/-! Wire a specified vertex set into one boundary vertex, preserving the
physical edge labels and their FK event probabilities. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped Classical

variable {V E : Type*}

abbrev BoundaryVertex (P : V → Prop) := Unit ⊕ {v : V // ¬ P v}

def boundaryVertex (P : V → Prop) (v : V) : BoundaryVertex P :=
  if h : P v then .inl () else .inr ⟨v,h⟩

theorem boundaryVertex_eq_wired {P : V → Prop} {v : V} (h : P v) :
    boundaryVertex P v = .inl () := by simp [boundaryVertex,h]

theorem boundaryVertex_eq_free {P : V → Prop} {v : V} (h : ¬ P v) :
    boundaryVertex P v = .inr ⟨v,h⟩ := by simp [boundaryVertex,h]

def Graph.collapseBoundary (G : Graph V E) (P : V → Prop) : Graph (BoundaryVertex P) E where
  src e := boundaryVertex P (G.src e)
  dst e := boundaryVertex P (G.dst e)

/-- Ordinary deterministic bonds connecting the specified boundary
vertices to one of their original vertices. -/
def boundaryStar (P : V → Prop) (hub : V) (v : {x : V // P x}) : V × V :=
  (hub,v.val)

private def boundarySpinsEquiv (G : Graph V E) (P : V → Prop) (hub : V) (hhub : P hub)
    [Fintype {v : V // P v}] (η : Finset E) :
    spins (G.addWires (boundaryStar P hub)) (η.disjSum Finset.univ) ≃
      spins (G.collapseBoundary P) η := by
  let H := G.addWires (boundaryStar P hub)
  let J := G.collapseBoundary P
  let read (s : Bits V) : BoundaryVertex P → Bit := Sum.elim (fun _ => s hub) (fun v => s v.val)
  have eval (s : spins H (η.disjSum Finset.univ)) (v : V) : read s.val (boundaryVertex P v) = s.val v := by
    by_cases h : P v
    · rw [boundaryVertex_eq_wired h]
      exact s.property (.inr ⟨v,h⟩) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))
    · rw [boundaryVertex_eq_free h]
      rfl
  let forward (s : spins H (η.disjSum Finset.univ)) : spins J η := ⟨read s.val,by
    intro e he
    change read s.val (boundaryVertex P (G.src e)) = read s.val (boundaryVertex P (G.dst e))
    rw [eval,eval]
    exact s.property (.inl e) (Finset.inl_mem_disjSum.mpr he)⟩
  let backward (s : spins J η) : spins H (η.disjSum Finset.univ) :=
    ⟨s.val ∘ boundaryVertex P,by
      rintro (e | b) he
      · exact s.property e (Finset.inl_mem_disjSum.mp he)
      · change s.val (boundaryVertex P hub) = s.val (boundaryVertex P b.val)
        rw [boundaryVertex_eq_wired hhub,boundaryVertex_eq_wired b.property]⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro s
    apply Subtype.ext
    funext v
    exact eval s v
  · intro s
    apply Subtype.ext
    funext v
    cases v with
    | inl a =>
      cases a
      change s.val (boundaryVertex P hub) = _
      rw [boundaryVertex_eq_wired hhub]
    | inr b =>
      change s.val (boundaryVertex P b.val) = _
      rw [boundaryVertex_eq_free b.property]

private theorem spin_count {U B : Type*} [Fintype U] (G : Graph U B) (η : Finset B) :
    Nat.card (spins G η) = 2 ^ clusters G η := by
  rw [Module.natCard_eq_pow_finrank (K := Bit), Nat.card_zmod, spin_dimension]

variable [Fintype V] [Fintype E]

/-- The boundary hub and its deterministic star may be contracted inside
the sampling law. The event reads the original labels in both models. -/
theorem graphEvent_boundaryStar_eq (G : Graph V E) (P : V → Prop) (hub : V) (hhub : P hub)
    (p : E → ℝ) (A : Finset E → Prop) :
    graphEvent (G.addWires (boundaryStar P hub)) (Sum.elim p (fun _ => 1))
      (fun ω => A ω.toLeft) = graphEvent (G.collapseBoundary P) p A := by
  apply graphEvent_forceWires_eq_of_weight _ _ _ _ _ A
  intro η
  have count := Nat.card_congr (boundarySpinsEquiv G P hub hhub η)
  rw [spin_count,spin_count] at count
  have factor : (2 : ℝ)^clusters (G.addWires (boundaryStar P hub)) (η.disjSum Finset.univ) =
      (2 : ℝ)^clusters (G.collapseBoundary P) η := by exact_mod_cast count
  unfold weight
  rw [factor,Fintype.prod_sum_type]
  simp [bondFactor]

end
end PaperA.FK
-/
-- P1 END PaperA.FKBoundaryCollapse

-- P1 SOURCE PaperA.FKGraphRelabel block
/-
module

public import PaperA.IsingGraphRelabel
public import PaperA.FKBoundaryCollapse

/-! The FK law is unchanged by undirected graph relabeling, including
reflections which reverse the orientation used to name a bond. -/

@[expose] public section
namespace PaperA.Ising.GraphRelabel

noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V E W F : Type*} {G : Graph V E} {H : Graph W F} (i : GraphRelabel G H)

private def componentMap (ω : Finset E) :
    Component G ω → Component H (ω.map i.edge.toEmbedding) := Quot.lift
  (fun v => Quot.mk _ (i.vertex v)) (by
    rintro a b ⟨e,he,rfl,rfl⟩
    have mem := Finset.mem_map_of_mem i.edge.toEmbedding he
    rcases i.ends e with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · exact Quot.sound ⟨i.edge e,mem,hs,hd⟩
    · exact (Quot.sound ⟨i.edge e,mem,hs,hd⟩).symm)

private theorem clusters_map (ω : Finset E) :
    clusters H (ω.map i.edge.toEmbedding) = clusters G ω := by
  let forward := i.componentMap ω
  let backward : Component H (ω.map i.edge.toEmbedding) → Component G ω := Quot.lift
    (fun v => Quot.mk _ (i.vertex.symm v)) (by
      rintro a b ⟨f,hf,rfl,rfl⟩
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hf
      rcases i.ends e with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · exact Quot.sound ⟨e,he,by simp [hs],by simp [hd]⟩
      · exact (Quot.sound ⟨e,he,by simp [hd],by simp [hs]⟩).symm)
  refine (Nat.card_congr (Equiv.mk forward backward ?_ ?_)).symm
  · intro a
    induction a using Quot.inductionOn with
    | _ v =>
      change (Quot.mk _ (i.vertex.symm (i.vertex v)) : Component G ω) = Quot.mk _ v
      rw [i.vertex.symm_apply_apply]
  · intro a
    induction a using Quot.inductionOn with
    | _ v =>
      change (Quot.mk _ (i.vertex (i.vertex.symm v)) : Component H _) = Quot.mk _ v
      rw [i.vertex.apply_symm_apply]

variable [Fintype E] [Fintype F]

private theorem weight_map (q : F → ℝ) (ω : Finset E) :
    weight H q (ω.map i.edge.toEmbedding) = weight G (q ∘ i.edge) ω := by
  unfold weight
  rw [i.clusters_map,← Equiv.prod_comp i.edge]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  simp [bondFactor]

/-- Every event has the same FK mass after transport of its edge labels
and edge parameters. -/
theorem graphEvent_map (q : F → ℝ) (A : Finset F → Prop) :
    graphEvent H q A =
      graphEvent G (q ∘ i.edge) (fun ω => A (ω.map i.edge.toEmbedding)) := by
  have partition_eq : partition H q = partition G (q ∘ i.edge) := by
    unfold partition
    rw [← Equiv.sum_comp i.edge.finsetCongr]
    simp only [Equiv.finsetCongr_apply,i.weight_map]
  unfold graphEvent
  rw [← Equiv.sum_comp i.edge.finsetCongr]
  simp only [Equiv.finsetCongr_apply,graphLaw,partition_eq,i.weight_map]

/-- The probability of a labelled open bond transports with the bond. -/
theorem graphEvent_occupied_map (q : F → ℝ) (e : E) :
    graphEvent H q (fun ω => i.edge e ∈ ω) =
      graphEvent G (q ∘ i.edge) (fun ω => e ∈ ω) := by
  rw [i.graphEvent_map]
  simp only [Finset.mem_map_equiv,i.edge.symm_apply_apply]

omit [Fintype E] [Fintype F] in
/-- Boundary collapse commutes with relabeling if the boundary predicates
select corresponding vertices. -/
def collapseBoundary (Q : V → Prop) (P : W → Prop)
    (compatible : ∀ v, P (i.vertex v) ↔ Q v) :
    GraphRelabel (G.collapseBoundary Q) (H.collapseBoundary P) := by
  let free : {v : V // ¬ Q v} ≃ {w : W // ¬ P w} :=
    i.vertex.subtypeEquiv (fun v => (not_congr (compatible v)).symm)
  let m := Equiv.sumCongr (Equiv.refl Unit) free
  have hv (v : V) : m (boundaryVertex Q v) = boundaryVertex P (i.vertex v) := by
    by_cases h : Q v
    · rw [boundaryVertex_eq_wired h,boundaryVertex_eq_wired ((compatible _).mpr h)]
      rfl
    · rw [boundaryVertex_eq_free h,boundaryVertex_eq_free (fun hp => h ((compatible _).mp hp))]
      rfl
  refine ⟨m,i.edge,?_⟩
  intro e
  change (boundaryVertex P (H.src (i.edge e)) = m (boundaryVertex Q (G.src e)) ∧
      boundaryVertex P (H.dst (i.edge e)) = m (boundaryVertex Q (G.dst e))) ∨
    (boundaryVertex P (H.src (i.edge e)) = m (boundaryVertex Q (G.dst e)) ∧
      boundaryVertex P (H.dst (i.edge e)) = m (boundaryVertex Q (G.src e)))
  simp only [hv]
  exact (i.ends e).imp
    (fun h => ⟨congrArg (boundaryVertex P) h.1,congrArg (boundaryVertex P) h.2⟩)
    (fun h => ⟨congrArg (boundaryVertex P) h.1,congrArg (boundaryVertex P) h.2⟩)

end
end PaperA.Ising.GraphRelabel
-/
-- P1 END PaperA.FKGraphRelabel

-- P1 SOURCE PaperA.FKWiringCost block
/-
module

public import PaperA.FKSubgraph
public import PaperA.IsingSourcePaths
public import Mathlib.Data.Finset.Sum

/-! Finite comparison when additional identifications are imposed by
deterministically open wiring bonds. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical

variable {V E W : Type*}

/-- Add labelled wiring bonds. Parallel bonds are allowed. -/
def Graph.addWires (G : Graph V E) (w : W → V × V) : Graph V (E ⊕ W) where
  src := Sum.elim G.src (fun b => (w b).1)
  dst := Sum.elim G.dst (fun b => (w b).2)

variable [Fintype V] [Fintype E] [Fintype W]

private def wireDifference (G : Graph V E) (w : W → V × V) (η : Finset E) :
    spins G η →ₗ[Bit] (W → Bit) where
  toFun := fun s b => s.val (w b).1 - s.val (w b).2
  map_add' := by
    intro x y
    funext b
    change (x.val (w b).1 + y.val (w b).1) - (x.val (w b).2 + y.val (w b).2) = _
    change _ = (x.val (w b).1-x.val (w b).2) + (y.val (w b).1-y.val (w b).2)
    abel
  map_smul' := by
    intro r x
    funext b
    change r*x.val (w b).1 - r*x.val (w b).2 = r*(x.val (w b).1-x.val (w b).2)
    exact (mul_sub ..).symm

omit [Fintype E] in
private theorem wired_cluster_identity (G : Graph V E) (w : W → V × V) (η : Finset E) :
    Module.finrank Bit (LinearMap.range (wireDifference G w η)) +
      clusters (G.addWires w) (η.disjSum Finset.univ) = clusters G η := by
  let eval := wireDifference G w η
  have equivalent : LinearMap.ker eval ≃ₗ[Bit] spins (G.addWires w) (η.disjSum Finset.univ) :=
    LinearEquiv.ofLinearMap
      { toFun := fun s => ⟨s.val.val, by
          rintro (e | b) he
          · exact s.val.property e (Finset.inl_mem_disjSum.mp he)
          · have zero : eval s.val b = 0 := congrFun (LinearMap.mem_ker.mp s.property) b
            exact sub_eq_zero.mp zero⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      { toFun := fun s => ⟨⟨s.val, fun e he => s.property (.inl e) (Finset.inl_mem_disjSum.mpr he)⟩,
          LinearMap.mem_ker.mpr (by
            funext b
            exact sub_eq_zero.mpr (s.property (.inr b) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))))⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      (by ext; rfl) (by ext; rfl)
  have equation := eval.finrank_range_add_finrank_ker
  rw [equivalent.finrank_eq, spin_dimension, spin_dimension] at equation
  exact equation

omit [Fintype E] in
private theorem wired_cluster_bounds (G : Graph V E) (w : W → V × V) (η : Finset E) :
    clusters (G.addWires w) (η.disjSum Finset.univ) ≤ clusters G η ∧
      clusters G η ≤ clusters (G.addWires w) (η.disjSum Finset.univ) + Fintype.card W := by
  have equation := wired_cluster_identity G w η
  have rank := (LinearMap.range (wireDifference G w η)).finrank_le
  have card : Module.finrank Bit (W → Bit) = Fintype.card W := by
    rw [Module.finrank_pi]
  rw [card] at rank
  omega

omit [Fintype V] in
private theorem weight_missWire_eq_zero (G : Graph V E) (w : W → V × V)
    (p : E → ℝ) (η : Finset E) {γ : Finset W} (h : γ ≠ Finset.univ) :
    weight (G.addWires w) (Sum.elim p (fun _ => 1)) (η.disjSum γ) = 0 := by
  obtain ⟨b,hb⟩ : ∃ b : W, b ∉ γ := by
    by_contra! all
    exact h (Finset.eq_univ_of_forall all)
  have f : bondFactor (Sum.elim p (fun _ => 1)) (η.disjSum γ) (.inr b) = 0 := by
    simp [bondFactor,hb]
  rw [weight,Finset.prod_eq_zero (Finset.mem_univ (.inr b)) f,mul_zero]

omit [Fintype V] in
private theorem weight_fullWire_eq (G : Graph V E) (w : W → V × V) (p : E → ℝ)
    (η : Finset E) :
    weight (G.addWires w) (Sum.elim p (fun _ => 1)) (η.disjSum Finset.univ) =
      (2 : ℝ)^clusters (G.addWires w) (η.disjSum Finset.univ) * ∏ e, bondFactor p η e := by
  unfold weight
  rw [Fintype.prod_sum_type]
  simp [bondFactor]

private theorem weight_fullWire_bounds (G : Graph V E) (w : W → V × V)
    {p : E → ℝ} (hp : admissible p) (η : Finset E) :
    let m := weight (G.addWires w) (Sum.elim p (fun _ => 1)) (η.disjSum Finset.univ)
    m ≤ weight G p η ∧ weight G p η ≤ (2 : ℝ)^Fintype.card W * m := by
  have count := wired_cluster_bounds G w η
  let P := ∏ e : E, bondFactor p η e
  have hP : 0 ≤ P := by
    apply Finset.prod_nonneg
    intro e _
    unfold bondFactor
    split
    · exact (hp e).1
    · exact sub_nonneg.mpr (hp e).2
  have fact : weight (G.addWires w) (Sum.elim p (fun _ => 1)) (η.disjSum Finset.univ) =
      (2 : ℝ)^clusters (G.addWires w) (η.disjSum Finset.univ) * P := weight_fullWire_eq G w p η
  have free : weight G p η = (2 : ℝ)^clusters G η * P := rfl
  dsimp only
  rw [fact,free]
  refine ⟨mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) count.1) hP,?_⟩
  rw [← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (by simpa only [add_comm] using count.2)) hP

omit [Fintype V] in
private theorem sum_only_fullWires (f : Finset (E ⊕ W) → ℝ)
    (miss : ∀ (η : Finset E) (γ : Finset W), γ ≠ Finset.univ → f (η.disjSum γ) = 0) :
    (∑ A, f A) = ∑ η : Finset E, f (η.disjSum (Finset.univ : Finset W)) := by
  rw [← Equiv.sum_comp Finset.sumEquiv.toEquiv.symm, Fintype.sum_prod_type]
  change (∑ η : Finset E, ∑ γ : Finset W, f (η.disjSum γ)) = _
  apply Finset.sum_congr rfl
  intro η _
  rw [Finset.sum_eq_single (Finset.univ : Finset W)]
  · intro γ _ h
    exact miss η γ h
  · simp

omit [Fintype V] in
private theorem graphEvent_fullWires_eq (G : Graph V E) (w : W → V × V)
    (p : E → ℝ) (A : Finset E → Prop) :
    let H := G.addWires w
    let q : E ⊕ W → ℝ := Sum.elim p (fun _ => 1)
    let m (η : Finset E) := weight H q (η.disjSum Finset.univ)
    graphEvent H q (fun η => A η.toLeft) = (∑ η, if A η then m η else 0)/partition H q := by
  dsimp only
  unfold graphEvent
  rw [sum_only_fullWires]
  · simp only [Finset.toLeft_disjSum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro η _
    by_cases h : A η <;> simp [graphLaw,h]
  · intro η γ h
    have zero : graphLaw (G.addWires w) (Sum.elim p (fun _ => 1)) (η.disjSum γ) = 0 := by
      unfold graphLaw
      rw [weight_missWire_eq_zero G w p η h,zero_div]
    rw [zero]
    split <;> rfl

omit [Fintype V] in
/-- An exact weight identity on configurations with every wire open
identifies the whole marginal law on the original edge labels. -/
theorem graphEvent_forceWires_eq_of_weight {U : Type*}
    (G : Graph V E) (w : W → V × V) (J : Graph U E) (p : E → ℝ)
    (same : ∀ η, weight (G.addWires w) (Sum.elim p (fun _ => 1))
      (η.disjSum Finset.univ) = weight J p η) (A : Finset E → Prop) :
    graphEvent (G.addWires w) (Sum.elim p (fun _ => 1)) (fun ω => A ω.toLeft) =
      graphEvent J p A := by
  have partition_eq : partition (G.addWires w) (Sum.elim p (fun _ => 1)) = partition J p := by
    unfold partition
    rw [sum_only_fullWires _ (fun η γ h => weight_missWire_eq_zero G w p η h)]
    simp only [same]
  have wired := graphEvent_fullWires_eq G w p A
  dsimp only at wired
  rw [wired, partition_eq]
  simp only [same, Finset.sum_div, graphEvent]
  apply Finset.sum_congr rfl
  intro η _
  by_cases h : A η <;> simp [graphLaw,h]

set_option maxHeartbeats 1300000 in
/-- Adding `|W|` deterministic wires changes the probability of any
event on the original bonds by at most the factor needed in the upper
disconnection estimate. -/
theorem graphEvent_le_of_forceWires (G : Graph V E) (w : W → V × V)
    {p : E → ℝ} (hp : admissible p) (A : Finset E → Prop) :
    graphEvent G p A ≤ (2 : ℝ)^Fintype.card W *
      graphEvent (G.addWires w) (Sum.elim p (fun _ => 1)) (fun ω => A ω.toLeft) := by
  let H := G.addWires w
  let q : E ⊕ W → ℝ := Sum.elim p (fun _ => 1)
  let m (η : Finset E) := weight H q (η.disjSum Finset.univ)
  have hq : admissible q := by
    rintro (e | b)
    · exact hp e
    · norm_num [q]
  have Z : partition H q = ∑ η, m η := by
    exact sum_only_fullWires (weight H q) (fun η γ h => weight_missWire_eq_zero G w p η h)
  have Zle : partition H q ≤ partition G p := by
    rw [Z,partition]
    exact Finset.sum_le_sum (fun η _ => (weight_fullWire_bounds G w hp η).1)
  have Nle : (∑ η, if A η then weight G p η else 0) ≤
      (2 : ℝ)^Fintype.card W * ∑ η, if A η then m η else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro η _
    by_cases h : A η
    · simpa only [h,ite_true] using (weight_fullWire_bounds G w hp η).2
    · simp [h]
  have Npos : 0 ≤ ∑ η, if A η then m η else 0 := by
    apply Finset.sum_nonneg
    intro η _
    split
    · exact weight_nonneg H hq _
    · exact le_rfl
  have free : graphEvent G p A = (∑ η, if A η then weight G p η else 0) / partition G p := by
    unfold graphEvent
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro η _
    by_cases h : A η <;> simp [graphLaw,h]
  have wired : graphEvent H q (fun η => A η.toLeft) =
      (∑ η, if A η then m η else 0)/partition H q := graphEvent_fullWires_eq G w p A
  rw [free,wired,← mul_div_assoc]
  exact (div_le_div_of_nonneg_right Nle (partition_pos G hp).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) Npos) (partition_pos H hq) Zle)

open PaperA.Ising

omit [Fintype E] in
private theorem singleWire_cluster_factor (G : Graph V E) (η : Finset E) (u v : V) :
    (2 : ℝ)^clusters (G.addWires (fun _ : Unit => (u,v))) (η.disjSum Finset.univ) =
      if Reach G η u v then 2 ^ clusters G η else (2 ^ clusters G η)/2 := by
  let w : Unit → V × V := fun _ => (u,v)
  let eval := wireDifference G w η
  have count := wired_cluster_identity G w η
  change Module.finrank Bit (LinearMap.range eval) +
    clusters (G.addWires w) (η.disjSum Finset.univ) = clusters G η at count
  have coord (s : spins G η) (x : V) :
      clusterSpins G η s (componentOf G η x) = s.val x := rfl
  by_cases h : Reach G η u v
  · have eq := (componentOf_eq_iff_reach G η u v).mpr h
    have evalZero : eval = 0 := by
      apply LinearMap.ext
      intro s
      funext b
      change s.val u - s.val v = 0
      rw [← coord s u, ← coord s v, eq, sub_self]
    rw [evalZero, LinearMap.range_zero, finrank_bot, zero_add] at count
    rw [ite_eq_left h]
    exact congrArg (fun n : ℕ => (2 : ℝ)^n) count
  · have ne : componentOf G η u ≠ componentOf G η v :=
      fun eq => h ((componentOf_eq_iff_reach G η u v).mp eq)
    let s := (clusterSpins G η).symm (fun c => if c = componentOf G η u then 1 else 0)
    have s_coord (x : V) : s.val x = if componentOf G η x = componentOf G η u then 1 else 0 := by
      rw [← coord s x]
      simp [s]
    have s_eval : eval s = fun _ => 1 := by
      funext b
      change s.val u - s.val v = 1
      rw [s_coord u, s_coord v, ite_eq_left rfl, ite_eq_right ne.symm, sub_zero]
    have surj : Function.Surjective eval := by
      intro f
      refine ⟨f () • s,?_⟩
      rw [map_smul,s_eval]
      funext b
      cases b
      change f ()*1 = f ()
      exact mul_one _
    have rank : Module.finrank Bit (LinearMap.range eval) = 1 := by
      rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_pi]
      simp
    rw [rank] at count
    rw [ite_eq_right h, ← count, pow_add]
    ring

private theorem weight_singleWire_eq (G : Graph V E) (p : E → ℝ) (η : Finset E) (u v : V) :
    weight (G.addWires (fun _ : Unit => (u,v))) (Sum.elim p (fun _ => 1)) (η.disjSum Finset.univ) =
      if Reach G η u v then weight G p η else (weight G p η)/2 := by
  rw [weight_fullWire_eq,singleWire_cluster_factor]
  by_cases h : Reach G η u v
  · simp only [h,ite_true,weight]
  · simp only [h,ite_false,weight]
    ring

set_option maxHeartbeats 1500000 in
/-- With the two boundary vertices wired together, the probability of
disconnection by original open bonds is the separately wired failure
mass divided by twice the connected mass plus the failure mass. -/
theorem graphEvent_singleWire_disconnection (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (u v : V) :
    let D (η : Finset E) := ¬ Reach G η u v
    let b := graphEvent G p D
    graphEvent (G.addWires (fun _ : Unit => (u,v))) (Sum.elim p (fun _ => 1))
      (fun ω => D ω.toLeft) = b/(2-b) := by
  let w : Unit → V × V := fun _ => (u,v)
  let H := G.addWires w
  let q : E ⊕ Unit → ℝ := Sum.elim p (fun _ => 1)
  let D (η : Finset E) := ¬ Reach G η u v
  let W (η : Finset E) := weight H q (η.disjSum Finset.univ)
  let eventWeight (A : Finset E → Prop) (m : Finset E → ℝ) :=
    ∑ η, if A η then m η else 0
  let M := eventWeight D (weight G p)
  let Z := partition G p
  have valid : admissible q := by
    rintro (e | b)
    · exact hp e
    · norm_num [q]
  have pair (η : Finset E) : W η = if Reach G η u v then weight G p η else weight G p η/2 :=
    weight_singleWire_eq G p η u v
  have numerator : eventWeight D W = M/2 := by
    unfold M eventWeight
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro η _
    by_cases h : Reach G η u v <;> simp [D,h,pair]
  have denominator : partition H q = Z-M/2 := by
    have sum := sum_only_fullWires (weight H q) (fun η γ h => weight_missWire_eq_zero G w p η h)
    change partition H q = ∑ η, W η at sum
    have point (η : Finset E) : W η = weight G p η -
        (@ite ℝ (D η) (Classical.propDecidable _) (weight G p η) 0)/2 := by
      by_cases h : Reach G η u v
      · simp [D,h,pair]
      · simp [D,h,pair]
        ring
    rw [sum]
    simp_rw [point]
    rw [Finset.sum_sub_distrib,← Finset.sum_div]
    rfl
  have b : graphEvent G p D = M/Z := by
    unfold graphEvent M eventWeight
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro η _
    by_cases h : D η <;> simp [graphLaw,Z,h]
  have Zpos : 0 < Z := partition_pos G hp
  have Wpos : 0 < Z-M/2 := denominator ▸ partition_pos H valid
  have bpos : 0 < 2-M/Z := sub_pos.mpr ((div_lt_iff₀ Zpos).2 (by linarith))
  have wired : graphEvent H q (fun ω => D ω.toLeft) = eventWeight D W/partition H q :=
    graphEvent_fullWires_eq G w p D
  change graphEvent H q (fun ω => D ω.toLeft) = graphEvent G p D/(2-graphEvent G p D)
  rw [wired,numerator,denominator,b]
  field_simp

end
end PaperA.FK
-/
-- P1 END PaperA.FKWiringCost

-- P1 SOURCE PaperA.FiniteBadEvents block
/-
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Field

/-! Finite weighted event estimates for the dependent fields in Appendices I and U. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped BigOperators Classical

variable {Ω S X : Type*} [Fintype Ω]

/-- Sum of the point masses over a finite event. -/
def eventMass (μ : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  ∑ ω, if A ω then μ ω else 0

theorem eventMass_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : eventMass μ A ≤ eventMass μ B := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω
  · simp [ha, h ω ha]
  · by_cases hb : B ω <;> simp [ha, hb, hμ ω]

theorem eventMass_compl (μ : Ω → ℝ) (A : Ω → Prop) :
    eventMass μ A + eventMass μ (fun ω => ¬ A ω) = ∑ ω, μ ω := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : A ω <;> simp [h]

/-- Union bound for a finite collection of witnesses covering an event. -/
theorem eventMass_le_sum {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {I : Type*}
    (indices : Finset I) (A : Ω → Prop) (B : I → Ω → Prop)
    (cover : ∀ ω, A ω → ∃ i ∈ indices, B i ω) :
    eventMass μ A ≤ ∑ i ∈ indices, eventMass μ (B i) := by
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω
  · obtain ⟨i, hi, hBi⟩ := cover ω ha
    rw [ite_eq_left ha]
    calc
      μ ω = (if B i ω then μ ω else 0) := (ite_eq_left hBi).symm
      _ ≤ _ := Finset.single_le_sum (s := indices) (f := fun j => if B j ω then μ ω else 0)
        (fun j _ => by by_cases hj : B j ω <;> simp [hj, hμ ω]) hi
  · rw [ite_eq_right ha]
    exact Finset.sum_nonneg fun i _ => by by_cases hi : B i ω <;> simp [hi, hμ ω]

/-- The event that every site of the specified set is bad. -/
def allBad (bad : S → Ω → Prop) (A : Finset S) (ω : Ω) : Prop :=
  ∀ s ∈ A, bad s ω

/-- An exterior observation may have zero-mass fibers. The inequality
form of the conditional bound applies to each fiber without division. -/
theorem eventMass_inter_le_of_fiber [Fintype X] (μ : Ω → ℝ) (ext : Ω → X)
    (A : Ω → Prop) (B : X → Prop) (a : ℝ)
    (hfiber : ∀ x, eventMass μ (fun ω => A ω ∧ ext ω = x) ≤
      a * eventMass μ (fun ω => ext ω = x)) :
    eventMass μ (fun ω => A ω ∧ B (ext ω)) ≤ a * eventMass μ (fun ω => B (ext ω)) := by
  have splitMass (P : Ω → Prop) :
      eventMass μ (fun ω => P ω ∧ B (ext ω)) =
        ∑ x, if B x then eventMass μ (fun ω => P ω ∧ ext ω = x) else 0 := by
    unfold eventMass
    have hterm (x : X) :
        (if B x then (∑ ω, if P ω ∧ ext ω = x then μ ω else 0) else 0) =
          ∑ ω, if x = ext ω then (if P ω ∧ B (ext ω) then μ ω else 0) else 0 := by
      by_cases hx : B x
      · rw [ite_eq_left hx]
        apply Finset.sum_congr rfl
        intro ω _
        by_cases he : x = ext ω
        · subst x
          simp [hx]
        · simp [he, Ne.symm he]
      · rw [ite_eq_right hx]
        symm
        apply Finset.sum_eq_zero
        intro ω _
        by_cases he : x = ext ω
        · subst x
          simp [hx]
        · simp [he]
    calc
      _ = ∑ ω, ∑ x : X, if x = ext ω then (if P ω ∧ B (ext ω) then μ ω else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro ω _
        simp
      _ = ∑ x : X, ∑ ω, if x = ext ω then (if P ω ∧ B (ext ω) then μ ω else 0) else 0 :=
        Finset.sum_comm
      _ = ∑ x, if B x then (∑ ω, if (fun ν => P ν ∧ ext ν = x) ω then μ ω else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact (hterm x).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : B x
        · simp only [hx, ite_true]
          apply Finset.sum_congr rfl
          intro ω _
          by_cases h : P ω ∧ ext ω = x <;> simp only [h, ite_false]
        · simp only [hx, ite_false]
  rw [splitMass A]
  have hb : eventMass μ (fun ω => B (ext ω)) =
      ∑ x, if B x then eventMass μ (fun ω => ext ω = x) else 0 := by
    simpa only [true_and] using splitMass (fun _ => True)
  rw [hb, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : B x <;> simp only [hx, ite_true, ite_false, mul_zero]
  · exact hfiber x
  · exact le_rfl

/-- Greedy thinning for a symmetric separation rule. Each retained site
deletes at most D sites, including itself. -/
theorem exists_separated_subset (near : S → Finset S) (D : ℕ)
    (hself : ∀ s, s ∈ near s) (hsymm : ∀ u v, u ∈ near v → v ∈ near u)
    (hD : ∀ s, (near s).card ≤ D) (A : Finset S) :
    ∃ B ⊆ A, A.card ≤ D * B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → v ∉ near u := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨s, hs⟩ := hA
      let R := A \ near s
      have hR : R ⊂ A := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.sdiff_subset, fun h => ?_⟩
        have hr : s ∈ R := h.symm ▸ hs
        exact (Finset.mem_sdiff.mp hr).2 (hself s)
      obtain ⟨B, hBR, hcard, hsep⟩ := ih R hR
      have hsB : s ∉ B := fun hb => (Finset.mem_sdiff.mp (hBR hb)).2 (hself s)
      refine ⟨insert s B, Finset.insert_subset_iff.mpr ⟨hs, hBR.trans hR.le⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hsB, Nat.mul_succ]
        have hcount : R.card + (A ∩ near s).card = A.card := Finset.card_sdiff_add_card_inter A (near s)
        have hcap : (A ∩ near s).card ≤ D :=
          (Finset.card_le_card Finset.inter_subset_right).trans (hD s)
        omega
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | huB <;> rcases Finset.mem_insert.mp hv with rfl | hvB
        · exact (huv rfl).elim
        · exact (Finset.mem_sdiff.mp (hBR hvB)).2
        · exact fun hz => (Finset.mem_sdiff.mp (hBR huB)).2 (hsymm _ _ hz)
        · exact hsep u huB v hvB huv
    · have hA' := Finset.not_nonempty_iff_eq_empty.mp hA
      subst A
      exact ⟨∅, by simp⟩

/-- Iterate the conditional estimate only inside a separated set. -/
theorem allBad_le_pow [Fintype X] (μ : Ω → ℝ) (hm : ∑ ω, μ ω = 1)
    (bad : S → Ω → Prop) (ext : S → Ω → X) (near : S → Finset S)
    (a : ℝ) (ha : 0 ≤ a)
    (hfiber : ∀ u x, eventMass μ (fun ω => bad u ω ∧ ext u ω = x) ≤
      a * eventMass μ (fun ω => ext u ω = x))
    (hmeas : ∀ u v, v ∉ near u → ∃ P : X → Prop, ∀ ω, bad v ω ↔ P (ext u ω))
    (B : Finset S) (hsep : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → v ∉ near u) :
    eventMass μ (allBad bad B) ≤ a ^ B.card := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa [allBad, eventMass] using hm.le
  | @insert u B hu ih =>
    have hsep' (s : S) (hs : s ∈ B) (t : S) (ht : t ∈ B) (hst : s ≠ t) : t ∉ near s :=
      hsep s (Finset.mem_insert_of_mem hs) t (Finset.mem_insert_of_mem ht) hst
    have houtside (v : B) : ∃ P : X → Prop, ∀ ω, bad v.val ω ↔ P (ext u ω) := by
      apply hmeas u v.val
      exact hsep u (Finset.mem_insert_self _ _) v.val (Finset.mem_insert_of_mem v.property)
        (fun h => hu (h.symm ▸ v.property))
    choose P hP using houtside
    let Q (x : X) := ∀ v : B, P v x
    have hQ (ω : Ω) : allBad bad B ω ↔ Q (ext u ω) := by
      constructor
      · exact fun hb v => (hP v ω).mp (hb v v.property)
      · exact fun hb v hv => (hP ⟨v, hv⟩ ω).mpr (hb ⟨v, hv⟩)
    have hinter : allBad bad (insert u B) = (fun ω => bad u ω ∧ Q (ext u ω)) := by
      funext ω
      apply propext
      simp only [allBad, Finset.forall_mem_insert]
      exact and_congr_right (fun _ => hQ ω)
    have hB : allBad bad B = (fun ω => Q (ext u ω)) := by
      funext ω
      exact propext (hQ ω)
    rw [hinter, Finset.card_insert_of_notMem hu, pow_succ, mul_comm]
    have h := eventMass_inter_le_of_fiber μ (ext u) (bad u) Q a (hfiber u)
    rw [← hB] at h
    exact h.trans (mul_le_mul_of_nonneg_left (ih hsep') ha)

/-- Joint bad-site bound without independence, using the local target
error b^D and the greedy separated subset. -/
theorem allBad_le_base_pow [Fintype X] (μ : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hm : ∑ ω, μ ω = 1) (bad : S → Ω → Prop) (ext : S → Ω → X)
    (near : S → Finset S) (D : ℕ) (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hself : ∀ s, s ∈ near s) (hsymm : ∀ u v, u ∈ near v → v ∈ near u)
    (hD : ∀ s, (near s).card ≤ D)
    (hfiber : ∀ u x, eventMass μ (fun ω => bad u ω ∧ ext u ω = x) ≤
      b ^ D * eventMass μ (fun ω => ext u ω = x))
    (hmeas : ∀ u v, v ∉ near u → ∃ P : X → Prop, ∀ ω, bad v ω ↔ P (ext u ω))
    (A : Finset S) : eventMass μ (allBad bad A) ≤ b ^ A.card := by
  obtain ⟨B, hBA, hcard, hsep⟩ := exists_separated_subset near D hself hsymm hD A
  calc
    _ ≤ eventMass μ (allBad bad B) := eventMass_mono hμ (fun _ h s hs => h s (hBA hs))
    _ ≤ (b ^ D) ^ B.card := allBad_le_pow μ hm bad ext near _ (pow_nonneg hb₀ _) hfiber hmeas B hsep
    _ = b ^ (D * B.card) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_of_le_one hb₀ hb₁ hcard

/-- Counting witnesses by their number of distinct sites. The index j
is the excess size above H. -/
theorem eventMass_le_counted_bad_sets {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (bad : S → Ω → Prop) (A : Ω → Prop) {b : ℝ}
    (joint : ∀ B, eventMass μ (allBad bad B) ≤ b ^ B.card)
    (H M : ℕ) (sets : ℕ → Finset (Finset S))
    (size : ∀ j B, B ∈ sets j → B.card = H + j)
    (cover : ∀ ω, A ω → ∃ j ∈ Finset.range M, ∃ B ∈ sets j, allBad bad B ω) :
    eventMass μ A ≤ ∑ j ∈ Finset.range M, ((sets j).card : ℝ) * b ^ (H + j) := by
  calc
    _ ≤ ∑ j ∈ Finset.range M, eventMass μ (fun ω => ∃ B ∈ sets j, allBad bad B ω) := by
      exact eventMass_le_sum hμ _ A _ cover
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ B ∈ sets j, eventMass μ (allBad bad B) :=
          eventMass_le_sum hμ (sets j) _ (allBad bad) (fun _ h => h)
        _ ≤ ∑ _B ∈ sets j, b ^ (H + j) := by
          apply Finset.sum_le_sum
          intro B hB
          simpa only [size j B hB] using joint B
        _ = _ := by simp

theorem finite_geometric_le_two {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (M : ℕ) :
    (∑ j ∈ Finset.range M, q ^ j) ≤ 2 := by
  apply le_trans _ (sum_geometric_two_le M)
  exact Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ hq hq' j)

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.FiniteBadEvents

-- P1 SOURCE PaperA.FiniteBernoulliFields block
/-
module

public import PaperA.FKAffineJoint
public import PaperA.FiniteProductEvent
public import Mathlib.Data.Finset.Preimage

/-! Bernoulli edge fields on a disjoint partition of the graph. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

variable {A E I : Type*}

def restrictEdges (e : A ↪ E) (s : Finset E) : Finset A :=
  s.preimage e e.injective.injOn

@[simp] theorem mem_restrictEdges (e : A ↪ E) (s : Finset E) (x : A) :
    x ∈ restrictEdges e s ↔ e x ∈ s := Finset.mem_preimage

theorem restrictEdges_mono (e : A ↪ E) : Monotone (restrictEdges e) := by
  intro s t h x hx
  rw [mem_restrictEdges] at hx ⊢
  exact h hx

@[simp] theorem restrictEdges_union (e : A ↪ E) (s t : Finset E) :
    restrictEdges e (s ∪ t) = restrictEdges e s ∪ restrictEdges e t := by
  ext x
  simp

variable {Edge : I → Type*} [Fintype I]

def assembleEdges (e : (Σ i, Edge i) ≃ E) (x : ∀ i, Finset (Edge i)) : Finset E :=
  (Finset.univ.sigma x).map e.toEmbedding

@[simp] theorem mem_assembleEdges (e : (Σ i, Edge i) ≃ E) (x : ∀ i, Finset (Edge i))
    (i : I) (a : Edge i) : e ⟨i, a⟩ ∈ assembleEdges e x ↔ a ∈ x i := by
  simp [assembleEdges, Finset.mem_sigma]

theorem assembleEdges_mono (e : (Σ i, Edge i) ≃ E) {x y : ∀ i, Finset (Edge i)}
    (h : ∀ i, x i ⊆ y i) : assembleEdges e x ⊆ assembleEdges e y := by
  intro b hb
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective b
  exact (mem_assembleEdges e y i a).mpr (h i ((mem_assembleEdges e x i a).mp hb))

def edgeFieldsEquiv (e : (Σ i, Edge i) ≃ E) : (∀ i, Finset (Edge i)) ≃ Finset E where
  toFun := assembleEdges e
  invFun s i := restrictEdges ⟨(fun a => e ⟨i, a⟩), fun a b h => by simpa using e.injective h⟩ s
  left_inv x := by
    funext i
    ext a
    exact (mem_restrictEdges _ _ _).trans (mem_assembleEdges _ _ _ _)
  right_inv s := by
    ext b
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective b
    exact (mem_assembleEdges _ _ _ _).trans (mem_restrictEdges _ _ _)

@[simp] theorem assembleEdges_union (e : (Σ i, Edge i) ≃ E) (x y : ∀ i, Finset (Edge i)) :
    assembleEdges e (fun i => x i ∪ y i) = assembleEdges e x ∪ assembleEdges e y := by
  ext b
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective b
  simp

variable [Fintype E] [∀ i, Fintype (Edge i)]

theorem bernoulliMass_assembleEdges (e : (Σ i, Edge i) ≃ E) (u : ℝ) (x : ∀ i, Finset (Edge i)) :
    bernoulliMass u (assembleEdges e x) = ∏ i, bernoulliMass u (x i) := by
  unfold bernoulliMass selected
  rw [← Equiv.prod_comp e, Fintype.prod_sigma]
  simp

/-- Restriction to disjoint edge blocks retains independence after taking the
union with a fixed set of occupied edges. -/
theorem bernoulliUnionEvent_assembleEdges (e : (Σ i, Edge i) ≃ E) (u : ℝ) (s : Finset E)
    (P : Finset E → Prop) :
    eventMass (bernoulliMass u) (fun η => P (s ∪ η)) =
      eventMass (fun ω : ∀ i, Finset (Edge i) =>
        ∏ i, bernoulliUnionMass u ((edgeFieldsEquiv e).symm s i) (ω i)) (fun ω => P (assembleEdges e ω)) := by
  let d := edgeFieldsEquiv e
  let fixed := d.symm s
  have hs : assembleEdges e fixed = s := d.apply_symm_apply s
  calc
    _ = eventMass (fun η : ∀ i, Finset (Edge i) => ∏ i, bernoulliMass u (η i))
        (fun η => P (assembleEdges e (fun i => fixed i ∪ η i))) := by
      unfold eventMass
      rw [← Equiv.sum_comp d]
      apply Finset.sum_congr rfl
      intro η _
      change (if P (s ∪ assembleEdges e η) then bernoulliMass u (assembleEdges e η) else 0) =
        (if P (assembleEdges e (fun i => fixed i ∪ η i)) then ∏ i, bernoulliMass u (η i) else 0)
      rw [assembleEdges_union, hs, bernoulliMass_assembleEdges]
    _ = _ := by
      rw [productEvent_pushforward (X := fun i => Finset (Edge i)) (Y := fun i => Finset (Edge i))
        (fun _ => bernoulliMass u) (fun i η => fixed i ∪ η) (fun ω => P (assembleEdges e ω))]
      unfold eventMass
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hω : P (assembleEdges e ω)
      · simp only [hω, ite_true]
        apply Finset.prod_congr rfl
        intro i _
        unfold bernoulliUnionMass
        apply Finset.sum_congr rfl
        intro η _
        by_cases h : fixed i ∪ η = ω i <;> simp [h, fixed, d] at *
      · simp [hω]

omit [Fintype I] [∀ i, Fintype (Edge i)] in
theorem bernoulliMass_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (s : Finset E) :
    0 ≤ bernoulliMass u s := by
  rw [bernoulliMass_eq_pow]
  exact mul_nonneg (pow_nonneg hu _) (pow_nonneg (sub_nonneg.mpr hu') _)

omit [Fintype I] [∀ i, Fintype (Edge i)] in
theorem bernoulliMass_sum (u : ℝ) : ∑ s : Finset E, bernoulliMass u s = 1 := by
  simp [bernoulliMass, sum_selected]

omit [Fintype I] [∀ i, Fintype (Edge i)] in
theorem bernoulliUnionMass_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (s ω : Finset E) :
    0 ≤ bernoulliUnionMass u s ω := by
  apply Finset.sum_nonneg
  intro η _
  split
  · exact bernoulliMass_nonneg hu hu' η
  · rfl

omit [Fintype E] [Fintype I] [∀ i, Fintype (Edge i)] in
private def edgeSubsetEquiv (p : E → Prop) : Finset E ≃ Finset { e // p e } × Finset { e // ¬ p e } where
  toFun s := (restrictEdges ⟨Subtype.val, Subtype.val_injective⟩ s,
    restrictEdges ⟨Subtype.val, Subtype.val_injective⟩ s)
  invFun x := x.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ x.2.map ⟨Subtype.val, Subtype.val_injective⟩
  left_inv s := by
    ext e
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, mem_restrictEdges]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> exact ha
    · intro he
      by_cases hp : p e
      · exact Or.inl ⟨⟨e, hp⟩, he, rfl⟩
      · exact Or.inr ⟨⟨e, hp⟩, he, rfl⟩
  right_inv x := by
    apply Prod.ext <;> ext e <;>
      simp only [mem_restrictEdges, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    · constructor
      · rintro (⟨a, ha, he⟩ | ⟨a, ha, he⟩)
        · exact (Subtype.ext he : a = e) ▸ ha
        · exact False.elim (a.property (he.symm ▸ e.property))
      · intro he
        exact Or.inl ⟨e, he, rfl⟩
    · constructor
      · rintro (⟨a, ha, he⟩ | ⟨a, ha, he⟩)
        · exact False.elim (e.property (he ▸ a.property))
        · exact (Subtype.ext he : a = e) ▸ ha
      · intro he
        exact Or.inr ⟨e, he, rfl⟩

omit [Fintype I] [∀ i, Fintype (Edge i)] in
/-- The restriction of an independent edge field to a subset is the
independent field on that subset. -/
theorem bernoulliEvent_restrict (p : E → Prop) (u : ℝ) (P : Finset { e // p e } → Prop) :
    eventMass (bernoulliMass (E := E) u) (fun s => P (restrictEdges ⟨Subtype.val, Subtype.val_injective⟩ s)) =
      eventMass (bernoulliMass u) P := by
  let e := edgeSubsetEquiv p
  have hmass (s : Finset E) : bernoulliMass u s = bernoulliMass u (e s).1 * bernoulliMass u (e s).2 := by
    have hfirst (a : { x // p x }) : a ∈ (e s).1 ↔ a.val ∈ s := mem_restrictEdges _ _ _
    have hsecond (a : { x // ¬p x }) : a ∈ (e s).2 ↔ a.val ∈ s := mem_restrictEdges _ _ _
    unfold bernoulliMass selected
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    simp only [hfirst, hsecond]
  unfold eventMass
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have hfirst (b : Finset { e // ¬p e }) :
      restrictEdges ⟨Subtype.val, Subtype.val_injective⟩ (e.symm (a, b)) = a :=
    congrArg Prod.fst (e.apply_symm_apply (a, b))
  simp_rw [hfirst, hmass (e.symm (_, _)), e.apply_symm_apply]
  by_cases ha : P a
  · simp only [ha, ite_true, ← Finset.mul_sum, bernoulliMass_sum, mul_one]
  · simp [ha]

omit [Fintype I] [∀ i, Fintype (Edge i)] in
theorem bernoulliUnionEvent_restrict (p : E → Prop) (u : ℝ) (s : Finset E)
    (P : Finset { e // p e } → Prop) :
    eventMass (bernoulliMass (E := E) u) (fun η => P (restrictEdges ⟨Subtype.val, Subtype.val_injective⟩ (s ∪ η))) =
      eventMass (bernoulliMass u) (fun η => P (restrictEdges ⟨Subtype.val, Subtype.val_injective⟩ s ∪ η)) := by
  let e := Function.Embedding.subtype p
  let Q (η : Finset { e // p e }) := P (restrictEdges e s ∪ η)
  have h : (fun η : Finset E => P (restrictEdges e (s ∪ η))) =
      fun η => Q (restrictEdges e η) := by
    funext η
    apply congrArg P
    ext a
    simp only [mem_restrictEdges, Finset.mem_union]
  change eventMass (bernoulliMass u) (fun η : Finset E => P (restrictEdges e (s ∪ η))) = _
  rw [h]
  exact bernoulliEvent_restrict p u Q

end
end PaperA.FK
-/
-- P1 END PaperA.FiniteBernoulliFields

-- P1 SOURCE PaperA.FiniteProductEvent block
/-
module

public import PaperA.FiniteBadEvents
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Prod

/-! Finite independent fields: coordinatewise comparison and pushforward. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {X Y : I → Type*} [∀ i, Fintype (X i)]

private theorem productEvent_split (μ : ∀ i, X i → ℝ) (i : I) (P : (∀ j, X j) → Prop) :
    eventMass (fun x => ∏ j, μ j (x j)) P =
      ∑ y : (∀ j : { j // j ≠ i }, X j), (∏ j : { j // j ≠ i }, μ j (y j)) *
        eventMass (μ i) (fun x => P ((Equiv.piSplitAt i X).symm (x, y))) := by
  let e := Equiv.piSplitAt i X
  have hmass (x : X i) (y : ∀ j : { j // j ≠ i }, X j) :
      (∏ j, μ j (e.symm (x, y) j)) = μ i x * ∏ j : { j // j ≠ i }, μ j (y j) := by
    rw [Fintype.prod_eq_mul_prod_compl i, Finset.prod_subtype (p := (· ≠ i)) _ (fun j => by simp)]
    apply congrArg₂ (· * ·)
    · simp [e, Equiv.piSplitAt_symm_apply]
    · apply Finset.prod_congr rfl
      intro j _
      simp [e, Equiv.piSplitAt_symm_apply, j.property]
  unfold eventMass
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (if P (e.symm (x, y)) then ∏ j, μ j (e.symm (x, y) j) else 0) =
    (∏ j : { j // j ≠ i }, μ j (y j)) * (if P (e.symm (x, y)) then μ i x else 0)
  rw [hmass]
  split <;> simp [mul_comm]

/-- Replacing the independent marginals by stochastically larger marginals
increases the mass of a coordinatewise increasing event. -/
theorem productEvent_mono [∀ i, Preorder (X i)] (μ ν : ∀ i, X i → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ i x, 0 ≤ ν i x)
    (hle : ∀ i (A : X i → Prop), (∀ x y, x ≤ y → A x → A y) →
      eventMass (μ i) A ≤ eventMass (ν i) A)
    (P : (∀ i, X i) → Prop) (hP : ∀ x y, (∀ i, x i ≤ y i) → P x → P y) :
    eventMass (fun x => ∏ i, μ i (x i)) P ≤ eventMass (fun x => ∏ i, ν i (x i)) P := by
  let m (s : Finset I) (i : I) : X i → ℝ := if i ∈ s then ν i else μ i
  have hstep (s : Finset I) : eventMass (fun x => ∏ i, μ i (x i)) P ≤
      eventMass (fun x => ∏ i, m s i (x i)) P := by
    induction s using Finset.induction_on with
    | empty => simp [m]
    | @insert i s hi ih =>
      apply ih.trans
      rw [productEvent_split (m s) i, productEvent_split (m (insert i s)) i]
      apply Finset.sum_le_sum
      intro y _
      have he : (∏ j : { j // j ≠ i }, m (insert i s) j (y j)) =
          ∏ j : { j // j ≠ i }, m s j (y j) := by
        apply Finset.prod_congr rfl
        intro j _
        simp [m, j.property, Finset.mem_insert]
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => by
        by_cases hj : (j : I) ∈ s <;> simp [m, hj, hμ, hν])
      simp only [m, hi, Finset.mem_insert_self, ite_false, ite_true]
      apply hle i
      intro x z hx
      apply hP
      intro j
      by_cases hj : j = i
      · subst j
        simpa [Equiv.piSplitAt_symm_apply] using hx
      · simp [Equiv.piSplitAt_symm_apply, hj]
  simpa [m] using hstep Finset.univ

/-- Applying one map to each independent coordinate pushes forward each
point mass separately, while retaining independence. -/
theorem productEvent_pushforward [∀ i, Fintype (Y i)] (μ : ∀ i, X i → ℝ) (f : ∀ i, X i → Y i)
    (P : (∀ i, Y i) → Prop) :
    eventMass (fun x : ∀ i, X i => ∏ i, μ i (x i)) (fun x => P (fun i => f i (x i))) =
      eventMass (fun y : ∀ i, Y i => ∏ i, ∑ x : X i, if f i x = y i then μ i x else 0) P := by
  have hprod (x : ∀ i, X i) (y : ∀ i, Y i) :
      (∏ i, if f i (x i) = y i then μ i (x i) else 0) =
        if (fun i => f i (x i)) = y then ∏ i, μ i (x i) else 0 := by
    by_cases h : (fun i => f i (x i)) = y
    · have h' (i : I) : f i (x i) = y i := congrFun h i
      rw [ite_eq_left h]
      simp only [h', ite_true]
    · have h' : ∃ i, f i (x i) ≠ y i := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨i, hi⟩ := h'
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  unfold eventMass
  symm
  calc
    _ = ∑ y : (∀ i, Y i), ∑ x : (∀ i, X i),
        if (fun i => f i (x i)) = y then
          if P y then ∏ i, μ i (x i) else 0
        else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      change (if P y then ∏ i, ∑ x : X i, if f i x = y i then μ i x else 0 else 0) = _
      rw [Fintype.prod_sum]
      by_cases h : P y
      · simp [h, hprod]
      · simp [h]
    _ = ∑ x : (∀ i, X i), ∑ y : (∀ i, Y i),
        if (fun i => f i (x i)) = y then
          if P y then ∏ i, μ i (x i) else 0
        else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (fun i => f i (x i))]
      · simp
      · intro y _ hy
        exact ite_eq_right (Ne.symm hy)
      · simp

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.FiniteProductEvent

-- P1 SOURCE PaperA.IsingGraphRelabel block
/-
module

public import PaperA.IsingBoltzmann

/-! Relabel vertices and edges of an unoriented finite Ising graph.
The physical edge convention sorts endpoints, so either orientation is allowed. -/

@[expose] public section
namespace PaperA.Ising
noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V W E D : Type*}

structure GraphRelabel (G : Graph V E) (H : Graph W D) where
  vertex : V ≃ W
  edge : E ≃ D
  ends : ∀ a,
    (H.src (edge a) = vertex (G.src a) ∧ H.dst (edge a) = vertex (G.dst a)) ∨
    (H.src (edge a) = vertex (G.dst a) ∧ H.dst (edge a) = vertex (G.src a))

theorem ordered_or_swapped_of_pair_eq {U : Type*} [DecidableEq U] {a b c d : U}
    (h : ({a, b} : Finset U) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset U) := h ▸ (Finset.mem_insert_self _ _)
  have hb : b ∈ ({c, d} : Finset U) := h ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hc : c ∈ ({a, b} : Finset U) := h.symm ▸ (Finset.mem_insert_self _ _)
  have hd : d ∈ ({a, b} : Finset U) := h.symm ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  grind

namespace GraphRelabel

variable {G : Graph V E} {H : Graph W D} (f : GraphRelabel G H)

def symm : GraphRelabel H G where
  vertex := f.vertex.symm
  edge := f.edge.symm
  ends := by
    intro a
    have h := f.ends (f.edge.symm a)
    rw [f.edge.apply_symm_apply] at h
    rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl ⟨(f.vertex.symm_apply_eq.mpr hl).symm,
        (f.vertex.symm_apply_eq.mpr hr).symm⟩
    · exact Or.inr ⟨(f.vertex.symm_apply_eq.mpr hr).symm,
        (f.vertex.symm_apply_eq.mpr hl).symm⟩

theorem step_map {A : Finset E} {u v : V} (h : Step G A u v) :
    Step H (A.map f.edge.toEmbedding) (f.vertex u) (f.vertex v) := by
  obtain ⟨a, ha, hend⟩ := h
  refine ⟨f.edge a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
  rcases f.ends a with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
    rcases hend with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hl, hr, hu, hv]

theorem reach_map {A : Finset E} {u v : V} (h : Reach G A u v) :
    Reach H (A.map f.edge.toEmbedding) (f.vertex u) (f.vertex v) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (f.step_map step)

theorem reach_map_iff {A : Finset E} {u v : V} :
    Reach H (A.map f.edge.toEmbedding) (f.vertex u) (f.vertex v) ↔ Reach G A u v := by
  refine ⟨fun h => ?_, f.reach_map⟩
  simpa [symm, Finset.map_map] using f.symm.reach_map h

variable [Fintype V] [Fintype W] [Fintype E] [Fintype D]

omit [Fintype V] [Fintype W] in
theorem boundary_map (A : Finset E) (u : V) :
    (incident H).mulVecLin (edgeBits (A.map f.edge.toEmbedding)) (f.vertex u) =
      (incident G).mulVecLin (edgeBits A) u := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp f.edge]
  apply Finset.sum_congr rfl
  intro a _
  have hmem : f.edge a ∈ A.map f.edge.toEmbedding ↔ a ∈ A := by
    rw [Finset.mem_map_equiv, f.edge.symm_apply_apply]
  simp only [edgeBits, hmem]
  have hc : incident H (f.vertex u) (f.edge a) = incident G u a := by
    rcases f.ends a with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp [incident, hl, hr]
    · simp [incident, hl, hr, add_comm]
  rw [hc]

omit [Fintype V] [Fintype W] in
theorem boundary_map_iff (A : Finset E) (a : Bits W) :
    (incident H).mulVecLin (edgeBits (A.map f.edge.toEmbedding)) = a ↔
      (incident G).mulVecLin (edgeBits A) = a ∘ f.vertex := by
  constructor
  · intro h
    funext u
    rw [← f.boundary_map A u, h]
    rfl
  · intro h
    funext w
    obtain ⟨u, rfl⟩ := f.vertex.surjective w
    rw [f.boundary_map A u, h]
    rfl

omit [Fintype V] [Fintype W] [Fintype E] [Fintype D] in
theorem sourceWeight_map (A : Finset E) (x : D → ℝ) :
    sourceWeight x (A.map f.edge.toEmbedding) = sourceWeight (x ∘ f.edge) A := by
  simp [sourceWeight, Finset.prod_map]

omit [Fintype V] [Fintype W] [Fintype E] [Fintype D] in
theorem twoSource_comp (u v : V) : twoSource (f.vertex u) (f.vertex v) ∘ f.vertex = twoSource u v := by
  funext z
  simp [twoSource, Pi.single_apply]

end GraphRelabel

variable [Fintype V] [Fintype W] [Fintype E] [Fintype D]

def sourceEventSum (G : Graph V E) (x : E → ℝ) (a : Bits V) (P : Finset E → Prop) : ℝ :=
  ∑ A : Finset E, if (incident G).mulVecLin (edgeBits A) = a ∧ P A
    then sourceWeight x A else 0

theorem sourceEventSum_true (G : Graph V E) (x : E → ℝ) (a : Bits V) :
    sourceEventSum G x a (fun _ => True) = sourceSum G x a := by
  unfold sourceEventSum sourceSum
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : (incident G).mulVecLin (edgeBits A) = a <;> simp only [h, true_and, false_and, ite_true, ite_false]

theorem sourceEventSum_mono (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (a : Bits V) {P Q : Finset E → Prop} (hp : ∀ A, P A → Q A) :
    sourceEventSum G x a P ≤ sourceEventSum G x a Q := by
  apply Finset.sum_le_sum
  intro A _
  by_cases h : (incident G).mulVecLin (edgeBits A) = a ∧ P A
  · simp only [h, show (incident G).mulVecLin (edgeBits A) = a ∧ Q A from ⟨h.1, hp A h.2⟩, le_rfl]
  · rw [ite_eq_right h]
    split
    · exact Finset.prod_nonneg fun e _ => hx e
    · exact le_rfl

namespace GraphRelabel

variable {G : Graph V E} {H : Graph W D} (f : GraphRelabel G H)

theorem sourceEventSum_map (x : D → ℝ) (a : Bits W) (P : Finset D → Prop) :
    sourceEventSum H x a P =
      sourceEventSum G (x ∘ f.edge) (a ∘ f.vertex) (fun A => P (A.map f.edge.toEmbedding)) := by
  unfold sourceEventSum
  let e := f.edge.finsetCongr
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro A _
  simp only [e, Equiv.finsetCongr_apply]
  rw [f.sourceWeight_map]
  have h := f.boundary_map_iff A a
  by_cases hb : (incident G).mulVecLin (edgeBits A) = a ∘ f.vertex
  · simp only [hb, h.mpr hb, true_and]
  · have hb' : (incident H).mulVecLin (edgeBits (A.map f.edge.toEmbedding)) ≠ a :=
      fun hh => hb (h.mp hh)
    simp only [hb, hb', false_and, ite_false]

theorem sourceSum_map (x : D → ℝ) (a : Bits W) :
    sourceSum H x a = sourceSum G (x ∘ f.edge) (a ∘ f.vertex) := by
  simpa only [sourceEventSum_true] using f.sourceEventSum_map x a (fun _ => True)

theorem isingCorrelation_map (K : D → ℝ) (hK : ∀ e, 0 ≤ K e) (u v : V) :
    isingCorrelation H K (f.vertex u) (f.vertex v) = isingCorrelation G (K ∘ f.edge) u v := by
  rw [isingCorrelation_eq_source H K hK, isingCorrelation_eq_source G (K ∘ f.edge) (fun e => hK (f.edge e))]
  unfold sourceCorrelation
  rw [f.sourceSum_map, f.sourceSum_map, f.twoSource_comp]
  rfl

end GraphRelabel
end
end PaperA.Ising
-/
-- P1 END PaperA.IsingGraphRelabel

-- P1 SOURCE PaperA.IsingSourcePaths block
/-
module

public import PaperA.FKClusterCharge
public import Mathlib.Tactic

/-! Paths in the actual finite edge set and the positive two-source
high-temperature bound. The graph may contain parallel bonds or loops. -/

@[expose] public section
namespace PaperA.Ising
noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

def twoSource (u v : V) : Bits V := Pi.single u 1 + Pi.single v 1

def edgeBits (A : Finset E) : Bits E := fun e => if e ∈ A then 1 else 0

def Step (G : Graph V E) (A : Finset E) (u v : V) : Prop :=
  ∃ e ∈ A, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

abbrev Reach (G : Graph V E) (A : Finset E) :=
  Relation.ReflTransGen (Step G A)

omit [Fintype V] [Fintype E] in
theorem step_symm (G : Graph V E) (A : Finset E) {u v : V} :
    Step G A u v → Step G A v u := by
  rintro ⟨e, he, h⟩
  exact ⟨e, he, h.symm⟩

omit [Fintype V] [Fintype E] in
theorem reach_mono (G : Graph V E) {A B : Finset E} (h : A ⊆ B)
    {u v : V} (hr : Reach G A u v) : Reach G B u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    obtain ⟨e, he, ends⟩ := step
    exact ih.tail ⟨e, h he, ends⟩

omit [Fintype V] [Fintype E] in
theorem componentOf_eq_iff_reach (G : Graph V E) (A : Finset E) (u v : V) :
    componentOf G A u = componentOf G A v ↔ Reach G A u v := by
  constructor
  · intro h
    let reachFrom : Component G A → Prop :=
      Quot.lift (fun x => Reach G A u x) (by
        rintro a b ⟨e, he, ha, hb⟩
        have hab : Step G A a b := ⟨e, he, Or.inl ⟨ha, hb⟩⟩
        exact propext ⟨fun h => h.tail hab, fun h => h.tail (step_symm G A hab)⟩)
    change reachFrom (componentOf G A v)
    rw [← h]
    exact Relation.ReflTransGen.refl
  · intro h
    induction h with
    | refl => rfl
    | tail _ step ih =>
      refine ih.trans ?_
      rcases step with ⟨e, he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · rw [← h₁, ← h₂]
        exact componentOf_edge G he
      · rw [← h₁, ← h₂]
        exact (componentOf_edge G he).symm

omit [Fintype E] in
theorem clusterCharge_twoSource (G : Graph V E) (A : Finset E) (u v : V) :
    clusterCharge G A (twoSource u v) = 0 ↔ Reach G A u v := by
  have hsingle (z : V) (c : Component G A) :
      clusterCharge G A (Pi.single z 1) c = if componentOf G A z = c then 1 else 0 := by
    simp [clusterCharge, Pi.single, Function.update]
  rw [← componentOf_eq_iff_reach G A u v]
  constructor
  · intro h
    have hc := congrFun h (componentOf G A v)
    by_contra hne
    simp [twoSource, map_add, hsingle, hne] at hc
  · intro h
    funext c
    simp only [twoSource, map_add, Pi.add_apply, hsingle, h, Pi.zero_apply]
    split <;> decide

/-- A vertex-simple path with its exact edge and vertex sets. -/
inductive SimplePath (G : Graph V E) : V → V → Finset E → Finset V → Prop
  | nil (u) : SimplePath G u u ∅ {u}
  | cons {u v w e A S}
      (ends : (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
      (freshVertex : u ∉ S) (freshEdge : e ∉ A) (tail : SimplePath G v w A S) :
      SimplePath G u w (insert e A) (insert u S)

omit [Fintype V] [Fintype E] in
theorem SimplePath.edgeEnds_mem {G : Graph V E} {u v A S} (p : SimplePath G u v A S)
    {e : E} (he : e ∈ A) : G.src e ∈ S ∧ G.dst e ∈ S := by
  induction p with
  | nil => simp at he
  | @cons u x v a A S ends hu ha htail ih =>
    have hstart : x ∈ S := by cases htail <;> simp
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases ends with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd, hstart]
    · exact ⟨Finset.mem_insert_of_mem (ih he).1, Finset.mem_insert_of_mem (ih he).2⟩

omit [Fintype V] [Fintype E] in
private theorem SimplePath.suffix {G : Graph V E} {u v A S} (p : SimplePath G u v A S)
    {x : V} (hx : x ∈ S) : ∃ B T, B ⊆ A ∧ SimplePath G x v B T := by
  induction p with
  | nil z =>
    have h : x = z := Finset.mem_singleton.mp hx
    subst x
    exact ⟨∅, {z}, Finset.Subset.rfl, .nil z⟩
  | @cons u z v e A S ends hU hE hTail ih =>
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨_, _, Finset.Subset.rfl, .cons ends hU hE hTail⟩
    · obtain ⟨B, T, hB, hT⟩ := ih hx
      exact ⟨B, T, hB.trans (Finset.subset_insert _ _), hT⟩

omit [Fintype V] [Fintype E] in
theorem Reach.exists_simplePath {G : Graph V E} {A : Finset E} {u v : V}
    (h : Reach G A u v) : ∃ B S, B ⊆ A ∧ SimplePath G u v B S := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨∅, {v}, Finset.empty_subset _, .nil v⟩
  | @head u x next rest ih =>
    obtain ⟨B, S, hB, p⟩ := ih
    by_cases hu : u ∈ S
    · obtain ⟨C, T, hC, q⟩ := p.suffix hu
      exact ⟨C, T, hC.trans hB, q⟩
    · obtain ⟨e, he, ends⟩ := next
      have heB : e ∉ B := by
        intro heB
        have hs := p.edgeEnds_mem heB
        exact hu (ends.elim (fun h => h.1 ▸ hs.1) (fun h => h.2 ▸ hs.2))
      exact ⟨insert e B, insert u S, Finset.insert_subset he hB, .cons ends hu heB p⟩

omit [Fintype V] in
theorem boundary_singleton (G : Graph V E) (e : E) :
    (incident G).mulVecLin (edgeBits {e}) = twoSource (G.src e) (G.dst e) := by
  funext v
  simp [edgeBits, Matrix.mulVec, dotProduct, incident, twoSource,
    Pi.single_apply, eq_comm]

omit [Fintype V] [Fintype E] in
private theorem edgeBits_insert {e : E} {A : Finset E} (he : e ∉ A) :
    edgeBits (insert e A) = edgeBits {e} + edgeBits A := by
  funext f
  by_cases hf : f = e
  · subst f
    simp [edgeBits, he]
  · simp [edgeBits, hf]

omit [Fintype V] in
theorem SimplePath.boundary {G : Graph V E} {u v A S} (p : SimplePath G u v A S) :
    (incident G).mulVecLin (edgeBits A) = twoSource u v := by
  induction p with
  | nil =>
    have hz : edgeBits (∅ : Finset E) = 0 := by funext e; simp [edgeBits]
    rw [hz, map_zero]
    simp [twoSource, ZModModule.add_self]
  | @cons u x v e A S ends hu he p ih =>
    rw [edgeBits_insert he, map_add, boundary_singleton, ih]
    have hends : twoSource (G.src e) (G.dst e) = twoSource u x := by
      rcases ends with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd, twoSource, add_comm]
    rw [hends]
    unfold twoSource
    calc
      _ = (Pi.single u 1 + Pi.single v 1) + (Pi.single x 1 + Pi.single x 1) := by abel
      _ = _ := by rw [ZModModule.add_self, add_zero]

theorem reach_of_boundary {G : Graph V E} {A : Finset E} {u v : V}
    (h : (incident G).mulVecLin (edgeBits A) = twoSource u v) : Reach G A u v := by
  apply (clusterCharge_twoSource G A u v).mp
  rw [← LinearMap.mem_ker, ← range_columns_eq_ker_clusterCharge]
  refine ⟨fun _ => 1, ?_⟩
  rw [← extend_boundary]
  convert h using 2
  funext e
  simp [extendBits, edgeBits]

def sourceWeight (x : E → ℝ) (A : Finset E) : ℝ := ∏ e ∈ A, x e

def sourceSum (G : Graph V E) (x : E → ℝ) (ξ : Bits V) : ℝ :=
  ∑ A : Finset E, if (incident G).mulVecLin (edgeBits A) = ξ then sourceWeight x A else 0

def sourceCorrelation (G : Graph V E) (x : E → ℝ) (u v : V) : ℝ :=
  sourceSum G x (twoSource u v) / sourceSum G x 0

theorem sourceSum_zero_pos (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) :
    0 < sourceSum G x 0 := by
  unfold sourceSum
  apply Finset.sum_pos' (fun A _ => by split <;> first | exact Finset.prod_nonneg (fun e _ => hx e) | rfl)
  refine ⟨∅, Finset.mem_univ _, ?_⟩
  have hz : edgeBits (∅ : Finset E) = 0 := by funext e; simp [edgeBits]
  simp [hz, sourceWeight]

omit [Fintype V] in
private theorem boundary_sdiff_of_path {G : Graph V E} {A P : Finset E} {u v : V}
    (hP : P ⊆ A) (hA : (incident G).mulVecLin (edgeBits A) = twoSource u v)
    (hp : (incident G).mulVecLin (edgeBits P) = twoSource u v) :
    (incident G).mulVecLin (edgeBits (A \ P)) = 0 := by
  have hBits : edgeBits (A \ P) + edgeBits P = edgeBits A := by
    funext e
    by_cases he : e ∈ P
    · simp [edgeBits, he, hP he]
    · simp [edgeBits, he]
  have hb := congrArg (incident G).mulVecLin hBits
  simp only [map_add, hp, hA] at hb
  exact add_right_cancel (hb.trans (zero_add _).symm)

/-- The source-path inequality. Path supports are counted once. Each support
is realized by a vertex-simple path, and the path sum may also be taken over
ordered simple paths. The deleted even remainder is disjoint from the path. -/
theorem sourceCorrelation_le_simplePaths (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (u v : V) :
    sourceCorrelation G x u v ≤
      ∑ P : Finset E, if ∃ S, SimplePath G u v P S then sourceWeight x P else 0 := by
  let IsSource := fun A => (incident G).mulVecLin (edgeBits A) = twoSource u v
  let src := (Finset.univ : Finset (Finset E)).filter IsSource
  let allPaths := (Finset.univ : Finset (Finset E)).filter (fun P => ∃ S, SimplePath G u v P S)
  let zeroes := (Finset.univ : Finset (Finset E)).filter (fun B => (incident G).mulVecLin (edgeBits B) = 0)
  let tgt := allPaths ×ˢ zeroes
  have selectPath (A : src) : ∃ P S, P ⊆ A.val ∧ SimplePath G u v P S :=
    (reach_of_boundary (Finset.mem_filter.mp A.property).2).exists_simplePath
  let path (A : src) := Classical.choose (selectPath A)
  have pathSpec (A : src) : ∃ S, path A ⊆ A.val ∧ SimplePath G u v (path A) S :=
    Classical.choose_spec (selectPath A)
  let split (A : src) : Finset E × Finset E := (path A, A.val \ path A)
  have hcancel : ∀ A : src, (split A).1 ∪ (split A).2 = A.val := by
    intro A
    obtain ⟨S, hsub, p⟩ := pathSpec A
    exact Finset.union_sdiff_of_subset hsub
  have hsplit (A : src) : split A ∈ tgt := by
    obtain ⟨S, hsub, p⟩ := pathSpec A
    simp only [tgt, allPaths, zeroes, split, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨S, p⟩,
      boundary_sdiff_of_path hsub (Finset.mem_filter.mp A.property).2 p.boundary⟩
  have hw (A : src) : sourceWeight x A.val = sourceWeight x (split A).1 * sourceWeight x (split A).2 := by
    obtain ⟨S, hsub, p⟩ := pathSpec A
    change (∏ e ∈ A.val, x e) = (∏ e ∈ path A, x e) * ∏ e ∈ A.val \ path A, x e
    rw [mul_comm, Finset.prod_sdiff hsub]
  have hsum : sourceSum G x (twoSource u v) ≤
      (∑ P : Finset E, if ∃ S, SimplePath G u v P S then sourceWeight x P else 0) * sourceSum G x 0 := by
    simp only [sourceSum, ← Finset.sum_filter]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    change (∑ A ∈ src, sourceWeight x A) ≤
      ∑ P ∈ allPaths, ∑ D ∈ zeroes, sourceWeight x P * sourceWeight x D
    rw [← Finset.sum_product allPaths zeroes (fun p => sourceWeight x p.1 * sourceWeight x p.2)]
    change (∑ A ∈ src, sourceWeight x A) ≤ ∑ q ∈ tgt, sourceWeight x q.1 * sourceWeight x q.2
    rw [← Finset.sum_attach]
    apply Finset.sum_le_sum_of_injOn split
    · intro A _ B _ he
      apply Subtype.ext
      rw [← hcancel A, ← hcancel B, he]
    · intro q hq
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hq
      exact hsplit A
    · intro A _
      exact (hw A).le
    · intro q _ _
      exact mul_nonneg (Finset.prod_nonneg fun e _ => hx e) (Finset.prod_nonneg fun e _ => hx e)
  exact (div_le_iff₀ (sourceSum_zero_pos G x hx)).mpr hsum

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingSourcePaths

-- P1 SOURCE PaperA.IsingTorusBondAnchors block
/-
module
public import PaperA.FKTorus

/-!
# The physical torus bond set is canonically Axis × Vertex.

This is the first geometric interface needed to put the Ising auxiliary
graph on exactly the same periodic bonds as `PaperA.FK.Torus.graph`.
It uses the existing legal-cell uniqueness theorem, rather than defining
a second, unrelated lattice graph.
-/

@[expose] public section
namespace PaperA.FK.Torus.IsingGeometry

noncomputable section
open scoped Classical
open PaperA.Cubical
open PaperA.Cubical.Grid

variable {L : ℕ} [NeZero L]

/-- The unique positive-coordinate anchor of a legal physical bond. -/
def bondAnchor (e : Bond L) : Axis × Vertex L :=
  (e.val.axis, readAnchor (fun k => k = e.val.axis) e.val.shape)

/-- The physical bond with direction `i` and positive-step anchor `x`.
The sorted endpoint convention is inherited from `cellShape`. -/
def bondOfAnchor (hL : 5 ≤ L) (i : Axis) (x : Vertex L) : Bond L :=
  ⟨⟨i, cellShape (fun k => k = i) x⟩,
    by
      change legal (fun k => k = i) (cellShape (fun k => k = i) x)
      exact legal_realize hL (fun k => k = i) x⟩

/-- Reading the anchor of a canonically constructed bond returns its input. -/
theorem bondAnchor_bondOfAnchor (hL : 5 ≤ L) (i : Axis) (x : Vertex L) :
    bondAnchor (bondOfAnchor hL i x) = (i, x) := by
  change (i, readAnchor (fun k => k = i) (cellShape (fun k => k = i) x)) = (i, x)
  rw [read_cell hL]

/-- Every legal bond is reconstructed from its unique anchor. -/
theorem bondOfAnchor_bondAnchor (hL : 5 ≤ L) (e : Bond L) :
    bondOfAnchor hL e.val.axis (bondAnchor e).2 = e := by
  rcases e with ⟨⟨i, s⟩, hs⟩
  apply Subtype.ext
  change (⟨i, cellShape (fun k => k = i) (readAnchor (fun k => k = i) s)⟩ :
      Edge (Fin L)) = ⟨i, s⟩
  have hlegal : legal (fun k => k = i) s := by
    simpa [legalEdge] using hs
  obtain ⟨x, hx, _hunique⟩ :=
    (legal_iff_unique_anchor hL (fun k => k = i) s).mp hlegal
  have hread : readAnchor (fun k => k = i) s = x := by
    rw [← hx]
    exact read_cell hL (fun k => k = i) x
  rw [hread, hx]

/-- Canonical equivalence between physical torus bonds and
(direction, positive-step anchor). -/
def bondAnchorEquiv (hL : 5 ≤ L) : Bond L ≃ Axis × Vertex L where
  toFun := bondAnchor
  invFun a := bondOfAnchor hL a.1 a.2
  left_inv e := by
    exact bondOfAnchor_bondAnchor hL e
  right_inv a := by
    rcases a with ⟨i, x⟩
    exact bondAnchor_bondOfAnchor hL i x

/-- The number of physical bonds is exactly `4 L^4`, including seam bonds. -/
theorem bond_card (hL : 5 ≤ L) :
    Fintype.card (Bond L) = 4 * L ^ 4 := by
  rw [Fintype.card_congr (bondAnchorEquiv hL)]
  simp [Axis, Vertex, Fintype.card_fun]

/-- The source endpoint of a canonical bond is the coordinatewise
lower endpoint of its sorted shape. -/
theorem graph_src_bondOfAnchor (hL : 5 ≤ L) (i : Axis) (x : Vertex L) :
    (graph L).src (bondOfAnchor hL i x) =
      Function.update x i (min (x i) (x i + 1)) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [graph, bondOfAnchor, cellShape]
  · simp [graph, bondOfAnchor, cellShape, hji]

/-- The target endpoint of a canonical bond is the coordinatewise
upper endpoint of its sorted shape. -/
theorem graph_dst_bondOfAnchor (hL : 5 ≤ L) (i : Axis) (x : Vertex L) :
    (graph L).dst (bondOfAnchor hL i x) =
      Function.update x i (max (x i) (x i + 1)) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [graph, bondOfAnchor, cellShape]
  · simp [graph, bondOfAnchor, cellShape, hji]

/-- The unordered pair of endpoints is the anchor and its positive
cyclic neighbour. This includes the seam edge `L-1 ↔ 0`. -/
theorem graph_endpoints_bondOfAnchor (hL : 5 ≤ L) (i : Axis) (x : Vertex L) :
    ({(graph L).src (bondOfAnchor hL i x),
      (graph L).dst (bondOfAnchor hL i x)} : Finset (Vertex L)) =
      {x, Function.update x i (x i + 1)} := by
  rw [graph_src_bondOfAnchor, graph_dst_bondOfAnchor]
  rcases le_total (x i) (x i + 1) with h | h
  · simp [h]
  · simp [h, Finset.pair_comm]

/-- Every physical bond is uniquely determined by its direction and
positive-step anchor. -/
theorem bondOfAnchor_injective (hL : 5 ≤ L) :
    Function.Injective (fun p : Axis × Vertex L => bondOfAnchor hL p.1 p.2) := by
  intro a b hab
  have h := congrArg bondAnchor hab
  simpa [bondAnchor_bondOfAnchor hL] using h

end
end PaperA.FK.Torus.IsingGeometry
-/
-- P1 END PaperA.IsingTorusBondAnchors

-- P1 SOURCE PaperA.IsingTorusPaths block
/-
module

public import PaperA.IsingTorusShell
public import PaperA.IsingSpinBond
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Counting simple paths on the seam-inclusive torus. The entering edge
is unavailable after the first step, giving eight initial choices and
seven subsequent choices. -/

@[expose] public section
namespace PaperA.Ising
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.FK

section GraphCounting

variable {V E : Type*} [Fintype V] [Fintype E]

def incidentEdges (G : Graph V E) (u : V) : Finset E :=
  Finset.univ.filter fun e => G.src e = u ∨ G.dst e = u

def pathSupports (G : Graph V E) (allowed : Finset E) (u : V) (n : ℕ) :
    Finset (V × Finset E) :=
  Finset.univ.filter fun p =>
    p.2 ⊆ allowed ∧ p.2.card = n ∧ ∃ S, SimplePath G u p.1 p.2 S

private theorem pathSupports_zero_card (G : Graph V E) (A : Finset E) (u : V) :
    (pathSupports G A u 0).card ≤ 1 := by
  let _ : DecidableEq E := Classical.decEq _
  have h : pathSupports G A u 0 ⊆ {(u, ∅)} := by
    rintro ⟨v, P⟩ h
    obtain ⟨hP, hn, S, p⟩ := (Finset.mem_filter.mp h).2
    cases p with
    | nil => simp
    | @cons u w v e B T ends hU hE hTail =>
      change (insert e B).card = 0 at hn
      rw [Finset.card_insert_of_notMem hE] at hn
      omega
  simpa using Finset.card_le_card h

private def otherEnd (G : Graph V E) (u : V) (e : E) : V :=
  if G.src e = u then G.dst e else G.src e

private theorem pathSupports_succ_card (G : Graph V E) (A : Finset E) (u : V) (n : ℕ) :
    (pathSupports G A u (n + 1)).card ≤
      ∑ e ∈ A ∩ incidentEdges G u, (pathSupports G (A.erase e) (otherEnd G u e) n).card := by
  let _ : DecidableEq E := Classical.decEq _
  let choices := A ∩ incidentEdges G u
  let pieces (e : E) :=
    (pathSupports G (A.erase e) (otherEnd G u e) n).image (fun p => (p.1, insert e p.2))
  have hsub : pathSupports G A u (n + 1) ⊆ choices.biUnion pieces := by
    rintro ⟨v, P⟩ hz
    obtain ⟨hP, hn, S, p⟩ := (Finset.mem_filter.mp hz).2
    cases p with
    | nil => simp at hn
    | @cons u w v e B T ends hU hE hTail =>
      have he : e ∈ A := hP (Finset.mem_insert_self _ _)
      have hw : w ∈ T := by cases hTail <;> simp
      have hwne : u ≠ w := fun equality => hU (equality ▸ hw)
      have hend : otherEnd G u e = w := by
        rcases ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · simp [otherEnd, hs, hd]
        · simp [otherEnd, hs, hwne.symm]
      have hi : e ∈ incidentEdges G u := by
        simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
      have hb : (v, B) ∈ pathSupports G (A.erase e) (otherEnd G u e) n := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_, ?_, T, ?_⟩
        · intro f hf
          exact Finset.mem_erase.mpr ⟨fun h => hE (h ▸ hf), hP (Finset.mem_insert_of_mem hf)⟩
        · change (insert e B).card = n + 1 at hn
          rw [Finset.card_insert_of_notMem hE] at hn
          exact Nat.add_right_cancel hn
        · simpa [hend] using hTail
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_inter.mpr ⟨he, hi⟩, Finset.mem_image_of_mem _ hb⟩
  calc
    _ ≤ (choices.biUnion pieces).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ choices, (pieces e).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun e _ => Finset.card_image_le

theorem card_pathSupports_le_seven (G : Graph V E)
    (hdeg : ∀ u, (incidentEdges G u).card ≤ 8) (n : ℕ) (u : V)
    (e : E) (he : e ∈ incidentEdges G u) (A : Finset E) (hA : e ∉ A) :
    (pathSupports G A u n).card ≤ 7 ^ n := by
  induction n generalizing u e A with
  | zero => simpa using pathSupports_zero_card G A u
  | succ n ih =>
    have hchoices : (A ∩ incidentEdges G u).card ≤ 7 := by
      have hsub : A ∩ incidentEdges G u ⊆ (incidentEdges G u).erase e := by
        intro f hf
        obtain ⟨hfA, hfu⟩ := Finset.mem_inter.mp hf
        exact Finset.mem_erase.mpr ⟨fun h => hA (h ▸ hfA), hfu⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem he] at hcard
      have := hdeg u
      omega
    refine (pathSupports_succ_card G A u n).trans ?_
    calc
      _ ≤ ∑ _f ∈ A ∩ incidentEdges G u, 7 ^ n := by
        apply Finset.sum_le_sum
        intro f hf
        obtain ⟨_, hfu⟩ := Finset.mem_inter.mp hf
        have h_other : f ∈ incidentEdges G (otherEnd G u f) := by
          unfold otherEnd
          split <;> simp [incidentEdges]
        exact ih _ f h_other _ (Finset.notMem_erase f A)
      _ = (A ∩ incidentEdges G u).card * 7 ^ n := by simp
      _ ≤ 7 * 7 ^ n := Nat.mul_le_mul_right _ hchoices
      _ = _ := by rw [pow_succ, Nat.mul_comm]

theorem card_pathSupports_le_eight_seven (G : Graph V E)
    (hdeg : ∀ u, (incidentEdges G u).card ≤ 8) (n : ℕ) (u : V) (A : Finset E) :
    (pathSupports G A u (n + 1)).card ≤ 8 * 7 ^ n := by
  refine (pathSupports_succ_card G A u n).trans ?_
  calc
    _ ≤ ∑ _e ∈ A ∩ incidentEdges G u, 7 ^ n := by
      apply Finset.sum_le_sum
      intro e _
      have h_other : e ∈ incidentEdges G (otherEnd G u e) := by
        unfold otherEnd
        split <;> simp [incidentEdges]
      exact card_pathSupports_le_seven G hdeg n _ e h_other _ (Finset.notMem_erase e A)
    _ = (A ∩ incidentEdges G u).card * 7 ^ n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_right).trans (hdeg u))

end GraphCounting

namespace Torus

open PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Cubical PaperA.Cubical.Grid

variable {L : ℕ} [NeZero L]

theorem torus_degree_le_eight (hL : 5 ≤ L) (u : Vertex L) :
    (incidentEdges (graph L) u).card ≤ 8 := by
  let candidates (a : Axis × Bool) :=
    bondOfAnchor hL a.1 (if a.2 then u else Function.update u a.1 (u a.1 - 1))
  have hsub : incidentEdges (graph L) u ⊆ (Finset.univ : Finset (Axis × Bool)).image candidates := by
    intro e he
    have hu : u ∈ ({(graph L).src e, (graph L).dst e} : Finset (Vertex L)) := by
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simpa [eq_comm] using he
    let b := bondAnchor e
    have heq : bondOfAnchor hL b.1 b.2 = e := bondOfAnchor_bondAnchor hL e
    rw [← heq, graph_endpoints_bondOfAnchor] at hu
    rcases Finset.mem_insert.mp hu with h | h
    · exact Finset.mem_image.mpr ⟨(b.1, true), Finset.mem_univ _, by simpa [candidates, h] using heq⟩
    · have h := Finset.mem_singleton.mp h
      have hinv : Function.update u b.1 (u b.1 - 1) = b.2 := by
        rw [h]
        funext i
        by_cases hi : i = b.1
        · subst i
          simp
        · simp [Function.update_of_ne hi]
      exact Finset.mem_image.mpr
        ⟨(b.1, false), Finset.mem_univ _, by simpa [candidates, hinv] using heq⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [Axis]

theorem simplePath_distance_le_card (hL : 5 ≤ L) {u v : Vertex L} {P S}
    (p : SimplePath (graph L) u v P S) : distance u v ≤ P.card := by
  let _ : DecidableEq (Bond L) := Classical.decEq _
  induction p with
  | nil => simp [distance]
  | @cons u w v e A S ends hU hE hTail ih =>
    have he : Step (graph L) Finset.univ u w := ⟨e, Finset.mem_univ _, ends⟩
    have hstep := step_distance_le_one hL he
    have htriangle := distance_triangle u w v
    rw [Finset.card_insert_of_notMem hE]
    omega

private theorem geometric_Icc_le (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) (k N : ℕ) :
    (∑ n ∈ Finset.Icc k N, z ^ n) ≤ z ^ k / (1 - z) := by
  have h := (summable_geometric_of_lt_one hz hz1).sum_le_tsum (Finset.range (N + 1 - k))
    (fun n _ => pow_nonneg hz n)
  rw [tsum_geometric_of_lt_one hz hz1] at h
  have hI : Finset.Icc k N = Finset.Ico k (N + 1) := by ext n; simp
  rw [hI, Finset.sum_Ico_eq_sum_range]
  calc
    _ = z ^ k * ∑ n ∈ Finset.range (N + 1 - k), z ^ n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [pow_add, mul_comm]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left h (pow_nonneg hz k)

set_option maxHeartbeats 1000000 in
/-- The high-temperature shell sum with the exact factor eight over seven. -/
theorem torus_source_path_sum (hL : 5 ≤ L) (x : Bond L → ℝ) {a : ℝ}
    (hx : ∀ e, 0 ≤ x e) (ha : 0 ≤ a) (hxa : ∀ e, x e ≤ a)
    (hsmall : 7 * a < 1) (u : Vertex L) {k : ℕ} (hk : 1 ≤ k) :
    (∑ v ∈ (Finset.univ.filter fun v : Vertex L => k ≤ distance u v),
        sourceCorrelation (graph L) x u v) ≤ (8 / 7 : ℝ) * (7 * a) ^ k / (1 - 7 * a) := by
  let far := (Finset.univ : Finset (Vertex L)).filter (fun v => k ≤ distance u v)
  let paths := (far ×ˢ (Finset.univ : Finset (Finset (Bond L)))).filter
    (fun p => ∃ S, SimplePath (graph L) u p.1 p.2 S)
  let N := Fintype.card (Bond L)
  let W (p : Vertex L × Finset (Bond L)) := sourceWeight x p.2
  let summand (p : Vertex L × Finset (Bond L)) :=
    if ∃ S, SimplePath (graph L) u p.1 p.2 S then W p else 0
  have hpaths : (∑ v ∈ far, sourceCorrelation (graph L) x u v) ≤ ∑ p ∈ paths, W p := by
    calc
      _ ≤ ∑ v ∈ far, ∑ P : Finset (Bond L),
          if ∃ S, SimplePath (graph L) u v P S then sourceWeight x P else 0 :=
        Finset.sum_le_sum fun v _ => sourceCorrelation_le_simplePaths (graph L) x hx u v
      _ = _ := by
        change (∑ v ∈ far, ∑ P : Finset (Bond L), summand (v, P)) = ∑ p ∈ paths, W p
        rw [← Finset.sum_product far (Finset.univ : Finset (Finset (Bond L))) summand]
        exact (Finset.sum_filter _ W).symm
  have hlen (p : Vertex L × Finset (Bond L)) (hp : p ∈ paths) :
      p.2.card ∈ Finset.Icc k N := by
    have h := Finset.mem_filter.mp hp
    obtain ⟨S, hS⟩ := h.2
    have hd := (Finset.mem_filter.mp (Finset.mem_product.mp h.1).1).2
    exact Finset.mem_Icc.mpr
      ⟨hd.trans (simplePath_distance_le_card hL hS), Finset.card_le_univ _⟩
  have hsum : (∑ p ∈ paths, W p) =
      ∑ n ∈ Finset.Icc k N, ∑ p ∈ paths.filter (fun p => p.2.card = n), W p :=
    (Finset.sum_fiberwise_of_maps_to hlen W).symm
  have hbound (n : ℕ) (hn : n ∈ Finset.Icc k N) :
      (∑ p ∈ paths.filter (fun p => p.2.card = n), W p) ≤ (8 / 7 : ℝ) * (7 * a) ^ n := by
    have hn' := hk.trans (Finset.mem_Icc.mp hn).1
    have hsubset : paths.filter (fun p => p.2.card = n) ⊆ pathSupports (graph L) Finset.univ u n := by
      intro p hp
      have h := Finset.mem_filter.mp hp
      have hpSimple := (Finset.mem_filter.mp h.1).2
      simp [pathSupports, h.2, hpSimple]
    have hcount : ((paths.filter (fun p => p.2.card = n)).card : ℝ) ≤ 8 * 7 ^ (n - 1) := by
      have hcard := (Finset.card_le_card hsubset).trans (show (pathSupports (graph L) Finset.univ u n).card ≤
          8 * 7 ^ (n - 1) from by
        cases n with
        | zero => omega
        | succ m => simpa using
            card_pathSupports_le_eight_seven (graph L) (torus_degree_le_eight hL) m u Finset.univ)
      exact_mod_cast hcard
    calc
      _ ≤ ∑ _p ∈ paths.filter (fun p => p.2.card = n), a ^ n := by
        apply Finset.sum_le_sum
        intro p hp
        have hcard := (Finset.mem_filter.mp hp).2
        rw [← hcard, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun e _ => hx e) (fun e _ => hxa e)
      _ = ((paths.filter (fun p => p.2.card = n)).card : ℝ) * a ^ n := by simp
      _ ≤ (8 * 7 ^ (n - 1)) * a ^ n := mul_le_mul_of_nonneg_right hcount (pow_nonneg ha _)
      _ = _ := by
        cases n with
        | zero => omega
        | succ m =>
          simp only [Nat.succ_sub_one, mul_pow, pow_succ _ m]
          ring
  refine hpaths.trans ?_
  rw [hsum]
  calc
    _ ≤ ∑ n ∈ Finset.Icc k N, (8 / 7 : ℝ) * (7 * a) ^ n :=
      Finset.sum_le_sum hbound
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (geometric_Icc_le _ (by positivity) hsmall k N) (by norm_num)

end Torus
end
end PaperA.Ising
-/
-- P1 END PaperA.IsingTorusPaths

-- P1 SOURCE PaperA.NativeWarmSourcePosterior block
/-
module

public import PaperA.CompletePauliFiberDecay

/-! The exact posterior law and the collision identity in Appendix H.1
for the physical quotient and its centered thermal source. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.PauliGibbs PaperA.LogicalFiber PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

/-- The equilibrium pairing on the physical Pauli quotient. -/
def weightedPairing (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (f g : PauliClass L → ℝ) : ℝ :=
  ∑ x, weight hL wX wZ x * f x * g x

/-- The autocorrelation of the initialized unit source of H.1. -/
def warmSourceResponse (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (origin : Syndrome (L := L) → PauliClass L) (t : ℝ) : ℝ :=
  let h₀ := centeredWarmDensity hL origin
  weightedPairing hL wX wZ h₀ (evolve (generator hL wX wZ r) t h₀) / 4095

/-- The posterior mass of an individual quotient label in its syndrome fiber. -/
def warmSourcePosterior (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (origin : Syndrome (L := L) → PauliClass L) (t : ℝ) (x : PauliClass L) : ℝ :=
  (1 + evolve (generator hL wX wZ r) t (centeredWarmDensity hL origin) x) / 4096

theorem weightedPairing_evolve_selfadjoint (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (t : ℝ) (f g : PauliClass L → ℝ) :
    weightedPairing hL wX wZ f (evolve (generator hL wX wZ r) t g) =
      weightedPairing hL wX wZ (evolve (generator hL wX wZ r) t f) g := by
  let ν := weight hL wX wZ
  let K := NormedSpace.exp (t • generator hL wX wZ r)
  change (∑ x, ν x * f x * (∑ y, K x y * g y)) =
    ∑ y, ν y * (∑ x, K y x * f x) * g y
  calc
    _ = ∑ x, ∑ y, (ν x * K x y) * (f x * g y) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_congr rfl (fun y _ => by ring)
    _ = ∑ x, ∑ y, (ν y * K y x) * (f x * g y) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        congrArg (fun z : ℝ => z * (f x * g y))
          (kernel_detailedBalance hL wX wZ r hkms t x y)
    _ = ∑ y, ∑ x, (ν y * K y x) * (f x * g y) := Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_congr rfl (fun x _ => by ring)

set_option maxHeartbeats 850000 in
/-- The posterior formula reads the push-forward of the actual
initialized probability mass under the original quotient kernel. -/
theorem warmSourcePosterior_eq_pushed_mass (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (hr : ∀ a ω, 0 ≤ r a ω) (origin : Syndrome (L := L) → PauliClass L)
    (t : ℝ) (ht : 0 ≤ t) (x : PauliClass L) :
    (∑ y : PauliClass L,
      (if y = origin (syndrome hL y) then syndromeGibbsWeight wX wZ (syndrome hL y) else 0) *
        NormedSpace.exp (t • generator hL wX wZ r) y x) =
      syndromeGibbsWeight wX wZ (syndrome hL x) * warmSourcePosterior hL wX wZ r origin t x := by
  let ν := weight hL wX wZ
  let K := NormedSpace.exp (t • generator hL wX wZ r)
  let h₀ := centeredWarmDensity hL origin
  have read (y : PauliClass L) :
      (if y = origin (syndrome hL y) then syndromeGibbsWeight wX wZ (syndrome hL y) else 0) =
        ν y * (1 + h₀ y) := by
    change (if y = origin (syndrome hL y) then syndromeGibbsWeight wX wZ (syndrome hL y) else 0) =
      (syndromeGibbsWeight wX wZ (syndrome hL y) / 4096) *
        (1 + ((if y = origin (syndrome hL y) then 4096 else 0) - 1))
    by_cases h : y = origin (syndrome hL y)
    · simp only [ite_eq_left h]
      ring
    · simp only [ite_eq_right h]
      ring
  have row : ∑ y, K x y = 1 := (kernel_probability hL wX wZ r hr t ht x).2
  calc
    _ = ∑ y, (ν y * K y x) * (1 + h₀ y) := by
      apply Finset.sum_congr rfl
      intro y _
      change _ * K y x = _
      rw [read]
      ring
    _ = ∑ y, ν x * (K x y * (1 + h₀ y)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [show ν y * K y x = ν x * K x y from kernel_detailedBalance hL wX wZ r hkms t y x]
      ring
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [mul_add, Finset.sum_add_distrib, mul_one, row]
      change (syndromeGibbsWeight wX wZ (syndrome hL x) / 4096) +
        (syndromeGibbsWeight wX wZ (syndrome hL x) / 4096) *
          evolve (generator hL wX wZ r) t h₀ x = _
      unfold warmSourcePosterior
      ring

theorem warmSourcePosterior_nonneg (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (hr : ∀ a ω, 0 ≤ r a ω) (origin : Syndrome (L := L) → PauliClass L)
    (t : ℝ) (ht : 0 ≤ t) (x : PauliClass L) :
    0 ≤ warmSourcePosterior hL wX wZ r origin t x := by
  have positive (s : Syndrome (L := L)) : 0 < syndromeGibbsWeight wX wZ s := by
    unfold syndromeGibbsWeight gibbsWeight
    exact div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)
  have nonneg :
      0 ≤ syndromeGibbsWeight wX wZ (syndrome hL x) * warmSourcePosterior hL wX wZ r origin t x := by
    rw [← warmSourcePosterior_eq_pushed_mass hL wX wZ r hkms hr origin t ht]
    apply Finset.sum_nonneg
    intro y _
    refine mul_nonneg ?_ ((kernel_probability hL wX wZ r hr t ht y).1 x)
    split
    · exact (positive _).le
    · exact le_rfl
  exact nonneg_of_mul_nonneg_right nonneg (positive _)

private theorem centeredWarmDensity_evolve_sum_fiber (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s)
    (t : ℝ) (s : Syndrome (L := L)) :
    (∑ x : SyndromeFiber hL s,
      evolve (generator hL wX wZ r) t (centeredWarmDensity hL origin) x.val) = 0 := by
  let h := evolve (generator hL wX wZ r) t (centeredWarmDensity hL origin)
  have center : logicalAverage hL h = 0 := by
    dsimp only [h]
    rw [logicalAverage_evolve, logicalAverage_centeredWarmDensity hL origin ho]
    simp [evolve]
  have zero := congrFun center (origin s)
  rw [logicalAverage_eq_fiber_average, ho s] at zero
  exact (mul_eq_zero.mp zero).resolve_left (by norm_num)

theorem warmSourcePosterior_sum_fiber (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s)
    (t : ℝ) (s : Syndrome (L := L)) :
    (∑ x : SyndromeFiber hL s, warmSourcePosterior hL wX wZ r origin t x.val) = 1 := by
  let h := evolve (generator hL wX wZ r) t (centeredWarmDensity hL origin)
  have sumZero : (∑ x : SyndromeFiber hL s, h x.val) = 0 :=
    centeredWarmDensity_evolve_sum_fiber hL wX wZ r origin ho t s
  have hcard : Fintype.card (SyndromeFiber hL s) = 4096 :=
    Nat.card_eq_fintype_card.symm.trans (syndromeFiber_card hL s)
  change (∑ x : SyndromeFiber hL s, (1 + h x.val) / 4096) = 1
  rw [← Finset.sum_div, Finset.sum_add_distrib, sumZero, add_zero, Finset.sum_const,
    Finset.card_univ, hcard, nsmul_eq_mul]
  norm_num

/-- Detailed balance and the semigroup law produce the factor (2t). -/
theorem warmSourceResponse_double (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (origin : Syndrome (L := L) → PauliClass L) (t : ℝ) :
    warmSourceResponse hL wX wZ r origin (2*t) =
      weightedNormSq hL wX wZ
        (evolve (generator hL wX wZ r) t (centeredWarmDensity hL origin)) / 4095 := by
  dsimp only [warmSourceResponse]
  rw [two_mul, evolve_add, weightedPairing_evolve_selfadjoint hL wX wZ r hkms]
  simp only [weightedPairing, weightedNormSq, pow_two, mul_assoc]

/-- The exact posterior collision identity in H.1. -/
theorem warmSourcePosterior_collision (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (origin : Syndrome (L := L) → PauliClass L) (t : ℝ) :
    (∑ s, syndromeGibbsWeight wX wZ s *
      ∑ x : SyndromeFiber hL s, (warmSourcePosterior hL wX wZ r origin t x.val - 1/4096)^2) =
      (4095 / 4096 : ℝ) * warmSourceResponse hL wX wZ r origin (2*t) := by
  let h := evolve (generator hL wX wZ r) t (centeredWarmDensity hL origin)
  have sumEq :
      (∑ s, syndromeGibbsWeight wX wZ s *
        ∑ x : SyndromeFiber hL s, (warmSourcePosterior hL wX wZ r origin t x.val - 1/4096)^2) =
        weightedNormSq hL wX wZ h / 4096 := by
    unfold weightedNormSq
    rw [← Finset.sum_fiberwise Finset.univ (syndrome hL)]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
      (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp),
      Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    rw [weight, x.property]
    change syndromeGibbsWeight wX wZ s * ((1+h x.val) / 4096 - 1/4096)^2 = _
    ring
  rw [sumEq, warmSourceResponse_double hL wX wZ r hkms]
  change weightedNormSq hL wX wZ h / 4096 =
    (4095 / 4096 : ℝ) * (weightedNormSq hL wX wZ h / 4095)
  ring

/-- The probability of the fixed decoder's label, averaged over the true
syndrome marginal, is the normalized autocorrelation of the source. -/
theorem warmSourcePosterior_fixed_label (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s)
    (t : ℝ) :
    (∑ s, syndromeGibbsWeight wX wZ s * warmSourcePosterior hL wX wZ r origin t (origin s)) =
      1/4096 + (4095 / 4096 : ℝ) * warmSourceResponse hL wX wZ r origin t := by
  let h := evolve (generator hL wX wZ r) t (centeredWarmDensity hL origin)
  let π := syndromeGibbsWeight wX wZ
  let ν := weight hL wX wZ
  have meanZero : (∑ x, ν x * h x) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ (syndrome hL)]
    apply Finset.sum_eq_zero
    intro s _
    rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
      (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]
    have density (x : SyndromeFiber hL s) : ν x.val = π s / 4096 := by dsimp [ν,π,weight]; rw [x.property]
    simp only [density, ← Finset.mul_sum]
    rw [show (∑ x : SyndromeFiber hL s, h x.val) = 0 from
      centeredWarmDensity_evolve_sum_fiber hL wX wZ r origin ho t s, mul_zero]
  let keep (x : PauliClass L) := if x = origin (syndrome hL x) then π (syndrome hL x) * h x else 0
  have term (x : PauliClass L) : ν x * centeredWarmDensity hL origin x * h x =
      keep x - ν x * h x := by
    unfold keep centeredWarmDensity
    by_cases h0 : x = origin (syndrome hL x)
    · simp only [ite_eq_left h0]
      change (π (syndrome hL x) / 4096) * (4096-1) * h x =
        π (syndrome hL x) * h x - (π (syndrome hL x) / 4096) * h x
      ring
    · simp only [ite_eq_right h0]
      ring
  have selected : (∑ x, keep x) = ∑ s, π s * h (origin s) := by
    rw [← Finset.sum_fiberwise Finset.univ (syndrome hL)]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
      (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]
    let o : SyndromeFiber hL s := ⟨origin s, ho s⟩
    rw [Finset.sum_eq_single o]
    · change (if o.val = origin (syndrome hL o.val) then π (syndrome hL o.val) * h o.val else 0) = _
      rw [o.property, ite_eq_left (show o.val = origin s from rfl)]
    · intro x _ ne
      change (if x.val = origin (syndrome hL x.val) then π (syndrome hL x.val) * h x.val else 0) = 0
      rw [x.property]
      exact ite_eq_right (fun eq => ne (Subtype.ext eq))
    · simp
  have pairing : weightedPairing hL wX wZ (centeredWarmDensity hL origin) h =
      ∑ s, π s * h (origin s) := by
    unfold weightedPairing
    simp only [show weight hL wX wZ = ν from rfl, term, Finset.sum_sub_distrib,
      meanZero, sub_zero, selected]
  have hπ : ∑ s, π s = 1 := (syndromeGibbsLaw wX wZ).normalized
  change (∑ s, π s * ((1+h (origin s))/4096)) =
    1/4096 + (4095/4096 : ℝ) * (weightedPairing hL wX wZ (centeredWarmDensity hL origin) h / 4095)
  rw [pairing]
  calc
    _ = ((∑ s, π s) + ∑ s, π s * h (origin s)) / 4096 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    _ = _ := by rw [hπ]; ring

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeWarmSourcePosterior

-- P1 SOURCE PaperA.PhysicalSlabReferenceEvent block
/-
module

public import PaperA.PauliSlabNetworkEvent
public import PaperA.FKSlabEnlargement
public import PaperA.IsingTorusBondAnchors
public import PaperA.FKGraphRelabel
public import PaperA.ContractibleCellGeometry
public import PaperA.NativeWarmSourceDefectDecay

section PhysicalSlabIntrinsic

/-! Intrinsic coordinates for the actual check edges of every physical slab. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Slab PaperA.FK.Torus
open PaperA.PauliSlabPotential PaperA.PauliSlabGibbs PaperA.PauliSlabAuxiliary PaperA.PauliSlabFilling
open PaperA.Ising PaperA.FK.Torus.IsingGeometry PaperA.ThermalDynamics
open PaperA.SlabNetworkFilms
local notation "IntrinsicVertex" => PaperA.FK.SlabEnlargement.Vertex
local notation "IntrinsicEdge" => PaperA.FK.SlabEnlargement.Edge
local notation "intrinsicGraph" => PaperA.FK.SlabEnlargement.slabGraph

variable {L k : ℕ} [NeZero L]

omit [NeZero L] in
private theorem blockEnd_le (b : Fin (L/k)) : (b.val + 1) * k ≤ L :=
  (Nat.mul_le_mul_right k (Nat.succ_le_of_lt b.isLt)).trans (Nat.div_mul_le_self L k)

/-- Local coordinates on the physical transverse block. -/
def blockCoordinate (b : Fin (L/k)) : Fin k ≃ {x : Fin L // inBlock k b x} where
  toFun x := ⟨⟨b.val*k + x.val, by
    have h := blockEnd_le b
    simp only [Nat.add_mul, one_mul] at h
    omega⟩, by
    change b.val*k ≤ b.val*k+x.val ∧ b.val*k+x.val < (b.val+1)*k
    simp only [Nat.add_mul, one_mul]
    omega⟩
  invFun x := ⟨x.val.val - b.val*k, by
    have h : b.val*k ≤ x.val.val ∧ x.val.val < b.val*k+k := by
      simpa only [inBlock, Nat.add_mul, one_mul] using x.property
    omega⟩
  left_inv x := Fin.ext (by simp)
  right_inv x := Subtype.ext (Fin.ext (by
    have h := x.property.1
    change b.val*k + (x.val.val - b.val*k) = x.val.val
    omega))

omit [NeZero L] in
private theorem blockCoordinate_val (b : Fin (L/k)) (x : Fin k) :
    (blockCoordinate b x).val.val = b.val*k + x.val := rfl

private theorem blockCoordinate_succ (b : Fin (L/k)) (x : Fin k) (hx : x.val+1 < k) :
    (blockCoordinate b ⟨x.val+1, hx⟩).val = (blockCoordinate b x).val + 1 := by
  apply Fin.ext
  have hb := blockEnd_le b
  rw [Nat.add_mul, one_mul] at hb
  have hlt : (blockCoordinate b x).val.val + 1 < L := by
    rw [blockCoordinate_val]
    omega
  simp only [Fin.val_add_one_of_lt' hlt, blockCoordinate_val]
  change b.val*k+(x.val+1) = b.val*k+x.val+1
  omega

private theorem blockCoordinate_forward_iff (hsize : k < L) (b : Fin (L/k)) (x : Fin k) :
    inBlock k b ((blockCoordinate b x).val+1) ↔ x.val+1 < k := by
  constructor
  · intro hm
    let a : Fin L := (blockCoordinate b x).val
    have hb : b.val*k+k ≤ L := by simpa only [Nat.add_mul, one_mul] using blockEnd_le b
    have ha : a.val = b.val*k+x.val := rfl
    have hx := a.isLt
    have h : b.val*k ≤ (a+1).val ∧ (a+1).val < b.val*k+k := by
      simpa only [a, inBlock, Nat.add_mul, one_mul] using hm
    by_cases hlt : a.val + 1 < L
    · rw [Fin.val_add_one_of_lt' hlt] at h
      omega
    · have hwrap : (a+1).val = 0 := by
        have hk : 1 ≤ k := Nat.succ_le_of_lt ((Nat.zero_le x.val).trans_lt x.isLt)
        have hL1 := hk.trans_lt hsize
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hL1,
          show a.val+1 = L by omega, Nat.mod_self]
      rw [hwrap] at h
      omega
  · intro hx
    rw [← blockCoordinate_succ b x hx]
    exact (blockCoordinate b ⟨_, hx⟩).property

private theorem blockCoordinate_in_arc (hk : 0 < k) (hsize : k < L) (b : Fin (L/k)) (x : Fin k) :
    (blockArc b hk hsize).contains (blockCoordinate b x).val := by
  have hl : x.val < L := x.isLt.trans hsize
  have hx : (blockCoordinate b x).val = (blockArc b hk hsize).start + (x.val : Fin L) := by
    apply Fin.ext
    have hb := blockEnd_le b
    rw [Nat.add_mul, one_mul] at hb
    have hcast : ((x.val : ℕ) : Fin L).val = x.val := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hl]
    have hlt : (blockArc b hk hsize).start.val + ((x.val : ℕ) : Fin L).val < L := by
      rw [hcast]
      change b.val*k+x.val < L
      omega
    rw [Fin.val_add_eq_of_add_lt hlt, hcast, blockCoordinate_val]
    rfl
  change ((blockCoordinate b x).val - (blockArc b hk hsize).start).val ≤ k-1
  rw [hx, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hl]
  omega

/-- Directions of the two tangent circles and the two transverse paths,
in the physical coordinates of this sector. -/
def slabDirectionEquiv (j : SlabDirection) : (Fin 2 ⊕ Fin 2) ≃ Axis :=
  (finSumFinEquiv (m := 2) (n := 2)).trans (slabAxisFrame j)

theorem slabDirectionEquiv_tangent (j : SlabDirection) (i : Fin 2) :
    slabDirectionEquiv j (.inl i) = slabAxisFrame j (Fin.castAdd 2 i) := rfl

theorem slabDirectionEquiv_transverse (j : SlabDirection) (i : Fin 2) :
    slabDirectionEquiv j (.inr i) = transverseAxis (tangentDirection j) i :=
  slabAxisFrame_transverse j i

/-- The two periodic coordinates are unchanged in the scan frame, and the
two finite transverse coordinates are offset by the physical block origin. -/
def slabVertexEquiv (j : SlabDirection) (B : SlabBlock L k) :
    IntrinsicVertex L k ≃ SlabVertex j B where
  toFun x :=
    let v (i : Axis) := Sum.elim x.1 (fun t => (blockCoordinate (B t) (x.2 t)).val) ((slabDirectionEquiv j).symm i)
    ⟨v, fun i => by
      rw [← slabDirectionEquiv_transverse j i]
      simpa only [v, Equiv.symm_apply_apply, Sum.elim_inr] using (blockCoordinate (B i) (x.2 i)).property⟩
  invFun v :=
    (fun i => v.val (slabDirectionEquiv j (.inl i)),
     fun i => (blockCoordinate (B i)).symm ⟨v.val (transverseAxis (tangentDirection j) i), v.property i⟩)
  left_inv x := by
    apply Prod.ext
    · funext i
      change Sum.elim x.1 _ ((slabDirectionEquiv j).symm (slabDirectionEquiv j (.inl i))) = x.1 i
      rw [Equiv.symm_apply_apply]
      rfl
    · funext i
      apply (blockCoordinate (B i)).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      change Sum.elim x.1 _ ((slabDirectionEquiv j).symm (transverseAxis (tangentDirection j) i)) = _
      rw [← slabDirectionEquiv_transverse j i, Equiv.symm_apply_apply]
      rfl
  right_inv v := by
    apply Subtype.ext
    funext a
    obtain ⟨i, rfl⟩ := (slabDirectionEquiv j).surjective a
    change Sum.elim _ _ ((slabDirectionEquiv j).symm (slabDirectionEquiv j i)) = _
    rw [Equiv.symm_apply_apply]
    cases i with
    | inl i => rfl
    | inr i =>
      rw [slabDirectionEquiv_transverse]
      exact congrArg Subtype.val ((blockCoordinate (B i)).apply_symm_apply
        ⟨v.val (transverseAxis (tangentDirection j) i), v.property i⟩)

omit [NeZero L] in
theorem slabVertexEquiv_tangent (j : SlabDirection) (B : SlabBlock L k)
    (x : IntrinsicVertex L k) (i : Fin 2) :
    (slabVertexEquiv j B x).val (slabDirectionEquiv j (.inl i)) = x.1 i := by
  change Sum.elim x.1 _ ((slabDirectionEquiv j).symm (slabDirectionEquiv j (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [NeZero L] in
private theorem slabVertexEquiv_transverse (j : SlabDirection) (B : SlabBlock L k)
    (x : IntrinsicVertex L k) (i : Fin 2) :
    (slabVertexEquiv j B x).val (slabDirectionEquiv j (.inr i)) = (blockCoordinate (B i) (x.2 i)).val := by
  change Sum.elim x.1 _ ((slabDirectionEquiv j).symm (slabDirectionEquiv j (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Each physical transverse coordinate belongs to the scan arc of its block. -/
theorem slabVertex_transverse_in_arc (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (v : SlabVertex j B) (i : Fin 2) :
    (slabScanArcs B hk hsize i).contains (v.val (slabAxisFrame j (Fin.natAdd 2 i))) := by
  obtain ⟨x, rfl⟩ := (slabVertexEquiv j B).surjective v
  rw [slabAxisFrame_transverse, ← slabDirectionEquiv_transverse j i, slabVertexEquiv_transverse]
  exact blockCoordinate_in_arc hk hsize (B i) (x.2 i)

/-- A positive product-slab bond written as a direction and its anchor. -/
def IntrinsicAnchor (L k : ℕ) :=
  {p : (Fin 2 ⊕ Fin 2) × IntrinsicVertex L k //
    p.1.elim (fun _ => True) (fun i => (p.2.2 i).val+1 < k)}

def intrinsicEdgeAnchor : IntrinsicEdge L k ≃ IntrinsicAnchor L k where
  toFun
    | .inl a => ⟨(.inl a.1, a.2), trivial⟩
    | .inr a => ⟨(.inr a.val.1, a.val.2), a.property⟩
  invFun
    | ⟨(.inl i, x), _⟩ => .inl (i,x)
    | ⟨(.inr i, x), h⟩ => .inr ⟨(i,x), h⟩
  left_inv := by rintro (a | a) <;> rfl
  right_inv := by rintro ⟨⟨a | a, x⟩, h⟩ <;> rfl

private theorem placedAnchor_src (j : SlabDirection) (B : SlabBlock L k) (e : IntrinsicEdge L k) :
    (slabVertexEquiv j B ((intrinsicGraph L k).src e)).val =
      (slabVertexEquiv j B (intrinsicEdgeAnchor e).val.2).val := by
  cases e <;> rfl

private theorem placedAnchor_dst (j : SlabDirection) (B : SlabBlock L k) (e : IntrinsicEdge L k) :
    let d := slabDirectionEquiv j (intrinsicEdgeAnchor e).val.1
    let x := (slabVertexEquiv j B (intrinsicEdgeAnchor e).val.2).val
    (slabVertexEquiv j B ((intrinsicGraph L k).dst e)).val = Function.update x d (x d + 1) := by
  dsimp only
  funext a
  obtain ⟨i, rfl⟩ := (slabDirectionEquiv j).surjective a
  rcases e with ⟨d,x⟩ | ⟨⟨d,x⟩,hd⟩
  · change (slabVertexEquiv j B (Function.update x.1 d (x.1 d+1),x.2)).val _ =
      Function.update (slabVertexEquiv j B x).val (slabDirectionEquiv j (.inl d))
        ((slabVertexEquiv j B x).val (slabDirectionEquiv j (.inl d))+1) _
    cases i with
    | inl i =>
      by_cases h : i = d
      · subst i; simp only [Function.update_self, slabVertexEquiv_tangent]
      · rw [Function.update_of_ne ((slabDirectionEquiv j).injective.ne (fun he => h (Sum.inl.inj he))),
          slabVertexEquiv_tangent, slabVertexEquiv_tangent]
        exact Function.update_of_ne h _ _
    | inr i =>
      rw [Function.update_of_ne ((slabDirectionEquiv j).injective.ne (by simp)),
        slabVertexEquiv_transverse, slabVertexEquiv_transverse]
  · change (slabVertexEquiv j B (x.1,Function.update x.2 d ⟨_,hd⟩)).val _ =
      Function.update (slabVertexEquiv j B x).val (slabDirectionEquiv j (.inr d))
        ((slabVertexEquiv j B x).val (slabDirectionEquiv j (.inr d))+1) _
    cases i with
    | inl i =>
      rw [Function.update_of_ne ((slabDirectionEquiv j).injective.ne (by simp)),
        slabVertexEquiv_tangent, slabVertexEquiv_tangent]
    | inr i =>
      by_cases h : i = d
      · subst i
        simp only [Function.update_self, slabVertexEquiv_transverse]
        exact blockCoordinate_succ (B d) (x.2 d) hd
      · rw [Function.update_of_ne ((slabDirectionEquiv j).injective.ne (fun he => h (Sum.inr.inj he))),
          slabVertexEquiv_transverse, slabVertexEquiv_transverse]
        exact congrArg (fun q => (blockCoordinate (B i) q).val) (Function.update_of_ne h _ _)

def internalEdgeOfBond (j : SlabDirection) (B : SlabBlock L k) (b : Bond L)
    (h : shapeInSlab k j B b.val.shape) : SlabInternalEdge k j B := by
  if hz : slabKind j = .z then
    exact ⟨Sum.inl b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, b.property, h⟩⟩
  else
    have hx : slabKind j = .x := by cases he : slabKind j <;> simp_all
    exact ⟨Sum.inr b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, b.property, h⟩⟩

private theorem edgeBond_internalEdgeOfBond (j : SlabDirection) (B : SlabBlock L k) (b : Bond L)
    (h : shapeInSlab k j B b.val.shape) : edgeBond (internalEdgeOfBond j B b h) = b := by
  unfold internalEdgeOfBond
  split <;> apply Subtype.ext <;> rfl

private theorem physicalSlabBond_injective (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) :
    Function.Injective (edgeBond (j := j) (B := B)) := by
  intro a b hab
  exact (physicalEdgeCode hL j B).injective (congrArg (fun c : Bond L => edgeKey c.val) hab)

def placedBond (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (e : IntrinsicEdge L k) : Bond L :=
  bondOfAnchor hL (slabDirectionEquiv j (intrinsicEdgeAnchor e).val.1)
    (slabVertexEquiv j B (intrinsicEdgeAnchor e).val.2).val

private theorem placedBond_endpoints (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (e : IntrinsicEdge L k) :
    ({(graph L).src (placedBond hL j B e), (graph L).dst (placedBond hL j B e)} : Finset (Vertex L)) =
      {(slabVertexEquiv j B ((intrinsicGraph L k).src e)).val,
       (slabVertexEquiv j B ((intrinsicGraph L k).dst e)).val} := by
  rw [placedBond, graph_endpoints_bondOfAnchor, placedAnchor_src, placedAnchor_dst]

def placeSlabEdge (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (e : IntrinsicEdge L k) : SlabInternalEdge k j B :=
  internalEdgeOfBond j B (placedBond hL j B e) (by
    intro i
    let a := transverseAxis (tangentDirection j) i
    change inBlock k (B i) ((graph L).src (placedBond hL j B e) a) ∧
      inBlock k (B i) ((graph L).dst (placedBond hL j B e) a)
    obtain (h | h) := ordered_or_swapped_of_pair_eq (placedBond_endpoints hL j B e)
    · rw [h.1, h.2]
      exact ⟨(slabVertexEquiv j B ((intrinsicGraph L k).src e)).property i,
        (slabVertexEquiv j B ((intrinsicGraph L k).dst e)).property i⟩
    · rw [h.1, h.2]
      exact ⟨(slabVertexEquiv j B ((intrinsicGraph L k).dst e)).property i,
        (slabVertexEquiv j B ((intrinsicGraph L k).src e)).property i⟩)

private theorem edgeBond_placeSlabEdge (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (e : IntrinsicEdge L k) : edgeBond (placeSlabEdge hL j B e) = placedBond hL j B e :=
  edgeBond_internalEdgeOfBond j B _ _

theorem placeSlabEdge_bijective (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hsize : k < L) : Function.Bijective (placeSlabEdge hL j B) := by
  constructor
  · intro a b hab
    have h := congrArg (fun x : SlabInternalEdge k j B => bondAnchor (edgeBond x)) hab
    simp only [edgeBond_placeSlabEdge, placedBond, bondAnchor_bondOfAnchor] at h
    obtain ⟨hd,hx⟩ := Prod.mk.inj h
    exact intrinsicEdgeAnchor.injective (Subtype.ext (Prod.ext
      ((slabDirectionEquiv j).injective hd) ((slabVertexEquiv j B).injective (Subtype.ext hx))))
  · intro e
    let b := edgeBond e
    let d := b.val.axis
    let x := (bondAnchor b).2
    have hb : bondOfAnchor hL d x = b := bondOfAnchor_bondAnchor hL b
    have hpair := graph_endpoints_bondOfAnchor hL d x
    rw [hb] at hpair
    have inside : (∀ i, inBlock k (B i) (x (transverseAxis (tangentDirection j) i))) ∧
        ∀ i, inBlock k (B i) (Function.update x d (x d + 1) (transverseAxis (tangentDirection j) i)) := by
      have hends (i : Fin 2) :
          inBlock k (B i) ((graph L).src b (transverseAxis (tangentDirection j) i)) ∧
          inBlock k (B i) ((graph L).dst b (transverseAxis (tangentDirection j) i)) := edgeBond_shape e i
      obtain (h | h) := ordered_or_swapped_of_pair_eq hpair
      · exact ⟨fun i => h.1 ▸ (hends i).1, fun i => h.2 ▸ (hends i).2⟩
      · exact ⟨fun i => h.2 ▸ (hends i).2, fun i => h.1 ▸ (hends i).1⟩
    let v := (slabVertexEquiv j B).symm ⟨x, inside.1⟩
    let a := (slabDirectionEquiv j).symm d
    have hv : (slabVertexEquiv j B v).val = x :=
      congrArg Subtype.val ((slabVertexEquiv j B).apply_symm_apply ⟨x, inside.1⟩)
    have ha : slabDirectionEquiv j a = d := Equiv.apply_symm_apply _ _
    have allowed : a.elim (fun _ => True) (fun i => (v.2 i).val+1 < k) := by
      cases h : a with
      | inl i => trivial
      | inr i =>
        have hd : d = transverseAxis (tangentDirection j) i := by
          rw [← ha, h, slabDirectionEquiv_transverse]
        have hcoord := slabVertexEquiv_transverse j B v i
        rw [slabDirectionEquiv_transverse, hv] at hcoord
        have hnext := inside.2 i
        rw [hd, Function.update_self, hcoord] at hnext
        exact (blockCoordinate_forward_iff hsize (B i) (v.2 i)).1 hnext
    let q : IntrinsicAnchor L k := ⟨(a,v), allowed⟩
    refine ⟨intrinsicEdgeAnchor.symm q, physicalSlabBond_injective hL j B ?_⟩
    rw [edgeBond_placeSlabEdge, placedBond, Equiv.apply_symm_apply]
    change bondOfAnchor hL (slabDirectionEquiv j a) (slabVertexEquiv j B v).val = b
    rwa [ha, hv]

/-- Every physical slab, in either sector and at any packed position,
has the product-slab vertices, bonds and unoriented incidences. -/
def slabGraph_relabel_intrinsic (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hsize : k < L) : GraphRelabel (intrinsicGraph L k) (slabGraph j B) where
  vertex := slabVertexEquiv j B
  edge := Equiv.ofBijective (placeSlabEdge hL j B) (placeSlabEdge_bijective hL j B hsize)
  ends e := by
    have h := ordered_or_swapped_of_pair_eq (placedBond_endpoints hL j B e)
    rw [← edgeBond_placeSlabEdge] at h
    exact h.imp (fun g => ⟨Subtype.ext g.1, Subtype.ext g.2⟩)
      (fun g => ⟨Subtype.ext g.1, Subtype.ext g.2⟩)

@[simp] theorem slabGraph_relabel_intrinsic_vertex (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hsize : k < L) :
    (slabGraph_relabel_intrinsic hL j B hsize).vertex = slabVertexEquiv j B := rfl

end
end PaperA.PauliSlabScan

end
end PhysicalSlabIntrinsic

section PhysicalSlabReferenceEvent

/-! E.4 uses the same ordinary FK failure probability for every packed
slab, with exactly the shared-endpoint scan event of the reference slab. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Slab PaperA.FK.Torus
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabFilling
open PaperA.SlabNetworkFilms PaperA.SlabNetworkFilms.ScanMesh PaperA.ContractibleCell
open PaperA.Ising PaperA.ThermalDynamics
open PaperA.NativeCellGap (shapeInCell)
local notation "IntrinsicVertex" => PaperA.FK.SlabEnlargement.Vertex
local notation "IntrinsicEdge" => PaperA.FK.SlabEnlargement.Edge
local notation "intrinsicGraph" => PaperA.FK.SlabEnlargement.slabGraph

variable {L k : ℕ} [NeZero L]

omit [NeZero L] in
private theorem insideWord_iff_tiles (U : Axis → Arc L) (w : Word L 4) :
    insideWord U w ↔ ∀ i, insideTile (U i) (tiles w i) := by
  constructor
  · rintro ⟨h0,h1,h2,h3,_⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨h 0,h 1,h 2,h 3,trivial⟩

private theorem framedVertex_inside_iff (hL : 5 ≤ L) {j : SlabDirection} {B : SlabBlock L k}
    (U : Axis → Arc L) (v : SlabVertex j B) :
    insideWord U (framedVertexWord v) ↔ ∀ i, (U i).contains (v.val (slabAxisFrame j i)) := by
  rw [insideWord_iff_tiles]
  apply forall_congr'
  intro i
  have ht := axisWordEquiv_tiles (slabAxisFrame j) (framedVertexWord v) i
  rw [show axisWordEquiv (slabAxisFrame j) (framedVertexWord v) = vertexWord v from
    (axisWordEquiv (slabAxisFrame j)).apply_symm_apply _] at ht
  rw [← ht, vertexWord_eq_native hL, native, tiles_four]
  simp only [Finset.notMem_empty, ite_false, insideTile]

private theorem framedEdge_inside_iff (hL : 5 ≤ L) {j : SlabDirection} {B : SlabBlock L k}
    (U : Axis → Arc L) (hU : ∀ i, (U i).width+1 < L) (e : SlabInternalEdge k j B) :
    insideWord U (framedEdgeCode hL j B e) ↔
      insideWord U (framedVertexWord ((slabGraph j B).src e)) ∧
        insideWord U (framedVertexWord ((slabGraph j B).dst e)) := by
  let f := slabAxisFrame j
  let C (i : Axis) := U (f.symm i)
  have hc : insideWord U (framedEdgeCode hL j B e) ↔ insideProduct (boxProduct C) (edgeWord e) := by
    have product : insideProduct (boxProduct C) (edgeWord e) ↔
        ∀ i, insideTile (C i) (tiles (edgeWord e) i) := by
      simpa only [four_tiles, boxProduct, insideAxis] using
        insideProduct_four_iff (boxProduct C) (tiles (edgeWord e))
    rw [insideWord_iff_tiles, product]
    conv_rhs => rw [f.symm.forall_congr_left]
    apply forall_congr'
    intro i
    have ht := axisWordEquiv_tiles f (framedEdgeCode hL j B e) i
    rw [show axisWordEquiv f (framedEdgeCode hL j B e) = edgeWord e from
      (axisWordEquiv f).apply_symm_apply _] at ht
    rw [← ht]
    simp only [C, Equiv.symm_symm, Equiv.symm_apply_apply]
  let a := (edgeBond e).val
  have ha : legal (· ∈ ({a.axis} : Finset Axis)) a.shape := by
    simpa [legalEdge, a] using (edgeBond e).property
  have hw (i : Axis) : (C i).width+1 < L := hU _
  have endpoints : shapeInCell C a.shape ↔
      (∀ i, (U i).contains (((slabGraph j B).src e).val (f i))) ∧
      (∀ i, (U i).contains (((slabGraph j B).dst e).val (f i))) := by
    constructor
    · intro h
      constructor
      · intro i
        have hi := (h (f i)).1
        change (C (f i)).contains (((slabGraph j B).src e).val (f i)) at hi
        simpa only [C, Equiv.symm_apply_apply] using hi
      · intro i
        have hi := (h (f i)).2
        change (C (f i)).contains (((slabGraph j B).dst e).val (f i)) at hi
        simpa only [C, Equiv.symm_apply_apply] using hi
    · rintro ⟨hsrc, hdst⟩ i
      have hs := hsrc (f.symm i)
      have hd := hdst (f.symm i)
      rw [Equiv.apply_symm_apply] at hs hd
      exact ⟨hs,hd⟩
  rw [hc, framedVertex_inside_iff hL, framedVertex_inside_iff hL, ← endpoints]
  exact ⟨shapeInCell_of_inside_word hL C _ _ ha, inside_word_of_shapeInCell hL C hw _ _ ha⟩

private theorem placedVertex_box_iff (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (A D : Arc L) (x : IntrinsicVertex L k) :
    insideWord (box A D (slabScanArcs B hk hsize)) (framedVertexWord (slabVertexEquiv j B x)) ↔
      A.contains (x.1 0) ∧ D.contains (x.1 1) := by
  have h0 := slabVertexEquiv_tangent j B x 0
  have h1 := slabVertexEquiv_tangent j B x 1
  rw [slabDirectionEquiv_tangent] at h0 h1
  rw [framedVertex_inside_iff hL]
  constructor
  · intro h
    have ha := h 0
    have hd := h 1
    change A.contains ((slabVertexEquiv j B x).val (slabAxisFrame j (Fin.castAdd 2 0))) at ha
    change D.contains ((slabVertexEquiv j B x).val (slabAxisFrame j (Fin.castAdd 2 1))) at hd
    exact ⟨h0 ▸ ha, h1 ▸ hd⟩
  · rintro ⟨ha,hd⟩ i
    fin_cases i
    · exact h0.symm ▸ ha
    · exact h1.symm ▸ hd
    · exact slabVertex_transverse_in_arc j B hk hsize (slabVertexEquiv j B x) 0
    · exact slabVertex_transverse_in_arc j B hk hsize (slabVertexEquiv j B x) 1

variable {n : ℕ}

private theorem slabTube_width (m : ScanMesh L n) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (e : CoarseEdge n)
    (i : Axis) : (m.tube (slabScanArcs B hk hsize) e i).width + 1 < L := by
  have he (a : Fin n) : (m.enlargedArc a).width+1 < L := by
    have h := m.short a
    change m.circle.width a + 2*m.radius + 1 < L
    omega
  have hv (a : Fin n) : (m.vertexArc a).width+1 < L := by
    have h := m.short a
    change 2*m.radius + 1 < L
    omega
  have ht (i : Fin 2) : (slabScanArcs B hk hsize i).width+1 < L :=
    (slabScanArcs_width B hk hsize i).trans_lt hsize
  cases e <;> fin_cases i
  all_goals first | exact he _ | exact hv _ | exact ht _

private theorem relabel_endpoints_iff {V W E D : Type*} {G : Graph V E} {H : Graph W D}
    (f : GraphRelabel G H) (a : E) (x y : V) :
    (H.src (f.edge a) = f.vertex x ∧ H.dst (f.edge a) = f.vertex y ∨
      H.dst (f.edge a) = f.vertex x ∧ H.src (f.edge a) = f.vertex y) ↔
    (G.src a = x ∧ G.dst a = y ∨ G.dst a = x ∧ G.src a = y) := by
  rcases f.ends a with h | h <;> rw [h.1,h.2] <;> simp only [Equiv.apply_eq_iff_eq]
  exact or_comm

private theorem slabTubeStep_map_iff [NeZero n] (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (m : ScanMesh L n) (e : CoarseEdge n)
    (ω : Finset (IntrinsicEdge L k)) (x y : IntrinsicVertex L k) :
    let f := slabGraph_relabel_intrinsic hL j B hsize
    slabTubeStep hL j B (m.tube (slabScanArcs B hk hsize) e) (ω.map f.edge.toEmbedding)
      (f.vertex x) (f.vertex y) ↔ FK.SlabEnlargement.tubeStep m e ω x y := by
  let f := slabGraph_relabel_intrinsic hL j B hsize
  let U := m.tube (slabScanArcs B hk hsize) e
  let G := intrinsicGraph L k
  let I := FK.SlabEnlargement.inTube m e
  have hvertex (a : IntrinsicVertex L k) : insideWord U (framedVertexWord (f.vertex a)) ↔ I a.1 := by
    cases e <;> exact placedVertex_box_iff hL j B hk hsize _ _ a
  have hedge (a : IntrinsicEdge L k) : insideWord U (framedEdgeCode hL j B (f.edge a)) ↔
      I (G.src a).1 ∧ I (G.dst a).1 := by
    rw [framedEdge_inside_iff hL _ (slabTube_width m B hk hsize e)]
    rcases f.ends a with h | h
    · rw [h.1,h.2,hvertex,hvertex]
    · rw [h.1,h.2,hvertex,hvertex]
      exact and_comm
  change slabTubeStep hL j B U (ω.map f.edge.toEmbedding) (f.vertex x) (f.vertex y) ↔
    FK.SlabEnlargement.tubeStep m e ω x y
  constructor
  · rintro ⟨b,hb,hbU,hends⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    have hends' := (relabel_endpoints_iff f a x y).1 hends
    have hh := (hedge a).1 hbU
    refine ⟨?_, ?_, a,ha,hends'⟩
    · rcases hends' with h | h
      · exact h.1 ▸ hh.1
      · exact h.1 ▸ hh.2
    · rcases hends' with h | h
      · exact h.2 ▸ hh.2
      · exact h.2 ▸ hh.1
  · rintro ⟨hx,hy,a,ha,hends⟩
    refine ⟨f.edge a,Finset.mem_map_of_mem f.edge.toEmbedding ha,(hedge a).2 ?_,
      (relabel_endpoints_iff f a x y).2 hends⟩
    rcases hends with h | h <;> rw [h.1,h.2]
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩

/-- The scan event has the same simultaneous endpoints and open tube
paths in the intrinsic slab and in every physical slab. -/
theorem physicalSlabGraphGood_map_iff (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    (ω : Finset (IntrinsicEdge L k)) :
    physicalSlabGraphGood hL j B hk hsize r hr hmesh
      (ω.map (slabGraph_relabel_intrinsic hL j B hsize).edge.toEmbedding) ↔
      FK.SlabEnlargement.meshGoodNetwork L k r hr hmesh ω := by
  let : NeZero (L/r) := ⟨(Nat.div_pos (by omega) hr).ne'⟩
  let f := slabGraph_relabel_intrinsic hL j B hsize
  let m := atSpacing L r hr hmesh
  let T := slabScanArcs B hk hsize
  have zoned (v : CoarseVertex (L/r)) (x : IntrinsicVertex L k) :
      insideWord (m.zone T v) (framedVertexWord (f.vertex x)) ↔ FK.SlabEnlargement.inZone m v x.1 :=
    placedVertex_box_iff hL j B hk hsize _ _ x
  have step (e : CoarseEdge (L/r)) (x y : IntrinsicVertex L k) :=
    slabTubeStep_map_iff hL j B hk hsize m e ω x y
  constructor
  · rintro ⟨x,hx,hwalk⟩
    refine ⟨f.vertex.symm ∘ x, ?_, ?_⟩
    · intro v
      exact (zoned v (f.vertex.symm (x v))).1 (by simpa only [Equiv.apply_symm_apply] using hx v)
    · intro e
      apply (hwalk e).lift f.vertex.symm
      intro a b hab
      apply (step e (f.vertex.symm a) (f.vertex.symm b)).1
      change slabTubeStep hL j B (m.tube T e) (ω.map f.edge.toEmbedding)
        (f.vertex (f.vertex.symm a)) (f.vertex (f.vertex.symm b))
      simpa only [Equiv.apply_symm_apply] using hab
  · rintro ⟨x,hx,hwalk⟩
    refine ⟨f.vertex ∘ x, fun v => (zoned v (x v)).2 (hx v), ?_⟩
    · intro e
      exact (hwalk e).lift f.vertex (fun a b hab => (step e a b).2 hab)

/-- Every physical slab has the same ordinary FK failure probability as
the intrinsic reference slab at the given scan spacing. -/
theorem physicalSlabBadMass_eq_intrinsic (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (p : ℝ) :
    graphEvent (slabGraph j B) (fun _ => p)
      (fun ω => ¬ physicalSlabGraphGood hL j B hk hsize r hr hmesh ω) =
      FK.SlabEnlargement.badNetworkMass p L k r hr hmesh := by
  let f := slabGraph_relabel_intrinsic hL j B hsize
  rw [f.graphEvent_map]
  apply congrArg (graphEvent (intrinsicGraph L k) (fun _ => p))
  funext ω
  exact propext (not_congr (physicalSlabGraphGood_map_iff hL j B hk hsize r hr hmesh ω))

open PaperA.CompletePauliLift PaperA.PauliQuotient PaperA.ThermalFrame PaperA.NativeDavies
open PaperA.FiniteChainEvolution

/-- Appendix E.4 on the original initialized Pauli source, with the
stationary failure average controlled by the single reference FK law. -/
theorem native_warmSource_decay_with_reference (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L)
    (r₀ : ℕ) (hr₀ : 0 < r₀) (hmesh : 6*r₀ < L) (w attempt : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ attempt)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (hr : ∀ a ω, 0 ≤ r a ω)
    (hfloor : ∀ (x : PauliClass L) (a : SingleFaceLabel L),
      attempt ≤ CompletePauliLift.rate hL (fun _ => w) (fun _ => w) r x a *
        (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a (syndrome hL x))))
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s) (t : ℝ) (ht : 0 ≤ t) :
    let Γ := filmGamma L k r₀ w attempt
    let δ := FK.SlabEnlargement.badNetworkMass (2*Real.exp (-w)/(1+Real.exp (-w))) L k r₀ hr₀ hmesh
    let p := warmSourceSlabFailureAverage hL hk hsize r₀ hr₀ hmesh w
    p ≤ 4*δ ∧ weightedNormSq hL (fun _ => w) (fun _ => w)
      (evolve (CompletePauliLift.generator hL (fun _ => w) (fun _ => w) r) t (centeredWarmDensity hL origin)) ≤
      4095 * Real.exp (-(2*Γ*t)) + 3*4096^2*p * (1 - Real.exp (-(2*Γ*t))) := by
  dsimp only
  constructor
  · apply warmSourceSlabFailureAverage_le_four hL hk hsize r₀ hr₀ hmesh w _ hw
    intro j B
    change graphEvent (slabGraph j B) (fun _ => 2*Real.exp (-w)/(1+Real.exp (-w)))
      (fun ω => ¬ physicalSlabGraphGood hL j B hk hsize r₀ hr₀ hmesh ω) ≤ _
    rw [physicalSlabBadMass_eq_intrinsic hL j B hk hsize r₀ hr₀ hmesh]
  · exact native_warmSourceSlab_decay hL hk hsize r₀ hr₀ hmesh w attempt hw ha r hkms hr hfloor origin ho t ht

end
end PaperA.PauliSlabScan

end
end PhysicalSlabReferenceEvent
-/
-- P1 END PaperA.PhysicalSlabReferenceEvent
