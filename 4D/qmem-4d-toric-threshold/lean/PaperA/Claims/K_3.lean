module

public import PaperA.RelayPairsFourPoint
public import PaperA.RelayPaperColdEstimates

/-!
# K.3 · Separated winding pairs

Paper label: relay:lem:pairs.

Checked Lean declarations:
- `PaperA.Relay.Tube.separated_winding_pair_bounds_from_four_point`
- `PaperA.Relay.Tube.relay_pair_and_cavity_bounds_of_strict_cold_coupling`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKLocalBoundaryComparison block
/-
module

public import PaperA.FKBoundaryCollapse
public import PaperA.FKHaloQuotient
public import PaperA.FKSurfaceTransfer

/-! Exterior conditioning bounds the local wired FK law between two
boundary identifications, and therefore bounds its single-bond response. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped Classical
open PaperA.FiniteBadEvents

variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
variable {G : Graph V E} {H : Graph W F}

/-- Collapse consistent boundary predicates on both sides of an embedding. -/
def Graph.Embedding.collapseBoundary (i : G.Embedding H) (Q : V → Prop) (P : W → Prop)
    (compatible : ∀ v, P (i.vertex v) ↔ Q v) :
    (G.collapseBoundary Q).Embedding (H.collapseBoundary P) := by
  let vmap : BoundaryVertex Q → BoundaryVertex P := Sum.elim Sum.inl
    (fun v => .inr ⟨i.vertex v.val, fun h => v.property ((compatible _).mp h)⟩)
  have read (v : V) : vmap (boundaryVertex Q v) = boundaryVertex P (i.vertex v) := by
    by_cases h : Q v
    · rw [boundaryVertex_eq_wired h, boundaryVertex_eq_wired ((compatible _).mpr h)]
      rfl
    · rw [boundaryVertex_eq_free h, boundaryVertex_eq_free (fun hp => h ((compatible _).mp hp))]
      rfl
  refine ⟨⟨vmap, ?_⟩, i.edge, ?_, ?_⟩
  · intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · cases hab
    · cases hab
    · exact congrArg Sum.inr (Subtype.ext (i.vertex.injective (congrArg Subtype.val
        (Sum.inr.inj hab))))
  · intro e
    change boundaryVertex P (H.src (i.edge e)) = vmap (boundaryVertex Q (G.src e))
    rw [i.src_eq,read]
  · intro e
    change boundaryVertex P (H.dst (i.edge e)) = vmap (boundaryVertex Q (G.dst e))
    rw [i.dst_eq,read]

omit [Fintype V] [Fintype E] [Fintype W] [Fintype F] in
private def haloLoopEquiv (H : Graph W F) (inside : F → Prop) (outside : Finset F)
    (loops : ∀ f, ¬ inside f → H.src f = H.dst f)
    (ω : Finset {f // inside f}) :
    Component H (completeHalo inside outside ω) ≃ Component H (completeHalo inside ∅ ω) := by
  let forward : Component H (completeHalo inside outside ω) →
      Component H (completeHalo inside ∅ ω) := Quot.lift (fun v => Quot.mk _ v) (by
    rintro a b ⟨f,hf,rfl,rfl⟩
    rcases (mem_completeHalo inside outside ω f).mp hf with h | h
    · exact Quot.sound ⟨f,(mem_completeHalo inside ∅ ω f).mpr (.inl h),rfl,rfl⟩
    · rw [loops f h.2])
  let backward : Component H (completeHalo inside ∅ ω) →
      Component H (completeHalo inside outside ω) := Quot.lift (fun v => Quot.mk _ v) (by
    rintro a b ⟨f,hf,rfl,rfl⟩
    rcases (mem_completeHalo inside ∅ ω f).mp hf with h | h
    · exact Quot.sound ⟨f,(mem_completeHalo inside outside ω f).mpr (.inl h),rfl,rfl⟩
    · exact (Finset.notMem_empty f h.1).elim)
  refine ⟨forward,backward,?_,?_⟩ <;> intro a <;> induction a using Quot.inductionOn <;> rfl

/-- After the exterior edges become loops, their pinned values have no
effect on the retained FK marginal. -/
theorem graphEvent_pinned_eq_of_exterior_loops (i : G.Embedding H) (p : F → ℝ)
    (outside : Finset F) (loops : ∀ f ∉ Set.range i.edge, H.src f = H.dst f)
    (B : Finset E → Prop) :
    graphEvent H (i.exteriorParameter p outside) (B ∘ i.restrict) =
      graphEvent G (p ∘ i.edge) B := by
  let inside := (· ∈ Set.range i.edge)
  let incl : {f // inside f} ↪ F := ⟨Subtype.val,Subtype.val_injective⟩
  let A (ω : Finset {f // inside f}) := B (i.restrict (ω.map incl))
  have read (ω : Finset F) : B (i.restrict ω) = A (restrictTo inside ω) := by
    suffices h : i.restrict ω = i.restrict ((restrictTo inside ω).map incl) by
      exact congrArg B h
    ext e
    have he : inside (i.edge e) := ⟨e,rfl⟩
    rw [i.mem_restrict,i.mem_restrict]
    constructor
    · intro h
      exact Finset.mem_map_of_mem incl ((mem_restrictTo inside ω ⟨i.edge e,he⟩).mpr h)
    · intro h
      obtain ⟨f,hf,eq⟩ := Finset.mem_map.mp h
      change f.val = i.edge e at eq
      rw [← eq]
      exact (mem_restrictTo inside ω f).mp hf
  have event_eq : B ∘ i.restrict = fun ω => A (restrictTo inside ω) := funext read
  have closed : i.closedParameter p = i.exteriorParameter p ∅ := by
    funext f
    simp [Graph.Embedding.closedParameter,Graph.Embedding.exteriorParameter]
  rw [← graphEvent_closed_restrict i p B,closed,event_eq,
    graphEvent_pinned_eq_on_induced_halo i p,graphEvent_pinned_eq_on_induced_halo i p]
  have hw (ω : Finset {f // inside f}) :
      weight (inducedHaloGraph H inside outside) (p ∘ Subtype.val) ω =
        weight (inducedHaloGraph H inside ∅) (p ∘ Subtype.val) ω := by
    unfold weight
    rw [← clusters_completeHalo,← clusters_completeHalo]
    rw [show clusters H (completeHalo inside outside ω) = clusters H (completeHalo inside ∅ ω)
      from Nat.card_congr (haloLoopEquiv H inside outside loops ω)]
  change graphEvent (inducedHaloGraph H inside outside) (p ∘ Subtype.val) A =
    graphEvent (inducedHaloGraph H inside ∅) (p ∘ Subtype.val) A
  have point_eq :
      weight (inducedHaloGraph H inside outside) (p ∘ Subtype.val) =
        weight (inducedHaloGraph H inside ∅) (p ∘ Subtype.val) := funext hw
  simp only [graphEvent,graphLaw,partition,point_eq]

private def Graph.addWiresEmbedding {K : Type*} [Fintype K] (H : Graph W F) (w : K → W × W) :
    H.Embedding (H.addWires w) :=
  ⟨Function.Embedding.refl _,⟨Sum.inl,Sum.inl_injective⟩,fun _ => rfl,fun _ => rfl⟩

/-- Identifying a set of vertices increases the mass of increasing bond events. -/
theorem graphEvent_le_collapseBoundary (H : Graph W F) (P : W → Prop)
    (hub : W) (hhub : P hub) {p : F → ℝ} (hp : admissible p)
    (A : Finset F → Prop) (inc : ∀ a b, a ⊆ b → A a → A b) :
    graphEvent H p A ≤ graphEvent (H.collapseBoundary P) p A := by
  let w := boundaryStar P hub
  let i := H.addWiresEmbedding w
  let q : F ⊕ {v : W // P v} → ℝ := Sum.elim p (fun _ => 1)
  have left : q ∘ i.edge = p := rfl
  have read (ω : Finset (F ⊕ {v : W // P v})) : i.restrict ω = ω.toLeft := by
    ext e
    rw [i.mem_restrict,Finset.mem_toLeft]
    rfl
  have wired : admissible q := by
    rintro (f | b)
    · exact hp f
    · exact ⟨zero_le_one,le_rfl⟩
  have compare := graphEvent_restrict_ge i wired A inc
  rw [left] at compare
  rw [show A ∘ i.restrict = fun ω => A ω.toLeft from funext (fun ω => congrArg A (read ω)),
    graphEvent_boundaryStar_eq H P hub hhub p A] at compare
  exact compare

/-- Conditional occupation of any increasing local event is bounded
above by wiring the entire exposed local boundary. -/
theorem graphEvent_restrict_cond_exterior_le_wired (i : G.Embedding H) {p : F → ℝ}
    (hp : ∀ f, 0 < p f ∧ p f < 1) (Q : V → Prop) (P : W → Prop)
    (compatible : ∀ v, P (i.vertex v) ↔ Q v) (hub : W) (hhub : P hub)
    (exposed : ∀ f ∉ Set.range i.edge, P (H.src f) ∧ P (H.dst f))
    (outside : Finset F) (B : Finset E → Prop) (inc : ∀ a b, a ⊆ b → B a → B b) :
    graphEvent H p (fun ω => i.agreesOutside outside ω ∧ B (i.restrict ω)) /
        graphEvent H p (i.agreesOutside outside) ≤
      graphEvent (G.collapseBoundary Q) (p ∘ i.edge) B := by
  rw [graphEvent_cond_exterior_eq i hp]
  let j := i.collapseBoundary Q P compatible
  have loops (f : F) (hf : f ∉ Set.range j.edge) :
      (H.collapseBoundary P).src f = (H.collapseBoundary P).dst f := by
    have ends := exposed f hf
    change boundaryVertex P (H.src f) = boundaryVertex P (H.dst f)
    rw [boundaryVertex_eq_wired ends.1,boundaryVertex_eq_wired ends.2]
  have up := graphEvent_le_collapseBoundary H P hub hhub
    (i.exteriorParameter_admissible (fun f => ⟨(hp f).1.le,(hp f).2.le⟩) outside)
    (B ∘ i.restrict) (fun a b hab => inc _ _ (i.restrict_mono hab))
  change graphEvent H (i.exteriorParameter p outside) (B ∘ i.restrict) ≤ _
  exact up.trans_eq (graphEvent_pinned_eq_of_exterior_loops j p outside loops B)

/-- For an exterior-measurable conditioning event, the change in occupation
is at most the difference of the wired and free local edge marginals. -/
theorem occupationDrop_le_localBoundaryGap (i : G.Embedding H) {p : F → ℝ}
    (hp : ∀ f, 0 < p f ∧ p f < 1) (Q : V → Prop) (P : W → Prop)
    (compatible : ∀ v, P (i.vertex v) ↔ Q v) (hub : W) (hhub : P hub)
    (exposed : ∀ f ∉ Set.range i.edge, P (H.src f) ∧ P (H.dst f))
    (D : Finset F → Prop) (extD : ∀ a b, i.agreesOutside a b → (D a ↔ D b))
    (positive : 0 < graphEvent H p D) (e : E) :
    occupationDrop H p D (i.edge e) ≤
      graphEvent (G.collapseBoundary Q) (p ∘ i.edge) (fun ω => e ∈ ω) -
        graphEvent G (p ∘ i.edge) (fun ω => e ∈ ω) := by
  let exterior := (· ∉ Set.range i.edge)
  let observe := restrictTo exterior
  let incl := Function.Embedding.subtype exterior
  let agrees (x : Finset {f // exterior f}) := i.agreesOutside (x.map incl)
  have read (x : Finset {f // exterior f}) (ω : Finset F) : agrees x ω ↔ observe ω = x := by
    constructor
    · intro hw
      ext f
      rw [mem_restrictTo, hw f.val f.property]
      exact Finset.mem_map' incl
    · intro hw f hf
      have h := Finset.ext_iff.mp hw (⟨f,hf⟩ : {f // exterior f})
      rw [mem_restrictTo] at h
      exact h.trans (Finset.mem_map' incl).symm
  let C (x : Finset {f // exterior f}) := D (x.map incl)
  have event_eq : (fun ω => C (observe ω)) = D := by
    funext ω
    exact propext (extD _ _ ((read (observe ω) ω).mpr rfl))
  let B (ω : Finset E) := e ∈ ω
  let lo := graphEvent G (p ∘ i.edge) B
  let hi := graphEvent (G.collapseBoundary Q) (p ∘ i.edge) B
  have hpₐ : admissible p := fun f => ⟨(hp f).1.le,(hp f).2.le⟩
  have inc : ∀ a b, a ⊆ b → B a → B b := fun _ _ h ha => h ha
  have transfer := occupationDrop_le_of_fiber H hpₐ (i.edge e) observe C
    (by simpa only [event_eq] using positive) lo hi
  rw [← event_eq]
  apply transfer
  intro x
  have exposed_eq : agrees x = (fun ω => observe ω = x) :=
    funext (fun ω => propext (read x ω))
  have occupied_eq : (fun ω => agrees x ω ∧ B (i.restrict ω)) =
      (fun ω => i.edge e ∈ ω ∧ observe ω = x) := by
    funext ω
    rw [exposed_eq,show B (i.restrict ω) ↔ i.edge e ∈ ω from i.mem_restrict ω e]
    exact propext and_comm
  have mass : 0 < graphEvent H p (agrees x) := by
    have nonneg : 0 ≤ graphEvent H p (agrees x) := by
      unfold graphEvent
      exact Finset.sum_nonneg (fun ω _ => by split; exacts [graphLaw_nonneg H hpₐ ω,le_rfl])
    refine lt_of_le_of_ne nonneg (Ne.symm ?_)
    intro hz
    have normalize := graphEvent_cond_exterior_eq i hp (x.map incl) (fun _ => True)
    change graphEvent H p (fun ω => agrees x ω ∧ True) / graphEvent H p (agrees x) = _ at normalize
    rw [hz,div_zero] at normalize
    simp only [graphEvent,ite_true,
      graphLaw_sum H (i.exteriorParameter_admissible hpₐ (x.map incl))] at normalize
    exact zero_ne_one normalize
  have low := graphEvent_restrict_cond_exterior_ge i hp (x.map incl) B inc
  have high := graphEvent_restrict_cond_exterior_le_wired i hp Q P compatible hub hhub exposed
    (x.map incl) B inc
  have low' := (le_div_iff₀ mass).mp low
  have high' := (div_le_iff₀ mass).mp high
  rw [occupied_eq,exposed_eq] at low' high'
  exact ⟨low',high'⟩

end
end PaperA.FK
-/
-- P1 END PaperA.FKLocalBoundaryComparison

-- P1 SOURCE PaperA.IsingStaticCavityWholeMass block
/-
module

public import PaperA.IsingStaticCavityInsertion
public import PaperA.RelayTubeWholeMark

/-! A whole null component can be compared with an even component on a
different graph using the normalized even cavity ratios. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Tube

variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]

theorem null_whole_component_mass (G : Graph V E) (x : E → ℝ)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) {A : Finset E}
    (hA : NullSubgraph G H A) (whole : Whole G A A) :
    eventMass (nullSubgraphLaw G x H) (fun S => Whole G S A) =
      sourceWeight x A * nullPartition G (cavityActivity (cavity G A) x) H /
        nullPartition G x H := by
  let marks : Finset (Finset E) := {A}
  have mark : markUnion marks = A := by
    ext e
    simp [marks,mem_markUnion]
  have pred (S : Finset E) : HasMarks G marks S ↔ Whole G S A := by simp [HasMarks,marks]
  have shape : HasMarks G marks = (fun S => Whole G S A) := funext fun S => propext (pred S)
  have hn : NullSubgraph G H (markUnion marks) := mark.symm ▸ hA
  have hm := marked_raw_mass_factor G H marks hn ((pred _).mpr (mark.symm ▸ whole)) x (fun _ => True)
  have raw : eventMass (nullPoint G x H) (HasMarks G marks) =
      sourceWeight x (markUnion marks) *
        nullPartition G (cavityActivity (cavity G (markUnion marks)) x) H := by
    simpa only [eventMass,and_true,ite_true,nullPartition] using hm
  unfold nullSubgraphLaw
  rw [eventMass_div,← shape,raw,mark]

theorem cavityEvenPartition_univ (G : Graph V E) (x : ℝ) :
    cavityEvenPartition G Finset.univ x = sourceSum G (fun _ => x) 0 := by
  unfold cavityEvenPartition
  have h : cavityActivity (Finset.univ : Finset E) (fun _ => x) = fun _ => x := by
    funext e
    simp [cavityActivity]
  rw [h]

theorem null_whole_le_even_cavity (G : Graph V E) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) {A : Finset E}
    (hA : NullSubgraph G H A) (whole : Whole G A A) :
    eventMass (nullSubgraphLaw G (fun _ => x) H) (fun S => Whole G S A) ≤
      16 * x ^ A.card *
        (cavityEvenPartition G (cavity G A) x / cavityEvenPartition G Finset.univ x) := by
  rw [null_whole_component_mass G (fun _ => x) H hA whole]
  rw [show sourceWeight (fun _ : E => x) A = x ^ A.card by simp [sourceWeight]]
  have hn := nullPartition_le_sourceSum G
    (fun e => (cavityActivity_unit G (fun _ => ⟨hx,hx₁⟩) A e).1) H
  have hd := nullPartition_lower G (fun _ => x) (fun _ => ⟨hx,hx₁⟩) H
  have hp := nullPartition_pos G (fun _ : E => hx) H
  have hz := cavityEvenPartition_pos G Finset.univ hx
  have hd' : cavityEvenPartition G Finset.univ x / 16 ≤ nullPartition G (fun _ => x) H := by
    rwa [cavityEvenPartition_univ]
  calc
    _ ≤ x ^ A.card * cavityEvenPartition G (cavity G A) x / nullPartition G (fun _ => x) H :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (pow_nonneg hx _)) hp.le
    _ ≤ x ^ A.card * cavityEvenPartition G (cavity G A) x / (cavityEvenPartition G Finset.univ x / 16) :=
      div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hx _) (cavityEvenPartition_pos _ _ hx).le)
        (div_pos hz (by norm_num)) hd'
    _ = _ := by ring

theorem whole_component_mass_le_of_cavity_ratio (G : Graph V E) (J : Graph W F)
    {x κ : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    {A : Finset E} {B : Finset F}
    (hA : NullSubgraph G H A) (hB : (incident J).mulVecLin (edgeBits B) = 0)
    (wholeA : Whole G A A) (wholeB : Whole J B B) (hcard : A.card = B.card)
    (hCav : cavityEvenPartition G (cavity G A) x / cavityEvenPartition G Finset.univ x ≤
      Real.exp κ * (cavityEvenPartition J (cavity J B) x / cavityEvenPartition J Finset.univ x)) :
    eventMass (nullSubgraphLaw G (fun _ => x) H) (fun S => Whole G S A) ≤ 16 * Real.exp κ *
      eventMass (nullSubgraphLaw J (fun _ => x) (0 : Bits F →ₗ[Bit] Bits (Fin 4)))
        (fun S => Whole J S B) := by
  rw [even_whole_component_mass J (fun _ => x) hB wholeB]
  rw [show sourceWeight (fun _ : F => x) B = x ^ B.card by simp [sourceWeight],
    ← cavityEvenPartition_univ J x]
  calc
    _ ≤ 16*x^A.card * (cavityEvenPartition G (cavity G A) x / cavityEvenPartition G Finset.univ x) :=
      null_whole_le_even_cavity G hx hx₁ H hA wholeA
    _ ≤ 16*x^A.card * (Real.exp κ * (cavityEvenPartition J (cavity J B) x /
        cavityEvenPartition J Finset.univ x)) :=
      mul_le_mul_of_nonneg_left hCav (mul_nonneg (by norm_num) (pow_nonneg hx _))
    _ = _ := by
      rw [hcard]
      change 16*x^B.card * (Real.exp κ * (cavityEvenPartition J (cavity J B) x /
        cavityEvenPartition J Finset.univ x)) =
        16*Real.exp κ * (x^B.card * cavityEvenPartition J (cavity J B) x /
          cavityEvenPartition J Finset.univ x)
      ring

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCavityWholeMass

-- P1 SOURCE PaperA.IsingStaticCollisionBoundary block
/-
module

public import PaperA.IsingStaticCollisionProjection

/-! A lattice path projected with no repeated physical bonds has precisely
the projected endpoint charges. At a collision they cancel. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.FK PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus

private theorem edgeBits_insert_disjoint {E : Type*} [DecidableEq E] {A : Finset E} {e : E}
    (he : e ∉ A) : edgeBits (insert e A) = edgeBits {e} + edgeBits A := by
  funext f
  by_cases hf : f = e
  · subst f
    simp [edgeBits, he]
  · simp [edgeBits, hf]

private theorem twoSource_compose {V : Type*} (u x v : V) :
    twoSource u x + twoSource x v = twoSource u v := by
  unfold twoSource
  rw [add_assoc, ← add_assoc (Pi.single x 1), ZModModule.add_self, zero_add]

theorem projected_simple_path_boundary {V W E D : Type*} [DecidableEq W] [DecidableEq D] [Fintype D]
    (G : Graph V E) (J : Graph W D) (f : V → W) (g : E → D)
    {u v : V} {A : Finset E} {S : Finset V} (P : SimplePath G u v A S)
    (hInj : Set.InjOn g ↑A)
    (hEnds : ∀ e ∈ A,
      ({J.src (g e), J.dst (g e)} : Finset W) = {f (G.src e), f (G.dst e)}) :
    (incident J).mulVecLin (edgeBits (A.image g)) = twoSource (f u) (f v) := by
  induction P with
  | nil u =>
    have hz : edgeBits (∅ : Finset D) = 0 := by
      funext e
      simp [edgeBits]
    rw [Finset.image_empty, hz, map_zero]
    simp [twoSource, ZModModule.add_self]
  | @cons u x v e A S ends _ he _ ih =>
    have hfresh : g e ∉ A.image g := by
      intro hm
      obtain ⟨d,hd,heq⟩ := Finset.mem_image.mp hm
      exact he ((hInj (Finset.mem_insert_of_mem hd) (Finset.mem_insert_self _ _) heq) ▸ hd)
    have hrest := ih
      (fun _ hx _ hy h => hInj (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) h)
      (fun d hd => hEnds d (Finset.mem_insert_of_mem hd))
    have hend := hEnds e (Finset.mem_insert_self _ _)
    have hp : ({J.src (g e), J.dst (g e)} : Finset W) = {f u, f x} := by
      rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · simpa only [hs,hd] using hend
      · simpa only [hs,hd,Finset.pair_comm (f x) (f u)] using hend
    have hsource : twoSource (J.src (g e)) (J.dst (g e)) = twoSource (f u) (f x) := by
      rcases ordered_or_swapped_of_pair_eq hp with h | h
      · rw [h.1,h.2]
      · simp only [h.1,h.2,twoSource,add_comm]
    rw [Finset.image_insert, edgeBits_insert_disjoint hfresh, map_add, boundary_singleton,
      hsource, hrest, twoSource_compose]

theorem rooted_projected_collision_boundary {L R : ℕ} [NeZero L] (hL : 5 ≤ L)
    (root : Vertex L) {u v : BoxVertex R} {A : Finset (BoxBond R)} {S : Finset (BoxVertex R)}
    (P : SimplePath (boxGraph R) u v A S)
    (hInj : Set.InjOn (rootedBondProjection (R := R) hL root) (↑A : Set (BoxBond R)))
    (hSame : rootedBoxProjection root u = rootedBoxProjection root v) :
    (incident (graph L)).mulVecLin (edgeBits (A.image (rootedBondProjection hL root))) = 0 := by
  rw [projected_simple_path_boundary (boxGraph R) (graph L) (rootedBoxProjection root)
    (rootedBondProjection hL root) P hInj (fun e _ => rootedBondProjection_endpoints hL root e), hSame]
  simp [twoSource, ZModModule.add_self]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCollisionBoundary

-- P1 SOURCE PaperA.IsingStaticExplorationCore block
/-
module

public import PaperA.IsingSourcePaths
public import Mathlib.Data.List.Nodup

/-! A finite deterministic exploration keeps the lifted vertices, the
physical keys and lifted bonds of all probes, and the first collision.
The schedule is chosen from the stored state and does not read currents. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.FK

structure CollisionProbe (B E X : Type*) where
  key : B
  bond : E
  tail : X
  head : X

structure CollisionScan (B E X : Type*) where
  seen : Finset X
  history : List (CollisionProbe B E X × ℕ)
  collision : Option (X × X)

def CollisionScan.initial {B E X : Type*} (root : X) : CollisionScan B E X :=
  ⟨{root}, [], none⟩

def CollisionScan.keys {B E X : Type*} [DecidableEq B] (s : CollisionScan B E X) : Finset B :=
  (s.history.map fun h => h.1.key).toFinset

def CollisionScan.positiveBonds {B E X : Type*} (s : CollisionScan B E X) : Finset E :=
  ((s.history.filter fun h => 0 < h.2).map fun h => h.1.bond).toFinset

def OrientedEnds {X E : Type*} (G : Graph X E) (e : E) (u v : X) : Prop :=
  (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

structure CollisionGeometry (V B X E : Type*) where
  physical : Graph V B
  lattice : Graph X E
  vertex : X → V
  bond : E → B

variable {V B X E : Type*} [DecidableEq B]

def CollisionProbe.valid (G : CollisionGeometry V B X E) (s : CollisionScan B E X)
    (p : CollisionProbe B E X) : Prop :=
  s.collision = none ∧ p.key ∉ s.keys ∧ p.tail ∈ s.seen ∧
  G.bond p.bond = p.key ∧ OrientedEnds G.lattice p.bond p.tail p.head ∧
  OrientedEnds G.physical p.key (G.vertex p.tail) (G.vertex p.head)

/-- Choose a physical key from a fixed order on the eligible keys, and
then an eligible lift without using the two currents. -/
def nextCollisionProbe [LinearOrder B] [Fintype B] (G : CollisionGeometry V B X E) (s : CollisionScan B E X) :
    Option (CollisionProbe B E X) :=
  let keys := Finset.univ.filter fun k => ∃ p, p.key = k ∧ p.valid G s
  if h : keys.Nonempty then
    some ((Finset.mem_filter.mp (Finset.min'_mem keys h)).2.choose)
  else none

theorem nextCollisionProbe_valid [LinearOrder B] [Fintype B]
    (G : CollisionGeometry V B X E) (s : CollisionScan B E X) {p : CollisionProbe B E X}
    (h : nextCollisionProbe G s = some p) : p.valid G s := by
  unfold nextCollisionProbe at h
  dsimp only at h
  split at h
  · rename_i hkeys
    have hc := (Finset.mem_filter.mp (Finset.min'_mem _ hkeys)).2.choose_spec
    cases h
    exact hc.2
  · contradiction

theorem nextCollisionProbe_eq_none_iff [LinearOrder B] [Fintype B]
    (G : CollisionGeometry V B X E) (s : CollisionScan B E X) :
    nextCollisionProbe G s = none ↔ ¬ ∃ p : CollisionProbe B E X, p.valid G s := by
  unfold nextCollisionProbe
  dsimp only
  split
  · rename_i h
    have hc := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.choose_spec
    exact ⟨fun h => by contradiction, fun hn => False.elim (hn ⟨_,hc.2⟩)⟩
  · rename_i h
    refine ⟨fun _ hp => ?_, fun _ => rfl⟩
    obtain ⟨p,hp⟩ := hp
    exact h ⟨p.key,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,rfl,hp⟩⟩

/-- A zero answer commits the probe but leaves the discovered lifts
unchanged. A positive answer either adds its lift or detects a clash. -/
def CollisionScan.commit (G : CollisionGeometry V B X E) (s : CollisionScan B E X)
    (p : CollisionProbe B E X) (k : ℕ) : CollisionScan B E X :=
  let history := s.history ++ [(p,k)]
  if k = 0 then ⟨s.seen,history,s.collision⟩
  else
    let old := s.seen.filter fun x => G.vertex x = G.vertex p.head
    if h : old.Nonempty then
      let x := Classical.choose (Finset.nonempty_def.mp h)
      if x = p.head then ⟨s.seen,history,s.collision⟩
      else ⟨s.seen,history,some (x,p.head)⟩
    else ⟨insert p.head s.seen,history,s.collision⟩

theorem CollisionScan.commit_history (G : CollisionGeometry V B X E) (s : CollisionScan B E X)
    (p : CollisionProbe B E X) (k : ℕ) :
    (s.commit G p k).history = s.history ++ [(p,k)] := by
  unfold CollisionScan.commit
  dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem CollisionScan.commit_keys (G : CollisionGeometry V B X E) (s : CollisionScan B E X)
    (p : CollisionProbe B E X) (k : ℕ) :
    (s.commit G p k).keys = insert p.key s.keys := by
  simp [CollisionScan.keys,CollisionScan.commit_history,Finset.union_comm]

def runCollisionScan [LinearOrder B] [Fintype B] (G : CollisionGeometry V B X E)
    (total : B → E → ℕ) : ℕ → CollisionScan B E X → CollisionScan B E X
  | 0, s => s
  | fuel+1, s =>
    match nextCollisionProbe G s with
    | none => s
    | some p => runCollisionScan G total fuel (s.commit G p (total p.key p.bond))

theorem runCollisionScan_history_mono [LinearOrder B] [Fintype B] (G : CollisionGeometry V B X E)
    (total : B → E → ℕ) (fuel : ℕ) (s : CollisionScan B E X)
    {t : CollisionProbe B E X × ℕ} (ht : t ∈ s.history) :
    t ∈ (runCollisionScan G total fuel s).history := by
  induction fuel generalizing s with
  | zero => exact ht
  | succ fuel ih =>
    cases h : nextCollisionProbe G s with
    | none => simpa [runCollisionScan,h] using ht
    | some p =>
      simp only [runCollisionScan,h]
      apply ih
      rw [CollisionScan.commit_history]
      exact List.mem_append_left _ ht

theorem runCollisionScan_eq_of_tested [LinearOrder B] [Fintype B] (G : CollisionGeometry V B X E)
    (first second : B → E → ℕ) (fuel : ℕ) (s : CollisionScan B E X)
    (hAgree : ∀ t ∈ (runCollisionScan G first fuel s).history,
      first t.1.key t.1.bond = second t.1.key t.1.bond) :
    runCollisionScan G first fuel s = runCollisionScan G second fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases h : nextCollisionProbe G s with
    | none => simp [runCollisionScan,h]
    | some p =>
      simp only [runCollisionScan,h] at hAgree ⊢
      have hm : (p,first p.key p.bond) ∈ (s.commit G p (first p.key p.bond)).history := by
        simp [CollisionScan.commit_history]
      have hval := hAgree _ (runCollisionScan_history_mono G first fuel _ hm)
      rw [← hval]
      exact ih _ hAgree

theorem runCollisionScan_exhausted [LinearOrder B] [Fintype B] (G : CollisionGeometry V B X E)
    (total : B → E → ℕ) (fuel : ℕ) (s : CollisionScan B E X)
    (hbudget : Fintype.card B ≤ fuel + s.keys.card) :
    nextCollisionProbe G (runCollisionScan G total fuel s) = none := by
  induction fuel generalizing s with
  | zero =>
    apply (nextCollisionProbe_eq_none_iff G s).mpr
    rintro ⟨p,hp⟩
    have hu : s.keys = Finset.univ := Finset.eq_univ_of_card _
      (le_antisymm (Finset.card_le_univ _) (by simpa using hbudget))
    exact hp.2.1 (hu.symm ▸ Finset.mem_univ _)
  | succ fuel ih =>
    cases h : nextCollisionProbe G s with
    | none => simp [runCollisionScan,h]
    | some p =>
      simp only [runCollisionScan,h]
      apply ih
      rw [CollisionScan.commit_keys, Finset.card_insert_of_notMem (nextCollisionProbe_valid G s h).2.1]
      omega

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticExplorationCore

-- P1 SOURCE PaperA.IsingStaticHistoryMatching block
/-
module

public import PaperA.IsingStaticCurrentReindex

/-! Give each tested pair one shared coordinate. All untested lattice and
torus edges retain separate coordinates, even if they project to a tested
physical key at a different lift. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical

variable {E B : Type*}

def matchingLeft : E ↪ E ⊕ B := ⟨Sum.inl,Sum.inl_injective⟩

theorem matchingWitness {A : Finset E} {f : E → B} {b : B}
    (h : b ∈ A.image f) : ∃ e, e ∈ A ∧ f e = b :=
  Finset.mem_image.mp h

def matchingRightFun (A : Finset E) (f : E → B) (b : B) : E ⊕ B :=
  if h : b ∈ A.image f then Sum.inl (matchingWitness h).choose else Sum.inr b

def matchingRight (A : Finset E) (f : E → B) : B ↪ E ⊕ B where
  toFun := matchingRightFun A f
  inj' := by
    intro b c h
    change matchingRightFun A f b = matchingRightFun A f c at h
    by_cases hb : b ∈ A.image f
    · by_cases hc : c ∈ A.image f
      · rw [matchingRightFun, matchingRightFun, dite_eq_left hb, dite_eq_left hc] at h
        have hbc := congrArg f (Sum.inl.inj h)
        rw [(matchingWitness hb).choose_spec.2, (matchingWitness hc).choose_spec.2] at hbc
        exact hbc
      · simp [matchingRightFun, hb, hc] at h
    · by_cases hc : c ∈ A.image f
      · simp [matchingRightFun, hb, hc] at h
      · simpa [matchingRightFun,hb,hc] using h

theorem matchingRight_on (A : Finset E) (f : E → B)
    (hinj : Set.InjOn f (↑A : Set E)) {e : E} (he : e ∈ A) :
    matchingRight A f (f e) = matchingLeft e := by
  have hh : f e ∈ A.image f := Finset.mem_image.mpr ⟨e,he,rfl⟩
  change matchingRightFun A f (f e) = Sum.inl e
  rw [matchingRightFun,dite_eq_left hh]
  exact congrArg Sum.inl (hinj (matchingWitness hh).choose_spec.1 he (matchingWitness hh).choose_spec.2)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticHistoryMatching

-- P1 SOURCE PaperA.IsingStaticMarkedNear block
/-
module

public import PaperA.IsingStaticMarkedPairSwitch
public import PaperA.IsingStaticNonliftable

/-! A bridge of at most r edges that exposes a charged subchain costs at
most the reciprocal of x^(2r) in the marked-union estimate. The bridge
condition is stated on the original occupied chain. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V E : Type*} [Fintype E]

theorem bernoulliUnionMass_covering (u : ℝ) (A B : Finset E) :
    (∑ U : Finset E, if B ⊆ U then bernoulliUnionMass u A U else 0) = u^(B \ A).card := by
  have hsub (η : Finset E) : B ⊆ A ∪ η ↔ B \ A ⊆ η := by
    constructor
    · intro h e he
      obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp he
      exact (Finset.mem_union.mp (h hb)).resolve_left ha
    · intro h e he
      by_cases ha : e ∈ A
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (h (Finset.mem_sdiff.mpr ⟨he,ha⟩))
  calc
    _ = ∑ U : Finset E, ∑ η : Finset E,
        if A ∪ η = U then if B ⊆ U then bernoulliMass u η else 0 else 0 := by
          apply Finset.sum_congr rfl
          intro U _
          by_cases h : B ⊆ U <;> simp [h,bernoulliUnionMass]
    _ = ∑ η : Finset E, if B \ A ⊆ η then bernoulliMass u η else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro η _
      simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,hsub η]
    _ = _ := sum_coveringWeight u (B \ A)

theorem bernoulliUnionMass_nonnegative {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (A U : Finset E) :
    0 ≤ bernoulliUnionMass u A U := by
  unfold bernoulliUnionMass
  apply Finset.sum_nonneg
  intro η _
  split
  · rw [bernoulliMass_eq_pow]
    exact mul_nonneg (pow_nonneg hu _) (pow_nonneg (sub_nonneg.mpr hu') _)
  · rfl

theorem bernoulliUnionMass_zero_outside {u : ℝ} (hu : 0 < u) {A U : Finset E} (h : ¬ A ⊆ U) :
    bernoulliUnionMass u A U = 0 := by
  have hh := coveringWeight_eq_pow_mul_unionMass u A U
  rw [coveringWeight,ite_eq_right h] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hu.ne')

private theorem chargedMass_eq_iterated (G : Graph V E) (w : ℝ)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) :
    let x := Real.exp (-w)
    (∑ S : EvenHomologyClass G H 0, ∑ T : EvenHomologyClass G H 0, ∑ U : Finset E,
      if chargedSubchain G H b U then x^S.val.card*x^T.val.card*
        bernoulliUnionMass (x^2) (S.val∪T.val) U else 0) =
      (classPartition G (fun _ => w) H b)^2 := by
  let x := Real.exp (-w)
  have hx : 0 < x := Real.exp_pos _
  rw [← marked_zero_pair_charged_mass_eq_partition_sq G w H b]
  let D := (Finset.univ : Finset (MarkedEvenPair G H 0 0)).filter
    (fun p => chargedSubchain G H b p.val.2)
  rw [← Finset.sum_subtype (p := fun p : MarkedEvenPair G H 0 0 => chargedSubchain G H b p.val.2)
    D (fun _ => by simp [D])]
  rw [Finset.sum_filter, ← Equiv.sum_comp (markedPairSigmaEquiv G H 0 0),
    Fintype.sum_sigma, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  let F (U : Finset E) :=
    if chargedSubchain G H b U then
      x^S.val.card*x^T.val.card*bernoulliUnionMass (x^2) (S.val∪T.val) U else 0
  change (∑ U, F U) = ∑ U : {U : Finset E // S.val ∪ T.val ⊆ U}, F U.val
  let K := (Finset.univ : Finset (Finset E)).filter fun U => S.val ∪ T.val ⊆ U
  rw [← Finset.sum_subtype (p := fun U => S.val ∪ T.val ⊆ U) K (fun _ => by simp [K]),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro U _
  by_cases hu : S.val ∪ T.val ⊆ U
  · simp only [hu,ite_true]
  · have hz := bernoulliUnionMass_zero_outside (pow_pos hx 2) hu
    simp [F,hu,hz]

private theorem classPartition_zero_pos (G : Graph V E) (w : ℝ)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) : 0 < classPartition G (fun _ => w) H 0 := by
  rw [classPartition_eq_evenHomologyClass_sum]
  have hz : edgeBits (∅ : Finset E) = 0 := by
    funext e
    simp [edgeBits]
  let z : EvenHomologyClass G H 0 := ⟨∅,by simp [hz,even]⟩
  apply Finset.sum_pos' (fun _ _ => pow_nonneg (Real.exp_pos _).le _)
  exact ⟨z,Finset.mem_univ _,pow_pos (Real.exp_pos _) _⟩

theorem marked_bridge_probability_le_ratio_sq (G : Graph V E) (w : ℝ) (hw : 0 ≤ w)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) (r : ℕ)
    (near : EvenHomologyClass G H 0 → Prop)
    (hBridge : ∀ S, near S → ∃ B : Finset E, B.card ≤ r ∧ chargedSubchain G H b (S.val∪B)) :
    let x := Real.exp (-w)
    x^(2*r) * ((∑ S : EvenHomologyClass G H 0, if near S then x^S.val.card else 0) /
      classPartition G (fun _ => w) H 0) ≤
      (classPartition G (fun _ => w) H b / classPartition G (fun _ => w) H 0)^2 := by
  let x := Real.exp (-w)
  have hx : 0 < x := Real.exp_pos _
  have hx' : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  have hu : 0 ≤ x^2 := sq_nonneg x
  have hu' : x^2 ≤ 1 := pow_le_one₀ hx.le hx'
  let Z := classPartition G (fun _ => w) H 0
  let N := ∑ S : EvenHomologyClass G H 0, if near S then x^S.val.card else 0
  have hZ : 0 < Z := classPartition_zero_pos G w H
  have hInner (S T : EvenHomologyClass G H 0) (hn : near S) :
      (x^2)^r ≤ ∑ U : Finset E, if chargedSubchain G H b U then
        bernoulliUnionMass (x^2) (S.val ∪ T.val) U else 0 := by
    obtain ⟨B,hB,C,hC⟩ := hBridge S hn
    let A := S.val ∪ T.val
    have hc : (B \ A).card ≤ r := (Finset.card_le_card Finset.sdiff_subset).trans hB
    calc
      _ ≤ (x^2)^(B \ A).card := pow_le_pow_of_le_one hu hu' hc
      _ = ∑ U : Finset E, if B ⊆ U then bernoulliUnionMass (x^2) A U else 0 :=
        (bernoulliUnionMass_covering _ A B).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro U _
        by_cases hA : A ⊆ U
        · by_cases hB : B ⊆ U
          · have hc : chargedSubchain G H b U := ⟨C,hC.trans
              (Finset.union_subset (fun e he => hA (Finset.mem_union_left _ he)) hB)⟩
            simp only [hc,hB,ite_true,A,le_refl]
          · simp only [hB,ite_false]
            split
            · exact bernoulliUnionMass_nonnegative hu hu' A U
            · rfl
        · have hz := bernoulliUnionMass_zero_outside (pow_pos hx 2) hA
          simp [A,hz]
  have hRaw : N*Z*(x^2)^r ≤ (classPartition G (fun _ => w) H b)^2 := by
    rw [← chargedMass_eq_iterated G w H b]
    unfold N Z
    rw [classPartition_eq_evenHomologyClass_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro S _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro T _
    by_cases hn : near S
    · simp only [hn,ite_true]
      have h := mul_le_mul_of_nonneg_left (hInner S T hn) (by positivity : 0 ≤ x^S.val.card*x^T.val.card)
      rw [Finset.mul_sum] at h
      exact h.trans_eq (Finset.sum_congr rfl fun U _ => by
        by_cases hc : chargedSubchain G H b U <;> simp only [hc,ite_true,ite_false,mul_zero,x])
    · simp only [hn,ite_false,zero_mul]
      apply Finset.sum_nonneg
      intro U _
      split
      · exact mul_nonneg (by positivity) (bernoulliUnionMass_nonnegative hu hu' _ _)
      · rfl
  change x^(2*r) * (N/Z) ≤ (classPartition G (fun _ => w) H b/Z)^2
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hZ 2)).mpr
  calc
    _ = N*Z*(x^2)^r := by rw [pow_mul]; field_simp
    _ ≤ _ := hRaw

theorem marked_bridge_union_probability_le_ratio_square_sum (G : Graph V E) (w : ℝ) (hw : 0 ≤ w)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (r : ℕ)
    (near : EvenHomologyClass G H 0 → Prop)
    (hBridge : ∀ S, near S → ∃ b : Bits (Fin 4), b ≠ 0 ∧
      ∃ B : Finset E, B.card ≤ r ∧ chargedSubchain G H b (S.val∪B)) :
    let x := Real.exp (-w)
    x^(2*r) * ((∑ S : EvenHomologyClass G H 0, if near S then x^S.val.card else 0) /
      classPartition G (fun _ => w) H 0) ≤
      ∑ b ∈ (Finset.univ : Finset (Bits (Fin 4))).erase 0,
        (classPartition G (fun _ => w) H b / classPartition G (fun _ => w) H 0)^2 := by
  let x := Real.exp (-w)
  let Z := classPartition G (fun _ => w) H 0
  let C := (Finset.univ : Finset (Bits (Fin 4))).erase 0
  let hasBridge (b : Bits (Fin 4)) (S : EvenHomologyClass G H 0) :=
    near S ∧ ∃ B : Finset E, B.card ≤ r ∧ chargedSubchain G H b (S.val ∪ B)
  let M (b : Bits (Fin 4)) :=
    ∑ S : EvenHomologyClass G H 0, if hasBridge b S then x^S.val.card else 0
  have hx : 0 < x := Real.exp_pos _
  have hZ : 0 < Z := classPartition_zero_pos G w H
  have hCover : (∑ S : EvenHomologyClass G H 0, if near S then x^S.val.card else 0) ≤
      ∑ b ∈ C, M b := by
    unfold M
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro S _
    have hpos (b : Bits (Fin 4)) : 0 ≤ if hasBridge b S then x^S.val.card else 0 := by
      split
      · positivity
      · rfl
    by_cases hn : near S
    · obtain ⟨b,hb,hb'⟩ := hBridge S hn
      have hbC : b ∈ C := by simp [C,hb]
      have h := Finset.single_le_sum (f := fun b => if hasBridge b S then x^S.val.card else 0)
        (fun a _ => hpos a) hbC
      simpa only [hn,show hasBridge b S from ⟨hn,hb'⟩,ite_true] using h
    · simp only [hn,ite_false]
      exact Finset.sum_nonneg fun b _ => hpos b
  calc
    _ ≤ x^(2*r) * ((∑ b ∈ C, M b) / Z) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCover hZ.le) (pow_nonneg hx.le _)
    _ = ∑ b ∈ C, x^(2*r) * (M b / Z) := by rw [Finset.sum_div,Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun b _ => by
      have hm : M b = ∑ S : EvenHomologyClass G H 0,
          @ite ℝ (hasBridge b S) (Classical.propDecidable _) (x^S.val.card) 0 := by
        unfold M
        apply Finset.sum_congr rfl
        intro S _
        by_cases hs : hasBridge b S <;> simp only [hs,ite_true,ite_false]
      rw [hm]
      exact marked_bridge_probability_le_ratio_sq G w hw H b r (hasBridge b) (fun _ h => h.2)

theorem native_nonzero_class_ratios_sq_sum_le_collision {L : ℕ} [NeZero L]
    (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    (hDecay : PaperA.Ising.Xi.FreeLimitSubcriticalDecay (Real.exp (-w))) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    (∑ b ∈ (Finset.univ : Finset (Bits (Fin 4))).erase 0,
      (classPartition (Torus.graph L) (fun _ => w) Torus.h b /
        classPartition (Torus.graph L) (fun _ => w) Torus.h 0)^2) ≤
      15*(windingPrefactor L * Real.exp (-(m*(L : ℝ))))^2 := by
  let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
  let C := (Finset.univ : Finset (Bits (Fin 4))).erase 0
  let R (b : Bits (Fin 4)) := classPartition (Torus.graph L) (fun _ => w) Torus.h b /
    classPartition (Torus.graph L) (fun _ => w) Torus.h 0
  let W := windingPrefactor L * Real.exp (-(m*(L : ℝ)))
  have hC : C.card = 15 := by
    unfold C
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    norm_num [Bits,Fintype.card_pi]
  have hR0 (b : Bits (Fin 4)) : 0 ≤ R b := by
    apply div_nonneg _ (classPartition_zero_pos (Torus.graph L) w Torus.h).le
    rw [classPartition_eq_evenHomologyClass_sum]
    exact Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _
  change (∑ b ∈ C, (R b)^2) ≤ 15*W^2
  calc
    _ ≤ ∑ _b ∈ C, W^2 := by
      apply Finset.sum_le_sum
      intro b hb
      exact pow_le_pow_left₀ (hR0 b)
        (native_nonzero_class_ratio_le_collision hL hw hDecay b (Finset.mem_erase.mp hb).1) 2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hC]; norm_num

theorem native_marked_bridge_near_bound {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    {w : ℝ} (hw : 0 < w) (hDecay : PaperA.Ising.Xi.FreeLimitSubcriticalDecay (Real.exp (-w)))
    (r : ℕ) (near : EvenHomologyClass (Torus.graph L) Torus.h 0 → Prop)
    (hBridge : ∀ S, near S → ∃ b : Bits (Fin 4), b ≠ 0 ∧
      ∃ B : Finset (Torus.Bond L), B.card ≤ r ∧ chargedSubchain (Torus.graph L) Torus.h b (S.val∪B)) :
    let x := Real.exp (-w)
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    x^(2*r) * ((∑ S : EvenHomologyClass (Torus.graph L) Torus.h 0, if near S then x^S.val.card else 0) /
      classPartition (Torus.graph L) (fun _ => w) Torus.h 0) ≤
      15*(windingPrefactor L * Real.exp (-(m*(L : ℝ))))^2 := by
  refine (marked_bridge_union_probability_le_ratio_square_sum (Torus.graph L) w hw.le
    Torus.h r near ?_).trans (native_nonzero_class_ratios_sq_sum_le_collision hL hw hDecay)
  intro S hs
  obtain ⟨b,hb,B,hB,hC⟩ := hBridge S hs
  refine ⟨b,hb,B,hB,?_⟩
  convert hC using 2
  ext e
  simp only [Finset.mem_union]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticMarkedNear

-- P1 SOURCE PaperA.IsingStaticNativeExploration block
/-
module

public import PaperA.IsingStaticExplorationInvariant
public import PaperA.IsingStaticCollisionBoxSteps

/-! Run the finite tested-edge exploration on the native torus and its
rooted lattice box. Every eligible test is available inside the box. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.FK PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

local instance : LinearOrder (Bond L) :=
  LinearOrder.lift' (Fintype.equivFin (Bond L)) (Fintype.equivFin (Bond L)).injective

def nativeCollisionGeometry (hL : 5 ≤ L) (root : Vertex L) :
    CollisionGeometry (Vertex L) (Bond L) (BoxVertex (L^4)) (BoxBond (L^4)) where
  physical := graph L
  lattice := boxGraph (L^4)
  vertex := rootedBoxProjection root
  bond := rootedBondProjection hL root

def nativeTestTotals (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ)
    (key : Bond L) (edge : BoxBond (L^4)) : ℕ := m edge + n key

def nativeCollisionScan (hL : 5 ≤ L) (root : Vertex L)
    (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ) :
    CollisionScan (Bond L) (BoxBond (L^4)) (BoxVertex (L^4)) :=
  runCollisionScan (nativeCollisionGeometry hL root) (nativeTestTotals m n)
    (Fintype.card (Bond L)) (.initial (center (L^4)))

theorem nativeCollisionScan_invariant (hL : 5 ≤ L) (root : Vertex L)
    (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ) :
    (nativeCollisionScan hL root m n).Invariant (nativeCollisionGeometry hL root)
      (center (L^4)) (radialDistance (L^4)) (nativeTestTotals m n) := by
  apply runCollisionScan_invariant
  · exact CollisionScan.invariant_initial _ _ _ _ (radialDistance_center _)
  · intro e u v h
    rcases h with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · exact hs ▸ hd ▸ (boxBond_radialDifference e).1
    · exact hs ▸ hd ▸ (boxBond_radialDifference e).2

theorem nativeCollisionScan_eq_of_tested (hL : 5 ≤ L) (root : Vertex L)
    (m m' : BoxBond (L^4) → ℕ) (n n' : Bond L → ℕ)
    (hAgree : ∀ t ∈ (nativeCollisionScan hL root m n).history,
      m t.1.bond + n t.1.key = m' t.1.bond + n' t.1.key) :
    nativeCollisionScan hL root m n = nativeCollisionScan hL root m' n' :=
  runCollisionScan_eq_of_tested _ _ _ _ _ hAgree

theorem nativeCollisionScan_no_available (hL : 5 ≤ L) (root : Vertex L)
    (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ) :
    ¬ ∃ p : CollisionProbe (Bond L) (BoxBond (L^4)) (BoxVertex (L^4)), p.valid (nativeCollisionGeometry hL root) (nativeCollisionScan hL root m n) := by
  apply (nextCollisionProbe_eq_none_iff _ _).mp
  apply runCollisionScan_exhausted
  exact Nat.le_add_right _ _

private theorem nativeCollisionScan_seen_card_le (hL : 5 ≤ L) (root : Vertex L)
    (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ) :
    (nativeCollisionScan hL root m n).seen.card ≤ L^4 := by
  let s := nativeCollisionScan hL root m n
  have h := Finset.card_image_of_injOn (nativeCollisionScan_invariant hL root m n).vertexInj
  have hc : Fintype.card (Vertex L) = L^4 := by simp [Vertex, Fintype.card_pi]
  exact h.symm.trans_le ((Finset.card_le_univ _).trans_eq hc)

theorem nativeCollisionScan_tested_of_incident (hL : 5 ≤ L) (root : Vertex L)
    (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ)
    (hNone : (nativeCollisionScan hL root m n).collision = none)
    (v : BoxVertex (L^4)) (hv : v ∈ (nativeCollisionScan hL root m n).seen) (f : Bond L)
    (hIncident : (graph L).src f = rootedBoxProjection root v ∨
      (graph L).dst f = rootedBoxProjection root v) :
    f ∈ (nativeCollisionScan hL root m n).keys := by
  by_contra hf
  have hlevel := ((nativeCollisionScan_invariant hL root m n).localLevel v hv).trans_le
    (nativeCollisionScan_seen_card_le hL root m n)
  obtain ⟨e,u,he,hends,_⟩ := exists_rooted_lifted_bond hL root v hlevel f hIncident
  have hproj := rootedBondProjection_endpoints hL root e
  rw [he] at hproj
  have hp : ({(graph L).src f, (graph L).dst f} : Finset (Vertex L)) =
      {rootedBoxProjection root v, rootedBoxProjection root u} := by
    rcases hends with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · simpa only [hs,hd] using hproj
    · simpa only [hs,hd,Finset.pair_comm (rootedBoxProjection root u) (rootedBoxProjection root v)] using hproj
  exact nativeCollisionScan_no_available hL root m n
    ⟨⟨f,e,v,u⟩,hNone,hf,hv,he,hends,ordered_or_swapped_of_pair_eq hp⟩

theorem nativeCollisionScan_aligned_bond (hL : 5 ≤ L) (root : Vertex L)
    (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ)
    (hNone : (nativeCollisionScan hL root m n).collision = none)
    (v : BoxVertex (L^4)) (hv : v ∈ (nativeCollisionScan hL root m n).seen)
    (f : Bond L) (hf : 0 < n f)
    (hIncident : (graph L).src f = rootedBoxProjection root v ∨
      (graph L).dst f = rootedBoxProjection root v) :
    ∃ e : BoxBond (L^4), rootedBondProjection hL root e = f ∧
      (boxGraph (L^4)).src e ∈ (nativeCollisionScan hL root m n).seen ∧
      (boxGraph (L^4)).dst e ∈ (nativeCollisionScan hL root m n).seen := by
  obtain ⟨t,ht,hkey⟩ := mem_scan_keys.mp
    (nativeCollisionScan_tested_of_incident hL root m n hNone v hv f hIncident)
  have hinv := nativeCollisionScan_invariant hL root m n
  obtain ⟨hb,hk,hends,_⟩ := hinv.recorded t ht
  have htpos : 0 < t.2 := by
    rw [hk]
    change 0 < m t.1.bond + n t.1.key
    rw [hkey]
    omega
  obtain ⟨htail,hhead⟩ := hinv.aligned hNone t ht htpos
  refine ⟨t.1.bond,hb.trans hkey,?_⟩
  rcases hends with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · exact ⟨hs.symm ▸ htail, hd.symm ▸ hhead⟩
  · exact ⟨hs.symm ▸ hhead, hd.symm ▸ htail⟩

theorem nativeCollisionScan_path (hL : 5 ≤ L) (root : Vertex L)
    (m : BoxBond (L^4) → ℕ) (n : Bond L → ℕ) {u v : BoxVertex (L^4)}
    (hClash : (nativeCollisionScan hL root m n).collision = some (u,v)) :
    CollisionSeparated L u v ∧
    ∃ A S, A ⊆ (nativeCollisionScan hL root m n).positiveBonds ∧
      SimplePath (boxGraph (L^4)) u v A S ∧
      Set.InjOn (rootedBondProjection (R := L^4) hL root) (↑A : Set (BoxBond (L^4))) ∧
      (incident (graph L)).mulVecLin (edgeBits (A.image (rootedBondProjection hL root))) = 0 := by
  have hInv := nativeCollisionScan_invariant hL root m n
  obtain ⟨hne,hproj,hreach⟩ := hInv.witness u v hClash
  refine ⟨collisionSeparated_of_eq_rootedBoxProjection root hne hproj, ?_⟩
  obtain ⟨A,S,hA,hs⟩ := hreach.exists_simplePath
  have hInj := (CollisionScan.lifted_bonds_inj _ hInv).mono hA
  exact ⟨A,S,hA,hs,hInj,rooted_projected_collision_boundary hL root hs hInj hproj⟩

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticNativeExploration

-- P1 SOURCE PaperA.IsingStaticProtectionComparison block
/-
module

public import PaperA.IsingStaticMarkedNear
public import PaperA.IsingStaticProtectionResidual

/-! Assemble the finite residual inequality from the marked near estimate
and the doubled-torus measure. The remaining geometric inputs say which
bridge is available and supply the far-cavity comparison. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

def zeroClassSupportProbability (L : ℕ) [NeZero L] (w : ℝ) (event : Finset (Bond L) → Prop) : ℝ :=
  (∑ S : EvenHomologyClass (graph L) h 0, if event S.val then Real.exp (-w)^S.val.card else 0) /
    classPartition (graph L) (fun _ => w) h 0

def hasNonzeroChargedSubchain (A : Finset (Bond L)) : Prop :=
  ∃ b : Bits (Fin 4), b ≠ 0 ∧ chargedSubchain (graph L) h b A

private theorem zero_partition_pos {w : ℝ} (hw : 0 ≤ w) :
    0 < classPartition (graph L) (fun _ => w) h 0 := by
  have hp := parameter_mem (fun _ : Bond L => hw)
  have he := even_partition_normalized (graph L) (fun _ => w) (fun _ => hw)
  have hP : 0 < prefactor (graph L) (parameter (fun _ => w)) := prefactor_pos _ hp
  have hE : 0 < evenPartition (graph L) (fun _ => w) :=
    pos_of_mul_pos_right (show 0 < prefactor (graph L) (parameter (fun _ => w)) *
      evenPartition (graph L) (fun _ => w) by rw [he]; norm_num) hP.le
  exact (div_pos hE (by norm_num : (0 : ℝ) < 16)).trans_le
    (zero_class_partition_ge_even_div_sixteen (graph L) _ (fun _ => hw) h)

private theorem zeroClassSupportProbability_le_sum_of_cover (w : ℝ) (hw : 0 ≤ w)
    (event A B C : Finset (Bond L) → Prop)
    (hCover : ∀ S : EvenHomologyClass (graph L) h 0, event S.val → A S.val ∨ B S.val ∨ C S.val) :
    zeroClassSupportProbability L w event ≤ zeroClassSupportProbability L w A +
      zeroClassSupportProbability L w B + zeroClassSupportProbability L w C := by
  unfold zeroClassSupportProbability
  rw [← add_div,← add_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (zero_partition_pos (L := L) hw).le
  apply Finset.sum_le_sum
  intro S _
  have hn (P : Prop) : 0 ≤ if P then Real.exp (-w)^S.val.card else 0 := by
    split
    · positivity
    · rfl
  by_cases he : event S.val
  · rw [ite_eq_left he]
    rcases hCover S he with ha | hb | hc
    · rw [ite_eq_left ha]
      linarith only [hn (B S.val),hn (C S.val)]
    · rw [ite_eq_left hb]
      linarith only [hn (A S.val),hn (C S.val)]
    · rw [ite_eq_left hc]
      linarith only [hn (A S.val),hn (B S.val)]
  · rw [ite_eq_right he]
    exact add_nonneg (add_nonneg (hn _) (hn _)) (hn _)

theorem native_protection_residual_of_geometric_comparisons (hL : 5 ≤ L) {w C c : ℝ}
    (hw : 0 < w) (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (near far : Finset (Bond L) → Prop)
    (hCover : ∀ S : EvenHomologyClass (graph L) h 0, NonliftableSupport S.val →
      hasNonzeroChargedSubchain S.val ∨ near S.val ∨ far S.val)
    (hBridge : ∀ S : EvenHomologyClass (graph L) h 0, near S.val →
      ∃ b : Bits (Fin 4), b ≠ 0 ∧ ∃ B : Finset (Bond L),
        B.card ≤ protectionRadius L ∧ chargedSubchain (graph L) h b (S.val∪B))
    (hFar : letI : NeZero (2*L) := ⟨by omega⟩
      zeroClassSupportProbability L w far ≤
        16*(L : ℝ)^4*Real.exp (protectionCavityCost C c L)*nonliftableEvenProbability (2*L) w) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    zeroClassSupportProbability L w NonliftableSupport ≤ staticProtectionEnvelope w m C c L := by
  let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
  let x := Real.exp (-w)
  let W := windingProtectionEnvelope m L
  let r := protectionRadius L
  have hCharged : zeroClassSupportProbability L w hasNonzeroChargedSubchain ≤ 15*W^2 := by
    have hc := native_marked_bridge_near_bound hL hw hDecay 0
      (fun S => hasNonzeroChargedSubchain S.val) (by
        intro S hS
        obtain ⟨b,hb,hc⟩ := hS
        exact ⟨b,hb,∅,by simp,by simpa using hc⟩)
    simpa only [zeroClassSupportProbability,W,windingProtectionEnvelope,mul_zero,pow_zero,one_mul] using hc
  have hNearRaw := native_marked_bridge_near_bound hL hw hDecay r (fun S => near S.val) hBridge
  have hNear : zeroClassSupportProbability L w near ≤ Real.exp (2*w*(r : ℝ))*(15*W^2) := by
    have hx : 0 < x := Real.exp_pos _
    change x^(2*r) * zeroClassSupportProbability L w near ≤ 15*W^2 at hNearRaw
    have hNearNumerator : zeroClassSupportProbability L w near*x^(2*r) ≤ 15*W^2 := by
      rw [mul_comm]
      exact hNearRaw
    have h := (le_div_iff₀ (pow_pos hx (2*r))).mpr hNearNumerator
    have hExp : (x^(2*r))⁻¹ = Real.exp (2*w*(r : ℝ)) := by
      unfold x
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    rw [div_eq_mul_inv,hExp,mul_comm (15*W^2)] at h
    exact h
  letI : NeZero (2*L) := ⟨by omega⟩
  have hdbl := doubled_torus_nonliftable_even_probability_bound hL hw hDecay
  have hF : zeroClassSupportProbability L w far ≤
      16*(L : ℝ)^4*Real.exp (protectionCavityCost C c L)*doubledProtectionEnvelope m L := by
    apply hFar.trans
    exact mul_le_mul_of_nonneg_left hdbl (by positivity)
  have h := zeroClassSupportProbability_le_sum_of_cover w hw.le NonliftableSupport
    hasNonzeroChargedSubchain near far hCover
  calc
    _ ≤ _ := h
    _ ≤ _ := add_le_add (add_le_add hCharged hNear) hF
    _ = _ := by unfold staticProtectionEnvelope W r; ring

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticProtectionComparison

-- P1 SOURCE PaperA.RelayCriticalFaceArmMass block
/-
module

public import PaperA.IsingNativeFoldedArm
public import PaperA.NativeProtectionSectorMass
public import PaperA.RelayDensityStaticBridge
public import PaperA.NativeProtectionIntegerIncrement

/-! The folded-current bound in the physical, zero-homology sector.
A single native label costs four face corners, eight sides, and the
factor sixteen from the homology conditioning. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators NNReal Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.FiniteBadEvents PaperA.NativePauli PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay.Current PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

theorem null_event_le_sixteen_even {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (x : E → ℝ) (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (P : Finset E → Prop) :
    eventMass (nullSubgraphLaw G x W) P ≤ 16 * (sourceEventSum G x 0 P / sourceSum G x 0) := by
  let z := sourceSum G x 0
  let n := nullPartition G x W
  let u := sourceEventSum G x 0 P
  have hz : 0 < z := sourceSum_zero_pos _ _ (fun e => (hx e).1)
  have hn : 0 < n := nullPartition_pos G (fun e => (hx e).1) W
  have hLower : z / 16 ≤ n := nullPartition_lower G x hx W
  have hU : 0 ≤ u := by
    unfold u sourceEventSum
    exact Finset.sum_nonneg fun A _ => by
      split
      · exact Finset.prod_nonneg fun e _ => (hx e).1
      · exact le_rfl
  calc
    _ ≤ u / n := by
      unfold eventMass u sourceEventSum
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro A _
      by_cases good : P A
      · rw [ite_eq_left good]
        simp only [good,and_true,nullSubgraphLaw]
        have point := nullPoint_le_sourcePoint G x (fun e => (hx e).1) W A
        apply div_le_div_of_nonneg_right _ hn.le
        by_cases evenA : (incident G).mulVecLin (edgeBits A) = 0 <;>
          simpa only [sourcePoint,evenA,ite_true,ite_false] using point
      · simp [good]
    _ ≤ u / (z / 16) := div_le_div_of_nonneg_left hU (by positivity) hLower
    _ = _ := by change u / (z/16) = 16 * (u/z); ring

def physicalFaceCorners (f : PhysicalFace (L := L)) : Finset (Vertex L) :=
  Finset.univ.filter (corner f.val.shape)

theorem physicalFaceCorners_card_le (f : PhysicalFace (L := L)) : (physicalFaceCorners f).card ≤ 4 := by
  let tag (v : Vertex L) : Bool × Bool :=
    (decide (v f.val.first = (f.val.shape f.val.first).2),
      decide (v f.val.second = (f.val.shape f.val.second).2))
  have inject : Set.InjOn tag ↑(physicalFaceCorners f) := by
    intro v hv u hu e
    have vc := (Finset.mem_filter.mp hv).2
    have uc := (Finset.mem_filter.mp hu).2
    have atAxis (i : Axis)
        (flag : decide (v i = (f.val.shape i).2) = decide (u i = (f.val.shape i).2)) : v i = u i := by
      by_cases right : v i = (f.val.shape i).2
      · have ur : u i = (f.val.shape i).2 := of_decide_eq_true (flag.symm.trans (decide_eq_true right))
        exact right.trans ur.symm
      · have ul : u i ≠ (f.val.shape i).2 := of_decide_eq_false (flag.symm.trans (decide_eq_false right))
        exact ((vc i).resolve_right right).trans ((uc i).resolve_right ul).symm
    funext i
    by_cases first : i = f.val.first
    · subst i; exact atAxis _ (congrArg Prod.fst e)
    · by_cases second : i = f.val.second
      · subst i; exact atAxis _ (congrArg Prod.snd e)
      · have ordered := (f.property i).2.2 (by simp [first,second])
        exact ((vc i).elim id (fun h => h.trans ordered.symm)).trans
          ((uc i).elim id (fun h => h.trans ordered.symm)).symm
  calc
    (physicalFaceCorners f).card = ((physicalFaceCorners f).image tag).card :=
      (Finset.card_image_of_injOn inject).symm
    _ ≤ ((Finset.univ : Finset (Bool × Bool))).card := Finset.card_le_card (Finset.subset_univ _)
    _ = _ := by decide

def criticalAxialPair (L : ℕ) [NeZero L] (K : ℝ≥0) : ℝ :=
  isingCorrelation (graph L) (fun _ => (K : ℝ)) 0
    (axialDisplacement (0 : Axis) ((2 * (L / 16) : ℕ) : Fin L))

def criticalFaceArm (f : PhysicalFace (L := L)) (S : Finset (Bond L)) : Prop :=
  ∃ (v : ↥(physicalFaceCorners f)) (d : Axis) (positive : Bool),
    faceArm v.val (L / 16) d positive S

def criticalLabelArm (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) : Prop :=
  criticalFaceArm (selectedPhysicalFace hL a) (nativeSectorSupport a.kind s)

set_option maxHeartbeats 1500000 in
theorem critical_label_arm_mass_le_512_pair (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    (a : SingleFaceLabel L) :
    syndromeEventMass (fun _ => w) (fun _ => w) (criticalLabelArm hL a) ≤
      512 * criticalAxialPair L (currentCoupling w) := by
  let K := currentCoupling w
  let x := Real.exp (-w)
  let f := selectedPhysicalFace hL a
  let I := ↥(physicalFaceCorners f) × Axis × Bool
  let P (i : I) := faceArm i.1.val (L / 16) i.2.1 i.2.2
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hTanh : Real.tanh (K : ℝ) = x := tanh_currentCoupling hw
  change syndromeEventMass (fun _ => w) (fun _ => w)
    (fun s => criticalFaceArm f (nativeSectorSupport a.kind s)) ≤ _
  rw [syndromeEventMass_nativeSector_eq_zeroClass hL w,← eventMass_sector_eq_zeroClassSupportProbability]
  have per (i : I) : eventMass (PaperA.Relay.sectorLaw L x) (P i) ≤ 16 * criticalAxialPair L K := by
    have cond := null_event_le_sixteen_even (graph L) (fun _ => x) (fun _ => ⟨hx,hx1⟩) h (P i)
    have folded := native_folded_current_arm_bound i.1.val i.2.1 i.2.2 K
    have per' : sourceEventSum (graph L) (fun _ => x) 0 (P i) / sourceSum (graph L) (fun _ => x) 0 ≤
        criticalAxialPair L K := by
      unfold nativeEvenFaceArmProbability at folded
      rw [hTanh] at folded
      exact folded
    exact cond.trans (mul_le_mul_of_nonneg_left per' (by norm_num))
  have g : 0 ≤ criticalAxialPair L K := by
    unfold criticalAxialPair
    rw [isingCorrelation_eq_source (graph L) (fun _ => (K : ℝ)) (fun _ => K.property)]
    exact sourceCorrelation_nonneg _ _ (fun _ => by rw [hTanh]; exact hx) _ _
  have count : (Fintype.card I : ℝ) ≤ 32 := by
    have n : Fintype.card I ≤ 32 := by
      unfold I
      rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
      have h := physicalFaceCorners_card_le f
      omega
    exact_mod_cast n
  calc
    _ ≤ ∑ i : I, eventMass (PaperA.Relay.sectorLaw L x) (P i) := by
      apply eventMass_le_sum (PaperA.Relay.sectorLaw_nonneg L hx) Finset.univ _ _ _
      rintro S ⟨v,d,pos,arm⟩
      exact ⟨⟨v,d,pos⟩,Finset.mem_univ _,arm⟩
    _ ≤ ∑ _ : I, 16 * criticalAxialPair L K := Finset.sum_le_sum (fun i _ => per i)
    _ ≤ 512 * criticalAxialPair L K := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      nlinarith only [mul_nonneg (sub_nonneg.mpr count) g]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayCriticalFaceArmMass

-- P1 SOURCE PaperA.RelayCriticalPlusCenters block
/-
module

public import PaperA.RelayCriticalSeparatedMeans
public import PaperA.IsingStaticFieldOrder

/-! All-plus boundary magnetization bounds the absolute conditional
center mean for every exterior, by spin flip and the finite Holley coupling. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem first_mean_le_of_upper {μ ν : BondSpins → ℝ} {M : BondSpins → BondSpins → ℝ}
    (h : UpperBondCoupling μ ν M) :
    spinPairExpectation μ (fun p => spinSign p.1) ≤
      spinPairExpectation ν (fun p => spinSign p.1) := by
  calc
    _ = ∑ a, ∑ b, spinSign a.1 * M a b := by
      unfold spinPairExpectation
      simp only [← Finset.mul_sum,h.lowerMarginal]
    _ ≤ ∑ a, ∑ b, spinSign b.1 * M a b := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      rcases eq_or_lt_of_le (h.nonneg a b) with hz | hp
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_right (h.ordered a b hp).1 hp.le
    _ = _ := by
      rw [Finset.sum_comm]
      unfold spinPairExpectation
      simp only [← Finset.mul_sum,h.upperMarginal]

private theorem conditional_center_mean_le_plus (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (u : ↥B) (out : Bits V) :
    conditionalCenterMean G B K u out ≤ conditionalCenterMean G B K u 0 := by
  rw [conditionalCenterMean_eq_field,conditionalCenterMean_eq_field]
  obtain ⟨M,hM⟩ := fieldOrderedBondCouplings_of_nonneg (interiorGraph G B)
    (fun e => K e.val) (fun e => hK e.val) (exteriorSpinField G B K out)
    (exteriorSpinField G B K 0) u u (exteriorSpinField_le_all_plus G B K hK out)
  simpa only [fieldIsingBondMarginal_first_mean] using first_mean_le_of_upper hM

omit [Fintype V] in
private theorem ising_weight_spin_flip (G : Graph V E) (K : E → ℝ) (s : Bits V) :
    isingWeight G K (s+1) = isingWeight G K s := by
  unfold isingWeight
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have parity : (s+1) (G.src e)+(s+1) (G.dst e) = s (G.src e)+s (G.dst e) := by
    change (s (G.src e)+1)+(s (G.dst e)+1) = _
    rw [show (s (G.src e)+1)+(s (G.dst e)+1) =
      s (G.src e)+s (G.dst e)+(1+1) by abel,
      show (1 : Bit)+1=0 by decide,add_zero]
  rw [parity]

omit [Fintype V] in
private theorem fillInteriorSpins_flip (B : Finset V) (out : Bits V) (s : Bits (↥B)) :
    fillInteriorSpins B (out+1) (s+1) = fillInteriorSpins B out s + 1 := by
  funext z
  by_cases hz : z ∈ B <;> simp [fillInteriorSpins,hz]

omit [Fintype V] in
private theorem conditional_spin_mass_flip (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (out : Bits V) (s : Bits (↥B)) :
    exteriorConditionalSpinMass G B K (out+1) (s+1) =
      exteriorConditionalSpinMass G B K out s := by
  unfold exteriorConditionalSpinMass
  rw [fillInteriorSpins_flip,ising_weight_spin_flip]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Bits (↥B)))
    (fun t => isingWeight G K (fillInteriorSpins B (out+1) t))]
  change (∑ t : Bits (↥B), isingWeight G K (fillInteriorSpins B (out+1) (t+1))) = _
  simp only [fillInteriorSpins_flip,ising_weight_spin_flip]

theorem conditionalCenterMean_spin_flip (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (u : ↥B) (out : Bits V) :
    conditionalCenterMean G B K u (out+1) = -conditionalCenterMean G B K u out := by
  unfold conditionalCenterMean
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Bits (↥B)))
    (fun s => spinSign (s u) * exteriorConditionalSpinMass G B K (out+1) s)]
  change (∑ s : Bits (↥B), spinSign ((s+1) u) *
    exteriorConditionalSpinMass G B K (out+1) (s+1)) = _
  simp only [conditional_spin_mass_flip,Pi.add_apply,Pi.one_apply,
    spinSign_add,spinSign_one,mul_neg,mul_one,neg_mul,Finset.sum_neg_distrib]

theorem abs_conditionalCenterMean_le_plus (G : Graph V E) (B : Finset V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (u : ↥B) (out : Bits V) :
    |conditionalCenterMean G B K u out| ≤ conditionalCenterMean G B K u 0 := by
  have h := conditional_center_mean_le_plus G B K hK u (out+1)
  rw [conditionalCenterMean_spin_flip] at h
  exact abs_le.mpr ⟨neg_le.mp h,conditional_center_mean_le_plus G B K hK u out⟩

/-- The two-point function between separated regions is bounded by the
product of the center magnetizations with all-plus exteriors. -/
theorem isingCorrelation_abs_le_plus_centers (G : Graph V E) (A B : Finset V)
    (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (u : ↥A) (v : ↥B) (hDisj : Disjoint A B)
    (hAB : ∀ e, G.src e ∈ A → G.dst e ∉ B)
    (hBA : ∀ e, G.dst e ∈ A → G.src e ∉ B) :
    |isingCorrelation G K u.val v.val| ≤
      conditionalCenterMean G A K u 0 * conditionalCenterMean G B K v 0 :=
  isingCorrelation_abs_le_of_conditional_centers G A B K u v hDisj hAB hBA
    (abs_conditionalCenterMean_le_plus G A K hK u) (abs_conditionalCenterMean_le_plus G B K hK v)

end
end PaperA.Ising.StaticWinding




-/
-- P1 END PaperA.RelayCriticalPlusCenters

-- P1 SOURCE PaperA.RelayCylinderFaceWord block
/-
module

public import PaperA.RelayCylinderSweepPlan
public import PaperA.RelayBatchFaceWord

/-! Serialize the full-cylinder plan into physical faces, padded to one
block of L slots per longitudinal layer. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile
open PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

def padFaceLayer (n : ℕ) (w : FaceWord L) : FaceWord L :=
  w ++ List.replicate (n - w.length) none

theorem padFaceLayer_length (n : ℕ) (w : FaceWord L) (fit : w.length ≤ n) :
    (padFaceLayer n w).length = n := by
  simp only [padFaceLayer,List.length_append,List.length_replicate]
  omega

theorem faceWordChain_idle (n : ℕ) :
    faceWordChain (List.replicate n none : FaceWord L) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,faceWordChain] using ih

theorem padFaceLayer_prefix_chain (n : ℕ) (w : FaceWord L) (r : ℕ) :
    faceWordChain ((padFaceLayer n w).take r) = faceWordChain (w.take r) := by
  rw [padFaceLayer,List.take_append,faceWordChain_append,List.take_replicate,faceWordChain_idle,add_zero]

theorem padFaceLayer_chain (n : ℕ) (w : FaceWord L) :
    faceWordChain (padFaceLayer n w) = faceWordChain w := by
  rw [padFaceLayer,faceWordChain_append,faceWordChain_idle,add_zero]

def concatFaceLayers (n slots : ℕ) (w : ℕ → FaceWord L) : FaceWord L :=
  (List.range n).flatMap (fun r => padFaceLayer slots (w r))

theorem concatFaceLayers_succ (n slots : ℕ) (w : ℕ → FaceWord L) :
    concatFaceLayers (n+1) slots w = concatFaceLayers n slots w ++ padFaceLayer slots (w n) := by
  simp only [concatFaceLayers,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem concatFaceLayers_length (n slots : ℕ) (w : ℕ → FaceWord L)
    (fit : ∀ r < n, (w r).length ≤ slots) :
    (concatFaceLayers n slots w).length = n*slots := by
  induction n with
  | zero => simp [concatFaceLayers]
  | succ n ih =>
    rw [concatFaceLayers_succ,List.length_append,ih (fun r hr => fit r (by omega)),
      padFaceLayer_length slots _ (fit n (by omega)),Nat.add_mul,one_mul]

theorem concatFaceLayers_chain (n slots : ℕ) (w : ℕ → FaceWord L) :
    faceWordChain (concatFaceLayers n slots w) = ∑ r ∈ Finset.range n, faceWordChain (w r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [concatFaceLayers_succ,faceWordChain_append,padFaceLayer_chain,ih,Finset.sum_range_succ]

theorem concatFaceLayers_prefix_chain (n slots : ℕ) (w : ℕ → FaceWord L) (t : ℕ) :
    let c := faceWordChain ((concatFaceLayers n slots w).take t)
    c = faceWordChain (concatFaceLayers n slots w) ∨
      ∃ r < n, ∃ q : ℕ, c = faceWordChain (concatFaceLayers r slots w) + faceWordChain ((w r).take q) := by
  induction n with
  | zero => simp [concatFaceLayers]
  | succ n ih =>
    let before := concatFaceLayers n slots w
    change faceWordChain ((concatFaceLayers (n+1) slots w).take t) = _ ∨ _
    rw [concatFaceLayers_succ]
    by_cases small : t ≤ before.length
    · rw [List.take_append_of_le_length small]
      rcases ih with eq | ⟨r,hr,q,eq⟩
      · exact Or.inr ⟨n,by omega,0,by simpa [faceWordChain] using eq⟩
      · exact Or.inr ⟨r,by omega,q,eq⟩
    · refine Or.inr ⟨n,by omega,t-before.length,?_⟩
      have big := Nat.le_of_not_ge small
      rw [List.take_append,List.take_of_length_le big,faceWordChain_append,padFaceLayer_prefix_chain]

def cylinderLayerWord (origin : Vertex L) (o₀ o p : Fin L) (j k : ℕ)
    (E : Chain (Grid.Word L 4)) (S : Fin L → Chain (Grid.Word L 3)) (r : ℕ) : FaceWord L :=
  serializeBatches origin (cylinderLayerBatches o p j k E S (o₀+(r : Fin L)))

def cylinderFaceWord (origin : Vertex L) (o₀ o p : Fin L) (j k : ℕ)
    (E : Chain (Grid.Word L 4)) (S : Fin L → Chain (Grid.Word L 3)) : FaceWord L :=
  concatFaceLayers L L (cylinderLayerWord origin o₀ o p j k E S)

variable {o p : Fin L} {j k : ℕ} {hj : j < L} {hk : k < L} {tail : Fin 1 → Arc L}
  {E : Chain (Grid.Word L 4)} {S : Fin L → Chain (Grid.Word L 3)} {H : ℕ}

theorem CylinderSweepInput.native_length (input : CylinderSweepInput o p j k hj hk tail E S H)
    (origin : Vertex L) (o₀ : Fin L) (fit : (j+k+1)*(5*H) ≤ L)
    (hL : 5 ≤ L) (kind : PauliKind) :
    (nativeFaceWord hL kind (cylinderFaceWord origin o₀ o p j k E S)).length = L^2 := by
  unfold nativeFaceWord cylinderFaceWord
  rw [List.length_map,concatFaceLayers_length L L _ ?_,pow_two]
  intro r _
  unfold cylinderLayerWord
  rw [serializeBatches_length]
  exact (input.layer_local_and_size (o₀+(r : Fin L))).2.trans fit

theorem CylinderSweepInput.layers_word_lift (input : CylinderSweepInput o p j k hj hk tail E S H)
    (hL : 5 ≤ L) (origin : Vertex L) (o₀ : Fin L) (n : ℕ) :
    recode faceKey (faceWordChain (concatFaceLayers n L (cylinderLayerWord origin o₀ o p j k E S))) =
      completedCylinder o₀ o p j k E S n := by
  rw [concatFaceLayers_chain,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact serializeBatches_lift hL origin _ (fun F hF w hw =>
    ((input.layer_local_and_size (o₀+(r : Fin L))).1 F hF w hw).1)

theorem CylinderSweepInput.native_period_boundary (input : CylinderSweepInput o p j k hj hk tail E S H)
    (hL : 5 ≤ L) (origin : Vertex L) (o₀ : Fin L) :
    d 4 (recode faceKey (faceWordChain (cylinderFaceWord origin o₀ o p j k E S))) = E := by
  rw [cylinderFaceWord,input.layers_word_lift hL origin o₀ L,input.period_boundary]

set_option maxHeartbeats 1300000 in
theorem CylinderSweepInput.native_prefix_outside (input : CylinderSweepInput o p j k hj hk tail E S H)
    (hL : 5 ≤ L) (origin : Vertex L) (o₀ : Fin L) (t : ℕ) :
    ((d 4 (recode faceKey (faceWordChain ((cylinderFaceWord origin o₀ o p j k E S).take t)))).support \
      E.support).card ≤ 20 * H := by
  let w := cylinderLayerWord origin o₀ o p j k E S
  rcases concatFaceLayers_prefix_chain L L w t with full | ⟨r,hr,q,parts⟩
  · change faceWordChain ((cylinderFaceWord origin o₀ o p j k E S).take t) =
      faceWordChain (cylinderFaceWord origin o₀ o p j k E S) at full
    rw [full,input.native_period_boundary hL origin o₀]
    simp
  · change faceWordChain ((cylinderFaceWord origin o₀ o p j k E S).take t) =
      faceWordChain (concatFaceLayers r L w) + faceWordChain ((w r).take q) at parts
    rw [parts,map_add,input.layers_word_lift hL origin o₀ r]
    let x := o₀+(r : Fin L)
    let bs := cylinderLayerBatches o p j k E S x
    have deg : ∀ F ∈ bs, ∀ u ∈ F.support, degree u = 2 := fun F hF u hu =>
      ((input.layer_local_and_size x).1 F hF u hu).1
    change ((d 4 (completedCylinder o₀ o p j k E S r +
      recode faceKey (faceWordChain ((serializeBatches origin bs).take q)))).support \ E.support).card ≤ _
    rcases serializeBatches_prefix_lift hL origin bs deg q with last | ⟨i,hi,F,sub,hit⟩
    · have step : completedCylinder o₀ o p j k E S (r+1) =
          completedCylinder o₀ o p j k E S r + bs.sum := by
        unfold completedCylinder
        rw [Finset.sum_range_succ]
      rw [last,← step]
      let done := ∑ a ∈ Finset.range (r+1), relaySweepEdge (n := 3) o₀
        (fun a => transverseSection E (o₀+(a : Fin L))) (fun a => outgoingSection E (o₀+(a : Fin L))) a
      let y := o₀+((r+1 : ℕ) : Fin L)
      rw [input.completed_boundary]
      change (((done + cons (vertex o₀) (S o₀)) + cons (vertex y) (S y)).support \ E.support).card ≤ _
      rw [add_assoc]
      apply (chainSupport_card_outside done _ E.support (completed_layers_sub_exchange E o₀ (r+1))).trans
      have cap := chainSupport_card_add_le (cons (n := 3) (vertex o₀) (S o₀)) (cons (vertex y) (S y))
      rw [cons_support_card,cons_support_card] at cap
      exact cap.trans (by have a := input.connectors_small o₀; have b := input.connectors_small y; omega)
    · rw [hit,← add_assoc]
      exact input.layer_prefix_outside o₀ r i hi F sub

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayCylinderFaceWord

-- P1 SOURCE PaperA.RelayDeletionCovariance block
/-
module

public import PaperA.RelayDeletionAssociation
public import PaperA.RelayDeletionLocalBound
public import PaperA.RelayDeletionTelescoping

/-! Discrete upper bound for the deletion rectangle in terms of mixed
four-source covariances. No differentiability or integration is required. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Relay.Marked

variable {V E : Type*} [Fintype V] [Fintype E]

def deletedEdges (H : Finset E) : Finset E :=
  Finset.univ.filter fun e => e ∉ H

theorem mem_deletedEdges {H : Finset E} {e : E} : e ∈ deletedEdges H ↔ e ∉ H := by
  simp [deletedEdges]

theorem even_rectangle_le_exp_of_covariance (G : Graph V E) {x δ : ℝ}
    (hx : 0 ≤ x) (hδ : 0 ≤ δ) (H₁ H₂ : Finset E) (cover : ∀ e, e ∈ H₁ ∨ e ∈ H₂)
    (cov : ∀ e ∈ deletedEdges H₁, ∀ f ∈ deletedEdges H₂, ∀ H : Finset E, e ∉ H → f ∉ H →
      sourceMomentOn G (fun _ => x) H (bondCharge G e + bondCharge G f) -
        sourceMomentOn G (fun _ => x) H (bondCharge G e) *
        sourceMomentOn G (fun _ => x) H (bondCharge G f) ≤ δ) :
    deletionRectangle (sourceSum G (fun _ => x) 0)
      (sourceSum G (cavityActivity H₁ (fun _ => x)) 0)
      (sourceSum G (cavityActivity H₂ (fun _ => x)) 0)
      (sourceSum G (cavityActivity (retainedIntersection H₁ H₂) (fun _ => x)) 0) ≤
      Real.exp (((deletedEdges H₁).card : ℝ) * (deletedEdges H₂).card * (x * x * δ)) := by
  let D₁ := deletedEdges H₁
  let D₂ := deletedEdges H₂
  let H := retainedIntersection H₁ H₂
  let Z (A : Finset E) := sourceSumOn G (fun _ => x) (H ∪ A) 0
  have pos (A : Finset E) : 0 < Z A := sourceSumOn_zero_pos G _ (fun _ => hx) _
  have disj : Disjoint D₁ D₂ := Finset.disjoint_left.mpr fun e h₁ h₂ =>
    (cover e).elim (mem_deletedEdges.mp h₁) (mem_deletedEdges.mp h₂)
  have atom (e : E) (he : e ∈ D₁) (f : E) (hf : f ∈ D₂)
      (T : Finset E) (heT : e ∉ T) (hfT : f ∉ T) :
      insertionRatio Z e (insert f T) ≤ Real.exp (x * x * δ) * insertionRatio Z e T := by
    have ne : e ≠ f := fun eq => Finset.disjoint_left.mp disj he (eq ▸ hf)
    have heH : e ∉ H ∪ T := by
      intro he'
      rcases Finset.mem_union.mp he' with he' | he'
      · exact mem_deletedEdges.mp he (Finset.mem_inter.mp he').1
      · exact heT he'
    have hfH : f ∉ H ∪ T := by
      intro hf'
      rcases Finset.mem_union.mp hf' with hf' | hf'
      · exact mem_deletedEdges.mp hf (Finset.mem_inter.mp hf').2
      · exact hfT hf'
    have one := source_partition_local_ratio_le G (fun _ => x) (fun _ => hx) heH hfH ne hδ
      (cov e he f hf (H ∪ T) heH hfH)
    simpa only [insertionRatio,Z,Finset.union_insert] using one
  have left : H ∪ D₁ = H₂ := by
    ext e
    have hc := cover e
    by_cases h₁ : e ∈ H₁ <;> by_cases h₂ : e ∈ H₂ <;>
      simp [H,D₁,retainedIntersection,mem_deletedEdges,h₁,h₂] at hc ⊢
  have right : H ∪ D₂ = H₁ := by
    ext e
    have hc := cover e
    by_cases h₁ : e ∈ H₁ <;> by_cases h₂ : e ∈ H₂ <;>
      simp [H,D₂,retainedIntersection,mem_deletedEdges,h₁,h₂] at hc ⊢
  have all : H ∪ (D₁ ∪ D₂) = Finset.univ := by
    ext e
    simp only [Finset.mem_union,Finset.mem_univ]
    by_cases h₁ : e ∈ H₁ <;> by_cases h₂ : e ∈ H₂ <;>
      simp [H,D₁,D₂,retainedIntersection,mem_deletedEdges,h₁,h₂]
  have telescoped := deletionRectangle_le_of_local_ratios Z pos D₁ D₂ disj (x * x * δ) atom
  dsimp only [Z] at telescoped
  rw [all,left,right,Finset.union_empty] at telescoped
  let z := sourceSumOn G (fun _ => x) Finset.univ 0
  let z₁ := sourceSumOn G (fun _ => x) H₁ 0
  let z₂ := sourceSumOn G (fun _ => x) H₂ 0
  let z₀ := sourceSumOn G (fun _ => x) H 0
  let K := Real.exp ((D₁.card : ℝ) * D₂.card * (x * x * δ))
  have h : z / z₂ ≤ K * (z₁ / z₀) := telescoped
  have posSum (S : Finset E) : 0 < sourceSumOn G (fun _ => x) S 0 :=
    sourceSumOn_zero_pos G _ (fun _ => hx) _
  have h₀ : 0 < z₀ := posSum H
  have h₁ : 0 < z₁ := posSum H₁
  have h₂ : 0 < z₂ := posSum H₂
  have wr : z₀ * z ≤ K * (z₁ * z₂) := by
    have h' := (div_le_iff₀ h₂).mp h
    have eq : K * (z₁ / z₀) * z₂ = K * (z₁ * z₂) / z₀ := by ring
    rw [eq] at h'
    exact (by simpa only [mul_comm z₀ z] using (le_div_iff₀ h₀).mp h')
  have on (S : Finset E) : sourceSumOn G (fun _ => x) S 0 =
      sourceSum G (cavityActivity S (fun _ => x)) 0 := sourceSumOn_eq_zero_extension G _ S 0
  have huniv : z = sourceSum G (fun _ => x) 0 := by
    dsimp only [z]
    rw [on]
    have univ : cavityActivity (Finset.univ : Finset E) (fun _ => x) = fun _ => x := by
      funext e
      simp [cavityActivity]
    rw [univ]
  unfold deletionRectangle
  rw [← huniv,← on H₁,← on H₂,← on H]
  exact (div_le_iff₀ (mul_pos h₁ h₂)).mpr wr

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayDeletionCovariance

-- P1 SOURCE PaperA.RelayDeletionLocalBound block
/-
module

public import PaperA.RelayPairDeletion

/-! An exact two-edge partition comparison. The only probabilistic input
is a bound for one four-source covariance in the remaining graph. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def bondCharge (G : Graph V E) (e : E) : Bits V := twoSource (G.src e) (G.dst e)

def sourceMomentOn (G : Graph V E) (x : E → ℝ) (H : Finset E) (a : Bits V) : ℝ :=
  sourceSumOn G x H a / sourceSumOn G x H 0

theorem sourceSumOn_insert_bond (G : Graph V E) (x : E → ℝ)
    {H : Finset E} {e : E} (outside : e ∉ H) (a : Bits V) :
    sourceSumOn G x (insert e H) a = sourceSumOn G x H a +
      x e * sourceSumOn G x H (a + bondCharge G e) := by
  let y (H : Finset E) (b : E) := if b ∈ H then x b else 0
  let spin (s : Bits V) (b : E) := 1 + x b * spinSign (s (G.src b) + s (G.dst b))
  have localWeight (H : Finset E) (s : Bits V) :
      highTempSpinWeight G (y H) s = ∏ b ∈ H, spin s b := by
    unfold highTempSpinWeight
    have p : (∏ b : E, (1 + y H b * spinSign (s (G.src b) + s (G.dst b)))) =
        ∏ b : E, if b ∈ H then spin s b else 1 :=
      Finset.prod_congr rfl fun b _ => by by_cases h : b ∈ H <;> simp [y,spin,h]
    rw [p,← Finset.prod_filter]
    congr 1
    ext b
    simp
  have charge (s : Bits V) : dotProduct (bondCharge G e) s = s (G.src e) + s (G.dst e) := by
    rw [bondCharge,twoSource,add_dotProduct,single_dotProduct,single_dotProduct]
    simp
  have point (s : Bits V) :
      spinSign (dotProduct a s) * highTempSpinWeight G (y (insert e H)) s =
      spinSign (dotProduct a s) * highTempSpinWeight G (y H) s +
        x e * (spinSign (dotProduct (a + bondCharge G e) s) * highTempSpinWeight G (y H) s) := by
    simp only [localWeight,Finset.prod_insert outside,add_dotProduct,charge,spinSign_add]
    dsimp only [spin]
    rw [spinSign_add (s (G.src e)) (s (G.dst e))]
    ring
  have expansion := Finset.sum_congr (s₁ := (Finset.univ : Finset (Bits V))) rfl (fun s _ => point s)
  have expand (S : Finset E) (ξ : Bits V) :
      (∑ s : Bits V, spinSign (dotProduct ξ s) * highTempSpinWeight G (y S) s) =
        2 ^ Fintype.card V * sourceSumOn G x S ξ :=
    (highTemp_spin_expansion G (y S) ξ).trans
      (congrArg (fun z : ℝ => 2 ^ Fintype.card V * z) (sourceSumOn_eq_zero_extension G x S ξ).symm)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,expand,expand,expand] at expansion
  have powpos : 0 < (2 : ℝ) ^ Fintype.card V := by positivity
  apply mul_left_cancel₀ powpos.ne'
  rw [mul_add,← mul_left_comm (x e)]
  exact expansion

theorem sourceMomentOn_nonneg (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (H : Finset E) (a : Bits V) : 0 ≤ sourceMomentOn G x H a := by
  apply div_nonneg _ (sourceSumOn_zero_pos G x hx H).le
  unfold sourceSumOn
  exact Finset.sum_nonneg fun P _ => by split <;> first | exact Finset.prod_nonneg (fun e _ => hx e) | rfl

theorem sourceMomentOn_insert_bond (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    {H : Finset E} {e : E} (outside : e ∉ H) (a : Bits V) :
    sourceMomentOn G x (insert e H) a =
      (sourceMomentOn G x H a + x e * sourceMomentOn G x H (a + bondCharge G e)) /
        (1 + x e * sourceMomentOn G x H (bondCharge G e)) := by
  have den : 0 < 1 + x e * sourceMomentOn G x H (bondCharge G e) :=
    lt_add_of_pos_of_le zero_lt_one (mul_nonneg (hx e) (sourceMomentOn_nonneg G x hx H _))
  have z := (sourceSumOn_zero_pos G x hx H).ne'
  unfold sourceMomentOn
  rw [sourceSumOn_insert_bond G x outside a,sourceSumOn_insert_bond G x outside 0,zero_add]
  field_simp [z]

theorem source_partition_ratio_insert (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    {H : Finset E} {e : E} (outside : e ∉ H) :
    sourceSumOn G x (insert e H) 0 / sourceSumOn G x H 0 =
      1 + x e * sourceMomentOn G x H (bondCharge G e) := by
  rw [sourceSumOn_insert_bond G x outside,zero_add,add_div,div_self (sourceSumOn_zero_pos G x hx H).ne',
    mul_div_assoc]
  rfl

theorem source_partition_local_ratio_le (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    {H : Finset E} {e f : E} (he : e ∉ H) (hf : f ∉ H) (ne : e ≠ f)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (cov : sourceMomentOn G x H (bondCharge G e + bondCharge G f) -
        sourceMomentOn G x H (bondCharge G e) * sourceMomentOn G x H (bondCharge G f) ≤ δ) :
    sourceSumOn G x (insert e (insert f H)) 0 / sourceSumOn G x (insert f H) 0 ≤
      Real.exp (x e * x f * δ) * (sourceSumOn G x (insert e H) 0 / sourceSumOn G x H 0) := by
  let p := sourceMomentOn G x H (bondCharge G e)
  let q := sourceMomentOn G x H (bondCharge G f)
  let r := sourceMomentOn G x H (bondCharge G e + bondCharge G f)
  have hp : 0 ≤ p := sourceMomentOn_nonneg G x hx H (bondCharge G e)
  have hq : 0 ≤ q := sourceMomentOn_nonneg G x hx H (bondCharge G f)
  have den : 0 < 1 + x f * q := lt_add_of_pos_of_le zero_lt_one (mul_nonneg (hx f) hq)
  have deltaBound : sourceMomentOn G x (insert f H) (bondCharge G e) ≤ p + x f * δ := by
    rw [sourceMomentOn_insert_bond G x hx hf]
    apply (div_le_iff₀ den).mpr
    have corr : r ≤ p * q + δ := by change r - p * q ≤ δ at cov; linarith only [cov]
    calc
      _ ≤ p + x f * (p * q + δ) := add_le_add le_rfl (mul_le_mul_of_nonneg_left corr (hx f))
      _ = p + x f * δ + p * (x f * q) := by ring
      _ ≤ _ := by
        have nonneg : 0 ≤ (x f * δ) * (x f * q) := mul_nonneg (mul_nonneg (hx f) hδ) (mul_nonneg (hx f) hq)
        nlinarith only [nonneg]
  have outside : e ∉ insert f H := by simp [ne,he]
  rw [source_partition_ratio_insert G x hx outside,source_partition_ratio_insert G x hx he]
  change 1 + x e * sourceMomentOn G x (insert f H) (bondCharge G e) ≤ Real.exp (x e * x f * δ) * (1 + x e * p)
  have ep : 0 ≤ x e * p := mul_nonneg (hx e) hp
  have d : 0 ≤ x e * x f * δ := mul_nonneg (mul_nonneg (hx e) (hx f)) hδ
  calc
    _ ≤ 1 + x e * (p + x f * δ) := add_le_add le_rfl (mul_le_mul_of_nonneg_left deltaBound (hx e))
    _ ≤ (1 + x e * x f * δ) * (1 + x e * p) := by nlinarith only [mul_nonneg d ep]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp (x e * x f * δ))
      (by positivity)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayDeletionLocalBound

-- P1 SOURCE PaperA.RelayDensityRate block
/-
module

public import PaperA.RelayDensityStaticBridge
public import PaperA.RelayDensityConditioning
public import PaperA.RelayDensityExponent

/-! Appendix U fixed-slot densities at the homological rate. The native
scan prefixes enter through their finite boundary and budget properties. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Topology
open Filter PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Ising.StaticWinding PaperA.Ising.Xi
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L m : ℕ} [NeZero L] {w C c A : ℝ}

theorem ColdScale.fixed_slot_density_at_winding_rate (scale : ColdScale L m w C c A)
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (hA : 40 ≤ c * A) (f : Directions) (a : Vertex L)
    (freeDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) {k α : ℝ} (hk : 0 < k)
    (large : 6 * scheduleLossConstant C ≤ (L : ℝ)) (budget : ℕ)
    (weight : let mass := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
      k * Real.exp (-(mass + α) * L) ≤
        windingWeight (Real.exp (-w)) (tube f.long (m + logRadius A L) a) (Pi.single f.long 1)) :
    let lane := laneOfSizes f a scale.sizes
    let x := Real.exp (-w)
    let r := logRadius A L
    let mass := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    let C₀ := (1 - scheduleLoss L lane.M r C c)⁻¹
    let K := (30 * (16 * 3^8)^2) / ((1 / 512 : ℝ)^2 * k^4)
    let D := K * (L : ℝ)^72 * Real.exp (2 * w * (budget : ℝ) + (2 * mass + 4 * α) * L)
    (∀ n, (n = 0 ∨ n = lane.M + 2) → ∀ s,
      lane.conditionedFirstMass x (r - 1) (lane.run n) s ≤ C₀ * sectorLaw L x s) ∧
    C₀ - 1 ≤ 6 * scheduleLossConstant C / (L : ℝ)^28 ∧
    (∀ n ≤ lane.M + 2, ∀ s,
      lane.conditionedFirstMass x (r - 1) (lane.run n) s ≤ D * sectorLaw L x s) ∧
    (∀ (i : Fin (lane.M + 2)) (mask : Finset (Bond L) → Finset (Bond L)),
      ScanPrefix lane (r - 1) i budget mask → ∀ s,
        lane.conditionedFirstMass x (r - 1) (lane.scanAt i mask) s ≤ D * sectorLaw L x s) := by
  intro lane x r mass C₀ K D
  let W := windingWeight x (tube f.long (m + r) a) (Pi.single f.long 1)
  let τ := r - 1
  have size := scale.sizes
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have Wpos : 0 < W := (mul_pos hk (Real.exp_pos _)).trans_le weight
  have pairs := scale.density_pairs hw hC hc f a
  obtain ⟨norm,conditioning,C₀pos,C₀bound,C₀near⟩ :=
    scale.density_conditioning hw hC hc hA f a Wpos large
  have cub : (0 : ℝ) < 1 / 512 := by norm_num
  have pn : 0 < lane.nucleationMass x := (show 0 < (1 / 512 : ℝ) * W^2 by positivity).trans_le
    pairs.lowerNucleation
  have cut : 4 * τ + 2 < L := size.room_box
  have gap : τ + 2 < 3 * lane.b := size.separation_margin
  have actual := lane.all_slot_density size.torus cut gap hw C₀pos.le cub Wpos budget pairs norm conditioning
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L from (by have := size.torus; omega))
  have Vnonneg : 0 ≤ windingPrefactor L := by unfold windingPrefactor; positivity
  have pen : 2 * (w * (budget : ℝ)) = 2 * w * (budget : ℝ) := by ring
  have scaled := slot_density_cap_le_exp_poly (w := w * (budget : ℝ)) hL Vnonneg
    (windingPrefactor_le_poly hL) C₀pos.le C₀bound cub hk
    (winding_partner_event_le_squared_static_bound size.torus hw freeDecay) weight
  rw [pen] at scaled
  refine ⟨?_,C₀near,?_,?_⟩
  · intro n ends s
    have hn : n ≤ lane.M + 2 := by rcases ends with rfl | rfl <;> omega
    have row := lane.boundary_density size.torus cut gap hx n hn s norm conditioning pn
    simpa only [ends,ite_true] using row
  · intro n hn s
    exact (actual.1 n hn s).trans (mul_le_mul_of_nonneg_right scaled (sectorLaw_nonneg L hx s))
  · intro i mask scan s
    exact (actual.2 i mask scan s).trans (mul_le_mul_of_nonneg_right scaled (sectorLaw_nonneg L hx s))

set_option maxHeartbeats 850000 in
theorem relay_fixed_slot_density_eventually_of_free_limit {w α δ : ℝ} (hw : 0 < w)
    (freeDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (hα : 0 < α) (hδ : 0 < δ)
    (f : Directions) {B : ℕ → ℕ} {S : ℝ} (hS : 0 ≤ S)
    (budget : ∀ᶠ L : ℕ in atTop, (B L : ℝ) ≤ S * Real.sqrt L) :
    let x := Real.exp (-w)
    let mass := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    ∃ (m : ℕ), 0 < m ∧ ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      40 < c * A ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        ∃ scale : ColdScale L m w C c A, ∀ a : Vertex L,
          let lane := laneOfSizes f a scale.sizes
          let r := logRadius A L
          let C₀ := (1 - scheduleLoss L lane.M r C c)⁻¹
          let D := Real.exp ((2 * mass + 4 * α + δ) * L)
          (∀ n, (n = 0 ∨ n = lane.M + 2) → ∀ s,
            lane.conditionedFirstMass x (r - 1) (lane.run n) s ≤ C₀ * sectorLaw L x s) ∧
          C₀ - 1 ≤ 6 * scheduleLossConstant C / (L : ℝ)^28 ∧
          (∀ n ≤ lane.M + 2, ∀ s,
            lane.conditionedFirstMass x (r - 1) (lane.run n) s ≤ D * sectorLaw L x s) ∧
          (∀ (i : Fin (lane.M + 2)) (mask : Finset (Bond L) → Finset (Bond L)),
            ScanPrefix lane (r - 1) i (B L) mask → ∀ s,
              lane.conditionedFirstMass x (r - 1) (lane.scanAt i mask) s ≤ D * sectorLaw L x s) := by
  intro x mass
  obtain ⟨m,hm,A,hA,C,hC,c,hc,k,hk,fast,tower⟩ :=
    relay_tube_weight_eventually_of_free_limit hw freeDecay f.long hα
  let K := (30 * (16 * 3^8)^2) / ((1 / 512 : ℝ)^2 * k^4)
  have fixedK : 0 < K := by dsimp [K]; positivity
  have enough : ∀ᶠ L : ℕ in atTop, 6 * scheduleLossConstant C ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have cap := eventually_density_poly_absorbed (R := 2 * mass + 4 * α) fixedK hw hδ hS budget
  refine ⟨m,hm,A,hA,C,hC,c,hc,fast,?_⟩
  filter_upwards [tower,enough,cap] with L assemble large absorb
  intro _
  obtain ⟨scale,H⟩ := assemble
  refine ⟨scale,fun a => ?_⟩
  obtain ⟨endpoint,endpointRate,boundaries,scans⟩ :=
    scale.fixed_slot_density_at_winding_rate hw hC.le hc.le fast.le f a freeDecay hk large (B L) (H a)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  exact ⟨endpoint,endpointRate,
    fun n hn s => (boundaries n hn s).trans (mul_le_mul_of_nonneg_right absorb (sectorLaw_nonneg L hx s)),
    fun i mask scan s => (scans i mask scan s).trans (mul_le_mul_of_nonneg_right absorb (sectorLaw_nonneg L hx s))⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayDensityRate

-- P1 SOURCE PaperA.RelayFKPivotalCut block
/-
module

public import PaperA.RelayFKExteriorEvent
public import PaperA.IsingStaticClosingBond
public import PaperA.IsingStaticBoundaryGibbs

/-! The vertices disconnected from a target set determine an exterior
event. An internal connection to the inner end of a boundary edge makes
that edge closed pivotal. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
open PaperA.Ising PaperA.Ising.StaticWinding

variable {V E : Type*} [Fintype V] [Fintype E]

def reachSet (G : Graph V E) (B : Finset V) (ω : Finset E) (u : V) : Prop :=
  ∃ v ∈ B, Reach G ω u v

def unreachedVertices (G : Graph V E) (B : Finset V) (ω : Finset E) : Finset V :=
  Finset.univ.filter fun u => ¬reachSet G B ω u

omit [Fintype V] [Fintype E] in
theorem reachSet_mono (G : Graph V E) (B : Finset V) {ω η : Finset E} (h : ω ⊆ η)
    {u : V} (hr : reachSet G B ω u) : reachSet G B η u :=
  ⟨hr.choose,hr.choose_spec.1,reach_mono G h hr.choose_spec.2⟩

omit [Fintype E] in
theorem mem_unreachedVertices (G : Graph V E) (B : Finset V) (ω : Finset E) (u : V) :
    u ∈ unreachedVertices G B ω ↔ ¬reachSet G B ω u := by
  simp [unreachedVertices]

omit [Fintype E] in
theorem unreachedVertices_disjoint (G : Graph V E) (B : Finset V) (ω : Finset E) :
    Disjoint (unreachedVertices G B ω) B :=
  Finset.disjoint_left.mpr fun _ h hB => (mem_unreachedVertices G B ω _).mp h ⟨_,hB,.refl⟩

def sharpnessInteriorEmbedding (G : Graph V E) (S : Finset V) :
    (interiorGraph G S).Embedding G where
  vertex := ⟨Subtype.val,Subtype.val_injective⟩
  edge := ⟨Subtype.val,Subtype.val_injective⟩
  src_eq _ := rfl
  dst_eq _ := rfl

theorem mem_sharpnessInterior_range (G : Graph V E) (S : Finset V) (e : E) :
    e ∈ Set.range (sharpnessInteriorEmbedding G S).edge ↔ G.src e ∈ S ∧ G.dst e ∈ S := by
  constructor
  · rintro ⟨⟨f,h⟩,rfl⟩
    exact h
  · intro h
    exact ⟨⟨e,h⟩,rfl⟩

omit [Fintype E] in
private theorem open_endpoints_unreached (G : Graph V E) (B : Finset V) (ω : Finset E)
    {a b : V} (step : Step G ω a b) :
    a ∈ unreachedVertices G B ω ↔ b ∈ unreachedVertices G B ω := by
  rw [mem_unreachedVertices,mem_unreachedVertices]
  apply not_congr
  exact ⟨fun ⟨v,hv,hr⟩ => ⟨v,hv,hr.head (step_symm G ω step)⟩,
    fun ⟨v,hv,hr⟩ => ⟨v,hv,hr.head step⟩⟩

omit [Fintype E] in
private theorem reach_inside_closed_cut (G : Graph V E) (S : Finset V) (ω : Finset E)
    (closed : ∀ e ∈ ω, G.src e ∈ S ↔ G.dst e ∈ S) {u v : V}
    (hu : u ∈ S) (hr : Reach G ω u v) : v ∈ S := by
  induction hr with
  | refl => exact hu
  | tail _ step ih =>
    obtain ⟨e,he,ends⟩ := step
    rcases ends with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact hb ▸ (closed e he).mp (ha.symm ▸ ih)
    · exact ha ▸ (closed e he).mpr (hb.symm ▸ ih)

private theorem reach_to_target_of_agreement (G : Graph V E) (B S : Finset V)
    (ω η : Finset E) (cut : unreachedVertices G B ω = S)
    (agree : (sharpnessInteriorEmbedding G S).agreesOutside ω η)
    {u v : V} (hv : v ∈ B) (hr : Reach G ω u v) : Reach G η u v := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b step rest ih =>
    have ha : a ∉ S := by
      rw [← cut,mem_unreachedVertices,not_not]
      exact ⟨v,hv,rest.head step⟩
    obtain ⟨e,he,ends⟩ := step
    have ext : e ∉ Set.range (sharpnessInteriorEmbedding G S).edge := by
      rw [mem_sharpnessInterior_range]
      rintro ⟨s,t⟩
      rcases ends with ⟨rfl,_⟩ | ⟨_,rfl⟩
      · exact ha s
      · exact ha t
    exact ih.head ⟨e,(agree e ext).mpr he,ends⟩

/-- The unreached set can be read from the exterior of its induced graph. -/
theorem unreachedVertices_eq_of_agreesOutside (G : Graph V E) (B S : Finset V)
    (ω η : Finset E) (cut : unreachedVertices G B ω = S)
    (agree : (sharpnessInteriorEmbedding G S).agreesOutside ω η) :
    unreachedVertices G B η = S := by
  have closed (e : E) (he : e ∈ η) : G.src e ∈ S ↔ G.dst e ∈ S := by
    by_cases h : e ∈ Set.range (sharpnessInteriorEmbedding G S).edge
    · obtain ⟨s,t⟩ := (mem_sharpnessInterior_range G S e).mp h
      exact iff_of_true s t
    · rw [← cut]
      exact open_endpoints_unreached G B ω ⟨e,(agree e h).mp he,Or.inl ⟨rfl,rfl⟩⟩
  have disjoint : Disjoint S B := cut ▸ unreachedVertices_disjoint G B ω
  ext u
  rw [mem_unreachedVertices]
  constructor
  · intro absent
    by_contra hu
    have source : reachSet G B ω u := by
      rw [← cut,mem_unreachedVertices,not_not] at hu
      exact hu
    exact absent ⟨source.choose,source.choose_spec.1,
      reach_to_target_of_agreement G B S ω η cut agree source.choose_spec.1 source.choose_spec.2⟩
  · rintro hu ⟨v,hv,hr⟩
    exact Finset.disjoint_left.mp disjoint (reach_inside_closed_cut G S η closed hu hr) hv

theorem closed_pivotal_of_cut_crossing (G : Graph V E) (B S : Finset V) (ω : Finset E)
    (cut : unreachedVertices G B ω = S) {u a b : V} (hu : u ∈ S) {e : E}
    (crossing : Crosses G S e a b)
    (path : Reach (interiorGraph G S) ((sharpnessInteriorEmbedding G S).restrict ω)
      ⟨u,hu⟩ ⟨a,crossing.1⟩) :
    ¬reachSet G B ω u ∧ reachSet G B (insert e ω) u := by
  have hb : reachSet G B ω b := by
    have hn := crossing.2.1
    rwa [← cut,mem_unreachedVertices,not_not] at hn
  have path' : Reach G ω u a :=
    Ising.StaticWinding.reach_restrict_image (sharpnessInteriorEmbedding G S) ω path
  have edge : Step G (insert e ω) a b := ⟨e,Finset.mem_insert_self _ _,crossing.2.2⟩
  refine ⟨(mem_unreachedVertices G B ω u).mp (cut.symm ▸ hu),hb.choose,hb.choose_spec.1,?_⟩
  have before := reach_mono G (Finset.subset_insert e ω) path'
  have after := reach_mono G (Finset.subset_insert e ω) hb.choose_spec.2
  exact (before.tail edge).trans after

end
end PaperA.FK


-/
-- P1 END PaperA.RelayFKPivotalCut

-- P1 SOURCE PaperA.RelayFKSharpnessArm block
/-
module

public import PaperA.RelayFKFiniteSharpness

/-! Integrating the finite FK response gives a positive boundary-arm
probability independent of box size. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
open Set PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

theorem fk_reachSet_lower_of_no_contraction_between (G : Graph V E) (B : Finset V) {u : V}
    (hu : u ∉ B) {p₀ p₁ : ℝ} (h₀ : 0 < p₀) (h₁ : p₁ < 1) (ordered : p₀ ≤ p₁)
    (noCert : ∀ p ∈ Icc p₀ p₁, ∀ S : Finset V, u ∈ S → Disjoint S B →
      1 ≤ finiteExitCoefficient G (fkActivityFromParameter p) S u) :
    1 - Real.exp (-(p₁-p₀)/2) ≤ graphEvent G (fun _ => p₁) (fun ω => reachSet G B ω u) := by
  let D (ω : Finset E) := ¬reachSet G B ω u
  let Q (t : ℝ) := graphEvent G (fun _ => t) D
  let F (t : ℝ) := Real.log (Q t) + t/2
  have empty : D ∅ := by
    rintro ⟨v,hv,hr⟩
    have eq : u = v := by
      induction hr with
      | refl => rfl
      | tail _ step _ => obtain ⟨e,he,_⟩ := step; exact (Finset.notMem_empty e he).elim
    exact hu (eq.symm ▸ hv)
  have interval (p : ℝ) (hp : p ∈ Icc p₀ p₁) : 0 < p ∧ p < 1 :=
    ⟨h₀.trans_le hp.1,hp.2.trans_lt h₁⟩
  have positive (p : ℝ) (hp : p ∈ Icc p₀ p₁) : 0 < Q p :=
    graphEvent_pos_of_empty G (fun _ => ⟨(interval p hp).1.le,(interval p hp).2⟩) D empty
  have unmark (t : ℝ) : markedParameter (Finset.univ : Finset E) (fun _ => p₀) t = (fun _ => t) := by
    funext e
    unfold markedParameter
    rw [ite_eq_left (Finset.mem_univ e)]
  have logDiff (p : ℝ) (hp : p ∈ Icc p₀ p₁) : DifferentiableAt ℝ (fun t => Real.log (Q t)) p := by
    have d := hasDerivAt_log_graphEvent_marked G Finset.univ (fun _ => p₀)
      (fun _ => ⟨h₀.le,(ordered.trans_lt h₁).le⟩) D (interval p hp).1 (interval p hp).2
      (by rw [unmark]; exact positive p hp)
    simp_rw [unmark] at d
    exact d.differentiableAt
  have halfDer (p : ℝ) : HasDerivAt (fun t : ℝ => t/2) (1/2) p := (hasDerivAt_id p).div_const 2
  have diffF (p : ℝ) (hp : p ∈ Icc p₀ p₁) : DifferentiableAt ℝ F p :=
    (logDiff p hp).add (halfDer p).differentiableAt
  have anti : AntitoneOn F (Icc p₀ p₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun p hp => (diffF p hp).continuousAt.continuousWithinAt)
      (fun p hp => (diffF p (interior_subset hp)).differentiableWithinAt)
    intro p hp
    have mem : p ∈ Icc p₀ p₁ := interior_subset hp
    have base := deriv_log_fk_failure_le_of_no_contraction G B hu (interval p mem).1 (interval p mem).2 (noCert p mem)
    change deriv (fun t => Real.log (Q t)) p ≤ -(1/2 : ℝ) at base
    change deriv ((fun t => Real.log (Q t)) + (fun t => t/2)) p ≤ 0
    rw [deriv_add (logDiff p mem) (halfDer p).differentiableAt,(halfDer p).deriv]
    linarith only [base]
  have low : Q p₀ ≤ 1 := by
    unfold Q graphEvent
    rw [← graphLaw_sum G (p := fun _ => p₀) (fun _ => ⟨h₀.le,(ordered.trans_lt h₁).le⟩)]
    apply Finset.sum_le_sum
    intro ω _
    split
    · exact le_rfl
    · exact graphLaw_nonneg G (fun _ => ⟨h₀.le,(ordered.trans_lt h₁).le⟩) _
  have logLe : Real.log (Q p₁) ≤ -(p₁-p₀)/2 := by
    have h := anti ⟨le_rfl,ordered⟩ ⟨ordered,le_rfl⟩ ordered
    have log0 := Real.log_nonpos (positive p₀ ⟨le_rfl,ordered⟩).le low
    change Real.log (Q p₁)+p₁/2 ≤ Real.log (Q p₀)+p₀/2 at h
    linarith only [h,log0]
  have expLe : Q p₁ ≤ Real.exp (-(p₁-p₀)/2) := by
    rw [← Real.exp_log (positive p₁ ⟨ordered,le_rfl⟩)]
    exact Real.exp_le_exp.mpr logLe
  change graphEvent G (fun _ => p₁) (fun ω => ¬reachSet G B ω u) ≤ _ at expLe
  rw [graphEvent_compl G (fun _ => ⟨(h₀.trans_le ordered).le,h₁.le⟩)] at expLe
  linarith only [expLe]

end
end PaperA.FK



-/
-- P1 END PaperA.RelayFKSharpnessArm

-- P1 SOURCE PaperA.RelayGoodSchedule block
/-
module

public import PaperA.FiniteBadEvents

/-! Relay:lem:good, the finite first-failure estimate from the
weight-preserving prefix maps and the pre-exchange type-class bounds. -/

@[expose] public section
namespace PaperA.Relay

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

variable {Ω : Type*} [Fintype Ω]

/-- A weight-preserving injection on an event bounds its mass by the
mass of any target event containing the image. -/
theorem eventMass_le_of_transport (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (A B : Ω → Prop) (T : Ω → Ω)
    (inj : Set.InjOn T {ω | A ω})
    (weight : ∀ ω, A ω → μ (T ω) = μ ω)
    (maps : ∀ ω, A ω → B (T ω)) :
    eventMass μ A ≤ eventMass μ B := by
  let a := Finset.univ.filter A
  let b := Finset.univ.filter B
  have ha (ω : Ω) : ω ∈ a ↔ A ω := by simp [a]
  have hb (ω : Ω) : ω ∈ b ↔ B ω := by simp [b]
  have hi : Set.InjOn T ↑a := fun _ h _ h' he => inj ((ha _).1 h) ((ha _).1 h') he
  have hs : a.image T ⊆ b := by
    intro x hx
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
    exact (hb _).2 (maps _ ((ha _).1 hω))
  calc
    _ = ∑ ω ∈ a, μ ω := (Finset.sum_filter _ _).symm
    _ = ∑ ω ∈ a, μ (T ω) := Finset.sum_congr rfl fun ω hω => (weight ω ((ha ω).1 hω)).symm
    _ = ∑ ω ∈ a.image T, μ ω := (Finset.sum_image hi).symm
    _ ≤ ∑ ω ∈ b, μ ω := Finset.sum_le_sum_of_subset_of_nonneg hs (fun ω _ _ => hμ ω)
    _ = _ := Finset.sum_filter _ _

def firstFailure {n : ℕ} (initial : Ω → Prop) (good : Fin n → Ω → Prop)
    (i : Fin n) (ω : Ω) : Prop :=
  initial ω ∧ (∀ j < i, good j ω) ∧ ¬ good i ω

omit [Fintype Ω] in
private theorem firstFailure_exists {n : ℕ} (initial : Ω → Prop) (good : Fin n → Ω → Prop)
    (ω : Ω) (hinit : initial ω) (hbad : ¬ ∀ i, good i ω) :
    ∃ i, firstFailure initial good i ω := by
  let f := Finset.univ.filter (fun i : Fin n => ¬ good i ω)
  have hf : f.Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := f.min' hf
  refine ⟨i, hinit, ?_, (Finset.mem_filter.mp (Finset.min'_mem f hf)).2⟩
  intro j hj
  by_contra hb
  have hmem : j ∈ f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  exact (not_le_of_gt hj) (Finset.min'_le f j hmem)

/-- The first and last stage use the marked-pair ratio, and the M
relay stages use the marked-pair/spectator ratio. -/
def scheduleStageError (M L : ℕ) (η ratio : ℝ) (i : Fin (M + 2)) : ℝ :=
  if i.val = 0 ∨ i.val = M + 1 then η * ratio else η * L * ratio ^ 2

theorem sum_scheduleStageError (M L : ℕ) (η ratio : ℝ) :
    ∑ i : Fin (M + 2), scheduleStageError M L η ratio i =
      η * (2 * ratio + M * L * ratio ^ 2) := by
  let ends : Finset (Fin (M + 2)) := {0, Fin.last (M + 1)}
  have hzero : (0 : Fin (M + 2)) ≠ Fin.last (M + 1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hend (i : Fin (M + 2)) : i ∈ ends ↔ i.val = 0 ∨ i.val = M + 1 := by
    simp only [ends, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro (h | h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
  have hcard : ends.card = 2 := by simp [ends, hzero]
  have hins : (Finset.univ.filter (fun i : Fin (M + 2) => i ∈ ends)) = ends := by ext; simp
  have hout : (Finset.univ.filter (fun i : Fin (M + 2) => i ∉ ends)).card = M := by
    have he : (Finset.univ.filter (fun i : Fin (M + 2) => i ∉ ends)) = Finset.univ \ ends := by
      ext
      simp
    rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard]
    omega
  simp only [scheduleStageError, ← hend]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, hins, hcard, hout]
  ring

omit [Fintype Ω] in
theorem markedPairRatio_le {z p c C W : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hW : 0 < W)
    (hz : z ≤ C * W ^ 2) (hp : c * W ^ 2 ≤ p) :
    z / p ≤ C / c := by
  have hp₀ : 0 < p := (mul_pos hc (pow_pos hW _)).trans_le hp
  apply (div_le_div_iff₀ hp₀ hc).mpr
  calc
    _ ≤ (C * W ^ 2) * c := mul_le_mul_of_nonneg_right hz hc.le
    _ = C * (c * W ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hC

omit [Fintype Ω] in
/-- The L spectator terms may repeat marked supports. The bound only
uses the number of terms and the uniform pair estimates. -/
theorem relaySpectatorRatio_le (L : ℕ) (z : Fin L → ℝ) {park pN pR c C W : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hW : 0 < W)
    (hpark : park ≤ C * W ^ 2)
    (hz₀ : ∀ a, 0 ≤ z a) (hz : ∀ a, z a ≤ C * W ^ 2)
    (hpN : c * W ^ 2 ≤ pN) (hpR : c * W ^ 2 ≤ pR) :
    park * (∑ a, z a) / (pN * pR) ≤ (L : ℝ) * (C / c) ^ 2 := by
  have hpR₀ : 0 < pR := (mul_pos hc (pow_pos hW _)).trans_le hpR
  have hsum : (∑ a, z a) ≤ (L : ℝ) * (C * W ^ 2) := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) (fun a _ => hz a))
  have hsum' : (∑ a, z a) / pR ≤ (L : ℝ) * (C / c) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hpR₀ hc).mpr
    calc
      _ ≤ ((L : ℝ) * (C * W ^ 2)) * c := mul_le_mul_of_nonneg_right hsum hc.le
      _ = ((L : ℝ) * C) * (c * W ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpR (by positivity)
  rw [← div_mul_div_comm]
  calc
    _ ≤ (C / c) * ((L : ℝ) * (C / c)) :=
      mul_le_mul (markedPairRatio_le hc hC hW hpark hpN) hsum'
        (div_nonneg (Finset.sum_nonneg fun a _ => hz₀ a) hpR₀.le) (div_nonneg hC hc.le)
    _ = _ := by ring

/-- The probability loss in relay:eq:good. The input on each stage is a
pre-exchange bad type class, its relative mass bound, and the injective
weight-preserving map from the corresponding first-failure event. -/
theorem good_schedule_of_prefix_transports (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (M L : ℕ) (η ratio T₀ : ℝ) (initial finalGood : Ω → Prop)
    (good : Fin (M + 2) → Ω → Prop)
    (advance : Fin (M + 2) → Ω → Ω) (terminal : Ω → Ω)
    (badClass : Fin (M + 2) → Ω → Prop) (badOutput : Ω → Prop)
    (prefix_inj : ∀ i, Set.InjOn (advance i) {ω | firstFailure initial good i ω})
    (prefix_weight : ∀ i ω, firstFailure initial good i ω → μ (advance i ω) = μ ω)
    (prefix_maps : ∀ i ω, firstFailure initial good i ω → badClass i (advance i ω))
    (stage_mass : ∀ i, eventMass μ (badClass i) ≤
      scheduleStageError M L η ratio i * eventMass μ initial)
    (terminal_inj : Set.InjOn terminal {ω | initial ω ∧ (∀ i, good i ω) ∧ ¬ finalGood ω})
    (terminal_weight : ∀ ω, initial ω ∧ (∀ i, good i ω) ∧ ¬ finalGood ω →
      μ (terminal ω) = μ ω)
    (terminal_maps : ∀ ω, initial ω ∧ (∀ i, good i ω) ∧ ¬ finalGood ω → badOutput (terminal ω))
    (terminal_mass : eventMass μ badOutput ≤ T₀ * eventMass μ initial) :
    (1 - (T₀ + η * (2 * ratio + M * L * ratio ^ 2))) * eventMass μ initial ≤
      eventMass μ (fun ω => initial ω ∧ (∀ i, good i ω) ∧ finalGood ω) := by
  let allGood (ω : Ω) := (∀ i, good i ω) ∧ finalGood ω
  let miss (ω : Ω) := initial ω ∧ ¬ allGood ω
  let missedFinal (ω : Ω) := initial ω ∧ (∀ i, good i ω) ∧ ¬ finalGood ω
  have hstage (i : Fin (M + 2)) : eventMass μ (firstFailure initial good i) ≤
      scheduleStageError M L η ratio i * eventMass μ initial :=
    (eventMass_le_of_transport μ hμ _ _ (advance i)
      (prefix_inj i) (prefix_weight i) (prefix_maps i)).trans (stage_mass i)
  have hterminal : eventMass μ missedFinal ≤ T₀ * eventMass μ initial :=
    (eventMass_le_of_transport μ hμ _ _ terminal terminal_inj terminal_weight terminal_maps).trans terminal_mass
  have hcover : ∀ ω, miss ω → ∃ i ∈ (Finset.univ : Finset (Fin (M + 2) ⊕ Unit)),
      Sum.elim (firstFailure initial good) (fun _ => missedFinal) i ω := by
    intro ω hω
    by_cases h : ∀ i, good i ω
    · exact ⟨.inr (), Finset.mem_univ _, hω.1, h, fun hf => hω.2 ⟨h, hf⟩⟩
    · obtain ⟨i, hi⟩ := firstFailure_exists initial good ω hω.1 h
      exact ⟨.inl i, Finset.mem_univ _, hi⟩
  have hmiss : eventMass μ miss ≤ (T₀ + η * (2 * ratio + M * L * ratio ^ 2)) * eventMass μ initial := by
    calc
      _ ≤ ∑ i, eventMass μ (Sum.elim (firstFailure initial good) (fun _ => missedFinal) i) :=
        eventMass_le_sum hμ Finset.univ miss _ hcover
      _ = (∑ i, eventMass μ (firstFailure initial good i)) + eventMass μ missedFinal := by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
      _ ≤ (∑ i, scheduleStageError M L η ratio i * eventMass μ initial) + T₀ * eventMass μ initial :=
        add_le_add (Finset.sum_le_sum fun i _ => hstage i) hterminal
      _ = _ := by rw [← Finset.sum_mul, sum_scheduleStageError]; ring
  have hsplit :
      eventMass μ (fun ω => initial ω ∧ allGood ω) + eventMass μ miss = eventMass μ initial := by
    unfold eventMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hi : initial ω <;> by_cases hg : allGood ω <;> simp [miss, hi, hg]
  change _ ≤ eventMass μ (fun ω => initial ω ∧ allGood ω)
  linarith only [hmiss, hsplit]

/-- The numerical loss bound used after the cavity errors are bounded by
their uniform L^-30 envelopes. -/
theorem schedule_error_envelope (M L : ℕ) (hL : 0 < L)
    {η ratio T₀ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ ratio)
    (hη : η ≤ A / (L : ℝ) ^ 30) (hT : T₀ ≤ B / (L : ℝ) ^ 30) :
    T₀ + η * (2 * ratio + M * L * ratio ^ 2) ≤
      (B + A * (2 * ratio + ratio ^ 2)) * ((M : ℝ) + 2) / (L : ℝ) ^ 29 := by
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLM : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  let mass : ℝ := B + A * (2 * ratio + ratio ^ 2)
  have hmass : 0 ≤ mass := by dsimp [mass]; positivity
  have hcap : B + A * (2 * ratio + M * L * ratio ^ 2) ≤ mass * ((M : ℝ) + 2) * L := by
    have h₁ : B ≤ B * (((M : ℝ) + 2) * L) :=
      le_mul_of_one_le_right hB (by nlinarith only [hL₁, hM, mul_nonneg hM hLM])
    have h₂ : 2 * ratio ≤ 2 * ratio * (((M : ℝ) + 2) * L) :=
      le_mul_of_one_le_right (by positivity) (by nlinarith only [hL₁, hM, mul_nonneg hM hLM])
    have h₃ : (M : ℝ) * L * ratio ^ 2 ≤ ((M : ℝ) + 2) * L * ratio ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hLM]) (sq_nonneg _)
    have ha := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hA
    unfold mass
    nlinarith only [h₁, ha]
  calc
    _ ≤ B / (L : ℝ) ^ 30 + A / (L : ℝ) ^ 30 * (2 * ratio + M * L * ratio ^ 2) :=
      add_le_add hT (mul_le_mul_of_nonneg_right hη (by positivity))
    _ = (B + A * (2 * ratio + M * L * ratio ^ 2)) / (L : ℝ) ^ 30 := by ring
    _ ≤ (mass * ((M : ℝ) + 2) * L) / (L : ℝ) ^ 30 :=
      div_le_div_of_nonneg_right hcap (by positivity)
    _ = _ := by
      change (mass * ((M : ℝ) + 2) * L) / (L : ℝ) ^ 30 = mass * ((M : ℝ) + 2) / (L : ℝ) ^ 29
      rw [show (30 : ℕ) = 29 + 1 by decide, pow_succ]
      field_simp [show (L : ℝ) ≠ 0 by positivity]

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayGoodSchedule

-- P1 SOURCE PaperA.RelayLanePairEstimates block
/-
module

public import PaperA.RelaySeparatedPairs
public import PaperA.RelayWindingWeightTranslation
public import PaperA.RelayDeletionAssociation
public import PaperA.RelayGoodFromPairs

/-! The exact constants from the separated-pair argument apply to every
parked, moving, and spectator tube of a concrete schedule. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

theorem cavity_union_eq_inter (P : SupportPair L) :
    cavity (graph L) (unionEdges P) =
      retainedIntersection (cavity (graph L) P.1) (cavity (graph L) P.2) := by
  have vertices : markedVertices (graph L) (unionEdges P) =
      markedVertices (graph L) P.1 ∪ markedVertices (graph L) P.2 := by
    ext v
    constructor
    · rintro ⟨e,he,hv⟩
      rcases (mem_unionEdges_iff P e).mp he with he | he
      · exact .inl ⟨e,he,hv⟩
      · exact .inr ⟨e,he,hv⟩
    · rintro (⟨e,he,hv⟩ | ⟨e,he,hv⟩)
      · exact ⟨e,(mem_unionEdges_iff P e).mpr (.inl he),hv⟩
      · exact ⟨e,(mem_unionEdges_iff P e).mpr (.inr he),hv⟩
  ext e
  rw [mem_cavity,vertices]
  simp only [retainedIntersection,Finset.mem_inter,mem_cavity,Hits,Set.mem_union]
  tauto

theorem hits_tube_of_not_mem_cavity {A : Finset (Bond L)} {T : Set (Vertex L)}
    (fits : ∀ e ∈ A, Inside (graph L) T e) {e : Bond L} (missing : e ∉ cavity (graph L) A) :
    Hits (graph L) T e := by
  have hit : Hits (graph L) (markedVertices (graph L) A) e := by
    by_contra h
    exact missing (mem_cavity.mpr h)
  exact hit.imp (fun h => markedVertices_subset fits h) (fun h => markedVertices_subset fits h)

theorem supDistance_bond_le_one (hL : 5 ≤ L) (e : Bond L) :
    supDistance ((graph L).src e) ((graph L).dst e) ≤ 1 := by
  have step : Step (graph L) (Finset.univ : Finset (Bond L)) ((graph L).src e) ((graph L).dst e) :=
    ⟨e,Finset.mem_univ _,Or.inl ⟨rfl,rfl⟩⟩
  exact (supDistance_le_distance _ _).trans (step_distance_le_one hL step)

theorem separated_cavities_cover (hL : 5 ≤ L) {U W : Set (Vertex L)} {P : SupportPair L}
    (left : ∀ e ∈ P.1, Inside (graph L) U e) (right : ∀ e ∈ P.2, Inside (graph L) W e)
    (apart : ∀ u ∈ U, ∀ v ∈ W, 1 < supDistance u v) (e : Bond L) :
    e ∈ cavity (graph L) P.1 ∨ e ∈ cavity (graph L) P.2 := by
  by_contra h
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  have l := hits_tube_of_not_mem_cavity left h₁
  have r := hits_tube_of_not_mem_cavity right h₂
  have near := supDistance_bond_le_one hL e
  have nearRev : supDistance ((graph L).dst e) ((graph L).src e) ≤ 1 :=
    (supDistance_symm _ _).trans_le near
  rcases l with l | l <;> rcases r with r | r
  · have h := apart _ l _ r
    rw [supDistance_self] at h
    omega
  · exact (not_lt_of_ge near) (apart _ l _ r)
  · exact (not_lt_of_ge nearRev) (apart _ l _ r)
  · have h := apart _ l _ r
    rw [supDistance_self] at h
    omega

theorem evenDeletionRectangle_ge_one_of_separation (hL : 5 ≤ L) (x : Bond L → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e < 1)
    {U W : Set (Vertex L)} {wind : Bits (Fin 4)} {P : SupportPair L}
    (apart : ∀ u ∈ U, ∀ v ∈ W, 1 < supDistance u v)
    (mem : P ∈ pairCatalogue U W wind) :
    1 ≤ evenDeletionRectangle (graph L) x P := by
  have fits := (mem_pairCatalogue.mp mem).1
  unfold evenDeletionRectangle
  rw [cavity_union_eq_inter]
  exact even_rectangle_ge_one_of_disjoint_cuts (graph L) x hx _ _
    (separated_cavities_cover hL (P := P) fits.insideLeft fits.insideRight apart)

def Lane.evenRectangleUpper (lane : Lane L) (x R : ℝ) : Prop :=
  (∀ m ≤ lane.M, ∀ P ∈ pairCatalogue lane.parked (lane.moving m) lane.class,
    evenDeletionRectangle (graph L) (fun _ => x) P ≤ R) ∧
  (∀ m ≤ lane.M, ∀ t : Fin L, ∀ P ∈ pairCatalogue (lane.moving m) (lane.spectator t) lane.class,
    evenDeletionRectangle (graph L) (fun _ => x) P ≤ R)

theorem lane_pair_estimates_from_even_upper (lane : Lane L) (hL : 5 ≤ L) (positiveB : 0 < lane.b)
    {τ : ℕ} (room : 2 * τ < L) (small : 4 * (2 * τ + 1) ^ 4 < L) {w C c : ℝ}
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v))
    (upper : lane.evenRectangleUpper (Real.exp (-w)) (257 / 256))
    (tail : individualTail L (τ + 1) C c ≤ 1 / 2) :
    lane.PairEstimates (Real.exp (-w)) (1 / 512) 257
      (windingWeight (Real.exp (-w)) lane.parked lane.class) := by
  let x := Real.exp (-w)
  let R : ℝ := 257 / 256
  let W := windingWeight x lane.parked lane.class
  have hx (e : Bond L) : 0 ≤ x ∧ x < 1 := ⟨(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)⟩
  have wind : lane.class lane.f.long ≠ 0 := by simp [Lane.class]
  have moving (m : ℕ) : windingWeight x (lane.moving m) lane.class = W :=
    windingWeight_axis_independent hL x _ _ _ _ _
  have spectator (t : Fin L) : windingWeight x (lane.spectator t) lane.class = W :=
    windingWeight_axis_independent hL x _ _ _ _ _
  have atPair (U V : Set (Vertex L))
      (apart : ∀ u ∈ U, ∀ v ∈ V, 1 < supDistance u v)
      (hu : windingWeight x U lane.class = W) (hv : windingWeight x V lane.class = W)
      (upper : ∀ P ∈ pairCatalogue U V lane.class, evenDeletionRectangle (graph L) (fun _ => x) P ≤ R) :
      (1 / 512 : ℝ) * W ^ 2 ≤ eventMass (sectorLaw L x) (PairType U V lane.class) ∧
        pairMarkSum x U V lane.class ≤ 257 * W ^ 2 := by
    have disj : Disjoint U V := disjoint_of_positive_distance (by decide : 0 < 2)
      (fun u uu v vv => apart u uu v vv)
    have b := separated_pairs_from_even_rectangle hL room small disj lane.f.long wind hw hC hc decay
      (fun P mem => ⟨evenDeletionRectangle_ge_one_of_separation hL _ hx apart mem,upper P mem⟩)
      (tail.trans (by norm_num))
    dsimp only at b
    rw [hu,hv,← pow_two W] at b
    have loss : (1 / 512 : ℝ) ≤ (1 - individualTail L (τ + 1) C c) / 256 := by
      linarith only [tail]
    refine ⟨(mul_le_mul_of_nonneg_right loss (sq_nonneg W)).trans b.1,?_⟩
    have num : (256 : ℝ) * R = 257 := by norm_num [R]
    simpa only [num] using b.2.2
  have park (m : ℕ) (hm : m ≤ lane.M) :=
    atPair lane.parked (lane.moving m)
      (fun _ hu _ hv => (by omega : 1 < 3 * lane.b).trans_le (lane.parked_moving m hu hv))
      rfl (moving m) (upper.1 m hm)
  have spec (m : ℕ) (hm : m ≤ lane.M) (t : Fin L) :=
    atPair (lane.moving m) (lane.spectator t)
      (fun _ hu _ hv => (by omega : 1 < 3 * lane.b).trans_le (lane.moving_spectator m t hu hv))
      (moving m) (spectator t) (upper.2 m hm t)
  exact ⟨(park 0 (Nat.zero_le _)).1,fun m hm t => (spec m hm t).1,
    fun m hm => (park m hm).2,fun m hm t => (spec m hm t).2⟩

/-- The good-schedule bound needs only the two-point estimate and the
upper bound for the even deletion rectangles. -/
theorem lane_good_probability_from_even_upper (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b)
    (small : 4 * (2 * τ + 1) ^ 4 < L) {w C c : ℝ}
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v))
    (upper : lane.evenRectangleUpper (Real.exp (-w)) (257 / 256))
    (tail : individualTail L (τ + 1) C c ≤ 1 / 2) :
    let x := Real.exp (-w)
    let T := individualTail L (τ + 1) C c
    let η := cavityTail L (τ + 1) C c
    let ratio : ℝ := 257 / (1 / 512)
    (1 - (T + η * (2 * ratio + lane.M * L * ratio ^ 2))) *
      eventMass (tupleLaw x) (lane.typeAt 0) ≤ eventMass (tupleLaw x)
      (fun t => lane.typeAt 0 t ∧ (∀ i, lane.goodAt τ i (lane.run i.val t)) ∧
        ¬Large (graph L) supDistance (τ + 1) (lane.run (lane.M + 2) t).1) := by
  intro x T η ratio
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have positiveB : 0 < lane.b := by omega
  let W := windingWeight x lane.parked lane.class
  have pairs := lane_pair_estimates_from_even_upper lane hL positiveB
    (by omega : 2 * τ < L) small hw hC hc decay upper tail
  have wn : 0 ≤ W := windingWeight_nonneg hx lane.parked lane.class
  rcases eq_or_lt_of_le wn with zero | pos
  · have pn : lane.nucleationMass x ≤ lane.parkMarkSum x 0 :=
      pairType_mass_le_pairMarkSum hL hx (lane_park_moving_disjoint lane positiveB 0)
    have bound : lane.parkMarkSum x 0 ≤ (257 : ℝ) * W ^ 2 := pairs.upperPark 0 (Nat.zero_le _)
    have pnZero : lane.nucleationMass x = 0 := by
      rw [← zero] at bound
      exact le_antisymm (pn.trans (by simpa using bound)) (eventMass_nonneg_sector hx _)
    let first : Fin (lane.M + 2) := ⟨0,by omega⟩
    have denom := lane_initial_mass_eq_stage_denominator lane hL x hx first
    have isFirst : first.val = 0 := rfl
    rw [Lane.stageDenominator,ite_eq_left (Or.inl isFirst),pnZero,zero_mul] at denom
    rw [denom,mul_zero]
    unfold eventMass
    exact Finset.sum_nonneg fun t _ => by split <;> first | exact tupleLaw_nonneg hx t | rfl
  · exact lane_good_probability_from_pairs lane hL cut gap hw hC hc
      (by norm_num : (0 : ℝ) < 1 / 512) (by norm_num : (0 : ℝ) ≤ 257) pos decay pairs

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayLanePairEstimates

-- P1 SOURCE PaperA.RelayNativeFixedSlot block
/-
module

public import PaperA.RelayNativeScanPrefix
public import PaperA.RelayDensityNativeGibbs

/-! Identify a completed native scan with the next exchange and
transfer its certified prefix densities to the native joint Gibbs law. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical symmDiff
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.ThermalDynamics
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

theorem scanAt_complete_eq_exchange (lane : Lane L) (i : Fin (lane.M + 2))
    (word : Finset (Bond L) → FaceWord L) (t : LaneTuple lane)
    (boundary :
      let s := lane.run i.val t
      let E := selected (graph L) (s.1,s.2 i) (lane.activeTubes i.val)
      boundary₂ (faceWordChain (word (scanDifference s.1 (s.2 i)))) = edgeEncoding (edgeBits E)) :
    lane.scanAt i (faceWordMask ∘ word) t = lane.run (i.val + 1) t := by
  let s := lane.run i.val t
  let D := scanDifference s.1 (s.2 i)
  let E := selected (graph L) (s.1,s.2 i) (lane.activeTubes i.val)
  have maskEnd : faceWordMask (word D) = E := faceWordMask_end_eq (word D) E boundary
  have runEnd : lane.run (i.val + 1) t = tubeSlot i (lane.activeTubes i.val) s := by
    change tubeSlot (lane.partner i.val) (lane.activeTubes i.val) s = _
    rw [lane.partner_at i]
  rw [runEnd]
  have active := lane.scanAt_active i (faceWordMask ∘ word) t
  change ((lane.scanAt i (faceWordMask ∘ word) t).1,(lane.scanAt i (faceWordMask ∘ word) t).2 i) =
    (scanDifference s.1 (faceWordMask (word D)),scanDifference (s.2 i) (faceWordMask (word D))) at active
  rw [maskEnd] at active
  have paired : ((lane.scanAt i (faceWordMask ∘ word) t).1,(lane.scanAt i (faceWordMask ∘ word) t).2 i) =
      ((tubeSlot i (lane.activeTubes i.val) s).1,(tubeSlot i (lane.activeTubes i.val) s).2 i) := by
    calc
      _ = (scanDifference s.1 E,scanDifference (s.2 i) E) := active
      _ = exchange (graph L) (lane.activeTubes i.val) (s.1,s.2 i) := rfl
      _ = _ := (tubeSlot_active i (lane.activeTubes i.val) s).symm
  apply Prod.ext
  · have left := congrArg (fun q : Finset (Bond L) × Finset (Bond L) => q.1) paired
    exact left
  · funext j
    by_cases ij : j = i
    · subst j
      have right := congrArg (fun q : Finset (Bond L) × Finset (Bond L) => q.2) paired
      exact right
    · rw [lane.scanAt_other i j ij, tubeSlot_other ij]

theorem conditioned_native_word_slot_density (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) {w C c U W : ℝ} (hw : 0 < w)
    (hC : 0 ≤ C) (hc : 0 < c) (hW : 0 < W) (budget : ℕ)
    (pairs : lane.PairEstimates (Real.exp (-w)) c U W)
    (norm : 0 < eventMass (tupleLaw (Real.exp (-w))) (lane.densityDomain τ))
    (conditioning : eventMass (tupleLaw (Real.exp (-w))) (lane.typeAt 0) ≤
      C * eventMass (tupleLaw (Real.exp (-w))) (lane.densityDomain τ))
    (i : Fin (lane.M + 2)) (word : Finset (Bond L) → FaceWord L)
    (prefixCondition : ScanPrefix lane τ i budget (faceWordMask ∘ word))
    (s u : Finset (Bond L)) (physS : physical (edgeBits s)) (physU : physical (edgeBits u)) :
    let x := Real.exp (-w)
    let D := slotDensityCap C (Real.exp (2 * w * budget)) c W (windingPartnerMass L x)
    lane.conditionedJointMass x τ (lane.scanAt i (faceWordMask ∘ word)) (sectorLaw L x) s u ≤
      D * (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
        (Ising.Torus.physicalSectorsEquiv (⟨edgeBits s,physS⟩,⟨edgeBits u,physU⟩)) := by
  intro x D
  exact lane.conditioned_joint_density_native hL w τ (lane.scanAt i (faceWordMask ∘ word)) s u physS physU
    ((lane.all_slot_density hL cut gap hw hC hc hW budget pairs norm conditioning).2
      i (faceWordMask ∘ word) prefixCondition s)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayNativeFixedSlot

-- P1 SOURCE PaperA.RelayNativeSlotLaw block
/-
module

public import PaperA.RelayNativeGlobalSlots
public import PaperA.RelayLaneScanDensity

/-! The conditioned tuple law pushed through the actual native word
has exactly the fixed-slot mass used in the density estimate. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.FiniteBadEvents PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay.Tube PaperA.Relay.Density PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def nativeGlobalSlotMass (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (fits : LaneSweepFits lane τ B) (x : ℝ) (kind : PauliKind) (k : ℕ) (s : Syndrome (L := L)) : ℝ :=
  let law := fun p : LaneTuple lane × Finset (Bond L) => tupleLaw x p.1 * sectorLaw L x p.2
  eventMass law (fun p =>
    ∃ good : lane.densityDomain τ p.1, ∃ legal : physical (edgeBits p.2),
      endState hL (syndromeWithActiveMask kind ⟨edgeBits p.1.1,good.1.1⟩ ⟨edgeBits p.2,legal⟩)
        ((laneNativeWord lane hL fits p.1 kind).take k) = s) /
    eventMass law (fun p => lane.densityDomain τ p.1 ∧ True)

private theorem edgeEncoding_mask_injective :
    Function.Injective (fun S : Finset (Bond L) => edgeEncoding (edgeBits S)) := by
  intro A B eq
  have h : edgeBits A = edgeBits B := by
    funext e
    simpa only [edgeEncoding_read] using congrArg (fun c : EC L => c e.val) eq
  simpa only [edgeSupport_edgeBits] using congrArg edgeSupport h

set_option maxHeartbeats 1000000 in
private theorem nativeGlobalSlotMass_eq_of_state (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (fits : LaneSweepFits lane τ B) (x : ℝ) (kind : PauliKind) (k : ℕ)
    (T : LaneTuple lane → LaneTuple lane)
    (state : ∀ (u : LaneTuple lane) (good : lane.densityDomain τ u) (other : PhysicalSector L),
      (endState hL (syndromeWithActiveMask kind ⟨edgeBits u.1,good.1.1⟩ other)
        ((laneNativeWord lane hL fits u kind).take k)).val =
        match kind with
        | .z => (edgeEncoding (edgeBits (T u).1),edgeEncoding other.val)
        | .x => (edgeEncoding other.val,edgeEncoding (edgeBits (T u).1)))
    (S U : Finset (Bond L)) (pS : physical (edgeBits S)) (pU : physical (edgeBits U)) :
    nativeGlobalSlotMass lane hL fits x kind k
      (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ ⟨edgeBits U,pU⟩) =
      lane.conditionedJointMass x τ T (sectorLaw L x) S U := by
  dsimp only [nativeGlobalSlotMass,Lane.conditionedJointMass]
  apply congrArg (fun m : ℝ => m / _)
  apply congrArg (eventMass _)
  funext p
  apply propext
  let out := (T p.1).1
  let z := syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ ⟨edgeBits U,pU⟩
  have compare (good : lane.densityDomain τ p.1) (legal : physical (edgeBits p.2)) :
      endState hL (syndromeWithActiveMask kind ⟨edgeBits p.1.1,good.1.1⟩ ⟨edgeBits p.2,legal⟩)
        ((laneNativeWord lane hL fits p.1 kind).take k) = z ↔
        out = S ∧ p.2 = U := by
    rw [← Subtype.coe_inj, state p.1 good ⟨edgeBits p.2,legal⟩]
    cases kind
    · change (edgeEncoding (edgeBits p.2),edgeEncoding (edgeBits out)) =
        (edgeEncoding (edgeBits U),edgeEncoding (edgeBits S)) ↔ _
      rw [Prod.mk.injEq,edgeEncoding_mask_injective.eq_iff,edgeEncoding_mask_injective.eq_iff,and_comm]
    · change (edgeEncoding (edgeBits out),edgeEncoding (edgeBits p.2)) =
        (edgeEncoding (edgeBits S),edgeEncoding (edgeBits U)) ↔ _
      rw [Prod.mk.injEq,edgeEncoding_mask_injective.eq_iff,edgeEncoding_mask_injective.eq_iff]
  constructor
  · rintro ⟨good,legal,h⟩
    obtain ⟨a,b⟩ := (compare good legal).mp h
    exact ⟨⟨good,a⟩,b⟩
  · rintro ⟨⟨good,a⟩,b⟩
    have legal : physical (edgeBits p.2) := b.symm ▸ pU
    exact ⟨good,legal,(compare good legal).mpr ⟨a,b⟩⟩

theorem nativeGlobalSlotMass_eq_bookkeeping (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    (x : ℝ) (kind : PauliKind) (i : Fin (lane.M+2)) (n : ℕ) (hn : n ≤ L^2)
    (S U : Finset (Bond L)) (pS : physical (edgeBits S)) (pU : physical (edgeBits U)) :
    let mask := fun X => faceWordMask ((stageFaceWord lane hL i τ (fits.room i) X).take n)
    nativeGlobalSlotMass lane hL fits x kind (i.val*L^2+n)
      (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ ⟨edgeBits U,pU⟩) =
      lane.conditionedJointMass x τ (lane.scanAt i mask) (sectorLaw L x) S U := by
  intro mask
  exact nativeGlobalSlotMass_eq_of_state lane hL fits x kind (i.val*L^2+n) (lane.scanAt i mask)
    (fun _ good other => lane_native_global_slot_eq_bookkeeping lane hL cut gap fits good kind other i n hn)
    S U pS pU

theorem nativeGlobalSlotMass_eq_endpoint (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    (x : ℝ) (kind : PauliKind) (j : ℕ) (endpt : j = 0 ∨ j = lane.M+2)
    (S U : Finset (Bond L)) (pS : physical (edgeBits S)) (pU : physical (edgeBits U)) :
    nativeGlobalSlotMass lane hL fits x kind (j*L^2)
      (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ ⟨edgeBits U,pU⟩) =
      lane.conditionedJointMass x τ (lane.run j) (sectorLaw L x) S U := by
  apply nativeGlobalSlotMass_eq_of_state lane hL fits x kind _ (lane.run j) _ S U pS pU
  intro u good other
  have hj : j ≤ lane.M+2 := by rcases endpt with rfl | rfl <;> omega
  have phys := (lane_run_has_types lane hL cut gap u ⟨good.1,good.2.1⟩ j hj
    (fun k _ => good.2.2.1 k)).1.1
  have word : (laneNativeWord lane hL fits u kind).take (j*L^2) =
      ((List.finRange (lane.M+2)).take j).flatMap (fun i => nativeFaceWord hL kind
        (stageWordOnTuple lane hL fits u i)) := by
    rcases endpt with rfl | rfl
    · simp
    · rw [List.take_of_length_le (le_of_eq (laneNativeWord_length lane hL cut gap fits good kind)),
        List.take_of_length_le (by rw [List.length_finRange]),laneNativeWord]
  rw [word,lane_native_completed_stages_state lane hL cut gap fits good kind other j hj phys]
  cases kind <;> rfl

private theorem conditionedActive_jointMass_le (lane : Lane L) (hL : 5 ≤ L) (τ : ℕ)
    (w D : ℝ) (kind : PauliKind) (T : LaneTuple lane → LaneTuple lane)
    (S U : Finset (Bond L)) (pS : physical (edgeBits S)) (pU : physical (edgeBits U))
    (bound : lane.conditionedFirstMass (Real.exp (-w)) τ T S ≤ D * sectorLaw L (Real.exp (-w)) S) :
    lane.conditionedJointMass (Real.exp (-w)) τ T (sectorLaw L (Real.exp (-w))) S U ≤
      D * (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
        (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ ⟨edgeBits U,pU⟩) := by
  rw [Lane.conditioned_joint_mass_eq _ _ _ _ _ (by
    simpa only [eventMass,ite_true] using eventMass_sector_unrestricted (L := L) (Real.exp (-w))
      (Real.exp_pos _).le)]
  have joint := physical_productSector_eq_native_gibbs hL w S U pS pU
  have joint' : sectorLaw L (Real.exp (-w)) S * sectorLaw L (Real.exp (-w)) U =
      (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
        (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ ⟨edgeBits U,pU⟩) := by
    cases kind
    · rw [mul_comm]
      exact physical_productSector_eq_native_gibbs hL w U S pU pS
    · exact joint
  rw [← joint',← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound (sectorLaw_nonneg L (Real.exp_pos _).le U)

theorem nativeGlobalSlotMass_le_bookkeeping_density (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    (w D : ℝ) (kind : PauliKind) (i : Fin (lane.M+2)) (n : ℕ) (hn : n ≤ L^2)
    (S U : Finset (Bond L)) (pS : physical (edgeBits S)) (pU : physical (edgeBits U))
    (bound : let mask := fun X => faceWordMask ((stageFaceWord lane hL i τ (fits.room i) X).take n)
      lane.conditionedFirstMass (Real.exp (-w)) τ (lane.scanAt i mask) S ≤ D * sectorLaw L (Real.exp (-w)) S) :
    nativeGlobalSlotMass lane hL fits (Real.exp (-w)) kind (i.val*L^2+n)
      (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ ⟨edgeBits U,pU⟩) ≤
      D * (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
        (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ ⟨edgeBits U,pU⟩) := by
  rw [nativeGlobalSlotMass_eq_bookkeeping lane hL cut gap fits _ kind i n hn S U pS pU]
  exact conditionedActive_jointMass_le lane hL τ w D kind _ S U pS pU bound

theorem nativeGlobalSlotMass_le_endpoint_density (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    (w C : ℝ) (kind : PauliKind) (j : ℕ) (endpt : j = 0 ∨ j = lane.M+2)
    (S U : Finset (Bond L)) (pS : physical (edgeBits S)) (pU : physical (edgeBits U))
    (bound : lane.conditionedFirstMass (Real.exp (-w)) τ (lane.run j) S ≤ C * sectorLaw L (Real.exp (-w)) S) :
    nativeGlobalSlotMass lane hL fits (Real.exp (-w)) kind (j*L^2)
      (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ ⟨edgeBits U,pU⟩) ≤
      C * (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
        (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ ⟨edgeBits U,pU⟩) := by
  rw [nativeGlobalSlotMass_eq_endpoint lane hL cut gap fits _ kind j endpt S U pS pU]
  exact conditionedActive_jointMass_le lane hL τ w C kind _ S U pS pU bound

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayNativeSlotLaw

-- P1 SOURCE PaperA.RelayPairsFourPoint block
/-
module

public import PaperA.RelayLaneFourPointBound

/-! Appendix U's separated winding-pair estimate for any two tube axes,
conditional on the four-source inequality and two-point decay. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

theorem separated_winding_pair_bounds_from_four_point (hL : 5 ≤ L) {τ : ℕ} (room : 2 * τ < L)
    (small : 4 * (2 * τ + 1) ^ 4 < L) (i : Axis) (ρ : ℕ) (a b : Vertex L)
    (apart : ∀ u ∈ tube i ρ a, ∀ v ∈ tube i ρ b, τ + 1 + 2 ≤ supDistance u v)
    {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v))
    (fourPoint : FourPointCrossBound (L := L) (Real.exp (-w)))
    (tail : individualTail L (τ + 1) C c ≤ 1 / 32) :
    let x := Real.exp (-w)
    let wind : Bits (Fin 4) := Pi.single i 1
    let W := windingWeight x (tube i ρ a) wind
    let probability := eventMass (sectorLaw L x) (PairType (tube i ρ a) (tube i ρ b) wind)
    let z := pairMarkSum x (tube i ρ a) (tube i ρ b) wind
    1 / 512 * W ^ 2 ≤ probability ∧ probability ≤ z ∧ z ≤ 257 * W ^ 2 := by
  intro x wind W probability z
  have nonzero : wind i ≠ 0 := by simp [wind]
  have sep (u v : Vertex L) (hu : u ∈ tube i ρ a) (hv : v ∈ tube i ρ b) : 1 < supDistance u v :=
    (by omega : 1 < τ + 1 + 2).trans_le (apart u hu v hv)
  have disjoint := disjoint_of_positive_distance (by norm_num : 0 < 2)
    (fun u hu v hv => sep u v hu hv)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  have xr (_ : Bond L) : 0 ≤ x ∧ x < 1 := ⟨hx,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)⟩
  have upper := exp_individualTail_sq_le_257 L (τ + 1) hC tail
  have interval := separated_pairs_from_even_rectangle hL room small disjoint i nonzero hw hC hc decay
    (R := 257 / 256) (fun P mem =>
      ⟨evenDeletionRectangle_ge_one_of_separation hL _ xr (fun u hu v hv => sep u v hu hv) mem,
        (evenDeletionRectangle_le_tail_square hL mem (by omega) apart hx hx₁ hC hc decay fourPoint).trans upper⟩)
    (tail.trans (by norm_num))
  dsimp only at interval
  have same : windingWeight x (tube i ρ b) wind = W := windingWeight_axis_independent hL x i ρ b a wind
  rw [same,show windingWeight x (tube i ρ a) wind = W from rfl,← pow_two W] at interval
  have lo : (1 / 512 : ℝ) ≤ (1 - individualTail L (τ + 1) C c) / 256 := by
    linarith only [tail]
  have hi : (256 : ℝ) * (257 / 256) = 257 := by norm_num
  rw [hi] at interval
  exact ⟨(mul_le_mul_of_nonneg_right lo (sq_nonneg W)).trans interval.1,interval.2⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayPairsFourPoint

-- P1 SOURCE PaperA.RelayPaperColdEstimates block
/-
module

public import PaperA.RelayLatticePlusSharpness
public import PaperA.RelayTubeHomologicalRate
public import PaperA.RelayColdConsequences
public import PaperA.RelayNativeGlobalDensity

/-! The strict subcritical condition supplies a finite-set certificate and common constants
and actual finite-volume estimates for the relay. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.FreeLatticeBox
open PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

/-- K.2, with the homological rate identified with the axial mass, and
the common scale consumed by the separated pairs, tails and schedule. -/
theorem relay_tube_weight_at_homological_rate_of_strict_cold_coupling {w : ℝ} (hw : 0 < w)
    (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling) (i : Axis) {α : ℝ} (hα : 0 < α) :
    let x := Real.exp (-w)
    let τ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L) / (L : ℝ)) atTop (𝓝 τ) ∧
      0 < τ ∧
      ∃ (m : ℕ), 0 < m ∧ ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ k > (0 : ℝ),
        40 < c * A ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
          ColdScale L m w C c A ∧ ∀ a : Vertex L,
            k * Real.exp (-(τ + α) * L) ≤ windingWeight x (tube i (m + logRadius A L) a) (Pi.single i 1) :=
  relay_tube_weight_at_homological_rate hw (freeLimitSubcriticalDecay_of_paper_sharpness hw (latticeSharpnessInput_of_strict_cold_coupling hw cold)) i hα

/-- K.3 and K.4 use the same fixed decay and logarithmic radius for
every pair of separated tubes and every pair of deleted-edge tori. -/
theorem relay_pair_and_cavity_bounds_of_strict_cold_coupling (m : ℕ) {w : ℝ} (hw : 0 < w)
    (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling) :
    ∃ (C c A : ℝ), 0 < C ∧ 0 < c ∧ 0 < A ∧ 40 < c*A ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        let x := Real.exp (-w)
        let r := logRadius A L
        let ρ := m+r
        (∀ H₁ H₂ : Finset (Bond L),
          eventMass (nullPairLaw (graph L) H₁ H₂ (fun _ => currentCoupling w) h)
            (fun P => (Large (graph L) supDistance r P.1 ∨ Large (graph L) supDistance r P.2) ∨
              CommonLarge (graph L) supDistance r H₁ H₂ P) ≤ cavityTail L r C c) ∧
        cavityTail L r C c ≤ (32*C+256*C^2)/(L : ℝ)^30 ∧
        (∀ (i : Axis) (a b : Vertex L),
          (∀ u ∈ tube i ρ a, ∀ v ∈ tube i ρ b, 3 * boxEdgeBound r ≤ supDistance u v) →
          let wind : Bits (Fin 4) := Pi.single i 1
          let W := windingWeight x (tube i ρ a) wind
          let prob := eventMass (sectorLaw L x) (PairType (tube i ρ a) (tube i ρ b) wind)
          let z := pairMarkSum x (tube i ρ a) (tube i ρ b) wind
          1 / 512 * W^2 ≤ prob ∧ prob ≤ z ∧ z ≤ 257 * W^2) := by
  obtain ⟨C,c,A,hC,hc,hA,hAC,scale⟩ :=
    eventually_cold_scale_of_free_limit m hw (freeLimitSubcriticalDecay_of_paper_sharpness hw (latticeSharpnessInput_of_strict_cold_coupling hw cold))
  refine ⟨C,c,A,hC,hc,hA,hAC,?_⟩
  filter_upwards [scale] with L hScale
  intro inst x r ρ
  have cold : ColdScale L m w C c A := hScale
  refine ⟨fun H₁ H₂ => (cold.cavity_tails hw hC.le hc.le hAC.le H₁ H₂).1,
    (cold.cavity_tails hw hC.le hc.le hAC.le ∅ ∅).2,?_⟩
  intro i a b apart
  exact cold.separated_pairs hw hC.le hc.le i a b apart

/-- K.6, on the full product-law good event and with the manuscript's
relative loss including its terminal diameter test. -/
theorem relay_good_schedule_weight_of_strict_cold_coupling (m : ℕ) {w : ℝ} (hw : 0 < w)
    (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling) (f : Directions) :
    ∃ (C c A : ℝ), 0 < C ∧ 0 < c ∧ 0 < A ∧ 40 < c*A ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∃ scale : ColdScale L m w C c A, ∀ a : Vertex L,
        let lane := laneOfSizes f a scale.sizes
        let x := Real.exp (-w)
        let r := logRadius A L
        let ratio : ℝ := 257 / (1 / 512)
        let ε := individualTail L r C c + cavityTail L r C c * (2 * ratio + lane.M * L * ratio ^ 2)
        let K := 32*C+256*C^2
        (1 - ε) * eventMass (tupleLaw x) (lane.typeAt 0) ≤ eventMass (tupleLaw x)
          (fun t => lane.typeAt 0 t ∧ (∀ i, lane.goodAt (r - 1) i (lane.run i.val t)) ∧
            ¬Large (graph L) supDistance r (lane.run (lane.M + 2) t).1 ∧
            (∀ D, Whole (graph L) t.1 D → D.card ≤ lane.b) ∧
            (∀ D, Whole (graph L) (lane.run (lane.M + 2) t).1 D → D.card ≤ lane.b)) ∧
        ε ≤ (K + K * (2 * ratio + ratio ^ 2)) * ((lane.M : ℝ) + 2) / (L : ℝ) ^ 29 := by
  obtain ⟨C,c,A,hC,hc,hA,hAC,scale⟩ :=
    eventually_cold_scale_of_free_limit m hw (freeLimitSubcriticalDecay_of_paper_sharpness hw (latticeSharpnessInput_of_strict_cold_coupling hw cold))
  refine ⟨C,c,A,hC,hc,hA,hAC,?_⟩
  filter_upwards [scale] with L cold
  intro inst
  exact ⟨cold,fun a => cold.good_schedule hw hC.le hc.le hAC.le f a⟩

end
end PaperA.Relay.Tube

namespace PaperA.Relay.Scan
noncomputable section
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi PaperA.Relay.Tube

/-- K.8 with the manuscript's finite-set sharpness condition supplying
the only analytic input to the actual concatenated scan. -/
theorem relay_actual_global_slot_density_eventually_of_strict_cold_coupling {w α δ : ℝ}
    (hw : 0 < w) (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling)
    (hα : 0 < α) (hδ : 0 < δ) (f : Directions) : ActualNativeGlobalDensity hw α δ f :=
  relay_actual_global_slot_density_eventually_of_free_limit hw
    (freeLimitSubcriticalDecay_of_paper_sharpness hw (latticeSharpnessInput_of_strict_cold_coupling hw cold)) hα hδ f

end
end PaperA.Relay.Scan



-/
-- P1 END PaperA.RelayPaperColdEstimates

-- P1 SOURCE PaperA.RelayStageCancellation block
/-
module

public import PaperA.RelayLaneMass

/-! The inactive type factors in the stage and initial masses agree up to
the initial nucleation factor that has already been consumed. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

def Lane.nucleationMass (lane : Lane L) (x : ℝ) : ℝ :=
  eventMass (sectorLaw L x) lane.nucleationType

def Lane.relayMass (lane : Lane L) (x : ℝ) (m : ℕ) : ℝ :=
  eventMass (sectorLaw L x) (lane.relayType m)

def Lane.stageDenominator (lane : Lane L) (x : ℝ) (i : Fin (lane.M + 2)) : ℝ :=
  if i.val = 0 ∨ i.val = lane.M + 1 then lane.nucleationMass x
  else lane.nucleationMass x * lane.relayMass x i.val

def Lane.inactiveMass (lane : Lane L) (x : ℝ) (i : Fin (lane.M + 2)) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, eventMass (sectorLaw L x) (lane.partnerTypeAt i.val j)

theorem eventMass_sector_unrestricted (x : ℝ) (hx : 0 ≤ x) :
    eventMass (sectorLaw L x) (fun _ => True) = 1 := by
  unfold eventMass sectorLaw
  simp only [ite_true,nullSubgraphLaw_sum (graph L) (fun _ => x) (fun _ => hx) h]

theorem lane_inactive_partner_mass_eq (lane : Lane L) (hL : 5 ≤ L) (x : ℝ)
    {k : ℕ} (hk : k ≤ lane.M + 1) (j : Fin (lane.M + 2)) (hj : j.val ≠ 0) :
    eventMass (sectorLaw L x) (lane.partnerTypeAt k j) =
      eventMass (sectorLaw L x) (lane.partnerTypeAt 0 j) := by
  by_cases endSlot : j.val = lane.M + 1
  · have notBefore : ¬ lane.M + 1 < k := by omega
    have same : lane.partnerTypeAt k j = lane.partnerTypeAt 0 j := by
      funext P
      simp [Lane.partnerTypeAt,endSlot,notBefore]
    rw [same]
  · by_cases before : j.val < k
    · have current : lane.partnerTypeAt k j = lane.relayType (j.val - 1) := by
        funext P
        simp [Lane.partnerTypeAt,hj,endSlot,before]
      have initial : lane.partnerTypeAt 0 j = lane.relayType j.val := by
        funext P
        simp [Lane.partnerTypeAt,hj,endSlot]
      have translated := relay_partner_type_mass_eq lane hL (j.val - 1) x
      rw [show j.val - 1 + 1 = j.val by omega] at translated
      rw [current,initial]
      exact translated.symm
    · have same : lane.partnerTypeAt k j = lane.partnerTypeAt 0 j := by
        funext P
        simp [Lane.partnerTypeAt,hj,endSlot,before]
      rw [same]

set_option maxHeartbeats 1500000 in
/-- The product present before the first exchange is the inactive product
times exactly the denominator used for the current stage. -/
theorem lane_initial_mass_eq_stage_denominator (lane : Lane L) (hL : 5 ≤ L)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin (lane.M + 2)) :
    eventMass (tupleLaw x) (lane.typeAt 0) =
      lane.stageDenominator x i * lane.inactiveMass x i := by
  let first : Fin (lane.M + 2) := ⟨0,by omega⟩
  let p (j : Fin (lane.M + 2)) := eventMass (sectorLaw L x) (lane.partnerTypeAt 0 j)
  let q (j : Fin (lane.M + 2)) := eventMass (sectorLaw L x) (lane.partnerTypeAt i.val j)
  let s := Finset.univ.erase i
  have init : eventMass (tupleLaw x) (lane.typeAt 0) = ∏ j, p j :=
    lane_initial_type_mass lane x hx
  have split : (∏ j, p j) = p i * ∏ j ∈ s, p j :=
    (Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)).symm
  have firstZero : first.val = 0 := rfl
  have pFirst : p first = lane.nucleationMass x := by
    have pred : lane.partnerTypeAt 0 first = lane.nucleationType := by
      funext P
      simp [Lane.partnerTypeAt,firstZero]
    dsimp only [p]
    rw [pred,Lane.nucleationMass]
  rw [init,split]
  change p i * (∏ j ∈ s, p j) = lane.stageDenominator x i * (∏ j ∈ s, q j)
  by_cases start : i.val = 0
  · have equals : i = first := Fin.ext start
    have pi : p i = lane.nucleationMass x := equals ▸ pFirst
    have pq : ∀ j, p j = q j := by
      intro j
      simp only [p,q,start]
    rw [pi,show (∏ j ∈ s, p j) = ∏ j ∈ s, q j from Finset.prod_congr rfl fun j _ => pq j]
    simp only [Lane.stageDenominator,start,true_or,ite_true]
  · have firstNe : first ≠ i := fun h => start (h ▸ firstZero)
    have belongs : first ∈ s := Finset.mem_erase.mpr ⟨firstNe,Finset.mem_univ _⟩
    have qFirst : q first = 1 := by
      have pred : lane.partnerTypeAt i.val first = fun _ => True := by
        funext P
        simp [Lane.partnerTypeAt,firstZero,start]
      dsimp only [q]
      rw [pred,eventMass_sector_unrestricted x hx]
    have equalOthers (j : Fin (lane.M + 2)) (hj : j ∈ s.erase first) : p j = q j := by
      have ne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      exact (lane_inactive_partner_mass_eq lane hL x (by have := i.isLt; omega) j ne).symm
    have rest : (∏ j ∈ s, p j) = lane.nucleationMass x * (∏ j ∈ s, q j) := by
      calc
        _ = p first * ∏ j ∈ s.erase first, p j := (Finset.mul_prod_erase s p belongs).symm
        _ = lane.nucleationMass x * ∏ j ∈ s.erase first, q j := by
          rw [pFirst,Finset.prod_congr rfl equalOthers]
        _ = _ := by
          have factor := Finset.mul_prod_erase s q belongs
          rw [qFirst,one_mul] at factor
          exact congrArg (fun z : ℝ => lane.nucleationMass x * z) factor
    rw [rest]
    by_cases close : i.val = lane.M + 1
    · have pi : p i = 1 := by
        have pred : lane.partnerTypeAt 0 i = fun _ => True := by
          funext P
          simp [Lane.partnerTypeAt,close]
        dsimp only [p]
        rw [pred,eventMass_sector_unrestricted x hx]
      simp only [Lane.stageDenominator,close,or_true,ite_true,pi,one_mul]
    · have pi : p i = lane.relayMass x i.val := by
        have pred : lane.partnerTypeAt 0 i = lane.relayType i.val := by
          funext P
          simp [Lane.partnerTypeAt,start,close]
        dsimp only [p]
        rw [pred,Lane.relayMass]
      simp only [Lane.stageDenominator,start,close,or_self,ite_false,pi]
      ring

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayStageCancellation

-- P1 SOURCE PaperA.RelayTubeHomologicalRate block
/-
module

public import PaperA.RelayTubeRate
public import PaperA.IsingStaticNativeCollisionMass

/-! Identify the axial mass in the Appendix U tube estimate with the
finite-volume partition-ratio rate from Appendix T. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Topology
open Filter PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical
open PaperA.Ising.StaticWinding PaperA.Ising.Xi

theorem relay_tube_weight_at_homological_rate {w : ℝ} (hw : 0 < w)
    (freeDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (i : Axis) {α : ℝ} (hα : 0 < α) :
    let x := Real.exp (-w)
    let τ := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L) / (L : ℝ)) atTop (𝓝 τ) ∧
      0 < τ ∧
      ∃ (m : ℕ), 0 < m ∧ ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ k > (0 : ℝ),
        40 < c * A ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
          ColdScale L m w C c A ∧ ∀ a : Vertex L,
            k * Real.exp (-(τ + α) * L) ≤ windingWeight x (tube i (m + logRadius A L) a) (Pi.single i 1) := by
  intro x τ
  have hx : 0 < x := Real.exp_pos _
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  have same : τ = sInf (finiteBoxCosts (axisBoxConnection x 0)) :=
    axialMass_eq_inf_finite_box_cost (nativeFreeAxialData hx hx₁)
  have rate := native_winding_rate_of_free_decay hw freeDecay
  change Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L) / (L : ℝ)) atTop
      (𝓝 (sInf (finiteBoxCosts (axisBoxConnection x 0)))) ∧
    0 < sInf (finiteBoxCosts (axisBoxConnection x 0)) at rate
  rw [← same] at rate
  exact ⟨rate.1,rate.2,relay_tube_weight_eventually_of_free_limit hw freeDecay i hα⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayTubeHomologicalRate
