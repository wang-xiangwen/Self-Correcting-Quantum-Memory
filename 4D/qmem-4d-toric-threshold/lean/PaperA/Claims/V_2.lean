module

public import PaperA.GibbsRegionalProtection
public import PaperA.NativeQuasilocalPaper

/-!
# V.2 · Exponentially quasilocal Gibbs-preserving dynamics

Paper label: cor:A-cold-quasilocal.

Checked Lean declarations:
- `PaperA.GibbsRegional.quasilocal_gibbs_memory_of_static_and_drift`
- `PaperA.GibbsRegional.native_paper_quasilocal_memory`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKBoundaryBipartition block
/-
module

public import PaperA.FKBoundaryCollapse

/-! Exact FK marginals for two ways of identifying a divided boundary. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped Classical BigOperators
open PaperA.Ising

variable {V U E W : Type*}

private def wiredSpinEquiv (G : Graph V E) (w : W → V × V) (J : Graph U E)
    (f : V → U) (onto : Function.Surjective f)
    (src : ∀ e, J.src e = f (G.src e)) (dst : ∀ e, J.dst e = f (G.dst e))
    (wire : ∀ b, f (w b).1 = f (w b).2)
    (fiber : ∀ s : Bits V, (∀ b, s (w b).1 = s (w b).2) →
      ∀ v v', f v = f v' → s v = s v')
    [Fintype W] (η : Finset E) :
    spins (G.addWires w) (η.disjSum Finset.univ) ≃ spins J η := by
  let H := G.addWires w
  let g (u : U) := Classical.choose (onto u)
  have right (u : U) : f (g u) = u := Classical.choose_spec (onto u)
  have read (s : spins H (η.disjSum Finset.univ)) (v : V) :
      s.val (g (f v)) = s.val v :=
    fiber s.val (fun b => s.property (.inr b) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))) _ _ (right _)
  let forward (s : spins H (η.disjSum Finset.univ)) : spins J η :=
    ⟨s.val ∘ g,fun e he => by
      change s.val (g (J.src e)) = s.val (g (J.dst e))
      rw [src,dst,read,read]
      exact s.property (.inl e) (Finset.inl_mem_disjSum.mpr he)⟩
  let backward (s : spins J η) : spins H (η.disjSum Finset.univ) :=
    ⟨s.val ∘ f,by
      rintro (e | b) he
      · change s.val (f (G.src e)) = s.val (f (G.dst e))
        rw [← src,← dst]
        exact s.property e (Finset.inl_mem_disjSum.mp he)
      · exact congrArg s.val (wire b)⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro s
    apply Subtype.ext
    exact funext (read s)
  · intro s
    apply Subtype.ext
    exact funext (fun u => congrArg s.val (right u))

private theorem spinCount [Fintype V] (G : Graph V E) (η : Finset E) :
    Nat.card (spins G η) = 2 ^ clusters G η := by
  rw [Module.natCard_eq_pow_finrank (K := Bit), Nat.card_zmod, spin_dimension]

/-- A vertex projection that implements exactly the specified wires
preserves the marginal on the original bond labels. -/
theorem graphEvent_forceWires_eq_of_vertexMap [Fintype V] [Fintype U] [Fintype E] [Fintype W]
    (G : Graph V E) (w : W → V × V) (J : Graph U E)
    (f : V → U) (onto : Function.Surjective f)
    (src : ∀ e, J.src e = f (G.src e)) (dst : ∀ e, J.dst e = f (G.dst e))
    (wire : ∀ b, f (w b).1 = f (w b).2)
    (fiber : ∀ s : Bits V, (∀ b, s (w b).1 = s (w b).2) →
      ∀ v v', f v = f v' → s v = s v')
    (p : E → ℝ) (A : Finset E → Prop) :
    graphEvent (G.addWires w) (Sum.elim p (fun _ => 1)) (fun ω => A ω.toLeft) =
      graphEvent J p A := by
  apply graphEvent_forceWires_eq_of_weight
  intro η
  have count := Nat.card_congr (wiredSpinEquiv G w J f onto src dst wire fiber η)
  rw [spinCount,spinCount] at count
  have factor : (2 : ℝ)^clusters (G.addWires w) (η.disjSum Finset.univ) =
      (2 : ℝ)^clusters J η := by exact_mod_cast count
  unfold weight
  rw [factor,Fintype.prod_sum_type]
  simp [bondFactor]

abbrev SplitBoundaryVertex (B : V → Prop) := Bool ⊕ {v : V // ¬ B v}

def splitBoundaryVertex (B : V → Prop) (side : V → Bool) (v : V) : SplitBoundaryVertex B :=
  if h : B v then .inl (side v) else .inr ⟨v,h⟩

theorem splitBoundaryVertex_eq_side {B : V → Prop} (side : V → Bool) {v : V} (h : B v) :
    splitBoundaryVertex B side v = .inl (side v) := by simp [splitBoundaryVertex,h]

theorem splitBoundaryVertex_eq_free {B : V → Prop} (side : V → Bool) {v : V} (h : ¬ B v) :
    splitBoundaryVertex B side v = .inr ⟨v,h⟩ := by simp [splitBoundaryVertex,h]

def Graph.splitBoundary (G : Graph V E) (B : V → Prop) (side : V → Bool) :
    Graph (SplitBoundaryVertex B) E where
  src e := splitBoundaryVertex B side (G.src e)
  dst e := splitBoundaryVertex B side (G.dst e)

/-- Connection between the two collapsed boundary classes means that some
original open path joins vertices of opposite classes. -/
theorem reach_splitBoundary_iff (G : Graph V E) (B : V → Prop) (side : V → Bool) (η : Finset E) :
    Reach (G.splitBoundary B side) η (.inl false) (.inl true) ↔
      ∃ u v, B u ∧ side u = false ∧ B v ∧ side v = true ∧ Reach G η u v := by
  let J := G.splitBoundary B side
  let f := splitBoundaryVertex B side
  constructor
  · intro path
    by_contra absent
    let Lower (v : V) := ∃ u, B u ∧ side u = false ∧ Reach G η u v
    let mark : SplitBoundaryVertex B → Prop := Sum.elim (· = false) (fun v => Lower v.val)
    have read (v : V) : mark (f v) ↔ Lower v := by
      by_cases h : B v
      · change mark (splitBoundaryVertex B side v) ↔ _
        rw [splitBoundaryVertex_eq_side side h]
        change side v = false ↔ Lower v
        constructor
        · intro lower
          exact ⟨v,h,lower,.refl⟩
        · rintro ⟨u,bu,lo,reaches⟩
          cases hv : side v
          · rfl
          · exact (absent ⟨u,v,bu,lo,h,hv,reaches⟩).elim
      · change mark (splitBoundaryVertex B side v) ↔ _
        rw [splitBoundaryVertex_eq_free side h]
        exact Iff.rfl
    have bond (e : E) (he : e ∈ η) : mark (J.src e) ↔ mark (J.dst e) := by
      change mark (f (G.src e)) ↔ mark (f (G.dst e))
      rw [read,read]
      have h : Step G η (G.src e) (G.dst e) := ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩
      exact ⟨fun ⟨u,hu,low,r⟩ => ⟨u,hu,low,r.tail h⟩,
        fun ⟨u,hu,low,r⟩ => ⟨u,hu,low,r.tail (step_symm G η h)⟩⟩
    have follow : ∀ {a b}, Reach J η a b → mark a → mark b := by
      intro a b r h
      induction r with
      | refl => exact h
      | tail _ step ih =>
        rcases step with ⟨e,he,⟨hs,hd⟩ | ⟨hs,hd⟩⟩
        · exact hd ▸ (bond e he).mp (hs.symm ▸ ih)
        · exact hs ▸ (bond e he).mpr (hd.symm ▸ ih)
    have impossible := follow path (show mark (.inl false) from rfl)
    change true = false at impossible
    cases impossible
  · rintro ⟨u,v,hu,lo,hv,hi,path⟩
    have lift : Reach J η (f u) (f v) := by
      apply Relation.ReflTransGen.lift f _ u v path
      rintro a b ⟨e,he,ends⟩
      exact ⟨e,he,ends.imp
        (fun h => ⟨congrArg f h.1,congrArg f h.2⟩)
        (fun h => ⟨congrArg f h.1,congrArg f h.2⟩)⟩
    have ueq : f u = .inl false := (splitBoundaryVertex_eq_side side hu).trans (congrArg Sum.inl lo)
    have veq : f v = .inl true := (splitBoundaryVertex_eq_side side hv).trans (congrArg Sum.inl hi)
    rwa [ueq,veq] at lift

variable [Fintype V] [Fintype E]

/-- Wiring the two split classes together restores the ordinary fully
wired boundary, with the same probability for every original-bond event. -/
theorem graphEvent_splitBoundary_merge (G : Graph V E) (B : V → Prop) (side : V → Bool)
    (p : E → ℝ) (A : Finset E → Prop) :
    graphEvent ((G.splitBoundary B side).addWires (fun _ : Unit => (.inl false,.inl true)))
      (Sum.elim p (fun _ => 1)) (fun ω => A ω.toLeft) =
    graphEvent (G.collapseBoundary B) p A := by
  let f : SplitBoundaryVertex B → BoundaryVertex B := Sum.elim (fun _ => .inl ()) Sum.inr
  have onto : Function.Surjective f := by
    rintro (u | v)
    · exact ⟨.inl false,by cases u; rfl⟩
    · exact ⟨.inr v,rfl⟩
  have read (v : V) : boundaryVertex B v = f (splitBoundaryVertex B side v) := by
    by_cases h : B v
    · rw [boundaryVertex_eq_wired h,splitBoundaryVertex_eq_side side h]; rfl
    · rw [boundaryVertex_eq_free h,splitBoundaryVertex_eq_free side h]; rfl
  apply graphEvent_forceWires_eq_of_vertexMap _ _ _ f onto (fun e => read (G.src e))
    (fun e => read (G.dst e)) (fun _ => rfl) _ p A
  intro s eq v v' hv
  rcases v with v | v <;> rcases v' with v' | v'
  · cases v <;> cases v'
    · rfl
    · exact eq ()
    · exact (eq ()).symm
    · rfl
  · cases hv
  · cases hv
  · exact congrArg (fun x => s (.inr x)) (Sum.inr.inj hv)

/-- Wiring another set into the existing boundary hub. -/
def extendBoundaryStar (P Q : V → Prop) (v : {x : V // ¬ P x ∧ Q x}) :
    BoundaryVertex P × BoundaryVertex P :=
  (.inl (),.inr ⟨v.val,v.property.1⟩)

/-- The existing wires and the new star give precisely the union of the
two boundary sets. -/
theorem graphEvent_extendBoundaryStar_eq [Fintype W] (G : Graph V E) (P Q : V → Prop)
    (wires : W → BoundaryVertex P × BoundaryVertex P)
    (labels : W ≃ {x : V // ¬ P x ∧ Q x})
    (wire_eq : ∀ w, wires w = extendBoundaryStar P Q (labels w))
    (p : E → ℝ) (A : Finset E → Prop) :
    graphEvent ((G.collapseBoundary P).addWires wires)
      (Sum.elim p (fun _ => 1)) (fun ω => A ω.toLeft) =
    graphEvent (G.collapseBoundary (fun v => P v ∨ Q v)) p A := by
  let R (v : V) := P v ∨ Q v
  let f : BoundaryVertex P → BoundaryVertex R :=
    Sum.elim (fun _ => .inl ()) (fun v => boundaryVertex R v.val)
  have onto : Function.Surjective f := by
    rintro (u | v)
    · exact ⟨.inl (),by cases u; rfl⟩
    · exact ⟨.inr ⟨v.val,fun hp => v.property (Or.inl hp)⟩,boundaryVertex_eq_free v.property⟩
  have read (v : V) : boundaryVertex R v = f (boundaryVertex P v) := by
    by_cases h : P v
    · rw [boundaryVertex_eq_wired h,boundaryVertex_eq_wired (show R v from Or.inl h)]; rfl
    · rw [boundaryVertex_eq_free h]; rfl
  have projects (w : W) : f (wires w).1 = f (wires w).2 := by
    rw [wire_eq]
    change .inl () = boundaryVertex R (labels w).val
    exact (boundaryVertex_eq_wired (show R (labels w).val from Or.inr (labels w).property.2)).symm
  apply graphEvent_forceWires_eq_of_vertexMap _ _ _ f onto (fun e => read (G.src e))
    (fun e => read (G.dst e)) projects _ p A
  intro s enabled v v' eq
  have stable (v : BoundaryVertex P) (h : f v = .inl ()) : s v = s (.inl ()) := by
    rcases v with u | v
    · cases u; rfl
    · by_cases hq : Q v.val
      · let b : {x : V // ¬ P x ∧ Q x} := ⟨v.val,v.property,hq⟩
        have join := enabled (labels.symm b)
        rw [wire_eq, labels.apply_symm_apply] at join
        exact join.symm
      · change boundaryVertex R v.val = .inl () at h
        rw [boundaryVertex_eq_free (show ¬ R v.val from not_or.mpr ⟨v.property,hq⟩)] at h
        cases h
  by_cases h : f v = .inl ()
  · exact (stable v h).trans (stable v' (eq.symm.trans h)).symm
  · have h' : f v' ≠ .inl () := fun hh => h (eq.trans hh)
    rcases v with u | v
    · exact (h (by cases u; rfl)).elim
    rcases v' with u' | v'
    · exact (h' (by cases u'; rfl)).elim
    have first : ¬ R v.val := fun hv => h (boundaryVertex_eq_wired hv)
    have second : ¬ R v'.val := fun hv => h' (boundaryVertex_eq_wired hv)
    change boundaryVertex R v.val = boundaryVertex R v'.val at eq
    rw [boundaryVertex_eq_free first,boundaryVertex_eq_free second] at eq
    exact congrArg (fun x : {x // ¬ P x} => s (.inr x))
      (Subtype.ext (congrArg (fun x : {x // ¬ R x} => x.val) (Sum.inr.inj eq)))

end
end PaperA.FK
-/
-- P1 END PaperA.FKBoundaryBipartition

-- P1 SOURCE PaperA.FKClosedEdgesCost block
/-
module

public import PaperA.FKFiniteEnergyUpper

/-! The finite cost of imposing closed bonds inside a decreasing event. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped Classical BigOperators

variable {V E : Type*} [Fintype E]

/-- Decreasing FK events are positively associated. -/
theorem graphEvent_decreasing_inter_ge_mul [Fintype V] (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (A B : Finset E → Prop)
    (decA : ∀ a b, a ⊆ b → A b → A a) (decB : ∀ a b, a ⊆ b → B b → B a) :
    graphEvent G p A * graphEvent G p B ≤ graphEvent G p (fun ω => A ω ∧ B ω) := by
  have inv : ∀ a b, a ⊆ b → ¬ A a → ¬ A b := fun a b hab ha hb => ha (decA a b hab hb)
  have compare := graphEvent_inter_le_mul G hp (fun ω => ¬ A ω) B inv decB
  have split : graphEvent G p (fun ω => A ω ∧ B ω) +
      graphEvent G p (fun ω => ¬ A ω ∧ B ω) = graphEvent G p B := by
    unfold graphEvent
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha,hb]
  rw [graphEvent_compl G hp A] at compare
  linarith only [split,compare]

/-- All marked bonds are closed. -/
def closedOn (S : Finset E) (ω : Finset E) : Prop := ∀ e ∈ S, e ∉ ω

omit [Fintype E] in
theorem closedOn.antitone (S : Finset E) {a b : Finset E} (hab : a ⊆ b) :
    closedOn S b → closedOn S a :=
  fun h e he ha => h e he (hab ha)

theorem graphEvent_closedOn_ge [Fintype V] (G : Graph V E) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (S : Finset E) :
    (1-p)^S.card ≤ graphEvent G (fun _ => p) (closedOn S) := by
  have admiss : admissible (fun _ : E => p) := fun _ => hp
  induction S using Finset.induction_on with
  | empty =>
    have full : closedOn (∅ : Finset E) = (fun _ => True) :=
      funext (fun ω => propext (by simp [closedOn]))
    rw [full]
    simp only [Finset.card_empty,pow_zero,graphEvent,ite_true,graphLaw_sum G admiss,le_rfl]
  | @insert e S he ih =>
    have single : 1-p ≤ graphEvent G (fun _ => p) (fun ω => e ∉ ω) := by
      rw [graphEvent_compl G admiss (fun ω => e ∈ ω)]
      exact sub_le_sub_left (graphEvent_occupied_le_parameter G admiss e) _
    have compare := graphEvent_decreasing_inter_ge_mul G admiss (closedOn S)
      (fun ω => e ∉ ω) (fun _ _ h => closedOn.antitone S h) (fun _ _ h hb ha => hb (h ha))
    have same : (fun ω : Finset E => closedOn S ω ∧ e ∉ ω) = closedOn (insert e S) := by
      funext ω
      apply propext
      simp only [closedOn,Finset.mem_insert,or_imp,forall_and,forall_eq]
      exact and_comm
    rw [same] at compare
    rw [Finset.card_insert_of_notMem he,pow_succ]
    have close_nonneg : 0 ≤ 1-p := sub_nonneg.mpr hp.2
    exact (mul_le_mul ih single close_nonneg ((pow_nonneg close_nonneg _).trans ih)).trans compare

/-- Adding a closed-bond requirement to a decreasing event costs at most
one factor of 1-p for each marked bond. -/
theorem graphEvent_mul_closedOn_le [Fintype V] (G : Graph V E) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (S : Finset E) (A : Finset E → Prop) (dec : ∀ a b, a ⊆ b → A b → A a) :
    (1-p)^S.card * graphEvent G (fun _ => p) A ≤
      graphEvent G (fun _ => p) (fun ω => closedOn S ω ∧ A ω) := by
  have w : 0 ≤ graphEvent G (fun _ => p) A := by
    unfold graphEvent
    exact Finset.sum_nonneg (fun ω _ => by split; exacts [graphLaw_nonneg G (fun _ => hp) ω,le_rfl])
  exact (mul_le_mul_of_nonneg_right (graphEvent_closedOn_ge G hp S) w).trans
    (graphEvent_decreasing_inter_ge_mul G (fun _ => hp) (closedOn S) A
      (fun _ _ h => closedOn.antitone S h) dec)

end
end PaperA.FK
-/
-- P1 END PaperA.FKClosedEdgesCost

-- P1 SOURCE PaperA.FKSurfaceWiredCrossing block
/-
module

public import PaperA.FKSurfaceWiredTransfer
public import PaperA.RectangleJunctionCrossing

/-! A physical end-to-end crossing contains an inner subcrossing, and
the entire marked face-bond family has surface-order cardinality. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.FK.LocalArmDensity PaperA.NativeCellGap
open PaperA.FiniteBadEvents

/-- An end-to-end path contains an internal path across the shorter
centered rectangle with the same tangential footprint. -/
theorem surfaceRectangleCrossing_inner {T L r d : ℕ} (hd : d ≤ T) (hrd : r ≤ d)
    {ω : Finset (SurfaceBond T L d)} (crossing : surfaceRectangleCrossing T L d ω) :
    surfaceRectangleCrossing T L r ((surfaceNestedEmbedding T L hrd).restrict ω) := by
  let G := surfaceRectangleGraph T L d
  let height (v : SurfaceVertex T L d) := (v.val (Fin.last 3)).val
  have move (u v : SurfaceVertex T L d) (h : Step G ω u v) : height v ≤ height u + 1 := by
    obtain ⟨e,_,ends⟩ := h
    have unit : Step (boxGraph T) {e.val} u.val v.val := by
      refine ⟨e.val,Finset.mem_singleton_self _,?_⟩
      exact ends.imp
        (fun s => ⟨congrArg Subtype.val s.1,congrArg Subtype.val s.2⟩)
        (fun s => ⟨congrArg Subtype.val s.1,congrArg Subtype.val s.2⟩)
    exact (boxStep_unit u.val v.val unit (Fin.last 3)).1
  obtain ⟨a,b,ha,hb,path⟩ := crossing
  change height a = T-d at ha
  change height b = T+d at hb
  obtain ⟨_,_,walk⟩ := exists_siteWalkTo_of_reach path
  obtain ⟨x,y,n,A,_,hx,hy,range,subwalk⟩ := walk.interval_subcrossing height move
    (step_symm G ω) (T-r) (T+r) (by omega) (by omega) (by omega)
  have inside (v : SurfaceVertex T L d) (hv : v ∈ A) : surfaceInRectangle T L r v.val := by
    intro j
    by_cases normal : j = Fin.last 3
    · subst j
      have bounds := range v hv
      change nearPort r T (height v)
      unfold nearPort
      omega
    · simpa only [normal,ite_false] using v.property j
  let x' : SurfaceVertex T L r := ⟨x.val,inside x subwalk.start_mem⟩
  let into (v : SurfaceVertex T L d) : SurfaceVertex T L r :=
    if h : v ∈ A then ⟨v.val,inside v h⟩ else x'
  have read (v : SurfaceVertex T L d) (hv : v ∈ A) : (into v).val = v.val := by
    simp only [into,dite_eq_left hv]
  let i := surfaceNestedEmbedding T L hrd
  have local_step (u : SurfaceVertex T L d) (hu : u ∈ A)
      (v : SurfaceVertex T L d) (hv : v ∈ A) (h : Step G ω u v) :
      Step (surfaceRectangleGraph T L r) (i.restrict ω) (into u) (into v) := by
    obtain ⟨e,he,orientation⟩ := h
    have hsrc : surfaceInRectangle T L r ((boxGraph T).src e.val) := by
      change surfaceInRectangle T L r (G.src e).val
      rcases orientation with ⟨hs,_⟩ | ⟨hs,_⟩
      · rw [hs]
        exact inside u hu
      · rw [hs]
        exact inside v hv
    have hdst : surfaceInRectangle T L r ((boxGraph T).dst e.val) := by
      change surfaceInRectangle T L r (G.dst e).val
      rcases orientation with ⟨_,ht⟩ | ⟨_,ht⟩
      · rw [ht]
        exact inside v hv
      · rw [ht]
        exact inside u hu
    let f : SurfaceBond T L r := ⟨e.val,hsrc,hdst⟩
    refine ⟨f,(i.mem_restrict _ _).mpr he,?_⟩
    let val (w : SurfaceVertex T L d) := w.val
    exact orientation.imp
      (fun p => ⟨Subtype.ext ((congrArg val p.1).trans (read u hu).symm),
        Subtype.ext ((congrArg val p.2).trans (read v hv).symm)⟩)
      (fun p => ⟨Subtype.ext ((congrArg val p.1).trans (read v hv).symm),
        Subtype.ext ((congrArg val p.2).trans (read u hu).symm)⟩)
  refine ⟨into x,into y,?_,?_,subwalk.lift_reach into local_step⟩
  · change ((into x).val (Fin.last 3)).val = T-r
    rw [read x subwalk.start_mem]
    exact hx
  · change ((into y).val (Fin.last 3)).val = T+r
    rw [read y subwalk.end_mem]
    exact hy

/-- The probability of inner crossing failure in the wired rectangle
is bounded by its wired outer face-to-face disconnection probability. -/
theorem surfaceWired_innerFailure_le_outer {T L r d : ℕ} (hd : d ≤ T) (hrd : r ≤ d)
    {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    graphEvent (surfaceWiredGraph T L d) (Sum.elim (fun _ => p) (fun _ => 1))
      (fun ω => surfaceInnerFailure T L hrd ω.toLeft) ≤
    graphEvent (surfaceWiredGraph T L d) (Sum.elim (fun _ => p) (fun _ => 1))
      (fun ω => ¬ surfaceRectangleCrossing T L d ω.toLeft) := by
  apply graphEvent_mono_event
  · rintro (_ | _)
    · exact hp
    · exact ⟨zero_le_one,le_rfl⟩
  · intro ω fail outer
    exact fail (surfaceRectangleCrossing_inner hd hrd outer)

private theorem surfaceFaceVertex_card_le {T L d : ℕ} (hL : L ≤ T) :
    Fintype.card {v : SurfaceVertex T L d // surfaceNormalBoundary T L d v} ≤
      2*(2*L+1)^3 := by
  let S := {v : SurfaceVertex T L d // surfaceNormalBoundary T L d v}
  let C := Bool × (Fin 3 → Fin (2*L+1))
  have strip (v : S) (j : Fin 3) :
      T-L ≤ (v.val.val j.castSucc).val ∧ (v.val.val j.castSucc).val ≤ T+L := by
    have fits := v.val.property j.castSucc
    simp only [Fin.castSucc_ne_last,ite_false,CubeCoord,nearPort] at fits
    omega
  let encode (v : S) : C := (decide (surfaceNormalFace T d true v.val.val),
    fun j => ⟨(v.val.val j.castSucc).val-(T-L),by have := strip v j; omega⟩)
  have inj : Function.Injective encode := by
    intro u v eq
    apply Subtype.ext
    apply Subtype.ext
    funext j
    apply Fin.ext
    induction j using Fin.lastCases with
    | last =>
      have same : surfaceNormalFace T d true u.val.val ↔ surfaceNormalFace T d true v.val.val :=
        decide_eq_decide.mp (congrArg (fun c : C => c.1) eq)
      by_cases h : surfaceNormalFace T d true u.val.val
      · exact h.trans (same.mp h).symm
      · exact (u.property.resolve_right h).trans (v.property.resolve_right (mt same.mpr h)).symm
    | cast j =>
      have h := congrArg (fun c : C => (c.2 j).val) eq
      change (u.val.val j.castSucc).val-(T-L) = (v.val.val j.castSucc).val-(T-L) at h
      have a := (strip u j).1
      have b := (strip v j).1
      omega
  exact (Fintype.card_le_of_injective encode inj).trans_eq (by simp [C])

theorem surfaceBond_eq_of_axis_dst {T L d : ℕ} {a b : SurfaceBond T L d}
    (axis : a.val.val.1 = b.val.val.1) (dst : (surfaceRectangleGraph T L d).dst a =
      (surfaceRectangleGraph T L d).dst b) : a = b := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext axis ?_
  funext j
  apply Fin.ext
  have h := congrArg (fun v : SurfaceVertex T L d => (v.val j).val) dst
  change ((boxGraph T).dst a.val j).val = ((boxGraph T).dst b.val j).val at h
  rw [boxGraph_dst_val,boxGraph_dst_val,axis] at h
  exact Nat.add_right_cancel h

/-- The finite family of all marked face bonds has cubic order. -/
theorem surfaceFaceBonds_card_le {T L d : ℕ} (hL : L ≤ T) :
    (surfaceFaceBonds T L d).card ≤ 16*(2*L+1)^3 := by
  let G := surfaceRectangleGraph T L d
  let S := {e : SurfaceBond T L d // e ∈ surfaceFaceBonds T L d}
  let R := {v : SurfaceVertex T L d // surfaceNormalBoundary T L d v}
  let C := Axis × Bool × R
  have boundary (e : S) :
      surfaceNormalBoundary T L d (G.src e.val) ∨ surfaceNormalBoundary T L d (G.dst e.val) := by
    obtain ⟨upper,hs | ht⟩ := (Finset.mem_filter.mp e.property).2
    · exact Or.inl (by cases upper; exacts [Or.inl hs,Or.inr hs])
    · exact Or.inr (by cases upper; exacts [Or.inl ht,Or.inr ht])
  let encode (e : S) : C := (e.val.val.val.1,
    if h : surfaceNormalBoundary T L d (G.src e.val) then
      (true,⟨_,h⟩) else (false,⟨_,(boundary e).resolve_left h⟩))
  have inj : Function.Injective encode := by
    intro a b eq
    have axis := congrArg (fun c : C => c.1) eq
    have side := congrArg (fun c : C => c.2.1) eq
    have pos := congrArg (fun c : C => c.2.2.val) eq
    apply Subtype.ext
    by_cases ha : surfaceNormalBoundary T L d (G.src a.val) <;>
      by_cases hb : surfaceNormalBoundary T L d (G.src b.val)
    · have h : G.src a.val = G.src b.val := by simpa [encode,ha,hb] using pos
      exact Subtype.ext (Subtype.ext (Prod.ext axis (congrArg Subtype.val h)))
    · simp [encode,ha,hb] at side
    · simp [encode,ha,hb] at side
    · exact surfaceBond_eq_of_axis_dst axis (by simpa [encode,ha,hb] using pos)
  calc
    (surfaceFaceBonds T L d).card = Fintype.card S := (Fintype.card_coe _).symm
    _ ≤ Fintype.card C := Fintype.card_le_of_injective encode inj
    _ = 8*Fintype.card R := by simp [C]; omega
    _ ≤ 8*(2*(2*L+1)^3) := Nat.mul_le_mul_left 8 (surfaceFaceVertex_card_le hL)
    _ = 16*(2*L+1)^3 := by ring

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKSurfaceWiredCrossing

-- P1 SOURCE PaperA.GibbsRegionalBlocks block
/-
module

public import PaperA.RegionSafety
public import PaperA.GibbsRegionalDrift
public import PaperA.NativeCorrection

/-! Corrected logical columns and their commutators with physical
finite-region Pauli cores on the incoming good syndrome blocks. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section
open scoped BigOperators Classical ComplexOrder Matrix
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeChecks PaperA.NativeCheckAlgebra PaperA.NativeDavies
open PaperA.NativeCorrection PaperA.NativeSyndromeResolution PaperA.RegionUpdate
open PaperA.ThermalFrameBridge

variable {S C I P : Type*}
variable [Fintype S] [Fintype C] [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

def correctedColumn (F : FrameGeometry S C I P) (A : Matrix I I ℂ) : Matrix P P ℂ :=
  ∑ s, frameOperator F s * A * frameOperatorAdj F s

theorem correctedColumn_mul_frame (F : FrameGeometry S C I P) (A : Matrix I I ℂ) (s : S) :
    correctedColumn F A * frameOperator F s = frameOperator F s * A := by
  rw [correctedColumn, Matrix.sum_mul, Finset.sum_eq_single s]
  · rw [Matrix.mul_assoc, frameOperator_isometry, Matrix.mul_one]
  · intro t _ hts
    rw [Matrix.mul_assoc, frameOperatorAdj_mul_frameOperator, ite_eq_right hts, Matrix.mul_zero]
  · simp

theorem correctedColumn_mul_column (F : FrameGeometry S C I P) (A B : Matrix I I ℂ) :
    correctedColumn F A * correctedColumn F B = correctedColumn F (A * B) := by
  change correctedColumn F A * (∑ s, frameOperator F s * B * frameOperatorAdj F s) =
    ∑ s, frameOperator F s * (A * B) * frameOperatorAdj F s
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = (correctedColumn F A * frameOperator F s) * B * frameOperatorAdj F s := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [correctedColumn_mul_frame, Matrix.mul_assoc (frameOperator F s) A B]

theorem correctedColumn_adjoint (F : FrameGeometry S C I P) (A : Matrix I I ℂ) :
    (correctedColumn F A)ᴴ = correctedColumn F Aᴴ := by
  unfold correctedColumn
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, frameOperatorAdj_is_adjoint,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem correctedColumn_one (F : FrameGeometry S C I P) : correctedColumn F 1 = 1 := by
  simp only [correctedColumn, Matrix.mul_one, frameOperator_range, F.projectors_complete]

theorem correctedColumn_sub (F : FrameGeometry S C I P) (A B : Matrix I I ℂ) :
    correctedColumn F (A - B) = correctedColumn F A - correctedColumn F B := by
  simp only [correctedColumn, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem correctedColumn_isContraction (F : FrameGeometry S C I P) (A : Matrix I I ℂ)
    (hA : PaperA.TraceNorm.IsContraction A) :
    PaperA.TraceNorm.IsContraction (correctedColumn F A) := by
  unfold PaperA.TraceNorm.IsContraction at hA ⊢
  rw [correctedColumn_adjoint, correctedColumn_mul_column, ← correctedColumn_one F, ← correctedColumn_sub]
  unfold correctedColumn
  apply Matrix.posSemidef_sum
  intro s _
  rw [frameOperatorAdj_is_adjoint]
  exact hA.mul_mul_conjTranspose_same _

theorem commutator_correctedColumn_mul_frame (F : FrameGeometry S C I P) (A : Matrix I I ℂ)
    (B : Matrix P P ℂ) (s t : S) (c : ℂ)
    (hB : B * frameOperator F s = c • frameOperator F t) :
    commutator B (correctedColumn F A) * frameOperator F s = 0 := by
  have hl : B * correctedColumn F A * frameOperator F s = c • (frameOperator F t * A) := by
    rw [Matrix.mul_assoc, correctedColumn_mul_frame, ← Matrix.mul_assoc, hB, Matrix.smul_mul]
  have hr : correctedColumn F A * B * frameOperator F s = c • (frameOperator F t * A) := by
    rw [Matrix.mul_assoc, hB, Matrix.mul_smul, correctedColumn_mul_frame]
  rw [commutator, Matrix.sub_mul, hl, hr, sub_self]

theorem commutator_correctedColumn_mul_good (F : FrameGeometry S C I P) (A : Matrix I I ℂ)
    (B : Matrix P P ℂ) (G : Finset S) (mass : S → ℂ)
    (hB : ∀ s ∈ G, ∃ (t : S) (c : ℂ), B * frameOperator F s = c • frameOperator F t) :
    commutator B (correctedColumn F A) *
      (∑ s ∈ G, mass s • (frameOperator F s * frameOperatorAdj F s)) = 0 := by
  rw [Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨t, c, hc⟩ := hB s hs
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, commutator_correctedColumn_mul_frame F A B s t c hc,
    Matrix.zero_mul, smul_zero]

variable {L : ℕ} [NeZero L]

theorem native_stabilizer_mul_projector (hL : 5 ≤ L) (s : Syndrome (L := L))
    (B : NativeOperator L) (hB : B ∈ nativeStabilizerAlgebra hL) :
    ∃ c : ℂ, B * nativeSyndromeProjector hL s = c • nativeSyndromeProjector hL s := by
  change B ∈ Algebra.adjoin ℂ (Set.range (nativeStabilizerCheck hL)) at hB
  induction hB using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨e, rfl⟩ := hA
    exact ⟨_, check_mul_projector hL e s⟩
  | algebraMap c =>
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]⟩
  | add A B _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [Matrix.add_mul, hc, hd, add_smul]⟩
  | mul A B _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨d * c, by rw [Matrix.mul_assoc, hd, Matrix.mul_smul, hc, smul_smul]⟩

/-- Every physical Pauli core multiplied by a stabilizer-algebra
coefficient intertwines the corrected logical input on a good block. -/
theorem regionalCore_mul_frame (hL : 5 ≤ L) {r : ℕ} (E : RegionPauli L r)
    (ord : LinearOrder (Face (Fin L))) (R : R1BData (L := L)) (hR : R1BSingletonLaw hL ord R)
    (s : Syndrome (L := L)) (τ : ℕ) (hcut : 2 * (2 * τ + r) < L)
    (hs : good s.val.1 τ ∧ good s.val.2 τ)
    (B : NativeOperator L) (hB : B ∈ nativeStabilizerAlgebra hL)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome) :
    let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
    ∃ c : ℂ, (E.operator hL * B) * frameOperator F s = c • frameOperator F (E.successor s) := by
  let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
  have hPV : nativeSyndromeProjector hL zeroSyndrome * V = V := by
    rw [← hCode, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hp (s : Syndrome (L := L)) :
      nativeSyndromeProjector hL s * frameOperator F s = frameOperator F s := by
    change stabilizerProjector F.check F.bit s * frameOperator F s = frameOperator F s
    rw [← frameOperator_range, Matrix.mul_assoc, frameOperator_isometry, Matrix.mul_one]
  obtain ⟨a, ha⟩ := native_stabilizer_mul_projector hL s B hB
  have hb : B * frameOperator F s = a • frameOperator F s := by
    conv_lhs => rw [← hp s]
    rw [← Matrix.mul_assoc, ha, Matrix.smul_mul, hp s]
  obtain ⟨b, _, hE⟩ := region_intertwiner_of_singletonLaw hL E ord R hR s τ hcut hs V hPV
  refine ⟨a * b, ?_⟩
  rw [Matrix.mul_assoc, hb, Matrix.mul_smul]
  change a • (E.operator hL * (r1bNativeCorrection R hL s * V)) =
    (a * b) • (r1bNativeCorrection R hL (E.successor s) * V)
  rw [hE, smul_smul]

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalBlocks

-- P1 SOURCE PaperA.GibbsRegionalLocalFactor block
/-
module

public import PaperA.GibbsRegionalBlocks
public import Mathlib.Data.Matrix.Basis

/-! Left/right local maps preserve the logical factor on good input
blocks, while potentially creating off-diagonal syndrome coefficients. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section
open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies
open PaperA.NativeCorrection PaperA.NativeSyndromeResolution PaperA.RegionUpdate
open PaperA.ThermalFrameBridge

variable {S C I P : Type*}
variable [Fintype S] [Fintype C] [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

def syndromeFactor (F : FrameGeometry S C I P) (A : Matrix I I ℂ) :
    Matrix S S ℂ →ₗ[ℂ] Matrix P P ℂ where
  toFun B := ∑ p : S × S, B p.1 p.2 • (frameOperator F p.1 * A * frameOperatorAdj F p.2)
  map_add' B D := by
    simp [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c B := by
    simp [Matrix.smul_apply, smul_smul, Finset.smul_sum, smul_eq_mul]

theorem syndromeFactor_single (F : FrameGeometry S C I P) (A : Matrix I I ℂ)
    [DecidableEq S] (s t : S) (c : ℂ) :
    syndromeFactor F A (Matrix.single s t c) = c • (frameOperator F s * A * frameOperatorAdj F t) := by
  change (∑ p : S × S, Matrix.single s t c p.1 p.2 •
    (frameOperator F p.1 * A * frameOperatorAdj F p.2)) = _
  rw [Finset.sum_eq_single (s, t)]
  · simp
  · intro p _ hp
    have hne : p.1 ≠ s ∨ p.2 ≠ t := by
      by_contra! h
      exact hp (Prod.ext h.1 h.2)
    rcases hne with h | h <;> simp [Ne.symm h]
  · simp

private theorem regionalCore_pair_eq (F : FrameGeometry S C I P)
    (E Q : Matrix P P ℂ) {s t u : S} {c d : ℂ}
    (hE : E * frameOperator F s = c • frameOperator F t)
    (hQ : Q * frameOperator F s = d • frameOperator F u) (A : Matrix I I ℂ) :
    E * (frameOperator F s * A * frameOperatorAdj F s) * Qᴴ =
      (c * star d) • (frameOperator F t * A * frameOperatorAdj F u) := by
  have hr : frameOperatorAdj F s * Qᴴ = star d • frameOperatorAdj F u := by
    simpa only [frameOperatorAdj_is_adjoint, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul]
      using congrArg Matrix.conjTranspose hQ
  calc
    _ = (E * frameOperator F s) * A * (frameOperatorAdj F s * Qᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hE, hr, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

variable {L : ℕ} [NeZero L]

/-- Every finite left/right Pauli expansion on a good incoming set factors
through a single syndrome matrix independent of the logical matrix. -/
theorem regional_leftRight_factorization (hL : 5 ≤ L) {r : ℕ}
    (ord : LinearOrder (Face (Fin L))) (R : R1BData (L := L)) (hR : R1BSingletonLaw hL ord R)
    (τ : ℕ) (hcut : 2 * (2 * τ + r) < L)
    (G : Finset (Syndrome (L := L))) (hG : ∀ s ∈ G, good s.val.1 τ ∧ good s.val.2 τ)
    {ι : Type*} [Fintype ι] (E Q : ι → RegionPauli L r) (u : ι → ℂ) (π : ↥G → ℂ)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome) :
    let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
    ∃ B : Matrix (Syndrome (L := L)) (Syndrome (L := L)) ℂ, ∀ A : Matrix (Fin 64) (Fin 64) ℂ,
      (∑ i, u i • ((E i).operator hL *
        (∑ s : ↥G, π s • (frameOperator F s.val * A * frameOperatorAdj F s.val)) *
          ((Q i).operator hL)ᴴ)) = syndromeFactor F A B := by
  let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
  have hPV : nativeSyndromeProjector hL zeroSyndrome * V = V := by
    rw [← hCode, Matrix.mul_assoc, hV, Matrix.mul_one]
  have action (P : ι → RegionPauli L r) (i : ι) (s : ↥G) :
      ∃ c : ℂ, (P i).operator hL * frameOperator F s.val =
        c • frameOperator F ((P i).successor s.val) := by
    obtain ⟨c, _, hc⟩ := region_intertwiner_of_singletonLaw hL (P i) ord R hR s.val τ hcut
      (hG s.val s.property) V hPV
    exact ⟨c, hc⟩
  choose c hc using action E
  choose d hd using action Q
  let B : Matrix (Syndrome (L := L)) (Syndrome (L := L)) ℂ :=
    ∑ i, ∑ s : ↥G, Matrix.single ((E i).successor s.val) ((Q i).successor s.val)
      ((u i * π s) * (c i s * star (d i s)))
  refine ⟨B, ?_⟩
  intro A
  simp only [B, map_sum, syndromeFactor_single, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  rw [regionalCore_pair_eq F _ _ (hc i s) (hd i s), smul_smul, smul_smul, mul_assoc]

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalLocalFactor

-- P1 SOURCE PaperA.GibbsRegionalNative block
/-
module

public import PaperA.GibbsRegionalBlocks
public import PaperA.GibbsRegionalCores
public import PaperA.SyndromePreparation

/-! The finite-range generator's bad-block drift on the specified thermal
encoder, before amplification to the logical/reference diamond bound. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section
open scoped BigOperators Classical ComplexOrder Matrix Matrix.Norms.L2Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.TraceNorm
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.NativeCorrection
open PaperA.NativeSyndromeResolution PaperA.RegionUpdate PaperA.ThermalFrameBridge PaperA.SyndromePreparation
open PaperA.QuantumChannels

variable {L : ℕ} [NeZero L]

def goodSyndromes (τ : ℕ) : Finset (Syndrome (L := L)) :=
  Finset.univ.filter fun s => good s.val.1 τ ∧ good s.val.2 τ

def gibbsBlockPart (hL : 5 ≤ L) (q : GibbsWeights (Syndrome (L := L)))
    (G : Finset (Syndrome (L := L))) : NativeOperator L :=
  ∑ s ∈ G, (q.weight s : ℂ) • syndromeState hL s

theorem traceNorm_gibbsBlockPart (hL : 5 ≤ L) (q : GibbsWeights (Syndrome (L := L)))
    (G : Finset (Syndrome (L := L))) :
    traceNorm (gibbsBlockPart hL q G) = ∑ s ∈ G, q.weight s := by
  have hp : (gibbsBlockPart hL q G).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro s _
    exact (syndromeState_posSemidef hL s).smul (RCLike.ofReal_nonneg.mpr (q.weight_nonneg s))
  rw [traceNorm_posSemidef hp]
  simp only [gibbsBlockPart, Matrix.trace_sum, Matrix.trace_smul, syndromeState_trace,
    smul_eq_mul, mul_one, ← Complex.ofReal_sum, Complex.ofReal_re]

private theorem frameProjector (hL : 5 ≤ L) (R : R1BData (L := L))
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (s : Syndrome (L := L)) :
    let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
    frameOperator F s * frameOperatorAdj F s = nativeSyndromeProjector hL s :=
  frameOperator_range _ s

private theorem native_column_times_gibbs (hL : 5 ≤ L) (R : R1BData (L := L))
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (q : GibbsWeights (Syndrome (L := L))) (G : Finset (Syndrome (L := L)))
    (A : Matrix (Fin 64) (Fin 64) ℂ) :
    let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
    correctedColumn F A * (gibbsBlockPart hL q G + gibbsBlockPart hL q Gᶜ) =
      thermalEncode F q ((1 / 64 : ℂ) • A) := by
  let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
  have he : gibbsBlockPart hL q G + gibbsBlockPart hL q Gᶜ = gibbsBlockPart hL q Finset.univ :=
    Finset.sum_add_sum_compl G _
  change correctedColumn F A * (gibbsBlockPart hL q G + gibbsBlockPart hL q Gᶜ) = _
  rw [he, gibbsBlockPart, Matrix.mul_sum, thermalEncode]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.mul_smul, syndromeState, Matrix.mul_smul, ← frameProjector hL R V hV hCode s,
    ← Matrix.mul_assoc, correctedColumn_mul_frame, Matrix.mul_smul, Matrix.smul_mul]

private theorem commutator_mul_gibbsPart_of_frames (hL : 5 ≤ L) (R : R1BData (L := L))
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (q : GibbsWeights (Syndrome (L := L))) (G : Finset (Syndrome (L := L)))
    (A : Matrix (Fin 64) (Fin 64) ℂ) (B : NativeOperator L)
    (hframes : let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
      ∀ s ∈ G, ∃ (t : Syndrome (L := L)) (c : ℂ), B * frameOperator F s = c • frameOperator F t) :
    let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
    commutator B (correctedColumn F A) * gibbsBlockPart hL q G = 0 := by
  let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
  have he : gibbsBlockPart hL q G = ∑ s ∈ G,
      ((q.weight s : ℂ) * (1 / 64 : ℂ)) • (frameOperator F s * frameOperatorAdj F s) := by
    apply Finset.sum_congr rfl
    intro s _
    rw [syndromeState, ← frameProjector hL R V hV hCode, smul_smul]
  dsimp only
  rw [he]
  exact commutator_correctedColumn_mul_good F A B G _ hframes

theorem boxCoreSpan_mul_good_gibbsPart (hL : 5 ≤ L) {r : ℕ}
    (ord : LinearOrder (Face (Fin L))) (R : R1BData (L := L)) (hR : R1BSingletonLaw hL ord R)
    (τ : ℕ) (hcut : 2 * (2 * τ + r) < L) (U W : ShortBox L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (q : GibbsWeights (Syndrome (L := L))) (A : Matrix (Fin 64) (Fin 64) ℂ)
    (B : NativeOperator L) (hB : B ∈ boxCoreSpan hL r U W) :
    let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
    commutator B (correctedColumn F A) * gibbsBlockPart hL q (goodSyndromes τ) = 0 := by
  dsimp only
  induction hB using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨E, _, _, g, hg, rfl⟩ := hB
    apply commutator_mul_gibbsPart_of_frames hL R V hV hCode q _ A _
    dsimp only
    intro s hs
    exact ⟨E.successor s, regionalCore_mul_frame hL E ord R hR s τ hcut
      (Finset.mem_filter.mp hs).2 g hg V hV hCode⟩
  | zero => simp [commutator]
  | add X Y _ _ hX hY =>
    have he (A : NativeOperator L) : commutator (X + Y) A = commutator X A + commutator Y A := by
      simp only [commutator, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [he, Matrix.add_mul, hX, hY, add_zero]
  | smul c X _ hX =>
    have he (A : NativeOperator L) : commutator (c • X) A = c • commutator X A := by
      simp only [commutator, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [he, Matrix.smul_mul, hX, smul_zero]

/-- The native penalty and every stabilizer coefficient commute with the
corrected logical columns on the entire physical space. -/
theorem native_stabilizer_column_commutes (hL : 5 ≤ L) (R : R1BData (L := L))
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (wX wZ : Edge (Fin L) → ℝ) (Hstab : NativeOperator L)
    (hstab : Hstab ∈ nativeStabilizerAlgebra hL) (A : Matrix (Fin 64) (Fin 64) ℂ) :
    let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
    commutator (nativeHamiltonian hL wX wZ + Hstab) (correctedColumn F A) = 0 := by
  let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
  let H₀ := nativeHamiltonian hL wX wZ + Hstab
  have hscalar (s : Syndrome (L := L)) : ∃ c : ℂ, H₀ * frameOperator F s = c • frameOperator F s := by
    let P := nativeSyndromeProjector hL s
    obtain ⟨c, hc⟩ := native_stabilizer_mul_projector hL s Hstab hstab
    have hHP : H₀ * P = ((syndromeEnergy wX wZ s : ℂ) + c) • P := by
      unfold H₀ P
      rw [Matrix.add_mul, nativeHamiltonian_mul_projector, hc, add_smul]
    have hPV : P * frameOperator F s = frameOperator F s := by
      unfold P
      rw [← frameProjector hL R V hV hCode s, Matrix.mul_assoc, frameOperator_isometry, Matrix.mul_one]
    refine ⟨(syndromeEnergy wX wZ s : ℂ) + c, ?_⟩
    conv_lhs => rw [← hPV]
    rw [← Matrix.mul_assoc, hHP, Matrix.smul_mul, hPV]
  have hz := commutator_correctedColumn_mul_good F A H₀ Finset.univ (fun _ => (1 : ℂ))
    (fun s _ => ⟨s, hscalar s⟩)
  have hsum : (∑ s, frameOperator F s * frameOperatorAdj F s) = 1 := by
    simp only [frameOperator_range, F.projectors_complete]
  simpa only [one_smul, hsum, Matrix.mul_one] using hz

/-- Physical corrected-column drift for the actual finite-region generator:
each `S†S` uses the very same pair of boxes as `S`. The hypotheses use
the total stationary generator and the stabilizer part's global commutation. -/
theorem native_thermal_column_budget (hL : 5 ≤ L) {r : ℕ}
    (ord : LinearOrder (Face (Fin L))) (R : R1BData (L := L)) (hR : R1BSingletonLaw hL ord R)
    (τ : ℕ) (hcut : 2 * (2 * τ + r) < L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (wX wZ : Edge (Fin L) → ℝ) (A : Matrix (Fin 64) (Fin 64) ℂ) (hA : ‖A‖ ≤ 1)
    {ι : Type*} [Fintype ι] (Hstab : NativeOperator L) (hstab : Hstab ∈ nativeStabilizerAlgebra hL)
    (H S : ι → NativeOperator L)
    (U W : ι → ShortBox L) (hU : ∀ a i, (U a).width i ≤ r) (hW : ∀ a i, (W a).width i ≤ r)
    (hH : ∀ a, H a ∈ boxCoreSpan hL r (U a) (W a))
    (hS : ∀ a, S a ∈ boxCoreSpan hL r (U a) (W a))
    (hstationary : generatorAction (nativeHamiltonian hL wX wZ + Hstab) H S
      (gibbsBlockPart hL (syndromeGibbsLaw wX wZ) Finset.univ) = 0) :
    let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
    let q := syndromeGibbsLaw wX wZ
    traceNorm (generatorAction (nativeHamiltonian hL wX wZ + Hstab) H S
      (thermalEncode F q ((1 / 64 : ℂ) • A))) ≤
      (∑ a, (3 * ‖S a‖ ^ 2 + 2 * ‖H a‖)) * (∑ s ∈ (goodSyndromes τ)ᶜ, q.weight s) := by
  let F := nativeFrameGeometryOfCodeSpace R hL V hV hCode (nativeSyndromeProjectors_complete hL)
  let q := syndromeGibbsLaw wX wZ
  let G := goodSyndromes (L := L) τ
  let X := correctedColumn F A
  let H₀ := nativeHamiltonian hL wX wZ + Hstab
  let ρG := gibbsBlockPart hL q G
  let ρB := gibbsBlockPart hL q Gᶜ
  have hstat : generatorAction H₀ H S (ρG + ρB) = 0 := by
    have he : ρG + ρB = gibbsBlockPart hL q Finset.univ := Finset.sum_add_sum_compl G _
    rwa [he]
  have hprotect (a : ι) (D : NativeOperator L) (hD : D ∈ boxCoreSpan hL r (U a) (W a)) :
      commutator D X * ρG = 0 :=
    boxCoreSpan_mul_good_gibbsPart hL ord R hR τ hcut (U a) (W a) V hV hCode q A D hD
  have hn : ‖X‖ ≤ 1 :=
    isContraction_norm_le_one (correctedColumn_isContraction F A (norm_le_one_isContraction hA))
  have hH₀ : commutator H₀ X = 0 :=
    native_stabilizer_column_commutes hL R V hV hCode wX wZ Hstab hstab A
  have hh := generator_corrected_column_budget H₀ X ρG ρB H S hstat hH₀ hn
    (fun a => hprotect a _ (hH a)) (fun a => hprotect a _ (hS a))
    (fun a => hprotect a _ (boxCoreSpan_adjoint_mul_self hL (hU a) (hW a) (hS a)))
  rw [show X * (ρG + ρB) = thermalEncode F q ((1 / 64 : ℂ) • A) from
    native_column_times_gibbs hL R V hV hCode q G A, traceNorm_gibbsBlockPart] at hh
  exact hh

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalNative

-- P1 SOURCE PaperA.GibbsRegionalQuasilocalColumns block
/-
module

public import PaperA.GibbsRegionalLocalFactor
public import PaperA.GibbsRegionalNativeAmplified
public import PaperA.GibbsRegionalProtection
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! A genuinely local left/right expansion preserves the normalized
logical column on incoming good syndromes, including output coherence. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical ComplexOrder Matrix Matrix.Norms.L2Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.TraceNorm
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.RegionUpdate
open PaperA.NativeSyndromeResolution PaperA.ThermalFrameBridge PaperA.CompletePauliLift

section Factor
variable {S C I P : Type*}
variable [Fintype S] [Fintype C] [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

theorem syndromeFactor_left_logical (F : FrameGeometry S C I P)
    (X A : Matrix I I ℂ) (B : Matrix S S ℂ) :
    syndromeFactor F (X * A) B = correctedColumn F X * syndromeFactor F A B := by
  change (∑ p : S × S, B p.1 p.2 • (frameOperator F p.1 * (X * A) * frameOperatorAdj F p.2)) =
    correctedColumn F X * (∑ p : S × S, B p.1 p.2 • (frameOperator F p.1 * A * frameOperatorAdj F p.2))
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Matrix.mul_smul, ← Matrix.mul_assoc (correctedColumn F X), ← Matrix.mul_assoc (correctedColumn F X),
    correctedColumn_mul_frame, Matrix.mul_assoc (frameOperator F p.1)]
  simp only [Matrix.mul_assoc]

theorem traceNorm_corrected_mul_le (F : FrameGeometry S C I P)
    (X : Matrix I I ℂ) (hX : ‖X‖ ≤ 1) (Y : Matrix P P ℂ) :
    traceNorm (correctedColumn F X * Y) ≤ traceNorm Y := by
  have hx : ‖correctedColumn F X‖ ≤ 1 :=
    isContraction_norm_le_one (correctedColumn_isContraction F X (norm_le_one_isContraction hX))
  have hi : ‖(1 : Matrix P P ℂ)‖ ≤ 1 := by
    apply isContraction_norm_le_one
    unfold IsContraction
    simpa only [Matrix.conjTranspose_one,Matrix.one_mul,sub_self] using
      (Matrix.PosSemidef.zero : (0 : Matrix P P ℂ).PosSemidef)
  have h := traceNorm_mul_operator_le (correctedColumn F X) Y (1 : Matrix P P ℂ)
  rw [Matrix.mul_one] at h
  calc
    _ ≤ _ := h
    _ ≤ 1 * traceNorm Y * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_right hx (traceNorm_nonneg Y)) hi
      (norm_nonneg _) (mul_nonneg zero_le_one (traceNorm_nonneg Y))
    _ = _ := by ring

theorem syndromeFactor_traceNorm_scaled_le (F : FrameGeometry S C I P)
    (X : Matrix I I ℂ) (hX : ‖X‖ ≤ 1) (c : ℂ) (B : Matrix S S ℂ) :
    traceNorm (syndromeFactor F (c • X) B) ≤ traceNorm (syndromeFactor F (c • 1) B) := by
  have he : c • X = X * (c • 1) := by rw [Matrix.mul_smul,Matrix.mul_one]
  rw [he,syndromeFactor_left_logical]
  exact traceNorm_corrected_mul_le F X hX _
end Factor

variable {L : ℕ} [NeZero L]

def leftRightLinear {n : Type*} [Fintype n] (E Q : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (mulRightLinearMap n ℂ Qᴴ).comp (mulLeftLinearMap n ℂ E)

theorem leftRightLinear_apply {n : Type*} [Fintype n] (E Q Y : Matrix n n ℂ) :
    leftRightLinear E Q Y = E * Y * Qᴴ := rfl

def regionalEncoderPiece (F : NativeBitstringFrameGeometry L)
    (q : GibbsWeights (Syndrome (L := L))) (G : Finset (Syndrome (L := L))) :
    Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] NativeOperator L :=
  ∑ s ∈ G, (q.weight s : ℂ) • PaperA.PauliBlockChannel.sandwich (frameOperator F s)

theorem regionalEncoderPiece_apply (F : NativeBitstringFrameGeometry L)
    (q : GibbsWeights (Syndrome (L := L))) (G : Finset (Syndrome (L := L)))
    (X : Matrix (Fin 64) (Fin 64) ℂ) :
    regionalEncoderPiece F q G X =
      ∑ s ∈ G, (q.weight s : ℂ) • (frameOperator F s * X * frameOperatorAdj F s) := by
  simp only [regionalEncoderPiece,LinearMap.sum_apply,LinearMap.smul_apply,frameOperatorAdj_is_adjoint]
  rfl

theorem regional_leftRight_good_piece_traceNorm_le (hL : 5 ≤ L) {r : ℕ}
    (τ : ℕ) (hcut : 2 * (2 * τ + r) < L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (q : GibbsWeights (Syndrome (L := L))) {ι : Type*} [Fintype ι]
    (E Q : ι → RegionPauli L r) (u : ι → ℂ)
    (X : Matrix (Fin 64) (Fin 64) ℂ) (hX : ‖X‖ ≤ 1) (c : ℂ) :
    let F := canonicalRegionalFrame hL V hV hCode
    let G := regionalEncoderPiece F q (goodSyndromes τ)
    let K := ∑ i, u i • leftRightLinear ((E i).operator hL) ((Q i).operator hL)
    traceNorm (K (G (c • X))) ≤ traceNorm (K (G (c • 1))) := by
  let F := canonicalRegionalFrame hL V hV hCode
  let G := goodSyndromes (L := L) τ
  let K := ∑ i, u i • leftRightLinear ((E i).operator hL) ((Q i).operator hL)
  have hg (s : Syndrome (L := L)) (hs : s ∈ G) :
      good s.val.1 τ ∧ good s.val.2 τ := (Finset.mem_filter.mp hs).2
  obtain ⟨B,hB⟩ := regional_leftRight_factorization hL physicalFaceOrder
    (canonicalR1BFullData hL) (canonicalR1BFullData_singletonLaw hL)
    τ hcut G hg E Q u (fun s => (q.weight s.val : ℂ)) V hV hCode
  have split (Y : Matrix (Fin 64) (Fin 64) ℂ) :
      K (regionalEncoderPiece F q G Y) = syndromeFactor F Y B := by
    simpa only [K,F,canonicalRegionalFrame,LinearMap.sum_apply,LinearMap.smul_apply,leftRightLinear_apply,
      regionalEncoderPiece_apply, ← Finset.sum_attach G, ← Finset.univ_eq_attach] using hB Y
  change traceNorm (K (regionalEncoderPiece F q G (c • X))) ≤
    traceNorm (K (regionalEncoderPiece F q G (c • 1)))
  rw [split,split]
  exact syndromeFactor_traceNorm_scaled_le F X hX c B

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalQuasilocalColumns

-- P1 SOURCE PaperA.GibbsRegionalTail block
/-
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! The explicit finite-size envelopes in the Gibbs-preserving bounds.
The finite-torus bad mass estimate is a separate input. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

def regionalCutoff (L side : ℕ) : ℕ := (L - 2 * side - 3) / 4

def shell (k : ℕ) : ℝ := ((2 * (k : ℝ) + 1) ^ 4 - (2 * (k : ℝ) - 1) ^ 4)

def isingDecay (α : ℝ) (R : ℕ) : ℝ := -Real.log α / R

def regionalTailConstant (α lam : ℝ) (r : ℕ) : ℝ :=
  2560 * α⁻¹ * (6 / (Real.exp 1 * lam)) ^ 3 * Real.exp (lam * (2 * (r : ℝ) + 3) / 8)

theorem regionalCutoff_bounds (L side : ℕ) (hL : 2 * side + 4 ≤ L) :
    2 * (2 * regionalCutoff L side + side) < L ∧
    2 * (regionalCutoff L side + 1) < L ∧
    (L : ℝ) - 2 * (side : ℝ) - 3 ≤ 4 * ((regionalCutoff L side + 1 : ℕ) : ℝ) := by
  have hdiv := Nat.mod_add_div (L - 2 * side - 3) 4
  have hm := Nat.mod_lt (L - 2 * side - 3) (by decide : 0 < 4)
  have hk : L ≤ 2 * side + 3 + 4 * (regionalCutoff L side + 1) := by
    unfold regionalCutoff
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold regionalCutoff
    omega
  · unfold regionalCutoff
    omega
  have hr : (L : ℝ) ≤ 2 * (side : ℝ) + 3 + 4 * ((regionalCutoff L side + 1 : ℕ) : ℝ) := by
    exact_mod_cast hk
  linarith

theorem isingDecay_pos {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {R : ℕ} (hR : 0 < R) :
    0 < isingDecay α R := by
  have h : (0 : ℝ) < R := by exact_mod_cast hR
  exact div_pos (neg_pos.mpr (Real.log_neg hα hα1)) h

theorem certificate_power_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {R : ℕ} (hR : 0 < R) (k : ℕ) :
    α ^ (k / R) ≤ α⁻¹ * Real.exp (-(isingDecay α R) * k) := by
  have hQ : k ≤ (k / R + 1) * R := by
    have h := Nat.mod_add_div k R
    have hm := Nat.mod_lt k hR
    rw [add_mul, one_mul, mul_comm (k / R) R]
    omega
  have hQ' : (k : ℝ) ≤ (((k / R : ℕ) : ℝ) + 1) * (R : ℝ) := by exact_mod_cast hQ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hq : (k : ℝ) / R - 1 ≤ ((k / R : ℕ) : ℝ) := by
    have := (div_le_iff₀ hR').mpr hQ'
    linarith
  have hlog : Real.log α ≤ 0 := (Real.log_neg hα hα1).le
  have hA : α ^ (k / R) = Real.exp (((k / R : ℕ) : ℝ) * Real.log α) := by
    rw [Real.exp_nat_mul, Real.exp_log hα]
  have hI : α⁻¹ = Real.exp (-Real.log α) := by rw [Real.exp_neg, Real.exp_log hα]
  rw [hA, hI, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold isingDecay
  have h := mul_le_mul_of_nonpos_right hq hlog
  calc
    _ ≤ ((k : ℝ) / R - 1) * Real.log α := h
    _ = _ := by ring

private theorem cubic_exp_envelope {lam v : ℝ} (hlam : 0 < lam) (hv : 0 ≤ v) :
    v ^ 3 * Real.exp (-(lam * v / 2)) ≤ (6 / (Real.exp 1 * lam)) ^ 3 := by
  have hscale : lam * v / 6 ≤ Real.exp (lam * v / 6 - 1) := by
    linarith [Real.add_one_le_exp (lam * v / 6 - 1)]
  have hm := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 6 / lam by positivity)
  have hleft : 6 / lam * (lam * v / 6) = v := by
    field_simp
  rw [hleft] at hm
  have hpow := pow_le_pow_left₀ hv hm 3
  refine (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc ((6 / lam) ^ 3), ← Real.exp_add]
  have he : ((3 : ℕ) : ℝ) * (lam * v / 6 - 1) + -(lam * v / 2) = -3 := by norm_num; ring
  have hex : Real.exp (-3) = Real.exp (-1) ^ 3 := by simpa using Real.exp_nat_mul (-1) 3
  rw [he, hex, ← mul_pow, Real.exp_neg]
  congr 1
  field_simp

private theorem regional_mass_envelope_length {L k r R : ℕ} {α pB length : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (hk : 1 ≤ k)
    (hcut : length - 2 * (r : ℝ) - 3 ≤ 4 * (k : ℝ))
    (htail : pB ≤ 32 * (L : ℝ) ^ 4 * shell k * α ^ (k / R)) :
    let lam := isingDecay α R
    pB ≤ regionalTailConstant α lam r * (L : ℝ) ^ 4 * Real.exp (-(lam * length / 8)) := by
  let lam := isingDecay α R
  have hlam : 0 < lam := isingDecay_pos hα hα1 hR
  have hK : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hS : shell k ≤ 80 * (k : ℝ) ^ 3 := by
    unfold shell
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (show 0 ≤ (k : ℝ) ^ 2 by positivity),
      mul_nonneg (sub_nonneg.mpr hK) (show 0 ≤ (k : ℝ) by positivity)]
  have hprod :
      shell k * α ^ (k / R) ≤
        80 * (k : ℝ) ^ 3 * (α⁻¹ * Real.exp (-(lam * (k : ℝ)))) := by
    apply mul_le_mul hS _ (by positivity) (by positivity)
    simpa only [neg_mul] using certificate_power_le hα hα1 hR k
  have hleft : Real.exp (-(lam * (k : ℝ) / 2)) ≤
      Real.exp (lam * (2 * (r : ℝ) + 3) / 8) * Real.exp (-(lam * length / 8)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_nonneg hlam.le (sub_nonneg.mpr hcut)]
  have hcubic := cubic_exp_envelope hlam (show 0 ≤ (k : ℝ) by positivity)
  have hexp : Real.exp (-(lam * (k : ℝ))) =
      Real.exp (-(lam * (k : ℝ) / 2)) * Real.exp (-(lam * (k : ℝ) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    pB ≤ _ := htail
    _ = (32 * (L : ℝ) ^ 4) * (shell k * α ^ (k / R)) := by ring
    _ ≤ (32 * (L : ℝ) ^ 4) * (80 * (k : ℝ) ^ 3 * (α⁻¹ * Real.exp (-(lam * (k : ℝ))))) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (2560 * α⁻¹ * (L : ℝ) ^ 4) * ((k : ℝ) ^ 3 * Real.exp (-(lam * (k : ℝ) / 2)) *
        Real.exp (-(lam * (k : ℝ) / 2))) := by
      rw [hexp]
      ring
    _ ≤ (2560 * α⁻¹ * (L : ℝ) ^ 4) * ((6 / (Real.exp 1 * lam)) ^ 3 *
        (Real.exp (lam * (2 * (r : ℝ) + 3) / 8) * Real.exp (-(lam * length / 8)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hcubic hleft (Real.exp_pos _).le (by positivity)
    _ = _ := by unfold regionalTailConstant; ring

/-- The exact static envelope for the finite-range cutoff. -/
theorem regional_mass_envelope {L k r R : ℕ} {α pB : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) (hk : 1 ≤ k)
    (hcut : (L : ℝ) - 2 * (r : ℝ) - 3 ≤ 4 * (k : ℝ))
    (htail : pB ≤ 32 * (L : ℝ) ^ 4 * shell k * α ^ (k / R)) :
    let lam := isingDecay α R
    pB ≤ regionalTailConstant α lam r * (L : ℝ) ^ 4 * Real.exp (-(lam * L / 8)) :=
  regional_mass_envelope_length hα hα1 hR hk hcut htail

/-- With the cut at floor L/8, the remaining effective length is at least
L/2, in the same static-tail certificate as for finite-range dynamics. -/
theorem quasilocal_mass_envelope {L r R : ℕ} {α pB : ℝ}
    (hL : 4 * r + 8 ≤ L) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (htail : let k := regionalCutoff L (r + 2 * (L / 8)) + 1
      pB ≤ 32 * (L : ℝ) ^ 4 * shell k * α ^ (k / R)) :
    let lam := isingDecay α R
    pB ≤ regionalTailConstant α lam r * (L : ℝ) ^ 4 * Real.exp (-(lam * L / 16)) := by
  let ell := L / 8
  let k := regionalCutoff L (r + 2 * ell) + 1
  have h8 : 8 * ell ≤ L := by
    dsimp only [ell]
    have := Nat.mod_add_div L 8
    omega
  have hsize : 2 * (r + 2 * ell) + 4 ≤ L := by omega
  have hcut := (regionalCutoff_bounds L (r + 2 * ell) hsize).2.2
  have h8R : 8 * (ell : ℝ) ≤ L := by exact_mod_cast h8
  push_cast at hcut
  have hhalf : (L : ℝ) / 2 - 2 * (r : ℝ) - 3 ≤ 4 * (k : ℝ) := by
    push_cast [k]
    linarith
  have henv := regional_mass_envelope_length (L := L) hα hα1 hR (k := k)
    (by dsimp only [k]; omega) hhalf htail
  simpa only [show ∀ x : ℝ, -(x * ((L : ℝ) / 2) / 8) = -(x * L / 16) from fun x => by ring]
    using henv

theorem quasilocal_exponential_remainder {L : ℕ} {A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) :
    A * Real.exp (-a * ((L / 8 : ℕ) : ℝ)) ≤ A * Real.exp a * Real.exp (-(a * L / 8)) := by
  have hN : L ≤ 8 * (L / 8 + 1) := by
    have := Nat.mod_add_div L 8
    have := Nat.mod_lt L (by decide : 0 < 8)
    omega
  have hR : (L : ℝ) ≤ 8 * (((L / 8 : ℕ) : ℝ) + 1) := by exact_mod_cast hN
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg ha (sub_nonneg.mpr hR)]

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalTail

-- P1 SOURCE PaperA.IsingXiBoxOffsets block
/-
module

public import PaperA.IsingXiBoxEmbedding

/-! Embed a free box into a larger box with a separate nonnegative
coordinate offset in each direction. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox
noncomputable section
open scoped Classical
open PaperA.FK PaperA.Cubical

variable {r R : ℕ}

def offsetVertices (off : Axis → ℕ) (h : ∀ j, off j + 2*r ≤ 2*R) :
    BoxVertex r ↪ BoxVertex R where
  toFun v i := ⟨(v i).val + off i, by have := h i; have := (v i).isLt; omega⟩
  inj' := by
    intro u v huv
    funext j
    have he := congrArg (fun z : BoxVertex R => (z j).val) huv
    apply Fin.ext
    change (u j).val + off j = (v j).val + off j at he
    omega

@[simp] theorem offsetVertices_val (off : Axis → ℕ) (h : ∀ j, off j + 2*r ≤ 2*R)
    (u : BoxVertex r) (j : Axis) : (offsetVertices off h u j).val = (u j).val + off j := rfl

def offsetEdges (off : Axis → ℕ) (h : ∀ j, off j + 2*r ≤ 2*R) : BoxBond r ↪ BoxBond R where
  toFun e := ⟨(e.val.1, offsetVertices off h e.val.2), by
    change (e.val.2 e.val.1).val + off e.val.1 < 2*R
    have := e.property
    have := h e.val.1
    omega⟩
  inj' := by
    intro a b hab
    refine Subtype.ext (Prod.ext (congrArg (fun e : BoxBond R => e.val.1) hab) ?_)
    exact (offsetVertices off h).injective (congrArg (fun e : BoxBond R => e.val.2) hab)

def offsetEmbedding (off : Axis → ℕ) (h : ∀ j, off j + 2*r ≤ 2*R) :
    (boxGraph r).Embedding (boxGraph R) where
  vertex := offsetVertices off h
  edge := offsetEdges off h
  src_eq _ := rfl
  dst_eq e := by
    funext j
    apply Fin.ext
    simp only [offsetVertices_val, boxGraph_dst_val]
    change (e.val.2 j).val + off j + (if j = e.val.1 then 1 else 0) = _
    omega

theorem offsetVertices_range (off : Axis → ℕ) (h : ∀ j, off j + 2*r ≤ 2*R)
    (u : BoxVertex R) :
    u ∈ Set.range (offsetVertices off h) ↔
      ∀ j, off j ≤ (u j).val ∧ (u j).val ≤ off j + 2*r := by
  constructor
  · rintro ⟨v, rfl⟩ j
    have := (v j).isLt
    rw [offsetVertices_val]
    omega
  · intro hu
    refine ⟨fun j => ⟨(u j).val - off j, by have := hu j; omega⟩, ?_⟩
    funext j
    apply Fin.ext
    rw [offsetVertices_val]
    change (u j).val - off j + off j = (u j).val
    exact Nat.sub_add_cancel (hu j).1

theorem offsetEdges_range (off : Axis → ℕ) (h : ∀ j, off j + 2*r ≤ 2*R) (e : BoxBond R) :
    e ∈ Set.range (offsetEdges off h) ↔
      (boxGraph R).src e ∈ Set.range (offsetVertices off h) ∧
      (boxGraph R).dst e ∈ Set.range (offsetVertices off h) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨⟨_, (offsetEmbedding off h).src_eq f |>.symm⟩,
      ⟨_, (offsetEmbedding off h).dst_eq f |>.symm⟩⟩
  · rintro ⟨⟨v,hv⟩, hd⟩
    have ht := ((offsetVertices_range off h _).mp hd e.val.1).2
    change offsetVertices off h v = e.val.2 at hv
    rw [boxGraph_dst_val, ite_eq_left rfl, ← hv, offsetVertices_val] at ht
    refine ⟨⟨(e.val.1,v), by change (v e.val.1).val < 2*r; omega⟩, ?_⟩
    exact Subtype.ext (Prod.ext rfl hv)

theorem offsetEmbedding_covers_interior (off : Axis → ℕ) (h : ∀ j, off j + 2*r ≤ 2*R)
    (S : Finset (BoxVertex r))
    (interior : ∀ v ∈ S, ∀ j, 0 < (v j).val ∧ (v j).val < 2*r) (e : BoxBond R)
    (incident : (boxGraph R).src e ∈ S.map (offsetVertices off h) ∨
      (boxGraph R).dst e ∈ S.map (offsetVertices off h)) : e ∈ Set.range (offsetEdges off h) := by
  apply (offsetEdges_range off h e).mpr
  rcases incident with hs | hd
  · obtain ⟨v, hv, eq⟩ := Finset.mem_map.mp hs
    refine ⟨⟨v, eq⟩, (offsetVertices_range off h _).mpr ?_⟩
    intro j
    have hj := interior v hv j
    have he := congrArg (fun u : BoxVertex R => (u j).val) eq
    simp only [offsetVertices_val, boxGraph_src_val] at he
    rw [boxGraph_dst_val]
    split <;> omega
  · obtain ⟨v, hv, eq⟩ := Finset.mem_map.mp hd
    refine ⟨(offsetVertices_range off h _).mpr ?_, ⟨v, eq⟩⟩
    intro j
    have hj := interior v hv j
    have he := congrArg (fun u : BoxVertex R => (u j).val) eq
    simp only [offsetVertices_val, boxGraph_dst_val] at he
    rw [boxGraph_src_val]
    split at he <;> omega

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.IsingXiBoxOffsets

-- P1 SOURCE PaperA.NativeProtectionDecoder block
/-
module

public import PaperA.NativeAllDecoder

/-! The prescribed recovery on each physical Pauli block, with the
reference of the diamond-norm test left untouched. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical ComplexOrder Kronecker Matrix
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeCorrection PaperA.NativeDavies
open PaperA.NativeSyndromeResolution
open PaperA.PauliQuotient PaperA.PauliBlockChannel PaperA.PauliDiamondNorm PaperA.ExactPauliLift
open PaperA.DiamondNorm PaperA.DiamondBounds PaperA.TraceNorm PaperA.QuantumChannels

variable {S C I J : Type*} [Fintype S] [Fintype C] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- The linear map with the prescribed thermal recovery Kraus operators. -/
def thermalDecoderMap (F : FrameGeometry S C I J) :
    Matrix J J ℂ →ₗ[ℂ] Matrix I I ℂ :=
  ∑ s, sandwich (frameOperatorAdj F s)

theorem thermalDecoderMap_apply (F : FrameGeometry S C I J) (X : Matrix J J ℂ) :
    thermalDecoderMap F X = thermalDecode F X := by
  simp only [thermalDecoderMap, LinearMap.sum_apply, thermalDecode, sandwich,
    LinearMap.coe_mk, AddHom.coe_mk, frameOperatorAdj_is_adjoint,
    Matrix.conjTranspose_conjTranspose]

theorem thermalDecoderMap_isChannel (F : FrameGeometry S C I J) :
    IsChannel (thermalDecoderMap F) := by
  constructor
  · intro X
    rw [thermalDecoderMap_apply]
    have hComplete : ∑ s, frameOperator F s * frameOperatorAdj F s = 1 :=
      decoder_kraus_complete F
    simp only [thermalDecode, Matrix.trace_sum]
    calc
      _ = ∑ s, Matrix.trace ((frameOperator F s * frameOperatorAdj F s) * X) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = _ := by
        rw [← Matrix.trace_sum, ← Matrix.sum_mul, hComplete, Matrix.one_mul]
  · intro d Y hY
    rw [thermalDecoderMap, amplify_sum_apply]
    apply Matrix.posSemidef_sum
    intro s _
    rw [amplify_sandwich]
    change (((frameOperatorAdj F s) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Y *
      ((frameOperatorAdj F s) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ).PosSemidef
    exact hY.mul_mul_conjTranspose_same _

theorem thermalDecoderMap_comp_frameBlock (F : FrameGeometry S C I J) (s : S) :
    (thermalDecoderMap F).comp (sandwich (frameOperator F s)) = LinearMap.id := by
  apply LinearMap.ext
  intro X
  simpa only [LinearMap.comp_apply, thermalDecoderMap_apply, LinearMap.id_apply,
    frameOperatorAdj_is_adjoint, sandwich, LinearMap.coe_mk, AddHom.coe_mk] using
    thermalDecode_frame_block F s X

theorem thermalDecoderMap_comp_supported (F : FrameGeometry S C I J) (s : S)
    (U : Matrix J I ℂ) (hU : stabilizerProjector F.check F.bit s * U = U) :
    (thermalDecoderMap F).comp (sandwich U) = sandwich (frameOperatorAdj F s * U) := by
  have hcross (t : S) (ht : t ≠ s) : frameOperatorAdj F t * U = 0 := by
    conv_lhs => rw [← hU, ← frameOperator_range F s, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [frameOperatorAdj_mul_frameOperator, ite_eq_right ht, Matrix.zero_mul, Matrix.zero_mul]
  apply LinearMap.ext
  intro X
  simp only [thermalDecoderMap, LinearMap.comp_apply, LinearMap.sum_apply]
  simp_rw [← LinearMap.comp_apply, sandwich_comp]
  rw [Finset.sum_eq_single s]
  · intro t _ ht
    rw [hcross t ht]
    simp [sandwich]
  · simp

theorem thermalDecoder_compressed_isometry (F : FrameGeometry S C I J) (s : S)
    (U : Matrix J I ℂ) (hU : stabilizerProjector F.check F.bit s * U = U)
    (hIso : Uᴴ * U = 1) : (frameOperatorAdj F s * U)ᴴ * (frameOperatorAdj F s * U) = 1 := by
  rw [Matrix.conjTranspose_mul, frameOperatorAdj_is_adjoint, Matrix.conjTranspose_conjTranspose]
  calc
    _ = Uᴴ * ((frameOperator F s * frameOperatorAdj F s) * U) := by
      rw [frameOperatorAdj_is_adjoint]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [frameOperator_range, hU, hIso]

variable {L : ℕ} [NeZero L]

/-- The physical six-qubit frame with the original correction. -/
def nativeDecodingFrame (hL : 5 ≤ L) (R : R1BData (L := L))
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    NativeBitstringFrameGeometry L :=
  nativeFrameGeometryOfCodeSpace R hL V hV (code_isometry_mul_adjoint hL V hV hCode)
    (nativeSyndromeProjectors_complete hL)

theorem blockEmbedding_supported (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (x : PauliClass L) :
    nativeSyndromeProjector hL (syndrome hL x) * blockEmbedding hL V x = blockEmbedding hL V x := by
  let U := blockEmbedding hL V x
  let P := nativeSyndromeProjector hL (syndrome hL x)
  let A := (1 : Matrix (Fin 64) (Fin 64) ℂ)
  let B := (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have h := (amplify_blockChannel_supported hL V hCode x (A ⊗ₖ B)).1
  change (P ⊗ₖ B) * amplify (Fin 1) (blockChannel hL V x) (A ⊗ₖ B) =
    amplify (Fin 1) (blockChannel hL V x) (A ⊗ₖ B) at h
  rw [amplify_kronecker, ← Matrix.mul_kronecker_mul, show B * B = B by simp [B]] at h
  have hp : P * (U * Uᴴ) = U * Uᴴ := by
    ext i j
    have e := congrArg (fun M => M (i, (0 : Fin 1)) (j, 0)) h
    change (P * (U * A * Uᴴ)) i j * B 0 0 = (U * A * Uᴴ) i j * B 0 0 at e
    simpa [A, B] using e
  calc
    P * U = (P * (U * Uᴴ)) * U := by
      simp only [Matrix.mul_assoc, blockEmbedding_isometry hL V hV x, Matrix.mul_one, U]
    _ = U := by
      rw [hp, Matrix.mul_assoc, show Uᴴ * U = 1 from blockEmbedding_isometry hL V hV x, Matrix.mul_one]

theorem nativeDecode_comp_correctionBlock (hL : 5 ≤ L) (R : R1BData (L := L))
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (s : Syndrome (L := L)) :
    (thermalDecoderMap (nativeDecodingFrame hL R V hV hCode)).comp
      (blockChannel hL V (correctionOrigin hL R s)) = LinearMap.id := by
  rw [correction_blockChannel hL R V hCode]
  exact thermalDecoderMap_comp_frameBlock (nativeDecodingFrame hL R V hV hCode) s

theorem nativeDecode_comp_block_isometry (hL : 5 ≤ L) (R : R1BData (L := L))
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (x : PauliClass L) :
    ∃ U : Matrix (Fin 64) (Fin 64) ℂ, Uᴴ * U = 1 ∧
      (thermalDecoderMap (nativeDecodingFrame hL R V hV hCode)).comp (blockChannel hL V x) =
        sandwich U := by
  let F := nativeDecodingFrame hL R V hV hCode
  let B := blockEmbedding hL V x
  let s := syndrome hL x
  have hSupport : stabilizerProjector F.check F.bit s * B = B :=
    blockEmbedding_supported hL V hV hCode x
  exact ⟨frameOperatorAdj F s * B,
    thermalDecoder_compressed_isometry F s B hSupport (blockEmbedding_isometry hL V hV x),
    thermalDecoderMap_comp_supported F s B hSupport⟩

theorem protectionDiamond_nonneg {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (F : Matrix P P ℂ →ₗ[ℂ] Matrix Q Q ℂ) : 0 ≤ diamondNorm F := by
  simpa only [map_zero, traceNorm_zero] using test_le_diamondNorm F 1 0 (by simp)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionDecoder

-- P1 SOURCE PaperA.NativeQuasilocalPaper block
/-
module

public import PaperA.NativeCheckActions
public import PaperA.NativeDavies
public import PaperA.RegionSafety
public import Mathlib.Data.Finsupp.Indicator
public import PaperA.GibbsRegionalQuasilocalColumns
public import PaperA.NativeOrderedPaper

section NativeLocalPauliMatrixUnits

/-! Local matrix units extended by identity on their physical complement
are finite sums of Pauli products supported inside the same face set. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.NativePauli PaperA.NativePauliProducts
open PaperA.NativeCheckActions PaperA.NativeDavies

variable {L : ℕ} [NeZero L]

abbrev LocalFaceConfig (U : Finset (PhysicalFace (L := L))) := U → Bool

def restrictFaceConfig (U : Finset (PhysicalFace (L := L))) (b : PhysicalConfig (L := L)) :
    LocalFaceConfig U := fun p => b p.val

def extendFaceConfig (U : Finset (PhysicalFace (L := L))) (b : LocalFaceConfig U) :
    PhysicalConfig (L := L) := fun p => if h : p ∈ U then b ⟨p,h⟩ else false

def localMatrixExtension (U : Finset (PhysicalFace (L := L)))
    (M : Matrix (LocalFaceConfig U) (LocalFaceConfig U) ℂ) : NativeOperator L :=
  fun out inp => if ∀ p ∉ U, out p = inp p then
    M (restrictFaceConfig U out) (restrictFaceConfig U inp) else 0

def localFlipSupport (U : Finset (PhysicalFace (L := L))) (a b : LocalFaceConfig U) :
    Finset (PhysicalFace (L := L)) :=
  U.filter fun p => extendFaceConfig U a p ≠ extendFaceConfig U b p

theorem localFlipSupport_subset (U : Finset (PhysicalFace (L := L))) (a b : LocalFaceConfig U) :
    localFlipSupport U a b ⊆ U := Finset.filter_subset _ _

private theorem character_product (B : Finset (PhysicalFace (L := L))) (inp : PhysicalConfig (L := L)) :
    coefficientSign (∑ p ∈ B, bitCoefficient (inp p)) = ∏ p ∈ B, pauliSign (inp p) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    rw [Finset.sum_insert hp, coefficientSign_add, coefficientSign_bit, Finset.prod_insert hp, ih]

private theorem pauli_word_entry (A B : Finset (PhysicalFace (L := L)))
    (out inp : PhysicalConfig (L := L)) :
    (xProduct A * zProduct B) out inp =
      if toggleFaces A out = inp then ∏ p ∈ B, pauliSign (inp p) else 0 := by
  have h := xProduct_mulVec_apply A (zProduct B *ᵥ Pi.single inp (1 : ℂ)) out
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply,
    zProduct_mulVec_apply, character_product] at h
  by_cases same : toggleFaces A out = inp
  · simpa [same] using h
  · simpa [same, Pi.single_apply, Ne.symm same] using h

private theorem xor_test (a b c : Bool) :
    Bool.xor c (decide (a ≠ b)) = b ↔ c = a := by
  cases a <;> cases b <;> cases c <;> decide

private theorem toggle_matches_matrix_unit (U : Finset (PhysicalFace (L := L)))
    (a b : LocalFaceConfig U) (out inp : PhysicalConfig (L := L))
    (input : restrictFaceConfig U inp = b) :
    toggleFaces (localFlipSupport U a b) out = inp ↔
      restrictFaceConfig U out = a ∧ (∀ p ∉ U, out p = inp p) := by
  have atEntry (p : PhysicalFace (L := L)) (hp : p ∈ U) :
      toggleFaces (localFlipSupport U a b) out p = inp p ↔ out p = a ⟨p,hp⟩ := by
    have hh := congrFun input ⟨p,hp⟩
    change inp p = b ⟨p,hp⟩ at hh
    rw [hh]
    have hm : p ∈ localFlipSupport U a b ↔ a ⟨p,hp⟩ ≠ b ⟨p,hp⟩ := by
      change p ∈ U.filter (fun q => extendFaceConfig U a q ≠ extendFaceConfig U b q) ↔ _
      rw [Finset.mem_filter]
      simp only [hp,true_and,extendFaceConfig,dite_true]
    simpa only [toggleFaces,hm] using xor_test (a ⟨p,hp⟩) (b ⟨p,hp⟩) (out p)
  have outside (p : PhysicalFace (L := L)) (hp : p ∉ U) :
      toggleFaces (localFlipSupport U a b) out p = out p := by
    simp [toggleFaces,localFlipSupport,hp]
  constructor
  · intro equality
    refine ⟨?_, fun p hp => (outside p hp).symm.trans (congrFun equality p)⟩
    funext p
    exact (atEntry p.val p.property).mp (congrFun equality p.val)
  · rintro ⟨hout,houtside⟩
    funext p
    by_cases hp : p ∈ U
    · exact (atEntry p hp).mpr (congrFun hout ⟨p,hp⟩)
    · exact (outside p hp).trans (houtside p hp)

private theorem signs_mul_add_one (a b : Bool) :
    pauliSign a * pauliSign b + 1 = if a = b then (2 : ℂ) else 0 := by
  cases a <;> cases b <;> simp [pauliSign] <;> norm_num

private theorem character_sum (U : Finset (PhysicalFace (L := L))) (b : LocalFaceConfig U)
    (inp : PhysicalConfig (L := L)) :
    (∑ B ∈ U.powerset, (∏ p ∈ B, pauliSign (extendFaceConfig U b p)) *
      ∏ p ∈ B, pauliSign (inp p)) =
        if restrictFaceConfig U inp = b then (2 : ℂ)^U.card else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Finset.prod_add_one U]
  by_cases input : restrictFaceConfig U inp = b
  · rw [ite_eq_left input]
    calc
      _ = ∏ _p ∈ U, (2 : ℂ) := by
        apply Finset.prod_congr rfl
        intro p hp
        have h := congrFun input ⟨p,hp⟩
        change inp p = b ⟨p,hp⟩ at h
        simp [signs_mul_add_one, extendFaceConfig, hp, h]
      _ = _ := by simp
  · have witness : ∃ p : U, inp p.val ≠ b p := by
      by_contra! h
      exact input (funext h)
    obtain ⟨p,hp⟩ := witness
    have term : pauliSign (extendFaceConfig U b p.val) * pauliSign (inp p.val) + 1 = 0 := by
      simp [signs_mul_add_one,extendFaceConfig,p.property,Ne.symm hp]
    exact (Finset.prod_eq_zero p.property term).trans (ite_eq_right input).symm

theorem local_matrix_unit_apply (U : Finset (PhysicalFace (L := L)))
    (a b : LocalFaceConfig U) (out inp : PhysicalConfig (L := L)) :
    localMatrixExtension U (Matrix.single a b 1) out inp =
      if restrictFaceConfig U out = a ∧ restrictFaceConfig U inp = b ∧
          (∀ p ∉ U, out p = inp p) then 1 else 0 := by
  let outside := ∀ p ∉ U, out p = inp p
  by_cases ho : outside
  · unfold localMatrixExtension
    rw [ite_eq_left (show ∀ p ∉ U, out p = inp p from ho), Matrix.single_apply]
    by_cases hab : restrictFaceConfig U out = a ∧ restrictFaceConfig U inp = b
    · rw [ite_eq_left ⟨hab.1.symm,hab.2.symm⟩, ite_eq_left ⟨hab.1,hab.2,ho⟩]
    · rw [ite_eq_right (fun h => hab ⟨h.1.symm,h.2.symm⟩),
        ite_eq_right (fun h => hab ⟨h.1,h.2.1⟩)]
  · unfold localMatrixExtension
    rw [ite_eq_right (show ¬ ∀ p ∉ U, out p = inp p from ho)]
    exact (ite_eq_right (fun h => ho h.2.2)).symm

set_option maxHeartbeats 1300000 in
/-- Fourier expansion of the diagonal input test, followed by the unique
supported flip from the input configuration to the output configuration. -/
theorem local_matrix_unit_eq_pauli_sum (U : Finset (PhysicalFace (L := L)))
    (a b : LocalFaceConfig U) :
    localMatrixExtension U (Matrix.single a b 1) =
      ((2 : ℂ)^U.card)⁻¹ • ∑ B ∈ U.powerset,
        (∏ p ∈ B, pauliSign (extendFaceConfig U b p)) •
          (xProduct (localFlipSupport U a b) * zProduct B) := by
  ext out inp
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pauli_word_entry]
  rw [local_matrix_unit_apply]
  let toggle := toggleFaces (localFlipSupport U a b) out = inp
  have hzero : (2 : ℂ)^U.card ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases input : restrictFaceConfig U inp = b <;> by_cases ht : toggle
  · have h := (toggle_matches_matrix_unit U a b out inp input).mp ht
    rw [ite_eq_left ⟨h.1,input,h.2⟩]
    simp only [show toggleFaces (localFlipSupport U a b) out = inp from ht, ite_true,
      character_sum, ite_eq_left input, inv_mul_cancel₀ hzero]
  · rw [ite_eq_right (fun h => ht ((toggle_matches_matrix_unit U a b out inp input).mpr ⟨h.1,h.2.2⟩))]
    simp only [show toggleFaces (localFlipSupport U a b) out ≠ inp from ht, ite_false,
      mul_zero, Finset.sum_const_zero]
  · rw [ite_eq_right (fun h => input h.2.1)]
    simp only [show toggleFaces (localFlipSupport U a b) out = inp from ht, ite_true,
      character_sum, ite_eq_right input, mul_zero]
  · rw [ite_eq_right (fun h => input h.2.1)]
    simp only [show toggleFaces (localFlipSupport U a b) out ≠ inp from ht, ite_false,
      mul_zero, Finset.sum_const_zero]
end
end PaperA.GibbsRegional

end
end NativeLocalPauliMatrixUnits

section NativeLocalRegionPauli

/-! A genuinely local face set has a primal box and a shifted-dual box.
Every Pauli word supported there has the native regional representative. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid PaperA.NativePauli PaperA.NativePauliProducts
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.RegionUpdate

variable {L : ℕ} [NeZero L]

structure NativeLocalRegion (hL : 5 ≤ L) (r : ℕ) where
  faces : Finset (PhysicalFace (L := L))
  primalBox : ShortBox L
  dualBox : ShortBox L
  primalInside : ∀ f ∈ faces, localized primalBox f.val.shape
  dualInside : ∀ f ∈ faces, localized dualBox ((dualToPhysicalFace hL).symm f).val.shape
  primalWidth : ∀ i, primalBox.width i ≤ r
  dualWidth : ∀ i, dualBox.width i ≤ r

abbrev regionalRawFace : PhysicalFace (L := L) ↪ Face (Fin L) :=
  ⟨Subtype.val, Subtype.val_injective⟩

def regionalFaceSetChain (A : Finset (PhysicalFace (L := L))) : FC L :=
  Finsupp.indicator (A.map regionalRawFace) (fun _ _ => 1)

theorem regional_face_chain_support (A : Finset (PhysicalFace (L := L))) :
    (regionalFaceSetChain A).support = A.map regionalRawFace := by
  ext f
  rw [Finsupp.mem_support_iff]
  by_cases h : f ∈ A.map regionalRawFace
  · rw [regionalFaceSetChain, Finsupp.indicator_of_mem h]
    simp [h]
  · rw [regionalFaceSetChain, Finsupp.indicator_of_notMem h]
    simp [h]

theorem regional_face_chain_legal (A : Finset (PhysicalFace (L := L))) :
    ∀ f ∈ (regionalFaceSetChain A).support, legalFace f := by
  intro f hf
  rw [regional_face_chain_support] at hf
  obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hf
  exact p.property

theorem regional_face_chain_inside (A : Finset (PhysicalFace (L := L))) (B : ShortBox L)
    (inside : ∀ f ∈ A, localized B f.val.shape) : regionalFaceSetChain A ∈ faceSpace B := by
  intro f hf
  rw [regional_face_chain_support] at hf
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hf
  exact inside p hp

def NativeLocalRegion.pauli {hL : 5 ≤ L} {r : ℕ} (U : NativeLocalRegion hL r)
    (X Z : Finset (PhysicalFace (L := L))) (hx : X ⊆ U.faces) (hz : Z ⊆ U.faces) :
    RegionPauli L r where
  primal := regionalFaceSetChain Z
  dual := regionalFaceSetChain (X.map (dualToPhysicalFace hL).symm.toEmbedding)
  primalLegal := regional_face_chain_legal Z
  dualLegal := regional_face_chain_legal _
  primalBox := U.primalBox
  dualBox := U.dualBox
  primalInside := regional_face_chain_inside _ _ (fun f hf => U.primalInside f (hz hf))
  dualInside := regional_face_chain_inside _ _ (by
    intro f hf
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hf
    exact U.dualInside p (hx hp))
  primalWidth := U.primalWidth
  dualWidth := U.dualWidth

private theorem product_on_raw_faces {M : Type*} [Monoid M]
    (W : PhysicalFace (L := L) → M) (hW : ∀ x y, Commute (W x) (W y))
    (A : Finset (PhysicalFace (L := L))) :
    (((A.map regionalRawFace).toList).map (fun p => if h : legalFace p then W ⟨p,h⟩ else 1)).prod =
      (A.toList.map W).prod := by
  let T (f : Face (Fin L)) := if h : legalFace f then W ⟨f,h⟩ else 1
  have hc (p q : Face (Fin L)) : Commute (T p) (T q) := by
    by_cases hp : legalFace p <;> by_cases hq : legalFace q <;> simp [T,hp,hq,hW]
  change ((A.map regionalRawFace).toList.map T).prod = (A.toList.map W).prod
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    rw [Finset.map_insert, finsetListProduct_insert T _ _ (by simpa using hp)
      (fun a _ b _ => hc a b), finsetListProduct_insert W p A hp (fun a _ b _ => hW a b), ih]
    simp [T, p.property, regionalRawFace]

private theorem physical_dual_face_support (hL : 5 ≤ L) (X : Finset (PhysicalFace (L := L))) :
    (physicalDualCorrection hL (regionalFaceSetChain
        (X.map (dualToPhysicalFace hL).symm.toEmbedding))).support = X.map regionalRawFace := by
  have eq (p : PhysicalFace (L := L)) :
      dualFace hL ((dualToPhysicalFace hL).symm p).val = p.val :=
    congrArg Subtype.val ((dualToPhysicalFace hL).apply_symm_apply p)
  unfold physicalDualCorrection
  rw [show (recode (dualFace hL) (regionalFaceSetChain
        (X.map (dualToPhysicalFace hL).symm.toEmbedding))).support =
      (regionalFaceSetChain (X.map (dualToPhysicalFace hL).symm.toEmbedding)).support.image
        (dualFace hL) from Finsupp.mapDomain_support_of_injective (dualFace_injective hL) _,
    regional_face_chain_support]
  ext f
  constructor
  · intro hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hg
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_map.mpr ⟨p,hp,(eq p).symm⟩
  · intro hf
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hf
    exact Finset.mem_image.mpr ⟨(dualToPhysicalFace hL).symm p |>.val,
      Finset.mem_map.mpr ⟨_, Finset.mem_map_of_mem _ hp,rfl⟩,eq p⟩

theorem NativeLocalRegion.pauli_operator {hL : 5 ≤ L} {r : ℕ} (U : NativeLocalRegion hL r)
    (X Z : Finset (PhysicalFace (L := L))) (hx : X ⊆ U.faces) (hz : Z ⊆ U.faces) :
    (U.pauli X Z hx hz).operator hL = xProduct X * zProduct Z := by
  change pauliXChain (physicalDualCorrection hL (regionalFaceSetChain
      (X.map (dualToPhysicalFace hL).symm.toEmbedding))) * pauliZChain (regionalFaceSetChain Z) = _
  unfold pauliXChain pauliZChain
  rw [physical_dual_face_support, regional_face_chain_support,
    product_on_raw_faces pauliX pauliX_commute, product_on_raw_faces pauliZ pauliZ_commute]
  rfl

end
end PaperA.GibbsRegional

end
end NativeLocalRegionPauli

section NativeLocalMapExpansion

/-! A local linear map acts on the face-set tensor factor and leaves all
complementary matrix entries untouched. Its Pauli expansion is derived
from that tensor support, including off-diagonal exterior entries. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.NativePauli PaperA.NativePauliProducts
open PaperA.NativeDavies PaperA.RegionUpdate

variable {L : ℕ} [NeZero L]

def patchFaceConfig (U : Finset (PhysicalFace (L := L))) (a : LocalFaceConfig U)
    (out : PhysicalConfig (L := L)) : PhysicalConfig (L := L) :=
  fun p => if h : p ∈ U then a ⟨p,h⟩ else out p

def localMatrixBlock (U : Finset (PhysicalFace (L := L))) (Y : NativeOperator L)
    (out inp : PhysicalConfig (L := L)) : Matrix (LocalFaceConfig U) (LocalFaceConfig U) ℂ :=
  fun a b => Y (patchFaceConfig U a out) (patchFaceConfig U b inp)

/-- Apply the same local map to every matrix block with fixed exterior
row and column. This is the identity extension on the exterior factor. -/
def localMapExtension (U : Finset (PhysicalFace (L := L)))
    (K : Matrix (LocalFaceConfig U) (LocalFaceConfig U) ℂ →ₗ[ℂ]
      Matrix (LocalFaceConfig U) (LocalFaceConfig U) ℂ) :
    NativeOperator L →ₗ[ℂ] NativeOperator L where
  toFun Y out inp := K (localMatrixBlock U Y out inp) (restrictFaceConfig U out) (restrictFaceConfig U inp)
  map_add' X Y := by
    ext out inp
    change K (localMatrixBlock U X out inp + localMatrixBlock U Y out inp) _ _ = _
    rw [map_add]
    rfl
  map_smul' c Y := by
    ext out inp
    change K (c • localMatrixBlock U Y out inp) _ _ = _
    rw [map_smul]
    rfl

private theorem eq_patchFaceConfig_iff (U : Finset (PhysicalFace (L := L)))
    (a : LocalFaceConfig U) (x out : PhysicalConfig (L := L)) :
    x = patchFaceConfig U a out ↔ restrictFaceConfig U x = a ∧ ∀ p ∉ U, x p = out p := by
  constructor
  · rintro rfl
    refine ⟨?_,?_⟩
    · funext p
      simp only [restrictFaceConfig,patchFaceConfig,dite_eq_left p.property]
    · intro p hp
      simp only [patchFaceConfig,dite_eq_right hp]
  · rintro ⟨h,ho⟩
    funext p
    by_cases hp : p ∈ U
    · simpa only [patchFaceConfig,dite_eq_left hp,restrictFaceConfig] using congrFun h ⟨p,hp⟩
    · simpa only [patchFaceConfig,dite_eq_right hp] using ho p hp

private theorem local_unit_conjTranspose (U : Finset (PhysicalFace (L := L))) (a b : LocalFaceConfig U) :
    (localMatrixExtension U (Matrix.single a b 1))ᴴ = localMatrixExtension U (Matrix.single b a 1) := by
  ext out inp
  rw [Matrix.conjTranspose_apply, local_matrix_unit_apply, local_matrix_unit_apply]
  have tests :
      (restrictFaceConfig U inp = a ∧ restrictFaceConfig U out = b ∧ (∀ p ∉ U, inp p = out p)) ↔
      (restrictFaceConfig U out = b ∧ restrictFaceConfig U inp = a ∧ (∀ p ∉ U, out p = inp p)) :=
    ⟨fun h => ⟨h.2.1,h.1,fun p hp => (h.2.2 p hp).symm⟩,
      fun h => ⟨h.2.1,h.1,fun p hp => (h.2.2 p hp).symm⟩⟩
  by_cases h : restrictFaceConfig U inp = a ∧ restrictFaceConfig U out = b ∧ ∀ p ∉ U, inp p = out p
  · rw [ite_eq_left h, ite_eq_left (tests.mp h), star_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (tests.mpr h')), star_zero]

private theorem local_unit_mul_apply (U : Finset (PhysicalFace (L := L))) (a b : LocalFaceConfig U)
    (Y : NativeOperator L) (out inp : PhysicalConfig (L := L)) :
    (localMatrixExtension U (Matrix.single a b 1) * Y) out inp =
      if restrictFaceConfig U out = a then Y (patchFaceConfig U b out) inp else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (patchFaceConfig U b out)]
  · rw [local_matrix_unit_apply]
    have h := (eq_patchFaceConfig_iff U b (patchFaceConfig U b out) out).mp rfl
    by_cases ho : restrictFaceConfig U out = a
    · rw [ite_eq_left ⟨ho,h.1,fun p hp => (h.2 p hp).symm⟩, ite_eq_left ho, one_mul]
    · rw [ite_eq_right (fun t => ho t.1), ite_eq_right ho, zero_mul]
  · intro k _ hne
    rw [local_matrix_unit_apply, ite_eq_right (fun t => hne
      ((eq_patchFaceConfig_iff U b k out).mpr ⟨t.2.1,fun p hp => (t.2.2 p hp).symm⟩)), zero_mul]
  · simp

private theorem mul_local_unit_apply (U : Finset (PhysicalFace (L := L))) (a b : LocalFaceConfig U)
    (Y : NativeOperator L) (out inp : PhysicalConfig (L := L)) :
    (Y * localMatrixExtension U (Matrix.single a b 1)) out inp =
      if restrictFaceConfig U inp = b then Y out (patchFaceConfig U a inp) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (patchFaceConfig U a inp)]
  · rw [local_matrix_unit_apply]
    have h := (eq_patchFaceConfig_iff U a (patchFaceConfig U a inp) inp).mp rfl
    by_cases hi : restrictFaceConfig U inp = b
    · rw [ite_eq_left ⟨h.1,hi,h.2⟩, ite_eq_left hi, mul_one]
    · rw [ite_eq_right (fun t => hi t.2.1), ite_eq_right hi, mul_zero]
  · intro k _ hne
    rw [local_matrix_unit_apply, ite_eq_right (fun t => hne
      ((eq_patchFaceConfig_iff U a k inp).mpr ⟨t.1,t.2.2⟩)), mul_zero]
  · simp

private theorem local_unit_leftRight_apply (U : Finset (PhysicalFace (L := L)))
    (a b c d : LocalFaceConfig U) (Y : NativeOperator L) (out inp : PhysicalConfig (L := L)) :
    leftRightLinear (localMatrixExtension U (Matrix.single a c 1))
      (localMatrixExtension U (Matrix.single b d 1)) Y out inp =
      if restrictFaceConfig U out = a ∧ restrictFaceConfig U inp = b
      then localMatrixBlock U Y out inp c d else 0 := by
  rw [leftRightLinear_apply, local_unit_conjTranspose, mul_local_unit_apply]
  by_cases h : restrictFaceConfig U inp = b
  · rw [ite_eq_left h, local_unit_mul_apply]
    simp only [h, and_true, localMatrixBlock]
  · rw [ite_eq_right h, ite_eq_right (fun t => h t.2)]

private theorem matrix_expand_units {I : Type*} [Fintype I] [DecidableEq I] (Y : Matrix I I ℂ) :
    Y = ∑ a : I, ∑ b : I, Y a b • Matrix.single a b 1 := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single u]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

private theorem local_map_expand_units (U : Finset (PhysicalFace (L := L)))
    (K : Matrix (LocalFaceConfig U) (LocalFaceConfig U) ℂ →ₗ[ℂ]
      Matrix (LocalFaceConfig U) (LocalFaceConfig U) ℂ) :
    localMapExtension U K = ∑ a : LocalFaceConfig U, ∑ b : LocalFaceConfig U,
      ∑ c : LocalFaceConfig U, ∑ d : LocalFaceConfig U,
        K (Matrix.single c d 1) a b •
          leftRightLinear (localMatrixExtension U (Matrix.single a c 1))
            (localMatrixExtension U (Matrix.single b d 1)) := by
  apply LinearMap.ext
  intro Y
  ext out inp
  let W := localMatrixBlock U Y out inp
  let u := restrictFaceConfig U out
  let v := restrictFaceConfig U inp
  change K W u v = _
  have input : K W u v = ∑ c : LocalFaceConfig U, ∑ d : LocalFaceConfig U,
      K (Matrix.single c d 1) u v * W c d := by
    calc
      _ = K (∑ c, ∑ d, W c d • Matrix.single c d 1) u v :=
        congrArg (fun Z => K Z u v) (matrix_expand_units W)
      _ = _ := by
        simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro d _
        ring
  rw [input]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, local_unit_leftRight_apply]
  change (∑ c, ∑ d, K (Matrix.single c d 1) u v * W c d) =
    ∑ a, ∑ b, ∑ c, ∑ d, K (Matrix.single c d 1) a b * (if u = a ∧ v = b then W c d else 0)
  symm
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private def regionalLeftRightSpan (hL : 5 ≤ L) (r : ℕ) :
    Submodule ℂ (NativeOperator L →ₗ[ℂ] NativeOperator L) :=
  Submodule.span ℂ (Set.range fun p : RegionPauli L r × RegionPauli L r =>
    leftRightLinear (p.1.operator hL) (p.2.operator hL))

private theorem leftRight_sum_left {n ι : Type*} [Fintype n] (S : Finset ι)
    (A : ι → Matrix n n ℂ) (B : Matrix n n ℂ) :
    leftRightLinear (∑ i ∈ S, A i) B = ∑ i ∈ S, leftRightLinear (A i) B := by
  apply LinearMap.ext
  intro Y
  simp only [leftRightLinear_apply, LinearMap.sum_apply, Matrix.sum_mul]

private theorem leftRight_sum_right {n ι : Type*} [Fintype n] (S : Finset ι)
    (A : Matrix n n ℂ) (B : ι → Matrix n n ℂ) :
    leftRightLinear A (∑ i ∈ S, B i) = ∑ i ∈ S, leftRightLinear A (B i) := by
  apply LinearMap.ext
  intro Y
  simp only [leftRightLinear_apply, LinearMap.sum_apply, Matrix.conjTranspose_sum, Matrix.mul_sum]

private theorem leftRight_smul_left {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (c : ℂ) :
    leftRightLinear (c • A) B = c • leftRightLinear A B := by
  apply LinearMap.ext
  intro Y
  simp only [leftRightLinear_apply, LinearMap.smul_apply, Matrix.smul_mul]

private theorem leftRight_smul_right {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (c : ℂ) :
    leftRightLinear A (c • B) = star c • leftRightLinear A B := by
  apply LinearMap.ext
  intro Y
  simp only [leftRightLinear_apply, LinearMap.smul_apply, Matrix.conjTranspose_smul, Matrix.mul_smul]

set_option maxHeartbeats 1300000 in
private theorem native_local_unit_leftRight_mem {hL : 5 ≤ L} {r : ℕ} (U : NativeLocalRegion hL r)
    (a b c d : LocalFaceConfig U.faces) :
    leftRightLinear (localMatrixExtension U.faces (Matrix.single a c 1))
      (localMatrixExtension U.faces (Matrix.single b d 1)) ∈ regionalLeftRightSpan hL r := by
  rw [local_matrix_unit_eq_pauli_sum, local_matrix_unit_eq_pauli_sum,
    leftRight_smul_left, leftRight_smul_right, leftRight_sum_left]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  apply Submodule.sum_mem
  intro B hB
  rw [leftRight_smul_left, leftRight_sum_right]
  refine Submodule.smul_mem _ _ ?_
  apply Submodule.sum_mem
  intro C hC
  rw [leftRight_smul_right]
  apply Submodule.smul_mem
  have Bsub := Finset.mem_powerset.mp hB
  have Csub := Finset.mem_powerset.mp hC
  rw [← U.pauli_operator _ _ (localFlipSupport_subset U.faces a c) Bsub,
    ← U.pauli_operator _ _ (localFlipSupport_subset U.faces b d) Csub]
  exact Submodule.subset_span ⟨(_, _),rfl⟩

set_option maxHeartbeats 1300000 in
/-- Derive the exact left/right expansion required by the thermal-frame
proof from genuine tensor support in a region of effective side r. -/
theorem native_local_map_has_pauli_expansion {hL : 5 ≤ L} {r : ℕ} (U : NativeLocalRegion hL r)
    (K : Matrix (LocalFaceConfig U.faces) (LocalFaceConfig U.faces) ℂ →ₗ[ℂ]
      Matrix (LocalFaceConfig U.faces) (LocalFaceConfig U.faces) ℂ) :
    ∃ (m : ℕ) (P Q : Fin m → RegionPauli L r) (u : Fin m → ℂ),
      localMapExtension U.faces K =
        ∑ i, u i • leftRightLinear ((P i).operator hL) ((Q i).operator hL) := by
  have belongs : localMapExtension U.faces K ∈ regionalLeftRightSpan hL r := by
    rw [local_map_expand_units]
    apply Submodule.sum_mem
    intro a _
    apply Submodule.sum_mem
    intro b _
    apply Submodule.sum_mem
    intro c _
    apply Submodule.sum_mem
    intro d _
    exact Submodule.smul_mem _ _ (native_local_unit_leftRight_mem U a b c d)
  let W (p : RegionPauli L r × RegionPauli L r) :=
    leftRightLinear (p.1.operator hL) (p.2.operator hL)
  change localMapExtension U.faces K ∈ Submodule.span ℂ (Set.range W) at belongs
  obtain ⟨v,hv⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp belongs
  let e := Fintype.equivFin ↥v.support
  refine ⟨Fintype.card ↥v.support, fun i => (e.symm i).val.1,
    fun i => (e.symm i).val.2, fun i => v (e.symm i).val, ?_⟩
  rw [← hv, Finsupp.sum,
    ← Finset.sum_attach v.support, ← Finset.univ_eq_attach]
  exact (Equiv.sum_comp e.symm (fun p : ↥v.support => v p.val • W p.val)).symm

end
end PaperA.GibbsRegional

end
end NativeLocalMapExpansion

section NativeQuasilocalPaper

/-! The quasilocal memory result uses the actual local tensor maps at the
scale floor(L/8). Their left/right Pauli expansion is proved. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Matrix
open PaperA.Cubical PaperA.FK.Torus PaperA.Ising.Xi PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.DiamondNorm
open PaperA.CompletePauliLift PaperA.QuantumChannels

variable {L : ℕ} [NeZero L]

theorem native_paper_quasilocal_memory (hL : 5 ≤ L) {r : ℕ} {w : ℝ}
    (cold : plusCriticalPenalty < w)
    (size : max (startingSize (nativeRegionalCertificateRadius (paper_ordered_coupling cold).1
      (regional_ordered_decay (paper_ordered_coupling cold).1 (paper_ordered_coupling cold).2)))
      (4*r+8) ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (wX wZ : Edge (Fin L) → ℝ)
    (hX : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wX e)
    (hZ : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wZ e)
    (H : NativeOperator L) (hH : H ∈ nativeStabilizerAlgebra hL) (hHa : Hᴴ = H)
    {ι : Type*} [Fintype ι] (M : ι → NativeOperator L →ₗ[ℂ] NativeOperator L) (κ : ι → ℝ)
    (U : ι → NativeLocalRegion hL (r + 2 * (L / 8)))
    (K : ∀ j, Matrix (LocalFaceConfig (U j).faces) (LocalFaceConfig (U j).faces) ℂ →ₗ[ℂ]
      Matrix (LocalFaceConfig (U j).faces) (LocalFaceConfig (U j).faces) ℂ)
    {A a J t : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hJ : 0 ≤ J) (ht : 0 ≤ t)
    (strength : ∑ j, κ j ≤ J * (L : ℝ)^4)
    (hM : ∀ j, inducedTraceBound (M j) (κ j))
    (hrem : ∀ j, inducedTraceBound (M j - localMapExtension (U j).faces (K j))
      (κ j * (A * Real.exp (-a * ((L / 8 : ℕ) : ℝ)))))
    (stationary : ((-Complex.I) • commutatorLinear H + ∑ j, M j)
      (gibbsBlockPart hL (syndromeGibbsLaw wX wZ) Finset.univ) = 0)
    (channels : ∀ s ≥ 0, IsChannel (linearExponential ((-Complex.I) • commutatorLinear H + ∑ j, M j) s)) :
    let F := canonicalRegionalFrame hL V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let T := linearExponential ((-Complex.I) • commutatorLinear H + ∑ j, M j) t
    let radius := nativeRegionalCertificateRadius (paper_ordered_coupling cold).1
      (regional_ordered_decay (paper_ordered_coupling cold).1 (paper_ordered_coupling cold).2)
    let α := cubeCoefficient (Real.exp (-w)) radius
    let lam := isingDecay α (radiusParameter radius)
    let bound := 8192 * (A * Real.exp a + (1 + A) * regionalTailConstant α lam r) *
      J * t * (L : ℝ)^8 * Real.exp (-(min (lam / 16) (a / 8) * (L : ℝ)))
    diamondNorm (T.comp E - E) ≤ min 2 bound ∧
    diamondNorm (D.comp (T.comp E) - LinearMap.id) ≤ min 2 bound :=
  native_quasilocal_memory_exponential_of_ordered_coupling hL
    (paper_ordered_coupling cold).1 (paper_ordered_coupling cold).2
    size V hV hCode wX wZ hX hZ H hH hHa M
    (fun j => localMapExtension (U j).faces (K j)) κ hA ha hJ ht strength hM hrem
    (fun j => native_local_map_has_pauli_expansion (U j) (K j)) stationary channels

end
end PaperA.GibbsRegional

end
end NativeQuasilocalPaper
-/
-- P1 END PaperA.NativeQuasilocalPaper

-- P1 SOURCE PaperA.RelayCylinderCutBound block
/-
module

public import PaperA.RelayParallelCutLift

/-! Specialize the layer connector to the actual forward-shifted tube
pair, including the cubic size of each transverse endpoint set. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Cubical
open PaperA.Relay.Tube PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.NativeCellGap

variable {L : ℕ} [NeZero L]

theorem transverse_tube_fiber_card_le (f : Directions) (layer : Fin L) (a : Vertex L)
    {r : ℕ} (width : 2 * r < L) (S : Finset (Vertex L))
    (tubeS : ∀ v ∈ S, v ∈ tube f.long r a) (layerS : ∀ v ∈ S, v f.long = layer) :
    S.card ≤ (2 * r + 1)^3 := by
  let e (v : {p // p ∈ S}) (j : Fin 3) : Fin (2 * r + 1) :=
    let d := f.axes j.succ
    let base := a d - (r : Fin L)
    ⟨(v.val d - base).val, Nat.lt_succ_iff.mpr ((coordDistance_le_iff_offset _ _ width).mp
      (tubeS v.val v.property d (fun eq => Fin.succ_ne_zero j (f.axes.injective eq))))⟩
  have injective : Function.Injective e := by
    intro p q eq
    apply Subtype.ext
    funext d
    obtain ⟨j,rfl⟩ := f.axes.surjective d
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (layerS p.val p.property).trans (layerS q.val q.property).symm
    · have values := congrArg (fun z : Fin (2 * r + 1) => z.val) (congrFun eq j)
      have h : p.val (f.axes j.succ) - (a (f.axes j.succ) - (r : Fin L)) =
          q.val (f.axes j.succ) - (a (f.axes j.succ) - (r : Fin L)) :=
        Fin.ext values
      simpa only [sub_add_cancel] using congrArg (· + (a (f.axes j.succ) - (r : Fin L))) h
  simpa only [Fintype.card_pi,Fintype.card_fin,Finset.prod_const,Finset.card_univ,Fintype.card_coe] using
    Fintype.card_le_of_injective e injective

set_option maxHeartbeats 850000 in
theorem cylinder_cut_canonical_connector (hL : 5 ≤ L) (f : Directions) (k : Fin L) (upper : Bool)
    (a : Vertex L) {dir : Axis} (transverse : dir ≠ f.long)
    {P : Finset (Bond L) × Finset (Bond L)} {otherU otherW : Set (Vertex L)}
    {ρ g τ : ℕ} (room : g + 2 * (ρ + (τ + 3)) < L)
    (exchange : TubeExchange P (tube f.long ρ a) (tube f.long ρ (shift dir g a)) otherU otherW τ
      (Pi.single f.long 1))
    (phys₁ : physical (edgeBits P.1)) (phys₂ : physical (edgeBits P.2)) :
    let r := ρ + (τ + 3)
    let layer := if upper then k + 1 else k
    let A := cutEndpointSet f.long k upper (selected (graph L) P (tube f.long ρ a))
    let B := cutEndpointSet f.long k upper (selected (graph L) P (tube f.long ρ (shift dir g a)))
    let lift := cutLift f layer a r
    let M := canonicalConnector hL f.axes ((A ∪ B).image lift)
    (incident (graph L)).mulVecLin (edgeBits M) = edgeBits (A ∪ B) ∧
      M.card ≤ g + 8 * r + 2 * ((2 * r + 1)^3 * (8 * r)) ∧
      (∀ e ∈ M, Inside (graph L) {v | ∃ p : LiftedVertex, projectLiftedVertex f.axes p = v ∧
        ∀ j, cutLiftLow f layer a r j ≤ p j ∧
          p j ≤ cutLiftLow f layer a r j + cutLiftWidth f r g dir j} e) := by
  intro r layer A B lift M
  obtain ⟨apart,oddA,oddB,inA,inB⟩ := tube_exchange_cut_endpoints hL f.long k upper exchange
    (by simp) phys₁ phys₂
  let lo := cutLiftLow f layer a r
  let hi := fun j => lo j + cutLiftWidth f r g dir j
  obtain ⟨short,boxA,boxB,diamA,diamB,cross⟩ := shifted_parallel_cut_lifts f layer a transverse room
  have tubeA : ∀ v ∈ A, v ∈ tube f.long r a := fun v hv => neighbourhood_tube_in_expanded (inA v hv)
  have tubeB : ∀ v ∈ B, v ∈ tube f.long r (shift dir g a) := fun v hv => neighbourhood_tube_in_expanded (inB v hv)
  have layerA : ∀ v ∈ A, v f.long = layer := cutEndpointSet_layer f.long k upper _
  have layerB : ∀ v ∈ B, v f.long = layer := cutEndpointSet_layer f.long k upper _
  have inBox (v : Vertex L) (hv : v ∈ A ∪ B) : LiftedInBox lo hi (lift v) := by
    rcases Finset.mem_union.mp hv with aa | bb
    · exact boxA v (tubeA v aa) (layerA v aa)
    · exact boxB v (tubeB v bb) (layerB v bb)
  obtain ⟨boundary,connectCost,contained⟩ := canonicalConnector_two_cut_sets hL f.axes A B apart oddA oddB
    lift lo hi short (fun v _ => cutLift_projects f layer a r v) inBox (8 * r) (8 * r) (g + 8 * r)
    (fun u hu v hv => diamA u (tubeA u hu) (layerA u hu) v (tubeA v hv) (layerA v hv))
    (fun u hu v hv => diamB u (tubeB u hu) (layerB u hu) v (tubeB v hv) (layerB v hv))
    (fun u hu v hv => cross u (tubeA u hu) (layerA u hu) v (tubeB v hv) (layerB v hv))
  have width : 2 * r < L := by omega
  have sizeA := transverse_tube_fiber_card_le f layer a width A tubeA layerA
  have sizeB := transverse_tube_fiber_card_le f layer (shift dir g a) width B tubeB layerB
  have costA := Nat.mul_le_mul_right (8 * r) (show (A.card - 1) / 2 ≤ (2 * r + 1)^3 by omega)
  have costB := Nat.mul_le_mul_right (8 * r) (show (B.card - 1) / 2 ≤ (2 * r + 1)^3 by omega)
  exact ⟨boundary,connectCost.trans (by omega),contained⟩

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayCylinderCutBound

-- P1 SOURCE PaperA.RelayIntegerLiftRoot block
/-
module

public import PaperA.RelayEndpointFillingClass
public import PaperA.NativeProtectionLiftSpan

/-! Normalize a consistent integer lift at a vertex of a whole component.
The normalization removes the choice of lift on its occupied vertices. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.Components
open PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

theorem whole_root_reaches_sources {S C : Finset (Bond L)} (whole : Whole (graph L) S C)
    {a : Vertex L} {e : Bond L} (he : e ∈ C) (root : Hits (graph L) {a} e) :
    ∀ f ∈ C, Reach (graph L) C a ((graph L).src f) := by
  have rev {u v : Vertex L} (h : Reach (graph L) C u v) : Reach (graph L) C v u :=
    (componentOf_eq_iff_reach (graph L) C v u).mp ((componentOf_eq_iff_reach (graph L) C u v).mpr h).symm
  have atBond {f : Bond L} (hf : f ∈ C) {v : Vertex L} (h : Hits (graph L) {v} f) :
      Reach (graph L) C ((graph L).src f) v := by
    rcases h with h | h
    · rw [← Set.mem_singleton_iff.mp h]
    · rw [← Set.mem_singleton_iff.mp h]
      exact .single ⟨f,hf,.inl ⟨rfl,rfl⟩⟩
  have path {d f : Bond L} (h : Connected (Adjacent (graph L)) C d f) :
      Reach (graph L) C ((graph L).src d) ((graph L).src f) := by
    induction h with
    | rel d f h =>
      obtain ⟨hd,hf,v,hv,hw⟩ := h
      exact (atBond hd hv).trans (rev (atBond hf hw))
    | refl => exact .refl
    | symm _ _ _ ih => exact rev ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact fun f hf => (rev (atBond he root)).trans (path (whole.connected e he f hf))

theorem whole_component_centre_reaches {S C : Finset (Bond L)} (whole : Whole (graph L) S C) :
    ∀ f ∈ C, Reach (graph L) C (endpointComponentCentre C) ((graph L).src f) := by
  obtain ⟨e,he,hroot⟩ := endpointComponentCentre_hits whole.nonempty
  exact whole_root_reaches_sources whole he hroot

theorem lift_difference_constant_of_reach (hL : 5 ≤ L) {C : Finset (Bond L)}
    {p q : Vertex L → Axis → ℤ} (hp : ConsistentBondLift C p) (hq : ConsistentBondLift C q)
    {u v : Vertex L} (path : Reach (graph L) C u v) (i : Axis) :
    liftCoordinate p u i - liftCoordinate q u i = liftCoordinate p v i - liftCoordinate q v i := by
  let F (z : Vertex L) := liftCoordinate p z i - liftCoordinate q z i
  have edgeStep (e : Bond L) (he : e ∈ C) : F ((graph L).src e) = F ((graph L).dst e) := by
    let d := (bondAnchor e).1
    let a := (bondAnchor e).2
    have same : F a = F (forwardVertex d a) := by
      have h := hp e he i
      have h' := hq e he i
      change liftCoordinate p (forwardVertex d a) i - liftCoordinate p a i = if i=d then 1 else 0 at h
      change liftCoordinate q (forwardVertex d a) i - liftCoordinate q a i = if i=d then 1 else 0 at h'
      change liftCoordinate p a i - liftCoordinate q a i =
        liftCoordinate p (forwardVertex d a) i - liftCoordinate q (forwardVertex d a) i
      omega
    have ends : OrientedEnds (graph L) e a (forwardVertex d a) := by
      have eq : bondOfAnchor hL d a = e := bondOfAnchor_bondAnchor hL e
      simpa only [eq] using anchoredBond_ends hL d a
    rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    · exact same
    · exact same.symm
  change F u = F v
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨e,he,ends⟩ := step
    apply ih.trans
    rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact h₁ ▸ h₂ ▸ edgeStep e he
    · exact h₁ ▸ h₂ ▸ (edgeStep e he).symm

def normalizedLiftSheets (s : Vertex L → Axis → ℤ) (root : Vertex L) (height : ℕ) : Vertex L → Axis → ℤ :=
  fun v i => s v i - s root i + height

theorem normalizedLift_consistent {C : Finset (Bond L)} {s : Vertex L → Axis → ℤ}
    (valid : ConsistentBondLift C s) (root : Vertex L) (height : ℕ) :
    ConsistentBondLift C (normalizedLiftSheets s root height) := by
  intro e he i
  have h := valid e he i
  simp only [liftCoordinate,normalizedLiftSheets] at h ⊢
  linarith only [h, show ∀ a b c : ℤ, (L : ℤ)*(a-b+c) = (L : ℤ)*a-(L : ℤ)*b+(L : ℤ)*c from
    fun a b c => by ring]

omit [NeZero L] in
theorem normalizedLift_root (s : Vertex L → Axis → ℤ) (root : Vertex L) (height : ℕ) (i : Axis) :
    liftCoordinate (normalizedLiftSheets s root height) root i = (root i).val+(L : ℤ)*height := by
  simp [liftCoordinate,normalizedLiftSheets]

theorem normalizedLift_coordinate_eq (hL : 5 ≤ L) {C : Finset (Bond L)}
    {p q : Vertex L → Axis → ℤ} (hp : ConsistentBondLift C p) (hq : ConsistentBondLift C q)
    {root v : Vertex L} (reach : Reach (graph L) C root v) (height : ℕ) (i : Axis) :
    liftCoordinate (normalizedLiftSheets p root height) v i = liftCoordinate (normalizedLiftSheets q root height) v i := by
  have same := lift_difference_constant_of_reach hL (normalizedLift_consistent hp root height)
    (normalizedLift_consistent hq root height) reach i
  rw [normalizedLift_root,normalizedLift_root,sub_self] at same
  omega

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayIntegerLiftRoot

-- P1 SOURCE PaperA.RelayLaneNativeScan block
/-
module

public import PaperA.RelayLaneScanGeometry
public import PaperA.RelayParallelTubeNativeScan

/-! The padded cylinder sweeps act on the actual successive exchange
pairs. At a fixed slot the mask is a function of their invariant XOR. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical symmDiff Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.ThermalDynamics PaperA.Relay.Tube PaperA.Relay.Marked PaperA.Relay.Exchange
open PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

def stageSweepBox (lane : Lane L) (i : Fin (lane.M + 2)) (τ : ℕ)
    (room : stageCylinderGap lane i + 2 * (lane.rho + (τ + 3)) + 1 < L) : Fin 3 → Arc L :=
  tubeScanBox (stageCylinderCentre lane i) (lane.rho + (τ + 3)) (stageCylinderGap lane i)
    (stageCylinderDirection lane i) (stageCylinderFrame lane.f) (by omega)

def stageSweepCap (lane : Lane L) (i : Fin (lane.M + 2)) (τ : ℕ) : ℕ :=
  let r := lane.rho + (τ+3)
  max (stageCylinderGap lane i + 8*r + 2*((2*r+1)^3*(8*r))) (8*(2*r+1)^3)

def stageFaceWord (lane : Lane L) (hL : 5 ≤ L) (i : Fin (lane.M + 2)) (τ : ℕ)
    (room : stageCylinderGap lane i + 2 * (lane.rho + (τ + 3)) + 1 < L)
    (xorMask : Finset (Bond L)) : FaceWord L :=
  parallelTubeNativeFaceWord hL lane.f (stageCylinderCentre lane i) (stageCylinderDirection lane i)
    (stageCylinderFrame lane.f) (lane.a lane.f.long) lane.rho (stageCylinderGap lane i) τ room
    (touching (graph L) xorMask (lane.activeTubes i.val))

theorem stageFaceWord_spec (lane : Lane L) (hL : 5 ≤ L) (i : Fin (lane.M + 2)) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b)
    (room : stageCylinderGap lane i + 2 * (lane.rho + (τ + 3)) + 1 < L)
    (fit : let B := stageSweepBox lane i τ room
      ((B 0).width + (B 1).width + 1) * (5 * stageSweepCap lane i τ) ≤ L)
    {P : Finset (Bond L) × Finset (Bond L)}
    (preL : physical (edgeBits P.1)) (preR : physical (edgeBits P.2))
    (good : lane.goodPairAt τ i.val P) (kind : PauliKind) :
    let E := selected (graph L) P (lane.activeTubes i.val)
    let w := stageFaceWord lane hL i τ room (scanDifference P.1 P.2)
    (nativeFaceWord hL kind w).length = L^2 ∧ faceWordMask w = E ∧
      ∀ t, ((faceWordMask (w.take t)) \ E).card ≤ 20 * stageSweepCap lane i τ ∧
        ∀ e ∈ faceWordMask (w.take t), Inside (graph L)
          (cylinderVertexRegion (stageCylinderFrame lane.f) (stageSweepBox lane i τ room)) e := by
  obtain ⟨active,A,B,ex⟩ := stageCylinder_transverse_pair lane hL cut gap i preL preR good
  have hx := parallelTubeNativeFaceWord_spec hL lane.f (stageCylinderCentre lane i)
    (stageCylinderDirection_ne_long lane i) (stageCylinderFrame lane.f) (stageCylinderFrame_long lane.f)
    room (otherU := A) (otherW := B) ex preL preR fit (lane.a lane.f.long) kind
  simpa only [stageFaceWord,stageSweepBox,stageSweepCap,Exchange.selected,scanDifference,active] using hx

theorem stageSweepBox_inside_band (lane : Lane L) (i : Fin (lane.M + 2)) {τ : ℕ}
    (room : stageCylinderGap lane i + 2 * (lane.rho + (τ + 3)) + 1 < L)
    (wide : τ + 3 ≤ lane.b) (first : i.val ≠ 0) (last : i.val ≠ lane.M + 1) :
    cylinderVertexRegion (stageCylinderFrame lane.f) (stageSweepBox lane i τ room) ⊆ lane.scanBand := by
  intro v hv
  let B := stageSweepBox lane i τ room
  have slice := (show ∀ q : Fin 3, (B q).contains (v (stageCylinderFrame lane.f q.succ)) from hv) 1
  have spectator := (stageCylinderFrame_transverse lane.f).2.1
  let r := lane.rho + (τ+3)
  have ss : Fin.succ (1 : Fin 3) = (2 : Axis) := rfl
  have base : stageCylinderCentre lane i lane.f.spectator = lane.a lane.f.spectator := by
    simp only [stageCylinderCentre,first,last,or_self,ite_false,station,
      shift_off lane.f.spectator_ne_travel,shift_off lane.f.spectator_ne_park]
  have dir : stageCylinderDirection lane i = lane.f.travel := by
    simp only [stageCylinderDirection,first,last,or_self,ite_false]
  change (v (stageCylinderFrame lane.f (Fin.succ (1 : Fin 3))) -
      (stageCylinderCentre lane i (stageCylinderFrame lane.f (Fin.succ (1 : Fin 3))) - (r : Fin L))).val ≤
    (if stageCylinderFrame lane.f (Fin.succ (1 : Fin 3)) = stageCylinderDirection lane i
      then stageCylinderGap lane i else 0) + 2*r at slice
  rw [ss,spectator,base,dir,ite_eq_right lane.f.spectator_ne_travel,zero_add] at slice
  exact ((coordDistance_le_iff_offset _ _ (by have := room; dsimp [r]; omega : 2*r < L)).mpr slice).trans
    (by dsimp [r]; omega)

set_option maxHeartbeats 850000 in
theorem scanPrefix_of_stageFaceWord (lane : Lane L) (hL : 5 ≤ L) (i : Fin (lane.M + 2)) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b)
    (room : stageCylinderGap lane i + 2 * (lane.rho + (τ + 3)) + 1 < L)
    (fit : let B := stageSweepBox lane i τ room
      ((B 0).width + (B 1).width + 1) * (5*stageSweepCap lane i τ) ≤ L)
    (wide : τ + 3 ≤ lane.b) {budget : ℕ} (bound : 20 * stageSweepCap lane i τ ≤ budget)
    (t : ℕ) : ScanPrefix lane τ i budget (fun xorMask => faceWordMask ((stageFaceWord lane hL i τ room xorMask).take t)) := by
  have stage (u : LaneTuple lane) (d : lane.densityDomain τ u) :=
    lane_run_has_types lane hL cut gap u ⟨d.1,d.2.1⟩ i.val (by omega) (fun j _ => d.2.2.1 j)
  have witness (u : LaneTuple lane) (d : lane.densityDomain τ u) :=
    stageFaceWord_spec lane hL i cut gap room fit (P := ((lane.run i.val u).1,(lane.run i.val u).2 i))
      (stage u d).1.1 ((stage u d).1.2 i) (d.2.2.1 i) .z
  refine ⟨fun _ _ => faceWordMask_physical _,?_,?_⟩
  · intro u d
    let s := lane.run i.val u
    let D := faceWordMask ((stageFaceWord lane hL i τ room (scanDifference s.1 (s.2 i))).take t)
    let E := Exchange.selected (graph L) (s.1,s.2 i) (lane.activeTubes i.val)
    have eq : unexchanged D E = D \ E := by
      ext e
      simp only [unexchanged,Finset.mem_sdiff]
    change (unexchanged D E).card ≤ budget
    rw [eq]
    exact ((witness u d).2.2 t).1.trans bound
  · intro u d first last e member
    exact (((witness u d).2.2 t).2 e member).mono (stageSweepBox_inside_band lane i room wide first last)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLaneNativeScan

-- P1 SOURCE PaperA.RelayPairMarks block
/-
module

public import PaperA.RelayLaneMass

/-! Finite enumeration of marked winding pairs. The spectator index is
retained even when different spectator tubes admit the same support. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

abbrev SupportPair (L : ℕ) [NeZero L] := Finset (Bond L) × Finset (Bond L)

def pairFamily {E : Type*} (P : Finset E × Finset E) : Finset (Finset E) := {P.1,P.2}

structure FitsPair (U W : Set (Vertex L)) (wind : Bits (Fin 4)) (P : SupportPair L) : Prop where
  insideLeft : ∀ e ∈ P.1, Inside (graph L) U e
  insideRight : ∀ e ∈ P.2, Inside (graph L) W e
  classLeft : h (edgeBits P.1) = wind
  classRight : h (edgeBits P.2) = wind

def pairCatalogue (U W : Set (Vertex L)) (wind : Bits (Fin 4)) : Finset (SupportPair L) :=
  Finset.univ.filter fun P => FitsPair U W wind P ∧
    NullSubgraph (graph L) h (markUnion (pairFamily P)) ∧
      HasMarks (graph L) (pairFamily P) (markUnion (pairFamily P))

theorem mem_pairCatalogue {U W : Set (Vertex L)} {wind : Bits (Fin 4)} {P : SupportPair L} :
    P ∈ pairCatalogue U W wind ↔ FitsPair U W wind P ∧
      NullSubgraph (graph L) h (markUnion (pairFamily P)) ∧
        HasMarks (graph L) (pairFamily P) (markUnion (pairFamily P)) := by
  simp only [pairCatalogue,Finset.mem_filter,Finset.mem_univ,true_and]

theorem has_pair_marks {P : SupportPair L} {X : Finset (Bond L)}
    (left : Whole (graph L) X P.1) (right : Whole (graph L) X P.2) :
    HasMarks (graph L) (pairFamily P) X := by
  intro M hm
  have : M = P.1 ∨ M = P.2 := by simpa [pairFamily] using hm
  rcases this with rfl | rfl
  · exact left
  · exact right

theorem tube_components_in_catalogue (hL : 5 ≤ L) {X : Finset (Bond L)}
    {U W : Set (Vertex L)} {wind : Bits (Fin 4)} (disj : Disjoint U W)
    (phys : physical (edgeBits X)) (a : TubeComponent X U wind) (b : TubeComponent X W wind) :
    (a.edges,b.edges) ∈ pairCatalogue U W wind := by
  let P : SupportPair L := (a.edges,b.edges)
  change P ∈ pairCatalogue U W wind
  apply (mem_pairCatalogue (U := U) (W := W) (wind := wind) (P := P)).mpr
  refine ⟨⟨a.contained,b.contained,a.winding,b.winding⟩,?_,?_⟩
  · have nullX : NullSubgraph (graph L) h X := (physical_iff hL (edgeBits X)).mp phys
    change NullSubgraph (graph L) h (markUnion (pairFamily (a.edges,b.edges)))
    exact pair_marks_null_of_cycles (graph L) h (X := X) (A := a.edges) (B := b.edges) nullX
      a.whole b.whole (distinct_marks a b disj) (a.winding.trans b.winding.symm)
  · exact hasMarks_in_union (has_pair_marks (P := P) (X := X) a.whole b.whole)

def pairMarkSum (x : ℝ) (U W : Set (Vertex L)) (wind : Bits (Fin 4)) : ℝ :=
  ∑ P ∈ pairCatalogue U W wind, eventMass (sectorLaw L x) (HasMarks (graph L) (pairFamily P))

theorem eventMass_nonneg_sector {x : ℝ} (hx : 0 ≤ x) (A : Finset (Bond L) → Prop) :
    0 ≤ eventMass (sectorLaw L x) A := by
  unfold eventMass
  exact Finset.sum_nonneg fun P _ => by split <;> first | exact sectorLaw_nonneg L hx P | rfl

theorem pairMarkSum_nonneg {x : ℝ} (hx : 0 ≤ x) (U W : Set (Vertex L)) (wind : Bits (Fin 4)) :
    0 ≤ pairMarkSum x U W wind :=
  Finset.sum_nonneg fun _ _ => eventMass_nonneg_sector hx _

def spectatorCatalogue (lane : Lane L) (m : ℕ) : Finset (Σ _ : Fin L, SupportPair L) :=
  Finset.univ.sigma fun t => pairCatalogue (lane.moving m) (lane.spectator t) lane.class

theorem mem_spectatorCatalogue (lane : Lane L) (m : ℕ) (p : Σ _ : Fin L, SupportPair L) :
    p ∈ spectatorCatalogue lane m ↔ p.2 ∈ pairCatalogue (lane.moving m) (lane.spectator p.1) lane.class := by
  simp [spectatorCatalogue,Finset.mem_sigma]

theorem sum_spectatorCatalogue (lane : Lane L) (m : ℕ) (x : ℝ) :
    (∑ p ∈ spectatorCatalogue lane m, eventMass (sectorLaw L x) (HasMarks (graph L) (pairFamily p.2))) =
      ∑ t : Fin L, pairMarkSum x (lane.moving m) (lane.spectator t) lane.class := by
  unfold spectatorCatalogue pairMarkSum
  exact Finset.sum_sigma (Finset.univ : Finset (Fin L))
    (fun t => pairCatalogue (lane.moving m) (lane.spectator t) lane.class)
    (fun p : Σ _ : Fin L, SupportPair L => eventMass (sectorLaw L x) (HasMarks (graph L) (pairFamily p.2)))

theorem empty_marks_null : NullSubgraph (graph L) h (markUnion (∅ : Finset (Finset (Bond L)))) := by
  have zero : edgeBits (∅ : Finset (Bond L)) = 0 := by funext e; simp [edgeBits]
  simp only [markUnion_empty,NullSubgraph,zero,map_zero,and_self]

theorem empty_marks_whole (X : Finset (Bond L)) : HasMarks (graph L) ∅ X := by
  intro M hm
  exact (Finset.notMem_empty M hm).elim

theorem empty_marks_mass (x : ℝ) (hx : 0 ≤ x) :
    eventMass (sectorLaw L x) (HasMarks (graph L) ∅) = 1 := by
  unfold eventMass sectorLaw
  simp only [empty_marks_whole,ite_true,nullSubgraphLaw_sum (graph L) (fun _ => x) (fun _ => hx) h]

theorem disjoint_of_positive_distance {U W : Set (Vertex L)} {r : ℕ} (pos : 0 < r)
    (apart : ∀ u ∈ U, ∀ v ∈ W, r ≤ supDistance u v) : Disjoint U W := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  have hh := apart v hv v hw
  rw [supDistance_self] at hh
  omega

theorem lane_park_moving_disjoint (lane : Lane L) (pos : 0 < lane.b) (m : ℕ) :
    Disjoint lane.parked (lane.moving m) :=
  disjoint_of_positive_distance (by omega : 0 < 3 * lane.b)
    (fun _ a _ b => lane.parked_moving m a b)

theorem lane_move_spectator_disjoint (lane : Lane L) (pos : 0 < lane.b) (m : ℕ) (t : Fin L) :
    Disjoint (lane.moving m) (lane.spectator t) :=
  disjoint_of_positive_distance (by omega : 0 < 3 * lane.b)
    (fun _ a _ b => lane.moving_spectator m t a b)

/-- Sum a bad cavity event over two independent lists of admissible marking
choices. The product form keeps the spectator repetitions in the count. -/
theorem product_catalogue_failure_le {I J : Type*} (left : Finset I) (right : Finset J)
    (mL : I → Finset (Finset (Bond L))) (mR : J → Finset (Finset (Bond L)))
    (okL : ∀ i ∈ left, NullSubgraph (graph L) h (markUnion (mL i)) ∧
      HasMarks (graph L) (mL i) (markUnion (mL i)))
    (okR : ∀ j ∈ right, NullSubgraph (graph L) h (markUnion (mR j)) ∧
      HasMarks (graph L) (mR j) (markUnion (mR j)))
    {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (τ : ℕ)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v))
    (A : SupportPair L → Prop)
    (cover : ∀ P, A P → ∃ i ∈ left, ∃ j ∈ right, bothMarked (graph L) (mL i) (mR j) P ∧
      ¬GoodCavities P (markUnion (mL i),markUnion (mR j)) τ) :
    let μ := sectorLaw L (Real.exp (-w))
    eventMass (productLaw μ μ) A ≤
      ((∑ i ∈ left, eventMass μ (HasMarks (graph L) (mL i))) *
        (∑ j ∈ right, eventMass μ (HasMarks (graph L) (mR j)))) * cavityTail L (τ + 1) C c := by
  intro μ
  have covered (P : SupportPair L) (hP : A P) : ∃ a ∈ left.product right,
      bothMarked (graph L) (mL a.1) (mR a.2) P ∧
        ¬GoodCavities P (markUnion (mL a.1),markUnion (mR a.2)) τ := by
    obtain ⟨i,hi,j,hj,hbad⟩ := cover P hP
    exact ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,hbad⟩
  have bound := marked_failure_union_bound (left.product right)
    (fun a => mL a.1) (fun a => mR a.2)
    (fun a ha => (okL a.1 (Finset.mem_product.mp ha).1).1)
    (fun a ha => (okR a.2 (Finset.mem_product.mp ha).2).1)
    (fun a ha => (okL a.1 (Finset.mem_product.mp ha).1).2)
    (fun a ha => (okR a.2 (Finset.mem_product.mp ha).2).2)
    hw hC hc τ decay A covered
  apply bound.trans
  apply le_of_eq
  congr 1
  calc
    _ = ∑ i ∈ left, ∑ j ∈ right, eventMass μ (HasMarks (graph L) (mL i)) *
          eventMass μ (HasMarks (graph L) (mR j)) := Finset.sum_product ..
    _ = _ := by simp only [← Finset.mul_sum,← Finset.sum_mul]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayPairMarks

-- P1 SOURCE PaperA.RelayPairsFromDecay block
/-
module

public import PaperA.RelayPairsFourPoint
public import PaperA.RelayFourPointCovariance

/-! The finite four-point inequality supplies the deleted-subgraph input
to both Appendix U bounds. The full-torus two-point estimate is explicit. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

theorem fourPointCrossBound_of_nonneg {x : ℝ} (hx : 0 ≤ x) : FourPointCrossBound (L := L) x := by
  intro H e f _ _ _
  exact sourceMomentOn_four_point_covariance_le (graph L) (fun _ => x) (fun _ => hx) H
    ((graph L).src e) ((graph L).dst e) ((graph L).src f) ((graph L).dst f)

theorem separated_winding_pair_bounds_from_decay (hL : 5 ≤ L) {τ : ℕ} (room : 2 * τ < L)
    (small : 4 * (2 * τ + 1) ^ 4 < L) (i : Axis) (ρ : ℕ) (a b : Vertex L)
    (apart : ∀ u ∈ tube i ρ a, ∀ v ∈ tube i ρ b, τ + 1 + 2 ≤ supDistance u v)
    {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v))
    (tail : individualTail L (τ + 1) C c ≤ 1 / 32) :
    let x := Real.exp (-w)
    let wind : Bits (Fin 4) := Pi.single i 1
    let W := windingWeight x (tube i ρ a) wind
    let probability := eventMass (sectorLaw L x) (PairType (tube i ρ a) (tube i ρ b) wind)
    let z := pairMarkSum x (tube i ρ a) (tube i ρ b) wind
    1 / 512 * W ^ 2 ≤ probability ∧ probability ≤ z ∧ z ≤ 257 * W ^ 2 :=
  separated_winding_pair_bounds_from_four_point hL room small i ρ a b apart hw hC hc decay
    (fourPointCrossBound_of_nonneg (Real.exp_pos _).le) tail

theorem lane_good_probability_from_decay (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) (small : 4 * (2 * τ + 1) ^ 4 < L)
    {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v))
    (tail : individualTail L (τ + 1) C c ≤ 1 / 32) :
    let x := Real.exp (-w)
    let T := individualTail L (τ + 1) C c
    let η := cavityTail L (τ + 1) C c
    let ratio : ℝ := 257 / (1 / 512)
    (1 - (T + η * (2 * ratio + lane.M * L * ratio ^ 2))) *
      eventMass (tupleLaw x) (lane.typeAt 0) ≤ eventMass (tupleLaw x)
      (fun t => lane.typeAt 0 t ∧ (∀ i, lane.goodAt τ i (lane.run i.val t)) ∧
        ¬Large (graph L) supDistance (τ + 1) (lane.run (lane.M + 2) t).1) :=
  lane_good_probability_from_four_point lane hL cut gap small hw hC hc decay
    (fourPointCrossBound_of_nonneg (Real.exp_pos _).le) tail

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayPairsFromDecay
