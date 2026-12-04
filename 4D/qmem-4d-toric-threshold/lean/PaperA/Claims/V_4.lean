module

public import PaperA.IsingXiNativeMemory
public import PaperA.NativeOrderedPaper

/-!
# V.4 · Thermal-frame memory throughout the ordered phase

Paper label: thm:ising-memory.

Checked Lean declarations:
- `PaperA.Ising.Xi.ordered_phase_uniform_of_free_decay`
- `PaperA.Ising.Xi.native_paper_ordered_phase_memory`
- `PaperA.Ising.Xi.native_paper_ordered_phase_exact`
- `PaperA.Ising.Xi.native_paper_ordered_phase_exact_of_free_certificate`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKHalfBoxExhaustion block
/-
module

public import PaperA.FKHalfBoxBoundaryLaw
public import Mathlib.Topology.Order.MonotoneConvergence

/-! Nested half-boxes give monotone extremal contact marginals. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising PaperA.FiniteBadEvents

/-- Each new half-box adds one layer to the back and to every lateral face. -/
def halfBoxSuccVertex (k : ℕ) (v : HalfBoxVertex k) : HalfBoxVertex (k+1) := fun j =>
  ⟨(v j).val + if j = Fin.last 3 then 0 else 1,by
    have h := (v j).isLt
    by_cases hj : j = Fin.last 3 <;> simp only [halfBoxWidth,hj,ite_true,ite_false] at h ⊢ <;> omega⟩

theorem halfBoxSuccVertex_injective (k : ℕ) : Function.Injective (halfBoxSuccVertex k) := by
  intro u v eq
  funext j
  apply Fin.ext
  exact Nat.add_right_cancel (congrArg (fun w : HalfBoxVertex (k+1) => (w j).val) eq)

theorem halfBoxSuccVertex_range (k : ℕ) (v : HalfBoxVertex (k+1)) :
    v ∈ Set.range (halfBoxSuccVertex k) ↔
      (∀ j : Fin 3, 1 ≤ (v j.castSucc).val ∧ (v j.castSucc).val ≤ 2*k+1) ∧
        (v (Fin.last 3)).val ≤ k := by
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨fun j => ?_,?_⟩
    · have h := (x j.castSucc).isLt
      simp only [halfBoxWidth,Fin.castSucc_ne_last,ite_false] at h
      change 1 ≤ (x j.castSucc).val + (if j.castSucc = Fin.last 3 then 0 else 1) ∧
        (x j.castSucc).val + (if j.castSucc = Fin.last 3 then 0 else 1) ≤ 2*k+1
      simp only [Fin.castSucc_ne_last,ite_false]
      omega
    · have h := (x (Fin.last 3)).isLt
      change (x (Fin.last 3)).val + (if Fin.last 3 = Fin.last 3 then 0 else 1) ≤ k
      simp only [halfBoxWidth,ite_true,Nat.add_zero] at h ⊢
      omega
  · intro h
    let x (j : Axis) : Fin (halfBoxWidth k j+1) :=
      ⟨(v j).val - (if j = Fin.last 3 then 0 else 1),by
        induction j using Fin.lastCases with
        | last =>
          simpa only [halfBoxWidth,ite_true,Nat.sub_zero,Nat.lt_succ_iff] using h.2
        | cast j =>
          have fit := h.1 j
          simp only [halfBoxWidth,Fin.castSucc_ne_last,ite_false]
          omega⟩
    refine ⟨x,?_⟩
    funext j
    apply Fin.ext
    induction j using Fin.lastCases with
    | last => simp only [halfBoxSuccVertex,x,ite_true,Nat.sub_zero,Nat.add_zero]
    | cast j =>
      have lo := (h.1 j).1
      simp only [halfBoxSuccVertex,x,Fin.castSucc_ne_last,ite_false]
      omega

def halfBoxSuccEmbedding (k : ℕ) : (halfBoxGraph k).Embedding (halfBoxGraph (k+1)) where
  vertex := ⟨halfBoxSuccVertex k,halfBoxSuccVertex_injective k⟩
  edge := ⟨fun e => ⟨(e.val.1,halfBoxSuccVertex k e.val.2),by
      have valid := e.property
      change (e.val.2 e.val.1).val + (if e.val.1 = Fin.last 3 then 0 else 1) < halfBoxWidth (k+1) e.val.1
      by_cases h : e.val.1 = Fin.last 3 <;> simp only [halfBoxWidth,h,ite_true,ite_false] at valid ⊢ <;> omega⟩,
    fun a b eq => Subtype.ext (Prod.ext (congrArg (fun e : HalfBoxBond (k+1) => e.val.1) eq)
      (halfBoxSuccVertex_injective k (congrArg (fun e : HalfBoxBond (k+1) => e.val.2) eq)))⟩
  src_eq _ := rfl
  dst_eq e := by
    funext j
    apply Fin.ext
    rw [halfBoxGraph_step]
    change (e.val.2 j).val + (if j = Fin.last 3 then 0 else 1) + (if j = e.val.1 then 1 else 0) =
      (((halfBoxGraph k).dst e) j).val + (if j = Fin.last 3 then 0 else 1)
    rw [halfBoxGraph_step]
    change (e.val.2 j).val + _ + _ = (e.val.2 j).val + _ + _
    omega

theorem halfBoxSuccVertex_onBase (k : ℕ) (v : HalfBoxVertex k) :
    halfBoxBase (k+1) (halfBoxSuccVertex k v) ↔ halfBoxBase k v := by
  simp only [halfBoxBase,halfBoxSuccVertex,ite_true,Nat.add_zero]

def halfBoxMixedSuccEmbedding (k : ℕ) : (halfBoxMixedGraph k).Embedding (halfBoxMixedGraph (k+1)) :=
  (halfBoxSuccEmbedding k).collapseBoundary (halfBoxBase k) (halfBoxBase (k+1)) (halfBoxSuccVertex_onBase k)

theorem halfBoxSuccVertex_core (k : ℕ) (v : HalfBoxVertex k) :
    halfBoxCore (k+1) (halfBoxSuccVertex k v) := by
  refine ⟨fun j => ?_,?_⟩
  · have h := (v j.castSucc).isLt
    simp only [halfBoxWidth,Fin.castSucc_ne_last,ite_false] at h
    simp only [halfBoxSuccVertex,Fin.castSucc_ne_last,ite_false]
    omega
  · have h := (v (Fin.last 3)).isLt
    simpa only [halfBoxSuccVertex,halfBoxWidth,ite_true,Nat.add_zero] using h

/-- The nonbase vertices of the smaller box avoid the newly wired sides. -/
def halfBoxMixedWiredSuccEmbedding (k : ℕ) : (halfBoxMixedGraph k).Embedding (halfBoxWiredGraph (k+1)) := by
  let i := halfBoxMixedSuccEmbedding k
  let P := halfBoxBoundary (k+1)
  have free (v : {v : HalfBoxVertex k // ¬ halfBoxBase k v}) : ¬ P (i.vertex (.inr v)) := by
    change ¬ ¬ halfBoxCore (k+1) (halfBoxSuccVertex k v.val)
    exact not_not_intro (halfBoxSuccVertex_core k v.val)
  refine ⟨⟨boundaryVertex P ∘ i.vertex,?_⟩,i.edge,?_,?_⟩
  · intro a b eq
    change boundaryVertex P (i.vertex a) = boundaryVertex P (i.vertex b) at eq
    have hub : P (i.vertex (.inl ())) := trivial
    rcases a with a | a <;> rcases b with b | b
    · cases a
      cases b
      rfl
    · cases a
      rw [boundaryVertex_eq_wired hub,boundaryVertex_eq_free (free b)] at eq
      cases eq
    · cases b
      rw [boundaryVertex_eq_free (free a),boundaryVertex_eq_wired hub] at eq
      cases eq
    · rw [boundaryVertex_eq_free (free a),boundaryVertex_eq_free (free b)] at eq
      exact i.vertex.injective (congrArg Subtype.val (Sum.inr.inj eq))
  · intro e
    exact congrArg (boundaryVertex P) (i.src_eq e)
  · intro e
    exact congrArg (boundaryVertex P) (i.dst_eq e)

private theorem halfBoxSucc_p (k : ℕ) (p t : ℝ) :
    halfBoxParameter (k+1) p t ∘ (halfBoxSuccEmbedding k).edge = halfBoxParameter k p t := by
  let i := halfBoxSuccEmbedding k
  funext e
  have mark : i.edge e ∈ halfBoxFaceBonds (k+1) ↔ e ∈ halfBoxFaceBonds k := by
    simp only [halfBoxFaceBonds,Finset.mem_filter,Finset.mem_univ,true_and,i.src_eq,i.dst_eq]
    exact or_congr (halfBoxSuccVertex_onBase k _) (halfBoxSuccVertex_onBase k _)
  change markedParameter (halfBoxFaceBonds (k+1)) (fun _ => p) t (i.edge e) = _
  simp only [halfBoxParameter,markedParameter,mark]

private theorem halfBoxSucc_contact {k : ℕ} (hk : 0 < k) :
    (halfBoxSuccEmbedding k).edge (halfBoxContact hk) = halfBoxContact (by omega : 0 < k+1) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext j
  apply Fin.ext
  change ((halfBoxSuccVertex k (halfBoxBaseCenter k)) j).val = (halfBoxBaseCenter (k+1) j).val
  by_cases hj : j = Fin.last 3 <;> simp only [halfBoxSuccVertex,halfBoxBaseCenter,hj,ite_true,ite_false,Nat.add_zero]

/-- The bottom-wired free-lateral contact occupation increases with the size. -/
theorem halfBox_mixed_contact_mono {p t : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    Monotone (fun n : ℕ => graphEvent (halfBoxMixedGraph (n+1)) (halfBoxParameter (n+1) p t)
      (fun ω => halfBoxContact (Nat.succ_pos n) ∈ ω)) := by
  apply monotone_nat_of_le_succ
  intro n
  let k := n+1
  let i := halfBoxMixedSuccEmbedding k
  let e := halfBoxContact (Nat.succ_pos n)
  let q := halfBoxParameter (k+1) p t
  have hq : admissible q := markedParameter_admissible _ (fun _ => hp) ht
  have compare := graphEvent_restrict_ge i hq (fun ω => e ∈ ω) (fun _ _ h ha => h ha)
  have param : q ∘ i.edge = halfBoxParameter k p t := halfBoxSucc_p k p t
  have event_eq : (fun ω => e ∈ i.restrict ω) = (fun ω => halfBoxContact (Nat.succ_pos (n+1)) ∈ ω) := by
    funext ω
    rw [i.mem_restrict]
    change ((halfBoxSuccEmbedding k).edge e ∈ ω) = _
    rw [halfBoxSucc_contact (Nat.succ_pos n)]
  rw [param] at compare
  change _ ≤ graphEvent _ q (fun ω => e ∈ i.restrict ω) at compare
  rw [event_eq] at compare
  exact compare

private def halfBoxWiredVertex (k : ℕ) (v : HalfBoxVertex k) : BoundaryVertex (halfBoxBoundary k) :=
  boundaryVertex (halfBoxBoundary k) (boundaryVertex (halfBoxBase k) v)

private theorem halfBoxWiredVertex_free {k : ℕ} {u : HalfBoxVertex k}
    (hu : ¬ halfBoxBase k u) (cu : halfBoxCore k u) {v : HalfBoxVertex k}
    (eq : halfBoxWiredVertex k v = halfBoxWiredVertex k u) : v = u := by
  unfold halfBoxWiredVertex at eq
  rw [boundaryVertex_eq_free hu,
    boundaryVertex_eq_free (show ¬ halfBoxBoundary k (.inr ⟨u,hu⟩) from not_not_intro cu)] at eq
  by_cases hv : halfBoxBase k v
  · rw [boundaryVertex_eq_wired hv,
      boundaryVertex_eq_wired (show halfBoxBoundary k (.inl ()) from trivial)] at eq
    cases eq
  · rw [boundaryVertex_eq_free hv] at eq
    by_cases cv : halfBoxCore k v
    · rw [boundaryVertex_eq_free (show ¬ halfBoxBoundary k (.inr ⟨v,hv⟩) from not_not_intro cv)] at eq
      exact congrArg Subtype.val (Sum.inr.inj (congrArg Subtype.val (Sum.inr.inj eq)))
    · rw [boundaryVertex_eq_wired (show halfBoxBoundary k (.inr ⟨v,hv⟩) from cv)] at eq
      cases eq

private theorem halfBoxSucc_neighbor {k : ℕ} {u : HalfBoxVertex k}
    (hu : halfBoxCore k u) {v : HalfBoxVertex (k+1)}
    (step : ∀ j, (v j).val ≤ (halfBoxSuccVertex k u j).val+1 ∧
      (halfBoxSuccVertex k u j).val ≤ (v j).val+1) :
    v ∈ Set.range (halfBoxSuccVertex k) := by
  apply (halfBoxSuccVertex_range k v).2
  refine ⟨fun j => ?_,?_⟩
  · have h := hu.1 j
    have unit := step j.castSucc
    simp only [halfBoxSuccVertex,Fin.castSucc_ne_last,ite_false] at unit
    omega
  · have h := hu.2
    have unit := step (Fin.last 3)
    simp only [halfBoxSuccVertex,ite_true,Nat.add_zero] at unit
    omega

private theorem halfBoxSucc_edge_range (k : ℕ) (e : HalfBoxBond (k+1))
    (p : (halfBoxGraph (k+1)).src e ∈ Set.range (halfBoxSuccVertex k))
    (q : (halfBoxGraph (k+1)).dst e ∈ Set.range (halfBoxSuccVertex k)) :
    e ∈ Set.range (halfBoxSuccEmbedding k).edge := by
  obtain ⟨a,hs⟩ := p
  obtain ⟨b,ht⟩ := q
  have move (j : Axis) : (b j).val = (a j).val + if j = e.val.1 then 1 else 0 := by
    have s := congrArg (fun v : HalfBoxVertex (k+1) => (v j).val) hs
    have t := congrArg (fun v : HalfBoxVertex (k+1) => (v j).val) ht
    have step := halfBoxGraph_step e j
    change (a j).val + (if j = Fin.last 3 then 0 else 1) = _ at s
    change (b j).val + (if j = Fin.last 3 then 0 else 1) = _ at t
    omega
  let f : HalfBoxBond k := ⟨(e.val.1,a),by
    have h := move e.val.1
    rw [ite_eq_left rfl] at h
    have upper := (b e.val.1).isLt
    change (a e.val.1).val < halfBoxWidth k e.val.1
    omega⟩
  exact ⟨f, Subtype.ext (Prod.ext rfl hs)⟩

private def halfBoxSuccExposed (k : ℕ) (v : BoundaryVertex (halfBoxBoundary (k+1))) : Prop :=
  ¬ ∃ x, (halfBoxMixedWiredSuccEmbedding k).vertex x = v ∧ ¬ halfBoxBoundary k x

private theorem halfBoxSuccExposed_inside (k : ℕ) (v : BoundaryVertex (halfBoxBase k)) :
    halfBoxSuccExposed k ((halfBoxMixedWiredSuccEmbedding k).vertex v) ↔ halfBoxBoundary k v := by
  let i := halfBoxMixedWiredSuccEmbedding k
  constructor
  · intro h
    by_contra hV
    exact h ⟨v,rfl,hV⟩
  · intro hv
    rintro ⟨w,eq,hw⟩
    exact hw (i.vertex.injective eq ▸ hv)

private theorem halfBoxSuccExposed_edges (k : ℕ) (e : HalfBoxBond (k+1))
    (outside : e ∉ Set.range (halfBoxMixedWiredSuccEmbedding k).edge) :
    halfBoxSuccExposed k ((halfBoxWiredGraph (k+1)).src e) ∧
      halfBoxSuccExposed k ((halfBoxWiredGraph (k+1)).dst e) := by
  let G := halfBoxGraph (k+1)
  let i := halfBoxMixedWiredSuccEmbedding k
  have source (w : HalfBoxVertex (k+1))
      (member : ∃ v, i.vertex v = halfBoxWiredVertex (k+1) w ∧ ¬ halfBoxBoundary k v) :
      ∃ u : HalfBoxVertex k, halfBoxCore k u ∧ halfBoxSuccVertex k u = w := by
    obtain ⟨v,eq,hv⟩ := member
    rcases v with v | v
    · exact (hv trivial).elim
    · have nomark : ¬ halfBoxBase (k+1) (halfBoxSuccVertex k v.val) :=
        fun h => v.property ((halfBoxSuccVertex_onBase k v.val).mp h)
      have core : halfBoxCore k v.val := Classical.not_not.mp hv
      have form : i.vertex (.inr v) = halfBoxWiredVertex (k+1) (halfBoxSuccVertex k v.val) := by
        change boundaryVertex (halfBoxBoundary (k+1)) (.inr ⟨halfBoxSuccVertex k v.val,nomark⟩) = _
        unfold halfBoxWiredVertex
        rw [boundaryVertex_eq_free nomark]
      rw [form] at eq
      exact ⟨v.val,core,(halfBoxWiredVertex_free nomark (halfBoxSuccVertex_core k v.val) eq.symm).symm⟩
  have unit (j : Axis) : ((G.dst e) j).val ≤ ((G.src e) j).val+1 ∧
      ((G.src e) j).val ≤ ((G.dst e) j).val+1 := by
    have h := halfBoxGraph_step e j
    change ((G.dst e) j).val = ((G.src e) j).val + if j = e.val.1 then 1 else 0 at h
    by_cases he : j = e.val.1 <;> simp only [he,ite_true,ite_false] at h <;> omega
  constructor
  · intro touched
    obtain ⟨u,core,eq⟩ := source (G.src e) touched
    have next : G.dst e ∈ Set.range (halfBoxSuccVertex k) :=
      halfBoxSucc_neighbor core (fun j => by simpa only [eq] using unit j)
    exact outside (halfBoxSucc_edge_range k e ⟨u,eq⟩ next)
  · intro touched
    obtain ⟨u,core,eq⟩ := source (G.dst e) touched
    have next : G.src e ∈ Set.range (halfBoxSuccVertex k) :=
      halfBoxSucc_neighbor core (fun j => by simpa only [eq] using And.symm (unit j))
    exact outside (halfBoxSucc_edge_range k e next ⟨u,eq⟩)

/-- Averaging the exterior conditional comparison bounds an increasing local
event by the law with its exposed boundary fully wired. -/
theorem graphEvent_restrict_le_wired {V E W F : Type*}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F] {G : Graph V E} {H : Graph W F}
    (i : G.Embedding H) {p : F → ℝ} (hp : ∀ f, 0 < p f ∧ p f < 1)
    (Q : V → Prop) (P : W → Prop) (compatible : ∀ v, P (i.vertex v) ↔ Q v)
    (hub : W) (hhub : P hub)
    (exposed : ∀ f ∉ Set.range i.edge, P (H.src f) ∧ P (H.dst f))
    (B : Finset E → Prop) (inc : ∀ a b, a ⊆ b → B a → B b) :
    graphEvent H p (B ∘ i.restrict) ≤ graphEvent (G.collapseBoundary Q) (p ∘ i.edge) B := by
  let exterior := (· ∉ Set.range i.edge)
  let observe := restrictTo exterior
  let incl := Function.Embedding.subtype exterior
  let A (ω : Finset F) := B (i.restrict ω)
  let hi := graphEvent (G.collapseBoundary Q) (p ∘ i.edge) B
  have hpₐ : admissible p := fun f => ⟨(hp f).1.le,(hp f).2.le⟩
  have fiber (x : Finset {f // exterior f}) :
      graphEvent H p (fun ω => A ω ∧ observe ω = x) ≤ hi * graphEvent H p (fun ω => observe ω = x) := by
    let D := i.agreesOutside (x.map incl)
    have agree (ω : Finset F) : D ω ↔ observe ω = x := by
      constructor
      · intro hw
        ext f
        rw [mem_restrictTo, hw f.val f.property]
        exact Finset.mem_map' incl
      · intro hw f hf
        have h := Finset.ext_iff.mp hw (⟨f,hf⟩ : {f // exterior f})
        rw [mem_restrictTo] at h
        exact h.trans (Finset.mem_map' incl).symm
    have event_eq : (fun ω => A ω ∧ observe ω = x) = (fun ω => D ω ∧ B (i.restrict ω)) := by
      funext ω
      rw [← agree]
      exact propext and_comm
    have exterior_eq : (fun ω => observe ω = x) = D :=
      funext (fun ω => propext (agree ω).symm)
    rw [event_eq,exterior_eq]
    have nonneg : 0 ≤ graphEvent H p D := by
      unfold graphEvent
      exact Finset.sum_nonneg (fun ω _ => by split; exacts [graphLaw_nonneg H hpₐ ω,le_rfl])
    rcases nonneg.eq_or_lt with hz | hz
    · rw [← hz,mul_zero]
      exact (graphEvent_mono_event H hpₐ (fun _ hw => hw.1)).trans_eq hz.symm
    · exact (div_le_iff₀ hz).mp (graphEvent_restrict_cond_exterior_le_wired
        i hp Q P compatible hub hhub exposed (x.map incl) B inc)
  have pooled := eventMass_inter_le_of_fiber (graphLaw H p) observe A (fun _ => True) hi fiber
  have event_eq : (fun ω => A ω ∧ True) = A := funext (fun _ => and_true _)
  have total : eventMass (graphLaw H p) (fun _ => True) = 1 := by
    simp only [eventMass,ite_true,graphLaw_sum H hpₐ]
  change eventMass (graphLaw H p) (fun ω => A ω ∧ True) ≤
    hi * eventMass (graphLaw H p) (fun _ => True) at pooled
  rw [event_eq,total,mul_one] at pooled
  exact pooled

/-- The fully wired contact occupation decreases with the size. -/
theorem halfBox_wired_contact_antitone {p t : ℝ} (hp : 0 < p ∧ p < 1) (ht : 0 < t ∧ t < 1) :
    Antitone (fun n : ℕ => graphEvent (halfBoxWiredGraph (n+1)) (halfBoxParameter (n+1) p t)
      (fun ω => halfBoxContact (Nat.succ_pos n) ∈ ω)) := by
  apply antitone_nat_of_succ_le
  intro n
  let k := n+1
  let i := halfBoxMixedWiredSuccEmbedding k
  let e := halfBoxContact (Nat.succ_pos n)
  let q := halfBoxParameter (k+1) p t
  let hub : BoundaryVertex (halfBoxBoundary (k+1)) := i.vertex (.inl ())
  have hq (a : HalfBoxBond (k+1)) : 0 < q a ∧ q a < 1 := by
    by_cases ha : a ∈ halfBoxFaceBonds (k+1)
    · simpa only [q,halfBoxParameter,markedParameter,ha,ite_true] using ht
    · simpa only [q,halfBoxParameter,markedParameter,ha,ite_false] using hp
  have compare := graphEvent_restrict_le_wired i hq (halfBoxBoundary k) (halfBoxSuccExposed k)
    (halfBoxSuccExposed_inside k) hub ((halfBoxSuccExposed_inside k _).mpr trivial)
    (halfBoxSuccExposed_edges k) (fun ω => e ∈ ω) (fun _ _ h ha => h ha)
  have param : q ∘ i.edge = halfBoxParameter k p t := halfBoxSucc_p k p t
  have event_eq : (fun ω => e ∈ i.restrict ω) = (fun ω => halfBoxContact (Nat.succ_pos (n+1)) ∈ ω) := by
    funext ω
    rw [i.mem_restrict]
    change ((halfBoxSuccEmbedding k).edge e ∈ ω) = _
    rw [halfBoxSucc_contact (Nat.succ_pos n)]
  rw [param] at compare
  change graphEvent _ q (fun ω => e ∈ i.restrict ω) ≤ _ at compare
  rw [event_eq] at compare
  exact compare

/-- Both contact occupations converge, with the mixed limit given by
the supremum and the fully wired limit by the infimum. -/
theorem tendsto_halfBox_contact_marginals {p t : ℝ} (hp : 0 < p ∧ p < 1) (ht : 0 < t ∧ t < 1) :
    let lo (n : ℕ) := graphEvent (halfBoxMixedGraph (n+1)) (halfBoxParameter (n+1) p t)
      (fun ω => halfBoxContact (Nat.succ_pos n) ∈ ω)
    let hi (n : ℕ) := graphEvent (halfBoxWiredGraph (n+1)) (halfBoxParameter (n+1) p t)
      (fun ω => halfBoxContact (Nat.succ_pos n) ∈ ω)
    Tendsto lo atTop (𝓝 (⨆ n, lo n)) ∧ Tendsto hi atTop (𝓝 (⨅ n, hi n)) := by
  dsimp only
  let lo (n : ℕ) := graphEvent (halfBoxMixedGraph (n+1)) (halfBoxParameter (n+1) p t)
    (fun ω => halfBoxContact (Nat.succ_pos n) ∈ ω)
  let hi (n : ℕ) := graphEvent (halfBoxWiredGraph (n+1)) (halfBoxParameter (n+1) p t)
    (fun ω => halfBoxContact (Nat.succ_pos n) ∈ ω)
  have valid (n : ℕ) : admissible (halfBoxParameter (n+1) p t) :=
    markedParameter_admissible _ (fun _ => ⟨hp.1.le,hp.2.le⟩) ⟨ht.1.le,ht.2.le⟩
  have bounded : BddAbove (Set.range lo) := by
    refine ⟨t,?_⟩
    rintro _ ⟨n,rfl⟩
    have le := graphEvent_occupied_le_parameter (halfBoxMixedGraph (n+1)) (valid n) (halfBoxContact (Nat.succ_pos n))
    exact le.trans_eq (ite_eq_left (halfBoxContact_marked (Nat.succ_pos n)))
  have nonneg : BddBelow (Set.range hi) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    unfold hi graphEvent
    exact Finset.sum_nonneg (fun ω _ => by
      split
      · exact graphLaw_nonneg _ (valid n) ω
      · exact le_rfl)
  exact ⟨tendsto_atTop_ciSup (halfBox_mixed_contact_mono ⟨hp.1.le,hp.2.le⟩ ⟨ht.1.le,ht.2.le⟩) bounded,
    tendsto_atTop_ciInf (halfBox_wired_contact_antitone hp ht) nonneg⟩

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKHalfBoxExhaustion

-- P1 SOURCE PaperA.FKSurfaceHalfBoxGap block
/-
module

public import PaperA.FKHalfBoxBoundaryLaw
public import PaperA.FKSurfaceWiredCrossing

/-! Every marked bond away from the lateral rim is controlled by one
standard half-box contact law, uniformly over the ambient rectangle. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.FK.LocalArmDensity PaperA.NativeCellGap

variable {T L d k : ℕ}

private theorem surfaceFarFace_endpoint (hL : L ≤ T) (hd : d ≤ T) (kd : k ≤ d)
    {e : SurfaceBond T L d} (he : e ∈ surfaceFarFaceBonds T L d k) :
    ∃ (upper : Bool) (u : SurfaceVertex T L d), surfaceNormalFace T d upper u.val ∧
      ((surfaceRectangleGraph T L d).src e = u ∨ (surfaceRectangleGraph T L d).dst e = u) ∧
      SurfaceHalfBoxFits u k := by
  let G := surfaceRectangleGraph T L d
  have far : e ∈ surfaceFaceBonds T L d ∧ e ∉ surfaceEndRimBonds T L d k := by
    simpa only [surfaceFarFaceBonds,Finset.mem_sdiff] using he
  have fit (u : SurfaceVertex T L d) (norim : ¬ surfaceEndRim T L d k u.val) (upper : Bool)
      (face : surfaceNormalFace T d upper u.val) : SurfaceHalfBoxFits u k := by
    have hu : ∀ j : Fin 3, T-L ≤ (u.val j.castSucc).val ∧ (u.val j.castSucc).val ≤ T+L := by
      intro j
      have h := u.property j.castSucc
      simp only [Fin.castSucc_ne_last,ite_false,CubeCoord,nearPort] at h
      omega
    refine ⟨hL,hd,kd,fun j => ⟨?_,?_⟩⟩
    · by_contra! h
      apply norim
      refine ⟨by cases upper; exacts [Or.inl face,Or.inr face],
        ⟨(j,true), hu,surface_normal_bounds u,?_⟩⟩
      change (u.val j.castSucc).val-(T-L) ≤ k
      have lo := (hu j).1
      omega
    · by_contra! h
      apply norim
      refine ⟨by cases upper; exacts [Or.inl face,Or.inr face],
        ⟨(j,false), hu,surface_normal_bounds u,?_⟩⟩
      change T+L-(u.val j.castSucc).val ≤ k
      have hi := (hu j).2
      omega
  obtain ⟨upper,src | dst⟩ := (Finset.mem_filter.mp far.1).2
  · have no : ¬ surfaceEndRim T L d k (G.src e).val := fun h =>
      far.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h⟩)
    exact ⟨upper,G.src e,src,Or.inl rfl,fit (G.src e) no upper src⟩
  · have no : ¬ surfaceEndRim T L d k (G.dst e).val := fun h =>
      far.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h⟩)
    exact ⟨upper,G.dst e,dst,Or.inr rfl,fit (G.dst e) no upper dst⟩

private theorem physical_baseCenter {u : SurfaceVertex T L d}
    (fits : SurfaceHalfBoxFits u k) (upper : Bool) (face : surfaceNormalFace T d upper u.val) :
    ((surfaceHalfBoxVertexEquiv fits upper (halfBoxBaseCenter k)).val) = u := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  rw [surfaceHalfBoxVertexEquiv_coord]
  induction j using Fin.lastCases with
  | last =>
    have depth := fits.depth_le
    change (u.val (Fin.last 3)).val = (if upper then T+d else T-d) at face
    rw [face]
    cases upper <;> simp only [surfaceHalfBoxMin,surfaceHalfBoxReflect,halfBoxPosition,halfBoxWidth,
      halfBoxBaseCenter,Fin.val_mk,ite_true,ite_false,Bool.false_eq_true,true_and,false_and] <;> omega
  | cast j =>
    have h := (fits.clearance j).1
    simp only [surfaceHalfBoxMin,surfaceHalfBoxReflect,halfBoxPosition,halfBoxBaseCenter,
      Fin.val_mk,Fin.castSucc_ne_last,ite_false,and_false]
    omega

private theorem surfaceHalfBoxContact_physical {u : SurfaceVertex T L d}
    (fits : SurfaceHalfBoxFits u k) (hk : 0 < k) (upper : Bool)
    (face : surfaceNormalFace T d upper u.val) (e : SurfaceBond T L d)
    (touches : (surfaceRectangleGraph T L d).src e = u ∨ (surfaceRectangleGraph T L d).dst e = u)
    (normal : e.val.val.1 = Fin.last 3) :
    ((surfaceHalfBoxRelabel fits upper).edge (halfBoxContact hk)).val = e := by
  let f := surfaceHalfBoxPhysicalBond fits upper (halfBoxContact hk)
  change f.val.val = e
  have axis : f.val.val.val.val.1 = Fin.last 3 := f.property.1
  let H := surfaceRectangleGraph T L d
  let height (v : SurfaceVertex T L d) := (v.val (Fin.last 3)).val
  have step : height (H.dst e) = height (H.src e) + 1 := by
    change ((boxGraph T).dst e.val (Fin.last 3)).val =
      ((boxGraph T).src e.val (Fin.last 3)).val + 1
    rw [boxGraph_dst_val,normal,ite_eq_left rfl]
    rfl
  have orient : height u = (if upper then T+d else T-d) := face
  have center := physical_baseCenter fits upper face
  cases upper with
  | false =>
    have hs : H.src f.val.val = u := by
      have loc := f.property.2.1
      change (surfaceHalfBoxGraph u k false).src f.val = _ at loc
      have h : ¬ surfaceHalfBoxReflect false (Fin.last 3) := by simp [surfaceHalfBoxReflect]
      change (surfaceHalfBoxGraph u k false).src f.val = surfaceHalfBoxVertexEquiv fits false
          (if surfaceHalfBoxReflect false (Fin.last 3) then (halfBoxGraph k).dst (halfBoxContact hk)
            else halfBoxBaseCenter k) at loc
      rw [ite_eq_right h] at loc
      exact (congrArg (fun v : SurfaceHalfBoxVertex u k false => v.val) loc).trans center
    have actual : H.src e = u := by
      rcases touches with h | h
      · exact h
      · rw [h] at step
        have lo : T-d ≤ height (H.src e) := (surface_normal_bounds (H.src e)).1
        change height u = T-d at orient
        omega
    exact Subtype.ext (Subtype.ext (Prod.ext (axis.trans normal.symm)
      (congrArg (fun v : SurfaceVertex T L d => v.val) (hs.trans actual.symm))))
  | true =>
    have ht : H.dst f.val.val = u := by
      have loc := f.property.2.2
      change (surfaceHalfBoxGraph u k true).dst f.val = surfaceHalfBoxVertexEquiv fits true
          (if surfaceHalfBoxReflect true (Fin.last 3) then halfBoxBaseCenter k
            else (halfBoxGraph k).dst (halfBoxContact hk)) at loc
      rw [ite_eq_left (show surfaceHalfBoxReflect true (Fin.last 3) from ⟨rfl,rfl⟩)] at loc
      exact (congrArg (fun v : SurfaceHalfBoxVertex u k true => v.val) loc).trans center
    have actual : H.dst e = u := by
      rcases touches with h | h
      · rw [h] at step
        have hi : height (H.dst e) ≤ T+d := (surface_normal_bounds (H.dst e)).2
        change height u = T+d at orient
        omega
      · exact h
    exact surfaceBond_eq_of_axis_dst (axis.trans normal.symm) (ht.trans actual.symm)

private theorem occupied_eq_parameter_of_loop {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) {p : E → ℝ} (hp : admissible p) (e : E) (loop : G.src e = G.dst e) :
    graphEvent G p (fun ω => e ∈ ω) = p e := by
  have factor := StaticWinding.closing_bond_probability_eq G p e (fun _ => True) (by
    intro ω _ _
    rw [loop])
  have total : graphEvent G p (fun _ => True) = 1 := by
    simp only [graphEvent,ite_true,graphLaw_sum G hp]
  change graphEvent G p (fun ω => True ∧ e ∈ ω) =
    p e * graphEvent G p (fun _ => True) at factor
  have event_eq : (fun ω : Finset E => True ∧ e ∈ ω) = (fun ω => e ∈ ω) :=
    funext (fun _ => true_and _)
  simpa only [event_eq,total,mul_one] using factor

private theorem tangent_loop {u : SurfaceVertex T L d} {upper : Bool}
    (f : SurfaceHalfBoxBond u k upper) (face : surfaceNormalFace T d upper u.val)
    (touches : (surfaceRectangleGraph T L d).src f.val = u ∨ (surfaceRectangleGraph T L d).dst f.val = u)
    (tangent : f.val.val.val.1 ≠ Fin.last 3) :
    (surfaceHalfBoxMixedGraph u k upper).src f = (surfaceHalfBoxMixedGraph u k upper).dst f := by
  let G := surfaceRectangleGraph T L d
  let height (v : SurfaceVertex T L d) := (v.val (Fin.last 3)).val
  have step : height (G.dst f.val) = height (G.src f.val) := by
    change ((boxGraph T).dst f.val.val (Fin.last 3)).val =
      ((boxGraph T).src f.val.val (Fin.last 3)).val
    rw [boxGraph_dst_val,ite_eq_right (Ne.symm tangent),Nat.add_zero]
    rfl
  have h : height u = (if upper then T+d else T-d) := face
  have edges : surfaceNormalFace T d upper (G.src f.val).val ∧
      surfaceNormalFace T d upper (G.dst f.val).val := by
    change height (G.src f.val) = _ ∧ height (G.dst f.val) = _
    rcases touches with eq | eq
    · rw [step,eq]
      exact ⟨h,h⟩
    · rw [← step,eq]
      exact ⟨h,h⟩
  have hs : surfaceHalfBoxBase u k upper ((surfaceHalfBoxGraph u k upper).src f) := by
    cases upper
    · exact Or.inl edges.1
    · exact Or.inr edges.1
  have ht : surfaceHalfBoxBase u k upper ((surfaceHalfBoxGraph u k upper).dst f) := by
    cases upper
    · exact Or.inl edges.2
    · exact Or.inr edges.2
  change boundaryVertex (surfaceHalfBoxBase u k upper) ((surfaceHalfBoxGraph u k upper).src f) =
    boundaryVertex (surfaceHalfBoxBase u k upper) ((surfaceHalfBoxGraph u k upper).dst f)
  rw [boundaryVertex_eq_wired hs,boundaryVertex_eq_wired ht]

/-- Every far marked bond in the physical rectangle has an occupation drop
bounded by the same normalized contact gap. Tangential face bonds are loops. -/
theorem surfaceFarFace_occupationDrop_le {r : ℕ} (hL : L ≤ T) (hd : d ≤ T)
    (hr : 0 < r) (sep : r+(k+1) < d)
    {p t : ℝ} (hp : 0 < p ∧ p < 1) (ht : 0 < t ∧ t < p)
    {e : SurfaceBond T L d} (he : e ∈ surfaceFarFaceBonds T L d (k+1)) :
    occupationDrop (surfaceMixedGraph T L d)
      (markedParameter (surfaceFaceBonds T L d) (fun _ => p) t)
      (surfaceInnerFailure T L (by omega : r ≤ d)) e ≤ halfBoxOccupationGap k p t := by
  obtain ⟨upper,u,face,touch,fits⟩ := surfaceFarFace_endpoint hL hd (by omega) he
  let q := markedParameter (surfaceFaceBonds T L d) (fun _ => p) t
  have hq (f : SurfaceBond T L d) : 0 < q f ∧ q f < 1 := by
    by_cases h : f ∈ surfaceFaceBonds T L d
    · simpa only [q,markedParameter,h,ite_true] using And.intro ht.1 (ht.2.trans hp.2)
    · simpa only [q,markedParameter,h,ite_false] using hp
  let hk := Nat.succ_pos k
  by_cases normal : e.val.val.1 = Fin.last 3
  · let f := (surfaceHalfBoxRelabel fits upper).edge (halfBoxContact hk)
    have heq : f.val = e := surfaceHalfBoxContact_physical fits hk upper face e touch normal
    have bound := surfaceHalfBox_occupationDrop_le (u := u) hk hr hd sep upper hq f
    rw [heq,surfaceHalfBox_occupationGap_eq fits upper p t] at bound
    exact bound
  · obtain ⟨f,hf⟩ := surfaceHalfBox_bond_of_faceEndpoint hk fits.depth_le upper face e touch
    have bound := surfaceHalfBox_occupationDrop_le (u := u) hk hr hd sep upper hq f
    rw [hf] at bound
    have loop := tangent_loop f face (by simpa only [hf] using touch) (by simpa only [hf] using normal)
    let G := surfaceHalfBoxMixedGraph u (k+1) upper
    let P := surfaceHalfBoxBoundary u (k+1) upper
    let K := q ∘ (Subtype.val : SurfaceHalfBoxBond u (k+1) upper → SurfaceBond T L d)
    have hK : admissible K := fun a => ⟨(hq a.val).1.le,(hq a.val).2.le⟩
    have wired_loop : (G.collapseBoundary P).src f = (G.collapseBoundary P).dst f :=
      congrArg (boundaryVertex P) loop
    change _ ≤ graphEvent (G.collapseBoundary P) K (fun ω => f ∈ ω) -
      graphEvent G K (fun ω => f ∈ ω) at bound
    rw [occupied_eq_parameter_of_loop _ hK f wired_loop,occupied_eq_parameter_of_loop _ hK f loop,
      sub_self] at bound
    exact bound.trans (halfBoxOccupationGap_bounds k ⟨hp.1.le,hp.2.le⟩ ⟨ht.1.le,(ht.2.trans hp.2).le⟩).1

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKSurfaceHalfBoxGap

-- P1 SOURCE PaperA.FKSurfaceLateralCount block
/-
module

public import PaperA.IsingXiBoxOffsets

/-! Count the lateral strips of a centered four-dimensional rectangle
using the actual lattice-box vertex labels. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical

/-- A strip of width `w` inside one lateral face. The three tangential
directions are the first three coordinates, with the last coordinate normal. -/
def surfaceLateralStrip (T L d w : ℕ) (k : Fin 3 × Bool) (v : BoxVertex T) : Prop :=
  (∀ j : Fin 3, T-L ≤ (v j.castSucc).val ∧ (v j.castSucc).val ≤ T+L) ∧
  (T-d ≤ (v (Fin.last 3)).val ∧ (v (Fin.last 3)).val ≤ T+d) ∧
  (if k.2 then (v k.1.castSucc).val-(T-L) else T+L-(v k.1.castSucc).val) ≤ w

theorem surfaceLateralStrip_zero_iff {T L d : ℕ} (k : Fin 3 × Bool) (v : BoxVertex T) :
    surfaceLateralStrip T L d 0 k v ↔
      (∀ j : Fin 3, T-L ≤ (v j.castSucc).val ∧ (v j.castSucc).val ≤ T+L) ∧
      (T-d ≤ (v (Fin.last 3)).val ∧ (v (Fin.last 3)).val ≤ T+d) ∧
      (v k.1.castSucc).val = (if k.2 then T-L else T+L) := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    have bounds := h.1 k.1
    have depth := h.2.2
    cases side : k.2 <;> simp only [side,Bool.false_eq_true,ite_false,ite_true] at depth ⊢ <;> omega
  · rintro ⟨inside,normal,onFace⟩
    refine ⟨inside,normal,?_⟩
    cases side : k.2 <;> simp only [side,Bool.false_eq_true,ite_false,ite_true] at onFace ⊢ <;> omega

/-- Each lateral strip has at most `w+1` layers, each with two
tangential coordinates and one normal coordinate. -/
theorem surfaceLateralStrip_card_le {T L d : ℕ} (hL : L ≤ T) (hd : d ≤ T)
    (w : ℕ) (k : Fin 3 × Bool) :
    Fintype.card {v : BoxVertex T // surfaceLateralStrip T L d w k v} ≤
      (w+1)*(2*L+1)^2*(2*d+1) := by
  let S := {v : BoxVertex T // surfaceLateralStrip T L d w k v}
  let C := Fin (w+1) × (Fin 2 → Fin (2*L+1)) × Fin (2*d+1)
  let normal (v : S) : Fin (2*d+1) :=
    ⟨(v.val (Fin.last 3)).val-(T-d), by
      have h := v.property.2.1
      omega⟩
  let along (v : S) (j : Fin 2) : Fin (2*L+1) :=
    ⟨(v.val (k.1.succAbove j).castSucc).val-(T-L), by
      have h := v.property.1 (k.1.succAbove j)
      omega⟩
  let depth (v : S) : Fin (w+1) :=
    ⟨if k.2 then (v.val k.1.castSucc).val-(T-L) else T+L-(v.val k.1.castSucc).val,
      Nat.lt_succ_of_le v.property.2.2⟩
  let code (v : S) : C := (depth v,along v,normal v)
  have injective : Function.Injective code := by
    intro a b eq
    apply Subtype.ext
    funext j
    apply Fin.ext
    induction j using Fin.lastCases with
    | last =>
      have h := congrArg (fun c : C => c.2.2.val) eq
      change (a.val (Fin.last 3)).val-(T-d) = (b.val (Fin.last 3)).val-(T-d) at h
      have ha := a.property.2.1.1
      have hb := b.property.2.1.1
      change (a.val (Fin.last 3)).val = (b.val (Fin.last 3)).val
      omega
    | cast j =>
      have ha := a.property.1 j
      have hb := b.property.1 j
      by_cases position : j = k.1
      · subst j
        have h := congrArg (fun c : C => c.1.val) eq
        change (if k.2 then (a.val k.1.castSucc).val-(T-L) else T+L-(a.val k.1.castSucc).val) =
          (if k.2 then (b.val k.1.castSucc).val-(T-L) else T+L-(b.val k.1.castSucc).val) at h
        split at h <;> omega
      · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq position
        have h := congrArg (fun c : C => (c.2.1 i).val) eq
        change (a.val (k.1.succAbove i).castSucc).val-(T-L) =
          (b.val (k.1.succAbove i).castSucc).val-(T-L) at h
        omega
  have size := Fintype.card_le_of_injective code injective
  simpa [S,C,Fintype.card_prod,Fintype.card_fun,Nat.mul_assoc] using size

/-- The union of the six lateral strips, including possible intersections
at the corners. With width zero this counts the lateral boundary. -/
theorem surfaceLateralRim_card_le {T L d : ℕ} (hL : L ≤ T) (hd : d ≤ T) (w : ℕ) :
    Fintype.card {v : BoxVertex T // ∃ k, surfaceLateralStrip T L d w k v} ≤
      6*(w+1)*(2*L+1)^2*(2*d+1) := by
  let S := {v : BoxVertex T // ∃ k, surfaceLateralStrip T L d w k v}
  let faces (k : Fin 3 × Bool) := {v : BoxVertex T // surfaceLateralStrip T L d w k v}
  let code (v : S) : (k : Fin 3 × Bool) × faces k :=
    ⟨Classical.choose v.property, v.val, Classical.choose_spec v.property⟩
  have injective : Function.Injective code := by
    intro a b eq
    exact Subtype.ext (congrArg (fun v : (k : Fin 3 × Bool) × faces k => v.2.val) eq)
  apply (Fintype.card_le_of_injective code injective).trans
  rw [Fintype.card_sigma]
  calc
    (∑ k : Fin 3 × Bool, Fintype.card (faces k)) ≤
      ∑ _k : Fin 3 × Bool, (w+1)*(2*L+1)^2*(2*d+1) :=
      Finset.sum_le_sum (fun k _ => surfaceLateralStrip_card_le hL hd w k)
    _ = _ := by simp [Nat.mul_assoc]

/-- At aspect ratio at most `δ`, the lateral boundary contributes
at most `162 δ L³` vertices. -/
theorem surfaceLateralRim_card_le_surfaceOrder {T L d : ℕ} (hL : L ≤ T) (hd : d ≤ T)
    {δ : ℝ} (hL₁ : 1 ≤ L) (scale : 1 ≤ δ*(L : ℝ)) (aspect : (d : ℝ) ≤ δ*(L : ℝ)) :
    (Fintype.card {v : BoxVertex T // ∃ k, surfaceLateralStrip T L d 0 k v} : ℝ) ≤
      162*δ*(L : ℝ)^3 := by
  have sites := surfaceLateralRim_card_le hL hd 0
  have hsites : (Fintype.card {v : BoxVertex T // ∃ k, surfaceLateralStrip T L d 0 k v} : ℝ) ≤
      6*(2*(L : ℝ)+1)^2*(2*(d : ℝ)+1) := by
    exact_mod_cast (show Fintype.card {v : BoxVertex T // ∃ k, surfaceLateralStrip T L d 0 k v} ≤
      6*(2*L+1)^2*(2*d+1) by simpa using sites)
  have hwidth : 2*(L : ℝ)+1 ≤ 3*(L : ℝ) := by
    linarith [show (1:ℝ) ≤ L by exact_mod_cast hL₁]
  have hheight : 2*(d : ℝ)+1 ≤ 3*(δ*(L : ℝ)) := by linarith
  have harea := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(L : ℝ)+1) hwidth 2
  calc
    _ ≤ 6*(2*(L : ℝ)+1)^2*(2*(d : ℝ)+1) := hsites
    _ ≤ 6*(3*(L : ℝ))^2*(3*(δ*(L : ℝ))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left harea (by norm_num)) hheight (by positivity) (by positivity)
    _ = _ := by ring

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKSurfaceLateralCount

-- P1 SOURCE PaperA.GibbsRegionalAmplifiedColumn block
/-
module

public import PaperA.GibbsRegionalTraceDecomposition

/-! The finite logical column bound extends to arbitrary references with
the square of the logical dimension. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator
open Matrix PaperA.TraceNorm PaperA.DiamondNorm

variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R]

omit [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] in
theorem matrixUnit_opNorm_le_one (i j : I) : ‖Matrix.single i j (1 : ℂ)‖ ≤ 1 := by
  apply isContraction_norm_le_one
  have gram : (Matrix.single i j (1 : ℂ))ᴴ * Matrix.single i j 1 = Matrix.single j j 1 := by
    simp [Matrix.conjTranspose_single]
  rw [IsContraction,gram]
  let d : I → ℂ := fun k => if k = j then 0 else 1
  have diag : 1 - Matrix.single j j (1 : ℂ) = Matrix.diagonal d := by
    ext a b
    by_cases h : a = b
    · subst b
      by_cases hj : a = j
      · subst a; simp [Matrix.single_apply,d]
      · simp [Matrix.single_apply,d,hj,Ne.symm hj]
    · have hnot : ¬ (j = a ∧ j = b) := fun he => h (he.1.symm.trans he.2)
      simp [h,hnot]
  rw [diag]
  exact Matrix.PosSemidef.diagonal (fun k => by unfold d; split <;> simp)

omit [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq R] in
theorem sum_vectorLength_reference_le (u : I × R → ℂ) :
    (∑ i : I, vectorLength (fun r : R => u (i,r))) ≤
      Real.sqrt (Fintype.card I : ℝ) * vectorLength u := by
  calc
    _ = ∑ i : I, 1 * vectorLength (fun r : R => u (i,r)) := by simp
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : I => 1)
      (fun i => vectorLength (fun r : R => u (i,r)))
    _ = _ := by
      simp only [one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
        vectorLength_sq]
      congr 1
      unfold vectorLength
      rw [Fintype.sum_prod_type]

omit [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R] in
private theorem dyad_sum_system_blocks (u v : I × R → ℂ) :
    dyad u v = ∑ p : I × I, Matrix.single p.1 p.2 (1 : ℂ) ⊗ₖ
      dyad (fun r : R => u (p.1,r)) (fun r : R => v (p.2,r)) := by
  ext i j
  rw [Matrix.sum_apply,Finset.sum_eq_single (i.1,j.1)]
  · simp [dyad,Matrix.vecMulVec_apply]
  · intro p _ hp
    have h : ¬ (p.1 = i.1 ∧ p.2 = j.1) := fun h => hp (Prod.ext h.1 h.2)
    rw [Matrix.kronecker_apply,Matrix.single_apply,ite_eq_right h,zero_mul]
  · simp

theorem traceNorm_amplify_le_dim_mul_of_matrixUnit_norm
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) {B : ℝ} (hB : 0 ≤ B)
    (column : ∀ i j, traceNorm (F (Matrix.single i j 1)) ≤ B)
    (Y : Matrix (I × R) (I × R) ℂ) :
    traceNorm (amplify R F Y) ≤ (Fintype.card I : ℝ) * B * traceNorm Y := by
  have rankOne (u v : I × R → ℂ) :
      traceNorm (amplify R F (dyad u v)) ≤ (Fintype.card I : ℝ) * B *
        (vectorLength u * vectorLength v) := by
    let a (i : I) := vectorLength (fun r : R => u (i,r))
    let b (i : I) := vectorLength (fun r : R => v (i,r))
    have ha : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun _ _ => vectorLength_nonneg _
    have hb : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun _ _ => vectorLength_nonneg _
    have hA := sum_vectorLength_reference_le u
    have hV := sum_vectorLength_reference_le v
    change (∑ i, a i) ≤ Real.sqrt (Fintype.card I : ℝ) * vectorLength u at hA
    change (∑ i, b i) ≤ Real.sqrt (Fintype.card I : ℝ) * vectorLength v at hV
    rw [dyad_sum_system_blocks,map_sum]
    simp only [amplify_kronecker]
    calc
      _ ≤ ∑ p : I × I, traceNorm (F (Matrix.single p.1 p.2 1) ⊗ₖ
          dyad (fun r : R => u (p.1,r)) (fun r : R => v (p.2,r))) := traceNorm_sum_le _ _
      _ ≤ ∑ p : I × I, B * (a p.1 * b p.2) := by
        apply Finset.sum_le_sum
        intro p _
        exact (traceNorm_kronecker_dyad_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (column p.1 p.2)
            (mul_nonneg (vectorLength_nonneg _) (vectorLength_nonneg _)))
      _ = B * ((∑ i, a i) * (∑ i, b i)) := by
        rw [← Finset.mul_sum,Fintype.sum_prod_type]
        simp only [← Finset.mul_sum,← Finset.sum_mul]
      _ ≤ B * ((Real.sqrt (Fintype.card I : ℝ) * vectorLength u) *
          (Real.sqrt (Fintype.card I : ℝ) * vectorLength v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA hV hb
          (mul_nonneg (Real.sqrt_nonneg _) (vectorLength_nonneg _))) hB
      _ = _ := by
        rw [show B * ((Real.sqrt (Fintype.card I : ℝ) * vectorLength u) *
            (Real.sqrt (Fintype.card I : ℝ) * vectorLength v)) =
          Real.sqrt (Fintype.card I : ℝ)^2 * B * (vectorLength u * vectorLength v) by ring,
          Real.sq_sqrt (by positivity)]
  obtain ⟨u,v,hY,hBudget⟩ := exists_dyad_decomposition Y
  conv_lhs => rw [hY,map_sum]
  rw [← hBudget, Finset.mul_sum]
  exact (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => rankOne (u k) (v k))

/-- If every operator-norm-one divided column has drift at most B,
then arbitrary references cost exactly the square of the system dimension. -/
theorem traceNorm_amplify_le_dim_sq_of_normalized_column [Nonempty I]
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) {B : ℝ} (hB : 0 ≤ B)
    (column : ∀ A : Matrix I I ℂ, ‖A‖ ≤ 1 →
      traceNorm (F ((1 / (Fintype.card I : ℂ)) • A)) ≤ B)
    (Y : Matrix (I × R) (I × R) ℂ) :
    traceNorm (amplify R F Y) ≤ (Fintype.card I : ℝ)^2 * B * traceNorm Y := by
  have hdim : (Fintype.card I : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I).ne'
  have scaled (i j : I) :
      traceNorm (F (Matrix.single i j 1)) ≤ (Fintype.card I : ℝ) * B := by
    let A : Matrix I I ℂ := Matrix.single i j 1
    have h := column A (matrixUnit_opNorm_le_one i j)
    have recover : (Fintype.card I : ℂ) • F ((1/(Fintype.card I : ℂ)) • A) = F A := by
      rw [map_smul,smul_smul,mul_one_div_cancel hdim,one_smul]
    change traceNorm (F A) ≤ _
    rw [← recover,traceNorm_smul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h := traceNorm_amplify_le_dim_mul_of_matrixUnit_norm F
    (mul_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ)) hB) scaled Y
  convert h using 1
  ring

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalAmplifiedColumn

-- P1 SOURCE PaperA.GibbsRegionalNativeLocalExponential block
/-
module

public import PaperA.GibbsRegionalNativeLocalMemory
public import PaperA.GibbsRegionalLindbladFlow
public import PaperA.NativeCodeIsometry
public import PaperA.PauliDiamondNorm

/-! The physical local-bath theorem evaluated at the actual exponential
of the native generator, with both thermal-frame readouts. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical Matrix
open Matrix PaperA.DiamondNorm PaperA.QuantumChannels PaperA.PauliDiamondNorm PaperA.NativeChecks
open PaperA.Cubical PaperA.FK.Torus PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.CompletePauliLift
open PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

theorem NativeRegionalBath.exponential_isChannel {hL : 5 ≤ L} {r : ℕ}
    {wX wZ : Edge (Fin L) → ℝ} {ι : Type*} [Fintype ι]
    (B : NativeRegionalBath hL r wX wZ ι) {t : ℝ} (ht : 0 ≤ t) :
    IsChannel (linearExponential B.generator t) := by
  have hermitian : (nativeHamiltonian hL wX wZ)ᴴ = nativeHamiltonian hL wX wZ := by
    unfold nativeHamiltonian
    simp [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,stabilizerFactor,
      Matrix.conjTranspose_add,Matrix.conjTranspose_neg,nativeStabilizerCheck_selfAdjoint]
  apply regionalGeneratorLinear_exponential_isChannel _ _ _ ?_ B.correction_hermitian ht
  rw [Matrix.conjTranspose_add,hermitian,B.stabilizer_hermitian]

def NativeRegionalBath.evolution {hL : 5 ≤ L} {r : ℕ}
    {wX wZ : Edge (Fin L) → ℝ} {ι : Type*} [Fintype ι]
    (B : NativeRegionalBath hL r wX wZ ι) : AmplifiedEvolution (PhysicalConfig (L := L)) :=
  exponentialEvolutionOfChannels B.generator (fun _ ht => B.exponential_isChannel ht)

/-- The exact bad-mass bound uses the physical geometry and total
stationarity at finite size, for both readouts. -/
theorem native_local_gibbs_memory_exponential_bad_mass (hL : 5 ≤ L)
    {r : ℕ} (hSize : 2*r+4 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    {wX wZ : Edge (Fin L) → ℝ} {ι : Type*} [Fintype ι]
    (B : NativeRegionalBath hL r wX wZ ι) {t : ℝ} (ht : 0 ≤ t) :
    let F := canonicalRegionalFrame hL V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let T := linearExponential B.generator t
    let exactBound := 4096 * t * B.strength * regionalBadWeight wX wZ (regionalCutoff L r)
    diamondNorm (T.comp E - E) ≤ min 2 exactBound ∧
    diamondNorm (D.comp (T.comp E) - LinearMap.id) ≤ min 2 exactBound := by
  let F := canonicalRegionalFrame hL V hV hCode
  let q := syndromeGibbsLaw wX wZ
  let E := thermalEncoderKrausMap F q
  let D := thermalDecoderMap F
  let pB := regionalBadWeight wX wZ (regionalCutoff L r)
  have cut := (regionalCutoff_bounds L r hSize).1
  have drift := diamondNorm_evolution_drift E B.generator B.evolution.atTime
    B.evolution.initial B.evolution.derivative B.evolution.contraction
    (fun d Y => traceNorm_amplify_thermalEncoderKrausMap F q Y)
    (4096 * B.strength * pB) t ht
    (fun d Y hY => native_regional_reference_drift hL _ cut V hV hCode B d Y hY)
  change diamondNorm ((linearExponential B.generator t).comp E - E) ≤
    min 2 (t * (4096 * B.strength * pB)) at drift
  have hphys : diamondNorm ((linearExponential B.generator t).comp E - E) ≤
      min 2 (4096 * t * B.strength * pB) := by
    convert drift using 2
    ring
  exact ⟨hphys, diamondNorm_recovery_le E D (linearExponential B.generator t)
    (thermalDecoderMap_comp_thermalEncoderKrausMap F q)
    (fun d Y => traceNorm_amplify_thermalDecoderMap F Y) _ hphys⟩

theorem exists_regional_code_frame (hL : 5 ≤ L) :
    ∃ V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome := by
  obtain ⟨V,hV,hfixed⟩ := exists_nativeCodeIsometry hL
  exact ⟨V,hV,code_isometry_mul_adjoint hL V hV hfixed⟩


theorem native_local_gibbs_memory_exponential_of_finite_certificate (hL : 5 ≤ L)
    {r R : ℕ} (hSize : 2*r+4 ≤ L)
    {w α : ℝ} (hw : 0 ≤ w) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (cert : PaperA.Ising.Torus.FiniteCertificate L w R α)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    {wX wZ : Edge (Fin L) → ℝ}
    (hX : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wX e)
    (hZ : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wZ e)
    {ι : Type*} [Fintype ι] (B : NativeRegionalBath hL r wX wZ ι)
    {J t : ℝ} (hJ : 0 ≤ J) (ht : 0 ≤ t) (hStrength : B.strength ≤ J * (L : ℝ)^4) :
    let F := canonicalRegionalFrame hL V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let T := linearExponential B.generator t
    let exactBound := 4096 * t * B.strength * regionalBadWeight wX wZ (regionalCutoff L r)
    let lam := isingDecay α R
    let envelope := 4096 * regionalTailConstant α lam r * J * t * (L : ℝ)^8 *
      Real.exp (-(lam * L / 8))
    diamondNorm (T.comp E - E) ≤ min 2 exactBound ∧
    diamondNorm (T.comp E - E) ≤ min 2 envelope ∧
    diamondNorm (D.comp (T.comp E) - LinearMap.id) ≤ min 2 envelope :=
  native_local_gibbs_memory_of_finite_certificate hL hSize hw hα hα1 hR cert
    V hV hCode hX hZ B B.evolution rfl hJ ht hStrength

/-- The uniform Ising certificate and the two memory bounds, including
the original constants, given free-limit subcritical decay. -/
theorem native_local_gibbs_memory_exponential_of_free_decay (hL₅ : 5 ≤ L)
    {r : ℕ} {w : ℝ} (hw : 0 < w) (decay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hL : max (startingSize (nativeRegionalCertificateRadius hw decay)) (2*r+4) ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL₅ zeroSyndrome)
    {wX wZ : Edge (Fin L) → ℝ}
    (hX : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wX e)
    (hZ : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wZ e)
    {ι : Type*} [Fintype ι] (B : NativeRegionalBath hL₅ r wX wZ ι)
    {J t : ℝ} (hJ : 0 ≤ J) (ht : 0 ≤ t) (hStrength : B.strength ≤ J * (L : ℝ)^4) :
    let F := canonicalRegionalFrame hL₅ V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let T := linearExponential B.generator t
    let exactBound := 4096 * t * B.strength * regionalBadWeight wX wZ (regionalCutoff L r)
    let α := cubeCoefficient (Real.exp (-w)) (nativeRegionalCertificateRadius hw decay)
    let lam := isingDecay α (radiusParameter (nativeRegionalCertificateRadius hw decay))
    let envelope := 4096 * regionalTailConstant α lam r * J * t * (L : ℝ)^8 *
      Real.exp (-(lam * L / 8))
    diamondNorm (T.comp E - E) ≤ min 2 exactBound ∧
    diamondNorm (T.comp E - E) ≤ min 2 envelope ∧
    diamondNorm (D.comp (T.comp E) - LinearMap.id) ≤ min 2 envelope :=
  native_local_gibbs_memory_of_free_decay hL₅ hw decay hL V hV hCode hX hZ B B.evolution rfl
    hJ ht hStrength

theorem native_local_gibbs_memory_exponential_of_seven_activity_lt_one (hL₅ : 5 ≤ L)
    {r : ℕ} {w : ℝ} (hw : 0 < w) (hsmall : 7 * Real.exp (-w) < 1)
    (hL : max (startingSize (nativeRegionalCertificateRadius hw
      (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos (-w)) hsmall))) (2*r+4) ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL₅ zeroSyndrome)
    {wX wZ : Edge (Fin L) → ℝ}
    (hX : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wX e)
    (hZ : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wZ e)
    {ι : Type*} [Fintype ι] (B : NativeRegionalBath hL₅ r wX wZ ι)
    {J t : ℝ} (hJ : 0 ≤ J) (ht : 0 ≤ t) (hStrength : B.strength ≤ J * (L : ℝ)^4) :
    let F := canonicalRegionalFrame hL₅ V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let T := linearExponential B.generator t
    let exactBound := 4096 * t * B.strength * regionalBadWeight wX wZ (regionalCutoff L r)
    let decay := freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos (-w)) hsmall
    let α := cubeCoefficient (Real.exp (-w)) (nativeRegionalCertificateRadius hw decay)
    let lam := isingDecay α (radiusParameter (nativeRegionalCertificateRadius hw decay))
    let envelope := 4096 * regionalTailConstant α lam r * J * t * (L : ℝ)^8 *
      Real.exp (-(lam * L / 8))
    diamondNorm (T.comp E - E) ≤ min 2 exactBound ∧
    diamondNorm (T.comp E - E) ≤ min 2 envelope ∧
    diamondNorm (D.comp (T.comp E) - LinearMap.id) ≤ min 2 envelope :=
  native_local_gibbs_memory_exponential_of_free_decay hL₅ hw
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos (-w)) hsmall)
    hL V hV hCode hX hZ B
    hJ ht hStrength

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalNativeLocalExponential

-- P1 SOURCE PaperA.GibbsRegionalNativeWorstLifetime block
/-
module

public import PaperA.GibbsRegionalLifetimeEnvelope
public import PaperA.GibbsRegionalWorstNativeReadout
public import PaperA.RelayPaperStrictCold

/-! The worst normalized regional lifetime has a two-sided exponential
order. The lower interval uses the finite Ising certificate. Admission
of a complete native heat bath suffices for the upper order. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped ENNReal Topology Matrix
open Filter PaperA.Targets PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.DiamondNorm PaperA.AllDecoderConverse PaperA.LowTemperature PaperA.CompletePauliLift
open PaperA.Ising.Xi

theorem normalized_regional_uniform_error_of_free_decay (H : RegionalLifetimeFamily)
    (r : ℕ) {w J : ℝ} (hw : 0 < w) (hJ : 0 ≤ J)
    (decay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    ∃ C > 0, ∃ c > 0, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L)
      (B : NormalizedRegionalBath hL r w J) (X : Readout) (t : ℝ), 0 ≤ t →
        normalizedRegionalError hL (H L hL) B X t ≤
          C*J*t*(L : ℝ)^8*Real.exp (-(c*(L : ℝ))) := by
  let cert := nativeFirstCrossing hw (Real.exp_pos (-w)) le_rfl decay
  let α := cubeCoefficient (Real.exp (-w)) cert.radius
  let R := radiusParameter cert.radius
  let lam := isingDecay α R
  let C := 4096 * regionalTailConstant α lam r
  have ha : 0 < α := (by positivity : 0 < Real.exp (-w)/2).trans_le cert.alpha_low
  have ha' : α < 1 := cert.alpha_high.trans_lt (by norm_num)
  have hR : 0 < R := by dsimp [R,radiusParameter]; omega
  have hl : 0 < lam := isingDecay_pos ha ha' hR
  have hC : 0 < C := by dsimp [C,regionalTailConstant]; positivity
  refine ⟨C,hC,lam/8,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max (startingSize cert.radius) (2*r+4))] with L size
  intro _ hL B X t ht
  let F := H L hL
  have eqsize : max (startingSize (nativeRegionalCertificateRadius hw decay)) (2*r+4) ≤ L := size
  have hm := native_local_gibbs_memory_exponential_of_free_decay hL hw decay eqsize
    F.basis F.isometry F.code (fun _ => le_rfl) (fun _ => le_rfl) B.bath hJ ht B.strength_bound
  have prescribed := hm.2.2.trans (min_le_right _ _)
  have readout : normalizedRegionalError hL F B .prescribed t =
      diamondNorm ((thermalDecoderMap (canonicalRegionalFrame hL F.basis F.isometry F.code)).comp
        ((linearExponential B.bath.generator t).comp
          (thermalEncoderKrausMap (canonicalRegionalFrame hL F.basis F.isometry F.code)
            (syndromeGibbsLaw (fun _ => w) (fun _ => w)))) - LinearMap.id) := by
    unfold normalizedRegionalError normalizedRegionalEncoded
    rw [regional_recovery_eq_canonical,canonicalRegionalFrame_encoder_eq_native]
  refine (normalizedRegionalError_le_prescribed hL F B X t).trans ?_
  rw [readout]
  have expEq : -(lam*(L : ℝ)/8) = -(lam/8*(L : ℝ)) := by ring
  simpa only [nativeRegionalCertificateRadius,cert,α,R,lam,C,expEq] using prescribed

/-- This is the size-uniform native admission condition in the paper. -/
def RegionalHeatBathAdmission (r : ℕ) (w J γ : ℝ) (hγ : 0 < γ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L),
    ∃ B : NormalizedRegionalBath hL r w J, IsCompleteRegionalHeatBath hL B γ hγ

theorem normalized_regional_worst_lifetime_of_free_decay (H : RegionalLifetimeFamily)
    (r : ℕ) {w J γ ε : ℝ} (hw : 0 < w) (hJ : 0 < J) (hγ : 0 < γ) (hε : admissible ε)
    (decay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (admission : RegionalHeatBathAdmission r w J γ hγ) (X : Readout) :
    let T := normalizedRegionalWorstLife H r w J ε X
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ L : ℕ in atTop,
      0 < T L ∧ T L < ⊤ ∧
        c₁*(L : ℝ) ≤ Real.log (J*(T L).toReal) ∧
        Real.log (J*(T L).toReal) ≤ c₂*(L : ℝ) := by
  intro T
  obtain ⟨C,hC,c,hc,hError⟩ := normalized_regional_uniform_error_of_free_decay H r hw hJ.le decay
  let a := ε/(C*J)
  let b := Real.exp (2*w) / (2*heatBathRateFloor w γ) *
    Real.log (Real.sqrt 4095 / (replacementThreshold - ε))
  have ha : 0 < a := div_pos hε.1 (mul_pos hC hJ)
  have hfloor := heat_bath_rate_floor_pos w hγ
  have hlog := replacement_log_pos hε
  have hb : 0 < b := by dsimp [b]; positivity
  apply log_lifetime_linear_of_envelopes T ha hb hc (show 0 ≤ 2*w by positivity) hJ
  · filter_upwards [eventually_ge_atTop (5 : ℕ),hError] with L hL hE
    letI : NeZero L := ⟨by omega⟩
    change ENNReal.ofReal _ ≤ normalizedRegionalWorstLife H r w J ε X L
    rw [normalizedRegionalWorstLife,dite_eq_left hL]
    apply le_sInf
    rintro _ ⟨B,rfl⟩
    let cutoff := a*Real.exp (c*(L : ℝ))/(L : ℝ)^8
    have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hT : 0 ≤ cutoff := by dsimp [cutoff]; positivity
    apply lifetime_lower_of_interval_bound _ _ _ hT
    intro t ht
    calc
      _ ≤ C*J*t*(L : ℝ)^8*Real.exp (-(c*(L : ℝ))) := hE hL B X t ht.1
      _ ≤ C*J*cutoff*(L : ℝ)^8*Real.exp (-(c*(L : ℝ))) := by gcongr; exact ht.2
      _ = ε := by
        dsimp [cutoff,a]
        rw [Real.exp_neg]
        field_simp [hC.ne',hJ.ne',hL'.ne',(Real.exp_pos _).ne']
  · filter_upwards [eventually_ge_atTop (5 : ℕ),admission] with L hL hA
    letI : NeZero L := ⟨by omega⟩
    obtain ⟨B,hB⟩ := hA hL
    change normalizedRegionalWorstLife H r w J ε X L ≤ _
    rw [normalizedRegionalWorstLife,dite_eq_left hL]
    have mem : lifetime (normalizedRegionalError hL (H L hL) B X) ε ∈
        Set.range (fun A : NormalizedRegionalBath hL r w J =>
          lifetime (normalizedRegionalError hL (H L hL) A X) ε) := ⟨B,rfl⟩
    refine (sInf_le mem).trans
      ((regional_heat_bath_lifetime_upper hL (H L hL) B hw.le hγ hε hB X).trans_eq
        (congrArg ENNReal.ofReal ?_))
    rw [show 2*w*((L : ℝ)+1) = 2*w*(L : ℝ)+2*w by ring,Real.exp_add]
    dsimp [b]
    ring

theorem normalized_regional_worst_lifetime_of_log_seven_lt (H : RegionalLifetimeFamily)
    (r : ℕ) {w J γ ε : ℝ} (hw : Real.log 7 < w) (hJ : 0 < J) (hγ : 0 < γ) (hε : admissible ε)
    (admission : RegionalHeatBathAdmission r w J γ hγ) (X : Readout) :
    let T := normalizedRegionalWorstLife H r w J ε X
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ L : ℕ in atTop,
      0 < T L ∧ T L < ⊤ ∧
        c₁*(L : ℝ) ≤ Real.log (J*(T L).toReal) ∧
        Real.log (J*(T L).toReal) ≤ c₂*(L : ℝ) := by
  have hpos : 0 < w := (Real.log_pos (by norm_num : (1 : ℝ) < 7)).trans hw
  have small : 7 * Real.exp (-w) < 1 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 7),← Real.exp_add,Real.exp_lt_one_iff]
    linarith
  exact normalized_regional_worst_lifetime_of_free_decay H r hpos hJ hγ hε
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos (-w)) small) admission X

theorem normalized_regional_worst_lifetime_of_strict_cold_coupling (H : RegionalLifetimeFamily)
    (r : ℕ) {w J γ ε : ℝ} (hw : 0 < w)
    (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling)
    (hJ : 0 < J) (hγ : 0 < γ) (hε : admissible ε)
    (admission : RegionalHeatBathAdmission r w J γ hγ) (X : Readout) :
    let T := normalizedRegionalWorstLife H r w J ε X
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ L : ℕ in atTop,
      0 < T L ∧ T L < ⊤ ∧
        c₁*(L : ℝ) ≤ Real.log (J*(T L).toReal) ∧
        Real.log (J*(T L).toReal) ≤ c₂*(L : ℝ) :=
  normalized_regional_worst_lifetime_of_free_decay H r hw hJ hγ hε
    (freeLimitSubcriticalDecay_of_paper_sharpness hw
      (latticeSharpnessInput_of_strict_cold_coupling hw cold)) admission X

theorem normalized_regional_worst_lifetime_of_strict_cold_penalty (H : RegionalLifetimeFamily)
    (r : ℕ) {w J γ ε : ℝ} (criticalPos : 0 < plusCriticalCoupling)
    (cold : plusCriticalPenalty < w) (hJ : 0 < J) (hγ : 0 < γ) (hε : admissible ε)
    (admission : RegionalHeatBathAdmission r w J γ hγ) (X : Readout) :
    let T := normalizedRegionalWorstLife H r w J ε X
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ L : ℕ in atTop,
      0 < T L ∧ T L < ⊤ ∧
        c₁*(L : ℝ) ≤ Real.log (J*(T L).toReal) ∧
        Real.log (J*(T L).toReal) ≤ c₂*(L : ℝ) := by
  obtain ⟨hw,sharpness⟩ := latticeSharpnessInput_of_strict_cold_penalty criticalPos cold
  exact normalized_regional_worst_lifetime_of_free_decay H r hw hJ hγ hε
    (freeLimitSubcriticalDecay_of_paper_sharpness hw sharpness) admission X

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalNativeWorstLifetime

-- P1 SOURCE PaperA.IsingRegionalMass block
/-
module

public import PaperA.IsingOrderedMemory
public import PaperA.GibbsRegionalNative

/-! The finite Ising certificate supplies the native bad-mass input at both
regional Gibbs-preserving cutoffs. -/

@[expose] public section
namespace PaperA.Ising.Torus
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK.Torus PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

theorem nativeBadMass_eq_good_complement (wX wZ : Edge (Fin L) → ℝ) (τ : ℕ) :
    nativeBadMass wX wZ τ =
      ∑ s ∈ (GibbsRegional.goodSyndromes τ)ᶜ, (syndromeGibbsLaw wX wZ).weight s := by
  unfold nativeBadMass
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp [GibbsRegional.goodSyndromes]

theorem regional_bad_mass_of_finite_certificate (hL : 5 ≤ L) {w α : ℝ} {R side : ℕ}
    (hSize : 2 * side + 4 ≤ L)
    (hw : 0 ≤ w) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (C : FiniteCertificate L w R α) (wX wZ : Edge (Fin L) → ℝ)
    (hx : ∀ e : Bond L, w ≤ sectorPenalties wX e)
    (hz : ∀ e : Bond L, w ≤ sectorPenalties wZ e) :
    let τ := GibbsRegional.regionalCutoff L side
    let k := τ + 1
    (∑ s ∈ (GibbsRegional.goodSyndromes τ)ᶜ, (syndromeGibbsLaw wX wZ).weight s) ≤
      32 * (L : ℝ) ^ 4 * GibbsRegional.shell k * α ^ (k / R) := by
  intro τ k
  rw [← nativeBadMass_eq_good_complement]
  have hcut : 4 * τ + 2 < L := by
    dsimp only [τ, GibbsRegional.regionalCutoff]
    omega
  exact native_bad_mass_of_finite_certificate hL hw hα hα1 hR C hcut wX wZ hx hz

theorem quasilocal_bad_mass_of_finite_certificate (hL : 5 ≤ L) {w α : ℝ} {R r : ℕ}
    (hSize : 4 * r + 8 ≤ L)
    (hw : 0 ≤ w) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (C : FiniteCertificate L w R α) (wX wZ : Edge (Fin L) → ℝ)
    (hx : ∀ e : Bond L, w ≤ sectorPenalties wX e)
    (hz : ∀ e : Bond L, w ≤ sectorPenalties wZ e) :
    let τ := GibbsRegional.regionalCutoff L (r + 2 * (L / 8))
    let k := τ + 1
    (∑ s ∈ (GibbsRegional.goodSyndromes τ)ᶜ, (syndromeGibbsLaw wX wZ).weight s) ≤
      32 * (L : ℝ) ^ 4 * GibbsRegional.shell k * α ^ (k / R) := by
  apply regional_bad_mass_of_finite_certificate hL _ hw hα hα1 hR C wX wZ hx hz
  omega

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingRegionalMass

-- P1 SOURCE PaperA.IsingStaticCollisionBoxSteps block
/-
module

public import PaperA.IsingStaticCollisionBoundary

/-! Each physical bond incident to an interior stored lift has a matching
free-box bond. A single test increases the lattice distance by at most one. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus PaperA.Ising.Xi

variable {L R : ℕ} [NeZero L]

theorem radialDistance_center (R : ℕ) : radialDistance R (center R) = 0 := by
  simp [radialDistance, center]

theorem boxBond_radialDifference (e : BoxBond R) :
    radialDistance R ((boxGraph R).dst e) ≤ radialDistance R ((boxGraph R).src e) + 1 ∧
    radialDistance R ((boxGraph R).src e) ≤ radialDistance R ((boxGraph R).dst e) + 1 := by
  let d := e.val.1
  let a := (boxGraph R).src e
  let b := (boxGraph R).dst e
  let r (v : BoxVertex R) (i : Axis) := ((v i).val - R) + (R - (v i).val)
  have heq : ∑ i ∈ (Finset.univ : Finset Axis).erase d, r a i =
      ∑ i ∈ (Finset.univ : Finset Axis).erase d, r b i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn := (Finset.mem_erase.mp hi).1
    have hb : b i = a i := by simp [a,b,d,boxGraph, Function.update_of_ne hn]
    simp only [r, hb]
  have ha := Finset.sum_erase_add (s := (Finset.univ : Finset Axis)) (f := r a) (Finset.mem_univ d)
  have hb := Finset.sum_erase_add (s := (Finset.univ : Finset Axis)) (f := r b) (Finset.mem_univ d)
  have hd : (b d).val = (a d).val + 1 := by simp [a,b,d,boxGraph]
  change (∑ i, r b i) ≤ (∑ i, r a i) + 1 ∧ (∑ i, r a i) ≤ (∑ i, r b i) + 1
  rw [← ha, ← hb, heq]
  dsimp only [r]
  omega

theorem boxBond_coordinate_step (e : BoxBond R) (j : Axis) :
    cubeLatticePoint R ((boxGraph R).dst e) j - cubeLatticePoint R ((boxGraph R).src e) j =
      if j = e.val.1 then 1 else 0 := by
  by_cases hj : j = e.val.1
  · subst j
    simp [cubeLatticePoint, boxGraph]
  · simp [cubeLatticePoint, boxGraph, hj]

/-- Orient an actual lattice bond from the specified stored lift. -/
theorem exists_rooted_lifted_bond (hL : 5 ≤ L) (root : Vertex L) (v : BoxVertex R)
    (hv : radialDistance R v < R) (f : Bond L)
    (hIncident : (graph L).src f = rootedBoxProjection root v ∨
      (graph L).dst f = rootedBoxProjection root v) :
    ∃ (e : BoxBond R) (u : BoxVertex R), rootedBondProjection hL root e = f ∧
      ((boxGraph R).src e = v ∧ (boxGraph R).dst e = u ∨
        (boxGraph R).src e = u ∧ (boxGraph R).dst e = v) ∧
      radialDistance R u ≤ radialDistance R v + 1 := by
  obtain ⟨⟨d,a⟩, rfl⟩ := (bondAnchorEquiv hL).symm.surjective f
  change (graph L).src (bondOfAnchor hL d a) = rootedBoxProjection root v ∨
    (graph L).dst (bondOfAnchor hL d a) = rootedBoxProjection root v at hIncident
  have hp := graph_endpoints_bondOfAnchor hL d a
  change ({(graph L).src (bondOfAnchor hL d a), (graph L).dst (bondOfAnchor hL d a)} :
    Finset (Vertex L)) = {a, forwardVertex d a} at hp
  have hm : rootedBoxProjection root v ∈ ({a, forwardVertex d a} : Finset (Vertex L)) := by
    rw [← hp]
    rcases hIncident with h | h <;> simp [← h]
  obtain ⟨hpos,hmax⟩ := radialDistance_lt_interior v hv d
  rcases Finset.mem_insert.mp hm with ha | hb
  · let e : BoxBond R := ⟨(d,v),hmax⟩
    refine ⟨e,(boxGraph R).dst e, ?_, Or.inl ⟨rfl,rfl⟩, (boxBond_radialDifference e).1⟩
    change bondOfAnchor hL d (rootedBoxProjection root v) = bondOfAnchor hL d a
    rw [ha]
  · have hb' : rootedBoxProjection root v = forwardVertex d a := Finset.mem_singleton.mp hb
    let u : BoxVertex R := Function.update v d ⟨(v d).val-1, by have := (v d).isLt; omega⟩
    let e : BoxBond R := ⟨(d,u), by
      change (u d).val < 2*R
      simp only [u, Function.update_self]
      omega⟩
    have hd : (boxGraph R).dst e = v := by
      funext i
      by_cases hi : i = d
      · subst i
        apply Fin.ext
        simp only [boxGraph, e, u, Function.update_self]
        omega
      · simp [boxGraph, e, u, Function.update_of_ne hi]
    have hproj := rootedBoxProjection_dst root e
    rw [hd] at hproj
    change rootedBoxProjection root v = forwardVertex d (rootedBoxProjection root u) at hproj
    have hanchor : rootedBoxProjection root u = a := by
      funext i
      have hh := congrFun (hproj.symm.trans hb') i
      by_cases hi : i = d
      · subst i
        simp only [forwardVertex, Function.update_self] at hh
        exact add_right_cancel hh
      · simpa only [forwardVertex,Function.update_of_ne hi] using hh
    refine ⟨e,u, ?_, Or.inr ⟨rfl,hd⟩, ?_⟩
    · change bondOfAnchor hL d (rootedBoxProjection root u) = bondOfAnchor hL d a
      rw [hanchor]
    · have h := (boxBond_radialDifference e).2
      rw [hd] at h
      exact h

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCollisionBoxSteps

-- P1 SOURCE PaperA.IsingSyndromeMass block
/-
module

public import PaperA.FKHomology
public import PaperA.ThermalDynamics

/-! The two physical zero-winding sectors are the actual joint Gibbs law.
The homology conditioning loss is paid separately in the two sectors. -/

@[expose] public section
namespace PaperA.Ising.Torus
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Cubical PaperA.Cubical.Grid
open PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

abbrev PhysicalSector (L : ℕ) [NeZero L] := {s : Bits (Bond L) // physical s}

private theorem fillable_legal {c : EC L} (h : FillableSector c) :
    ∀ e ∈ c.support, legalEdge e := by
  obtain ⟨f, hf⟩ := h
  rw [← hf.2]
  exact boundary₂_valid_of_faces hf.1

def readPhysicalSector (c : EC L) (hc : FillableSector c) : PhysicalSector L :=
  ⟨fun e => c e.val, by
    change FillableSector (edgeEncoding (fun e : Bond L => c e.val))
    rw [all_legal_chains c (fillable_legal hc)]
    exact hc⟩

def physicalSectorsEquiv : (PhysicalSector L × PhysicalSector L) ≃ Syndrome (L := L) where
  toFun p := ⟨(edgeEncoding p.1.val, edgeEncoding p.2.val), p.1.property, p.2.property⟩
  invFun s := (readPhysicalSector s.val.1 s.property.1, readPhysicalSector s.val.2 s.property.2)
  left_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> funext e <;> exact edgeEncoding_read _ _
  right_inv s := by
    apply Subtype.ext
    exact Prod.ext (all_legal_chains _ (fillable_legal s.property.1))
      (all_legal_chains _ (fillable_legal s.property.2))

def sectorPenalties (w : Edge (Fin L) → ℝ) (e : Bond L) : ℝ := w e.val

private theorem sectorBoltzmann (w : Edge (Fin L) → ℝ) (s : Bits (Bond L)) :
    Real.exp (-(∑ e ∈ (edgeEncoding s).support, w e)) = FK.gibbsWeight (sectorPenalties w) s := by
  have hs : ((Finset.univ.filter fun e : Bond L => s e ≠ 0).map
      ⟨Subtype.val, Subtype.val_injective⟩) = (edgeEncoding s).support := by
    ext e
    constructor
    · intro he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
      apply Finsupp.mem_support_iff.mpr
      change edgeEncoding s f.val ≠ 0
      rw [edgeEncoding_read]
      exact (Finset.mem_filter.mp hf).2
    · intro he
      let f : Bond L := ⟨e, encoding_legal s e he⟩
      exact Finset.mem_map.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← edgeEncoding_read s f]
        exact Finsupp.mem_support_iff.mp he⟩, rfl⟩
  rw [← hs, Finset.sum_map, FK.gibbsWeight]
  simp only [sectorPenalties, Function.Embedding.coeFn_mk]
  have hterm (e : Bond L) : (if s e = 0 then 1 else Real.exp (-w e.val)) =
      Real.exp (if s e ≠ 0 then -w e.val else 0) := by
    by_cases h : s e = 0 <;> simp [h]
  simp_rw [hterm]
  rw [← Real.exp_sum, ← Finset.sum_filter, Finset.sum_neg_distrib]

private theorem physicalMass_eq_subtype_sum (w : Bond L → ℝ) (B : Bits (Bond L) → Prop) :
    physicalMass w B =
      ∑ s : PhysicalSector L, if B s.val then FK.gibbsWeight w s.val else 0 := by
  unfold physicalMass
  let F : Finset (Bits (Bond L)) := Finset.univ.filter physical
  calc
    _ = ∑ s ∈ F, if B s then FK.gibbsWeight w s else 0 := by
      dsimp only [F]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hp : physical s <;> by_cases hB : B s <;> simp [hp, hB]
    _ = _ := Finset.sum_subtype (p := physical) F (by simp [F]) _

def sectorLaw (w : Bond L → ℝ) (s : PhysicalSector L) : ℝ :=
  FK.gibbsWeight w s.val / physicalMass w (fun _ => True)

theorem physicalGibbs_eq_sectorLaw (w : Bond L → ℝ) (B : Bits (Bond L) → Prop) :
    physicalGibbs w B = ∑ s : PhysicalSector L, if B s.val then sectorLaw w s else 0 := by
  rw [physicalGibbs, physicalMass_eq_subtype_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : B s.val <;> simp [h, sectorLaw]

theorem sectorLaw_nonneg (w : Bond L → ℝ) (s : PhysicalSector L) : 0 ≤ sectorLaw w s :=
  div_nonneg (Finset.prod_nonneg (fun e _ => by split <;> positivity)) (physical_partition_pos w).le

theorem sectorLaw_sum (w : Bond L → ℝ) : ∑ s : PhysicalSector L, sectorLaw w s = 1 := by
  have h := physicalGibbs_eq_sectorLaw (L := L) w (fun _ => True)
  simpa [physicalGibbs, div_self (physical_partition_pos w).ne'] using h.symm

theorem syndromePartition_eq_twoSector (wX wZ : Edge (Fin L) → ℝ) :
    partitionFunction (syndromeEnergy wX wZ) =
      physicalMass (sectorPenalties wX) (fun _ => True) *
        physicalMass (sectorPenalties wZ) (fun _ => True) := by
  unfold partitionFunction
  rw [← Equiv.sum_comp (physicalSectorsEquiv (L := L)), Fintype.sum_prod_type]
  have h (a b : PhysicalSector L) :
      Real.exp (-syndromeEnergy wX wZ (physicalSectorsEquiv (a, b))) =
        FK.gibbsWeight (sectorPenalties wX) a.val * FK.gibbsWeight (sectorPenalties wZ) b.val := by
    change Real.exp (-( (∑ e ∈ (edgeEncoding a.val).support, wX e) +
      (∑ e ∈ (edgeEncoding b.val).support, wZ e))) = _
    rw [neg_add, Real.exp_add, sectorBoltzmann, sectorBoltzmann]
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul, physicalMass_eq_subtype_sum, ite_true]

theorem syndromeLaw_eq_twoSector (wX wZ : Edge (Fin L) → ℝ) (a b : PhysicalSector L) :
    (syndromeGibbsLaw wX wZ).weight (physicalSectorsEquiv (a, b)) =
      sectorLaw (sectorPenalties wX) a * sectorLaw (sectorPenalties wZ) b := by
  rw [syndromeGibbsLaw_weight, syndromeGibbsWeight, ThermalFrame.gibbsWeight,
    syndromePartition_eq_twoSector, sectorLaw, sectorLaw, div_mul_div_comm]
  congr 1
  change Real.exp (-( (∑ e ∈ (edgeEncoding a.val).support, wX e) +
    (∑ e ∈ (edgeEncoding b.val).support, wZ e))) = _
  rw [neg_add, Real.exp_add, sectorBoltzmann, sectorBoltzmann]

def nativeBadMass (wX wZ : Edge (Fin L) → ℝ) (τ : ℕ) : ℝ :=
  ∑ s : Syndrome (L := L), if ¬ (good s.val.1 τ ∧ good s.val.2 τ)
    then (syndromeGibbsLaw wX wZ).weight s else 0

theorem nativeBadMass_le_twoSector (wX wZ : Edge (Fin L) → ℝ) (τ : ℕ) :
    nativeBadMass wX wZ τ ≤
      physicalGibbs (sectorPenalties wX) (fun s => ¬ good (edgeEncoding s) τ) +
      physicalGibbs (sectorPenalties wZ) (fun s => ¬ good (edgeEncoding s) τ) := by
  let q := sectorLaw (sectorPenalties wX)
  let r := sectorLaw (sectorPenalties wZ)
  unfold nativeBadMass
  rw [← Equiv.sum_comp (physicalSectorsEquiv (L := L)), Fintype.sum_prod_type,
    physicalGibbs_eq_sectorLaw, physicalGibbs_eq_sectorLaw]
  simp only [syndromeLaw_eq_twoSector]
  simp only [physicalSectorsEquiv, Equiv.coe_fn_mk]
  calc
    _ ≤ ∑ a : PhysicalSector L, ∑ b : PhysicalSector L,
          ((if ¬ good (edgeEncoding a.val) τ then q a else 0) * r b +
            q a * (if ¬ good (edgeEncoding b.val) τ then r b else 0)) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      have hqa := sectorLaw_nonneg (sectorPenalties wX) a
      have hrb := sectorLaw_nonneg (sectorPenalties wZ) b
      by_cases ha : good (edgeEncoding a.val) τ <;> by_cases hb : good (edgeEncoding b.val) τ <;>
        simp [ha, hb, q, r, mul_nonneg hqa hrb]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hq : (∑ a, q a) = 1 := sectorLaw_sum _
      have hr : (∑ b, r b) = 1 := sectorLaw_sum _
      rw [hq, hr, one_mul, mul_one]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;>
        by_cases ha : good (edgeEncoding a.val) τ <;> simp [ha, q, r]

theorem nativeBadMass_le_fk (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (hX : ∀ e : Bond L, 0 ≤ sectorPenalties wX e)
    (hZ : ∀ e : Bond L, 0 ≤ sectorPenalties wZ e)
    (τ : ℕ) (B : Finset (Bond L) → Prop)
    (cover : ∀ ω (s : cycles (graph L) ω), ¬ good (edgeEncoding s.val) τ → B ω) :
    nativeBadMass wX wZ τ ≤
      16 * graphEvent (graph L) (parameter (sectorPenalties wX)) B +
        16 * graphEvent (graph L) (parameter (sectorPenalties wZ)) B :=
  (nativeBadMass_le_twoSector wX wZ τ).trans (add_le_add
    (physical_event_le_sixteen hL _ hX _ B (fun ω s _ => cover ω s))
    (physical_event_le_sixteen hL _ hZ _ B (fun ω s _ => cover ω s)))

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingSyndromeMass

-- P1 SOURCE PaperA.IsingXiBoxEmbedding block
/-
module

public import PaperA.IsingFreeLatticeBox

/-! Centered inclusions of the free lattice cubes, with their induced
internal bonds and the full incidence of strictly interior sets. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Cubical

variable {r R : ℕ}

def centerVertices (h : r ≤ R) : BoxVertex r ↪ BoxVertex R where
  toFun v i := ⟨(v i).val + (R-r), by have := (v i).isLt; omega⟩
  inj' := by
    intro u v huv
    funext j
    have he := congrArg (fun z : BoxVertex R => (z j).val) huv
    apply Fin.ext
    change (u j).val + (R-r) = (v j).val + (R-r) at he
    omega

@[simp] theorem centerVertices_val (h : r ≤ R) (u : BoxVertex r) (j : Axis) :
    (centerVertices h u j).val = (u j).val + (R-r) := rfl

@[simp] theorem centerVertices_center (h : r ≤ R) : centerVertices h (center r) = center R := by
  funext j
  apply Fin.ext
  change r + (R-r) = R
  omega

theorem centerVertices_range (h : r ≤ R) (u : BoxVertex R) :
    u ∈ Set.range (centerVertices h) ↔
      ∀ j, R-r ≤ (u j).val ∧ (u j).val ≤ R-r + 2*r := by
  constructor
  · rintro ⟨v, rfl⟩ j
    have := (v j).isLt
    simp only [centerVertices_val]
    omega
  · intro hu
    refine ⟨fun j => ⟨(u j).val - (R-r), by have := (hu j).2; omega⟩, ?_⟩
    funext j
    apply Fin.ext
    have := (hu j).1
    change (u j).val - (R-r) + (R-r) = (u j).val
    omega

@[simp] theorem boxGraph_src_val (r : ℕ) (e : BoxBond r) (j : Axis) :
    ((boxGraph r).src e j).val = (e.val.2 j).val := rfl

theorem boxGraph_dst_val (r : ℕ) (e : BoxBond r) (j : Axis) :
    ((boxGraph r).dst e j).val = (e.val.2 j).val + if j = e.val.1 then 1 else 0 := by
  by_cases hj : j = e.val.1
  · subst j
    simp [boxGraph]
  · simp [boxGraph, hj]

def centerEdges (h : r ≤ R) : BoxBond r ↪ BoxBond R where
  toFun e := ⟨(e.val.1, centerVertices h e.val.2), by
    change (e.val.2 e.val.1).val + (R-r) < 2*R
    have := e.property
    omega⟩
  inj' := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun e : BoxBond R => e.val.1) hab
    · exact (centerVertices h).injective (congrArg (fun e : BoxBond R => e.val.2) hab)

def centerEmbedding (h : r ≤ R) : (boxGraph r).Embedding (boxGraph R) where
  vertex := centerVertices h
  edge := centerEdges h
  src_eq _ := rfl
  dst_eq e := by
    funext j
    apply Fin.ext
    simp only [centerVertices_val, boxGraph_dst_val]
    change (e.val.2 j).val + (R-r) + (if j = e.val.1 then 1 else 0) = _
    omega

def centeredCube (h : r ≤ R) : Finset (BoxVertex R) :=
  Finset.univ.map (centerVertices h)

theorem mem_centeredCube (h : r ≤ R) (u : BoxVertex R) :
    u ∈ centeredCube h ↔ ∀ j, R-r ≤ (u j).val ∧ (u j).val ≤ R-r + 2*r := by
  rw [← centerVertices_range h u]
  simp [centeredCube, Set.mem_range, Finset.mem_map]

theorem centerEdges_range (h : r ≤ R) (e : BoxBond R) :
    e ∈ Set.range (centerEdges h) ↔
      (boxGraph R).src e ∈ centeredCube h ∧ (boxGraph R).dst e ∈ centeredCube h := by
  constructor
  · rintro ⟨f, rfl⟩
    constructor
    · exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
    · have he := (centerEmbedding h).dst_eq f
      change (boxGraph R).dst (centerEdges h f) = centerVertices h ((boxGraph r).dst f) at he
      rw [he]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  · intro he
    have hs := (mem_centeredCube h _).mp he.1
    have hd := (mem_centeredCube h _).mp he.2
    obtain ⟨v,hv⟩ := (centerVertices_range h e.val.2).mpr hs
    have ht := (hd e.val.1).2
    rw [boxGraph_dst_val, ite_eq_left rfl, ← hv, centerVertices_val] at ht
    have hlt : (v e.val.1).val < 2*r := by omega
    refine ⟨⟨(e.val.1,v), hlt⟩, ?_⟩
    exact Subtype.ext (Prod.ext rfl hv)

theorem centeredCube_internalEdges (h : r ≤ R) :
    PaperA.Ising.internalEdges (boxGraph R) (centeredCube h) =
      Finset.univ.map (centerEdges h) := by
  ext e
  simpa [PaperA.Ising.internalEdges, Finset.mem_map, Set.mem_range] using (centerEdges_range h e).symm

theorem centerEmbedding_covers_interior (h : r ≤ R) (S : Finset (BoxVertex r))
    (hInterior : ∀ v ∈ S, ∀ j, 0 < (v j).val ∧ (v j).val < 2*r)
    (e : BoxBond R)
    (he : (boxGraph R).src e ∈ S.map (centerVertices h) ∨
      (boxGraph R).dst e ∈ S.map (centerVertices h)) : e ∈ Set.range (centerEdges h) := by
  apply (centerEdges_range h e).mpr
  rcases he with he | he <;> obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp he
  · refine ⟨Finset.mem_map.mpr ⟨v, Finset.mem_univ _, heq⟩, (mem_centeredCube h _).mpr ?_⟩
    intro j
    have hj := hInterior v hv j
    have hh := congrArg (fun u : BoxVertex R => (u j).val) heq
    simp only [centerVertices_val, boxGraph_src_val] at hh
    rw [boxGraph_dst_val]
    split <;> omega
  · refine ⟨(mem_centeredCube h _).mpr ?_, Finset.mem_map.mpr ⟨v, Finset.mem_univ _, heq⟩⟩
    intro j
    have hj := hInterior v hv j
    have hh := congrArg (fun u : BoxVertex R => (u j).val) heq
    simp only [centerVertices_val, boxGraph_dst_val] at hh
    rw [boxGraph_src_val]
    split at hh <;> omega

theorem centeredCube_nested {s : ℕ} (hrs : r ≤ s) (hsR : s ≤ R) :
    (centeredCube hrs).map (centerVertices hsR) = centeredCube (hrs.trans hsR) := by
  unfold centeredCube
  rw [Finset.map_map]
  congr 1
  ext v j
  change (v j).val + (s-r) + (R-s) = (v j).val + (R-r)
  omega

theorem centerVertices_radialDistance (h : r ≤ R) (u : BoxVertex r) :
    radialDistance R (centerVertices h u) = radialDistance r u := by
  unfold radialDistance
  apply Finset.sum_congr rfl
  intro j _
  simp only [centerVertices_val]
  omega

theorem radialDistance_le_four_mul (r : ℕ) (u : BoxVertex r) : radialDistance r u ≤ 4*r := by
  unfold radialDistance
  calc
    _ ≤ ∑ _j : Axis, r := by
      apply Finset.sum_le_sum
      intro j _
      have := (u j).isLt
      omega
    _ = _ := by simp [Axis]

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.IsingXiBoxEmbedding

-- P1 SOURCE PaperA.IsingXiExplicitDecay block
/-
module

public import PaperA.IsingXiCanonicalFreeLimit

/-! In the deep-cold physical regime corresponding to `7x < 1` in
the auxiliary Ising model, a geometric path tail proves the free-limit
decay premise. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.FreeLatticeBox

theorem radialDistance_vertexOf_axis (r n : ℕ) (d : Axis)
    (h : InFreeCube r (latticeAxisPoint d (n : ℤ))) :
    radialDistance r (vertexOfLatticePoint h) = n := by
  let v := vertexOfLatticePoint h
  have hv := cubeLatticePoint_vertexOfLatticePoint h
  have hterm (j : Axis) : (v j).val - r + (r - (v j).val) = if j = d then n else 0 := by
    have hp := congrFun hv j
    change ((v j).val : ℤ) - r = latticeAxisPoint d (n : ℤ) j at hp
    by_cases hj : j = d
    · subst j
      simp [latticeAxisPoint] at hp
      exact (show (v d).val - r + (r - (v d).val) = n by omega).trans
        (ite_eq_left rfl).symm
    · simp [latticeAxisPoint, hj] at hp
      rw [ite_eq_right hj]
      omega
  unfold radialDistance
  change (∑ j : Axis, ((v j).val - r + (r - (v j).val))) = n
  simp [hterm]

theorem freeVolume_axis_geometric_bound {x : ℝ} (hx : 0 ≤ x) (hsmall : 7*x < 1)
    (r n : ℕ) (hn : 1 ≤ n) (d : Axis) :
    freeVolumePair x r 0 (latticeAxisPoint d (n : ℤ)) ≤
      (8 / 7 : ℝ) * (7*x)^n / (1 - 7*x) := by
  have hx1 : x ≤ 1 := by linarith
  have h0 : InFreeCube r (0 : LatticeVertex) := by intro j; simp
  by_cases hnIn : InFreeCube r (latticeAxisPoint d (n : ℤ))
  · have hc : vertexOfLatticePoint h0 = center r := by
      apply cubeLatticePoint_injective r
      rw [cubeLatticePoint_vertexOfLatticePoint, cubeLatticePoint_center]
    rw [freeVolumePair_eq h0 hnIn, hc]
    let L := 4*r+5
    letI : NeZero L := ⟨by dsimp [L]; omega⟩
    have hL : 5 ≤ L := by dsimp [L]; omega
    have hsize : 4*r+4 ≤ L := by dsimp [L]; omega
    have hbox : 2*r+1 ≤ L := by dsimp [L]; omega
    let i := boxEmbedding hL hbox
    let u := i.vertex (center r)
    let v := i.vertex (vertexOfLatticePoint hnIn)
    have hdist : Torus.distance u v = n :=
      (distance_center_box_embedding hsize hbox _).trans (radialDistance_vertexOf_axis r n d hnIn)
    have hmon : cubeCorrelation x r (center r) (vertexOfLatticePoint hnIn) ≤
        sourceCorrelation (graph L) (fun _ => x) u v :=
      sourceCorrelation_le_embedding i (fun _ => x) (fun _ => ⟨hx,hx1⟩) _ _
    have htail := Torus.torus_source_path_sum hL (fun _ => x) (fun _ => hx) hx
      (fun _ => le_rfl) hsmall u hn
    apply hmon.trans (_ : sourceCorrelation (graph L) (fun _ => x) u v ≤ _)
    apply le_trans _ htail
    exact Finset.single_le_sum (f := fun z => sourceCorrelation (graph L) (fun _ => x) u z)
      (fun z _ => sourceCorrelation_nonneg _ _ (fun _ => hx) u z)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist.ge⟩)
  · unfold freeVolumePair
    rw [dite_eq_right (fun h => hnIn h.2)]
    positivity

theorem freeLimit_axis_geometric_bound {x : ℝ} (hx : 0 ≤ x) (hsmall : 7*x < 1)
    (n : ℕ) (hn : 1 ≤ n) (d : Axis) :
    freeLimitCorrelation x (latticeAxisPoint d (n : ℤ)) ≤
      (8 / 7 : ℝ) * (7*x)^n / (1 - 7*x) := by
  unfold freeLimitCorrelation freeLimitPair
  exact ciSup_le fun r => freeVolume_axis_geometric_bound hx hsmall r n hn d

theorem freeLimitSubcriticalDecay_of_seven_activity_lt_one {x : ℝ} (hx : 0 < x)
    (hsmall : 7*x < 1) : FreeLimitSubcriticalDecay x := by
  let z := 7*x
  let ρ := -Real.log z
  let A := (8/7 : ℝ) / (1-z)
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z < 1 := hsmall
  have hx1 : x ≤ 1 := by linarith
  have hρ : 0 < ρ := neg_pos.mpr (Real.log_neg hz hz1)
  have hA : 0 < A := div_pos (by norm_num) (sub_pos.mpr hz1)
  refine ⟨ρ, hρ, A, hA, ?_⟩
  intro n
  have he : Real.exp (-(ρ * (n : ℝ))) = z^n := by
    calc
      _ = Real.exp ((n : ℝ) * Real.log z) := by congr 1; dsimp [ρ]; ring
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hz]
  rw [he]
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · have h0 : latticeAxisPoint (0 : Axis) 0 = 0 := by simp [latticeAxisPoint]
    simp only [Nat.cast_zero, h0, freeLimitCorrelation_origin hx.le hx1, pow_zero, mul_one]
    apply (le_div_iff₀ (sub_pos.mpr hz1)).mpr
    linarith
  · exact (freeLimit_axis_geometric_bound hx.le hsmall n hn (0 : Axis)).trans_eq (by
      dsimp [A, z]
      ring)

theorem canonical_cube_first_crossing_of_seven_activity_lt_one {x x0 : ℝ}
    (hx0 : 0 < x0) (hx : x0 ≤ x) (hsmall : 7*x < 1) :
    Nonempty (FirstCrossing (canonicalFreeIsingLimit (hx0.trans_le hx) (by linarith)
      (freeLimitSubcriticalDecay_of_seven_activity_lt_one (hx0.trans_le hx) hsmall)).correlationLength
      x0 (cubeCoefficient x)) :=
  canonical_cube_first_crossing hx0 hx (by linarith)
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (hx0.trans_le hx) hsmall)

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiExplicitDecay

-- P1 SOURCE PaperA.NativeOrderedPaper block
/-
module

public import PaperA.NativeOrderedPhaseMemory
public import PaperA.OrderedCriticalPlusExistence
public import PaperA.GibbsRegionalNativeWorstLifetime

/-! The manuscript's strict penalty condition uses the original critical
coupling, whose positivity follows from the wired-cube estimates. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section

open scoped ENNReal Topology Matrix
open Filter PaperA.Cubical PaperA.FK.Torus PaperA.LowTemperature PaperA.Targets
open PaperA.GibbsRegional PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.NativePauli
open PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.DiamondNorm PaperA.CompletePauliLift

theorem paper_ordered_coupling {w : ℝ} (cold : plusCriticalPenalty < w) :
    0 < w ∧ Real.artanh (Real.exp (-w)) < plusCriticalCoupling :=
  ordered_coupling_of_strict_cold_penalty plusCriticalCoupling_pos cold

/-- Uniform ordered-phase thermal-frame memory for the actual pair of
channels and every complete capped single-face bath. -/
theorem native_paper_ordered_phase_memory {w : ℝ} (cold : plusCriticalPenalty < w) :
    ∃ (L₀ : ℕ) (A c : ℝ), 32 ≤ L₀ ∧ 0 < A ∧ 0 < c ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        ∀ (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) (wX wZ : Edge (Fin L) → ℝ),
          (∀ e : Bond L, w ≤ Torus.sectorPenalties wX e) →
          (∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e) →
          ∀ t ≥ 0, max (nativeOrderedPhysicalError hL F wX wZ t)
            (nativeOrderedDecodedError hL F wX wZ t) ≤
              min 2 (A * F.rates.gamma0 * t * (L : ℝ)^8 * Real.exp (-(c * L))) :=
  native_ordered_phase_memory_of_ordered_coupling (paper_ordered_coupling cold).1
    (paper_ordered_coupling cold).2

variable {L : ℕ} [NeZero L]

theorem native_paper_ordered_phase_exact (hL : 5 ≤ L) {w : ℝ}
    (cold : plusCriticalPenalty < w) (F : NativeLowTemperatureData hL)
    (size : startingSize (nativeFirstCrossing (paper_ordered_coupling cold).1 (Real.exp_pos (-w))
      le_rfl (regional_ordered_decay (paper_ordered_coupling cold).1 (paper_ordered_coupling cold).2)).radius ≤ L)
    (wX wZ : Edge (Fin L) → ℝ)
    (hx : ∀ e : Bond L, w ≤ Torus.sectorPenalties wX e)
    (hz : ∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e) (t : ℝ) (ht : 0 ≤ t) :
    let C := nativeFirstCrossing (paper_ordered_coupling cold).1 (Real.exp_pos (-w))
      le_rfl (regional_ordered_decay (paper_ordered_coupling cold).1 (paper_ordered_coupling cold).2)
    let α := cubeCoefficient (Real.exp (-w)) C.radius
    let R := radiusParameter C.radius
    let k := Torus.orderedCutoff L + 1
    let lam := isingDecay α R
    let err := max (nativeOrderedPhysicalError hL F wX wZ t)
      (nativeOrderedDecodedError hL F wX wZ t)
    err ≤ min 2 (768 * F.rates.gamma0 * t * (L : ℝ)^8 * shell k * α^(k/R)) ∧
    err ≤ min 2 (Torus.orderedConstant α lam * F.rates.gamma0 * t *
      (L : ℝ)^8 * Real.exp (-(lam * (L : ℝ) / 8))) :=
  native_ordered_cube_error hL F (Real.exp_pos (-w)) (paper_ordered_coupling cold).1.le
    _ size wX wZ hx hz t ht

/-- Theorem V.4 for an arbitrary finite free-lattice certificate `(R, α)` at
activity `e^{-w}` (Appendix B.1), not only the cube certificate produced by
the sharpness argument: both explicit envelopes hold with `λ = isingDecay α R`
once `32 ≤ L` and `4R + 4 ≤ L`. -/
theorem native_paper_ordered_phase_exact_of_free_certificate (hL : 5 ≤ L) {w α : ℝ} {R : ℕ}
    (hw : 0 ≤ w) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (cert : FreeLatticeBox.FreeCertificate (Real.exp (-w)) R α)
    (h32 : 32 ≤ L) (hsize : 4 * R + 4 ≤ L) (F : NativeLowTemperatureData hL)
    (wX wZ : Edge (Fin L) → ℝ)
    (hx : ∀ e : Bond L, w ≤ Torus.sectorPenalties wX e)
    (hz : ∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e) (t : ℝ) (ht : 0 ≤ t) :
    let k := Torus.orderedCutoff L + 1
    let lam := isingDecay α R
    let err := max (nativeOrderedPhysicalError hL F wX wZ t)
      (nativeOrderedDecodedError hL F wX wZ t)
    err ≤ min 2 (768 * F.rates.gamma0 * t * (L : ℝ)^8 * shell k * α^(k/R)) ∧
    err ≤ min 2 (Torus.orderedConstant α lam * F.rates.gamma0 * t *
      (L : ℝ)^8 * Real.exp (-(lam * (L : ℝ) / 8))) :=
  Torus.ordered_phase_thermal_memory h32 hw hα hα1 hR (cert.toFiniteCertificate hL hsize) wX wZ hx hz
    (fun s => max (nativeOrderedPhysicalError hL F wX wZ s) (nativeOrderedDecodedError hL F wX wZ s))
    F.rates.gamma0_pos.le (fun s hs => native_ordered_thermal_interface hL F wX wZ s hs) t ht

/-- The normalized finite-range bath result at the manuscript's strict
penalty, keeping both arbitrary-reference diamond errors. -/
theorem native_paper_normalized_local_memory (hL : 5 ≤ L) {r : ℕ} {w : ℝ}
    (cold : plusCriticalPenalty < w)
    (size : max (startingSize (nativeRegionalCertificateRadius (paper_ordered_coupling cold).1
      (regional_ordered_decay (paper_ordered_coupling cold).1 (paper_ordered_coupling cold).2)))
      (2*r+4) ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    {wX wZ : Edge (Fin L) → ℝ}
    (hx : ∀ e : Bond L, w ≤ Torus.sectorPenalties wX e)
    (hz : ∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e)
    {ι : Type*} [Fintype ι] (B : NativeRegionalBath hL r wX wZ ι)
    {J t : ℝ} (hJ : 0 ≤ J) (ht : 0 ≤ t) (strength : B.strength ≤ J * (L : ℝ)^4) :
    let F := canonicalRegionalFrame hL V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let T := linearExponential B.generator t
    let radius := nativeRegionalCertificateRadius (paper_ordered_coupling cold).1
      (regional_ordered_decay (paper_ordered_coupling cold).1 (paper_ordered_coupling cold).2)
    let α := cubeCoefficient (Real.exp (-w)) radius
    let lam := isingDecay α (radiusParameter radius)
    let bound := 4096 * regionalTailConstant α lam r * J * t * (L : ℝ)^8 *
      Real.exp (-(lam * (L : ℝ) / 8))
    diamondNorm (T.comp E - E) ≤ min 2 (4096*t*B.strength*regionalBadWeight wX wZ (regionalCutoff L r)) ∧
    diamondNorm (T.comp E - E) ≤ min 2 bound ∧
    diamondNorm (D.comp (T.comp E) - LinearMap.id) ≤ min 2 bound :=
  native_local_gibbs_memory_exponential_of_ordered_coupling hL
    (paper_ordered_coupling cold).1 (paper_ordered_coupling cold).2
    size V hV hCode hx hz B hJ ht strength

theorem native_paper_normalized_worst_lifetime (H : RegionalLifetimeFamily)
    (r : ℕ) {w J γ ε : ℝ} (cold : plusCriticalPenalty < w) (hJ : 0 < J)
    (hγ : 0 < γ) (hε : admissible ε) (admission : RegionalHeatBathAdmission r w J γ hγ) (X : Readout) :
    let T := normalizedRegionalWorstLife H r w J ε X
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ L : ℕ in atTop,
      0 < T L ∧ T L < ⊤ ∧
        c₁*(L : ℝ) ≤ Real.log (J*(T L).toReal) ∧
        Real.log (J*(T L).toReal) ≤ c₂*(L : ℝ) :=
  normalized_regional_worst_lifetime_of_strict_cold_penalty H r plusCriticalCoupling_pos
    cold hJ hγ hε admission X

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeOrderedPaper

-- P1 SOURCE PaperA.OrderedCriticalPlanarArm block
/-
module

public import PaperA.RectangleBadArc

/-! A uniform corner connection for a finite square with a joint
bad-site bound and a good far corner. -/

@[expose] public section
namespace PaperA.FiniteBadEvents
noncomputable section

open scoped BigOperators Classical
open RectangleContour

def nearCorner (R : ℕ) : RectangleSite (R+1) (R+1) := (0,0)

def farCorner (R : ℕ) : RectangleSite (R+1) (R+1) :=
  (⟨R, Nat.lt_succ_self _⟩, ⟨R, Nat.lt_succ_self _⟩)

private def lowStarts (R n : ℕ) : Finset (RectangleSite (R+1) (R+1)) :=
  Finset.univ.filter fun p => p.1.val ≤ n ∧ p.2.val ≤ n

private def highStarts (R n : ℕ) : Finset (RectangleSite (R+1) (R+1)) :=
  Finset.univ.filter fun p => R-p.1.val ≤ n ∧ R-p.2.val ≤ n

private def cornerStarts (R n : ℕ) : Finset (RectangleSite (R+1) (R+1)) :=
  lowStarts R n ∪ highStarts R n

private theorem low_starts_card (R n : ℕ) : (lowStarts R n).card ≤ (n+1)^2 := by
  let f (v : RectangleSite (R+1) (R+1)) : Fin (n+1) × Fin (n+1) :=
    (⟨v.1.val % (n+1), Nat.mod_lt _ (by omega)⟩, ⟨v.2.val % (n+1), Nat.mod_lt _ (by omega)⟩)
  have count : (lowStarts R n).card ≤ (Finset.univ : Finset (Fin (n+1) × Fin (n+1))).card := by
    apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
    intro u hu v hv eq
    change u ∈ lowStarts R n at hu
    change v ∈ lowStarts R n at hv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have h₁ := congrArg (fun w : Fin (n+1) × Fin (n+1) => w.1.val) eq
    have h₂ := congrArg (fun w : Fin (n+1) × Fin (n+1) => w.2.val) eq
    change u.1.val % (n+1) = v.1.val % (n+1) at h₁
    change u.2.val % (n+1) = v.2.val % (n+1) at h₂
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h₁
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h₂
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  simpa [pow_two] using count

private theorem high_starts_card (R n : ℕ) : (highStarts R n).card ≤ (n+1)^2 := by
  let rev (p : RectangleSite (R+1) (R+1)) : RectangleSite (R+1) (R+1) :=
    (p.1.rev, p.2.rev)
  have count : (highStarts R n).card ≤ (lowStarts R n).card := by
    apply Finset.card_le_card_of_injOn rev
    · intro u hu
      change u ∈ highStarts R n at hu
      change rev u ∈ lowStarts R n
      simpa [highStarts, lowStarts, rev, Fin.val_rev] using hu
    · intro u _ v _ h
      have hh := congrArg rev h
      simpa [rev] using hh
  exact count.trans (low_starts_card R n)

private theorem corner_starts_card (R n : ℕ) : (cornerStarts R n).card ≤ 2*(n+1)^2 :=
  (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (low_starts_card R n) (high_starts_card R n)).trans_eq (by omega))

private theorem star_walk_coordinate_bounds {R : ℕ} {bad : RectangleSite (R+1) (R+1) → Prop}
    {u v : RectangleSite (R+1) (R+1)} {n : ℕ} {A : Finset (RectangleSite (R+1) (R+1))}
    (p : SiteWalkTo (rectangleBadStarLink bad) u v n A) :
    u.1.val ≤ v.1.val+n ∧ v.1.val ≤ u.1.val+n ∧
    u.2.val ≤ v.2.val+n ∧ v.2.val ≤ u.2.val+n := by
  induction p with
  | nil u => simp
  | @cons a b c k T hab _ ih =>
    obtain ⟨_, hx, hx', hy, hy'⟩ := hab.1
    omega

private theorem corner_blocker_start {R n : ℕ} {u v : RectangleSite (R+1) (R+1)}
    (distance : u.1.val ≤ v.1.val+n ∧ v.1.val ≤ u.1.val+n ∧
      u.2.val ≤ v.2.val+n ∧ v.2.val ≤ u.2.val+n)
    (location : spansRectangle R R (rectanglePoint u) (rectanglePoint v) ∨
      betweenCoords (rectanglePoint u) (rectanglePoint v) (rectanglePoint (nearCorner R)) ∨
      betweenCoords (rectanglePoint u) (rectanglePoint v) (rectanglePoint (farCorner R))) :
    u ∈ cornerStarts R n := by
  have ux : u.1.val ≤ R := by have := u.1.isLt; omega
  have uy : u.2.val ≤ R := by have := u.2.isLt; omega
  have vx : v.1.val ≤ R := by have := v.1.isLt; omega
  have vy : v.2.val ≤ R := by have := v.2.isLt; omega
  rw [cornerStarts, Finset.mem_union, lowStarts, highStarts]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases location with hs | hl | hh
  · have hn : R ≤ n := by
      change spansRectangle R R (u.1.val,u.2.val) (v.1.val,v.2.val) at hs
      dsimp [spansRectangle] at hs
      omega
    exact Or.inl ⟨ux.trans hn, uy.trans hn⟩
  · left
    change betweenCoords (u.1.val,u.2.val) (v.1.val,v.2.val) (0,0) at hl
    dsimp [betweenCoords] at hl
    omega
  · right
    simp only [betweenCoords, farCorner] at hh
    omega

private theorem corner_failure_witness {Ω : Type*} [Fintype Ω] {R : ℕ} (hR : 0 < R)
    (bad : RectangleSite (R+1) (R+1) → Ω → Prop) (ω : Ω)
    (farGood : ¬bad (farCorner R) ω)
    (failure : ¬goodReach rectangleNearest bad ω (nearCorner R) (farCorner R)) :
    ∃ n u A, u ∈ cornerStarts R n ∧ A.card = n+1 ∧
      SiteWalk rectangleStar u n A ∧ allBad bad A ω := by
  by_cases root : bad (nearCorner R) ω
  · refine ⟨0, nearCorner R, {nearCorner R}, ?_, by simp, .nil _, ?_⟩
    · exact Finset.mem_union_left _ (by simp [lowStarts, nearCorner])
    · simpa only [allBad, Finset.mem_singleton, forall_eq] using root
  · have hnear : RectangleContour.boundaryVertex R R (rectanglePoint (nearCorner R)) := by
      simp [RectangleContour.boundaryVertex, nearCorner]
    have hfar : RectangleContour.boundaryVertex R R (rectanglePoint (farCorner R)) := by
      simp [RectangleContour.boundaryVertex, farCorner]
    obtain ⟨u,v,_,bu,_,path,loc⟩ := exists_badStar_box_of_disconnected hR hR
      (fun a => bad a ω) (nearCorner R) (farCorner R) hnear hfar root farGood failure
    obtain ⟨n,A,walk⟩ := exists_siteWalkTo_of_reach path
    obtain ⟨m,B,_,count,simple⟩ := walk.exists_simple
    exact ⟨m,u,B,corner_blocker_start (star_walk_coordinate_bounds simple) loc, count,
      simple.forget_end (fun _ _ h => h.1),
      simple.allBad_of_links bad ω bu (fun _ _ h => h.2.2)⟩

private theorem succ_sq_le_four_pow (n : ℕ) : (n+1)^2 ≤ 4^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have step : n + 1 + 1 ≤ 2 * (n + 1) := by omega
    calc
      _ ≤ (2*(n+1))^2 := Nat.pow_le_pow_left step _
      _ = 4*(n+1)^2 := by ring
      _ ≤ 4*4^n := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

set_option maxHeartbeats 1300000 in
/-- The probability of failure to connect the two corners is uniformly at
most 1/64 when distinct bad sites have joint cost at most 1/256 per site. -/
theorem corner_connection_failure_le {Ω : Type*} [Fintype Ω] {R : ℕ} (hR : 0 < R)
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (bad : RectangleSite (R+1) (R+1) → Ω → Prop)
    (joint : ∀ A, eventMass μ (allBad bad A) ≤ (1/256 : ℝ)^A.card)
    (farGood : ∀ ω, ¬bad (farCorner R) ω) :
    eventMass μ (fun ω => ¬goodReach rectangleNearest bad ω (nearCorner R) (farCorner R)) ≤ 1/64 := by
  let M := Fintype.card (RectangleSite (R+1) (R+1))
  let sets (n : ℕ) := codedPathSets rectangleStep (cornerStarts R n) (1+n)
  have cover (ω : Ω) (hω : ¬goodReach rectangleNearest bad ω (nearCorner R) (farCorner R)) :
      ∃ j ∈ Finset.range M, ∃ A ∈ sets j, allBad bad A ω := by
    obtain ⟨n,u,A,hu,count,w,all⟩ := corner_failure_witness hR bad ω (farGood ω) hω
    have card := Finset.card_le_univ A
    rw [count] at card
    have hn : n < M := by dsimp [M]; omega
    refine ⟨n, Finset.mem_range.mpr hn, A, ?_, all⟩
    change A ∈ codedPathSets rectangleStep (cornerStarts R n) (1+n)
    have hlength : 1 + n - 1 = n := by omega
    exact SiteWalk.mem_codedPathSets rectangleStep rectangleStar_exists_code _ hu
      (by omega) (by rwa [hlength])
  have size (n : ℕ) (A : Finset (RectangleSite (R+1) (R+1))) (hA : A ∈ sets n) :
      A.card = 1+n := (Finset.mem_filter.mp hA).2
  have count (n : ℕ) : (sets n).card ≤ (2 * 4^n) * 8^n := by
    have h := codedPathSets_card rectangleStep (cornerStarts R n) (1+n)
    have hlength : 1 + n - 1 = n := by omega
    rw [hlength] at h
    exact h.trans (Nat.mul_le_mul_right _ ((corner_starts_card R n).trans
      (Nat.mul_le_mul_left _ (succ_sq_le_four_pow n))))
  have term (n : ℕ) : ((sets n).card : ℝ) * (1/256 : ℝ)^(1+n) ≤
      (1/128 : ℝ) * (1/8 : ℝ)^n := by
    have hcount : ((sets n).card : ℝ) ≤ (2*4^n)*8^n := by exact_mod_cast count n
    refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq ?_
    rw [pow_add, pow_one]
    calc
      _ = (1/128 : ℝ) * (4^n * 8^n * (1/256)^n) := by ring
      _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
  calc
    _ ≤ ∑ j ∈ Finset.range M, ((sets j).card : ℝ) * (1/256 : ℝ)^(1+j) :=
      eventMass_le_counted_bad_sets hμ bad _ joint 1 M sets size cover
    _ ≤ ∑ j ∈ Finset.range M, (1/128 : ℝ) * (1/8 : ℝ)^j :=
      Finset.sum_le_sum fun j _ => term j
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (finite_geometric_le_two (by norm_num) (by norm_num) M)
        (by norm_num : (0 : ℝ) ≤ 1/128)).trans_eq (by norm_num)

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.OrderedCriticalPlanarArm

-- P1 SOURCE PaperA.RectangleCrossingsMeet block
/-
module

public import PaperA.RectangleWalkFlow

/-! Perpendicular nearest-neighbor crossings meet at a site. A bottom-to-top
walk with one extra edge at either end gives a parity of vertical flux to
the left of each site. This parity is constant along any walk avoiding it,
but differs at the left and right sides. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped BigOperators Classical
open RectangleContour

namespace SiteWalkTo

variable {S : Type*} {rel : S → S → Prop} {u v : S} {k : ℕ} {A : Finset S}

theorem start_mem (p : SiteWalkTo rel u v k A) : u ∈ A := by
  cases p <;> simp

theorem end_mem (p : SiteWalkTo rel u v k A) : v ∈ A := by
  induction p with
  | nil _ => exact Finset.mem_singleton_self _
  | cons _ _ ih => exact Finset.mem_insert_of_mem ih

/-- Lift a walk using a map on its two endpoints and on each step. -/
theorem lift_reach {T : Type*} {rel' : T → T → Prop} (p : SiteWalkTo rel u v k A)
    (f : S → T) (h : ∀ a ∈ A, ∀ b ∈ A, rel a b → rel' (f a) (f b)) :
    Relation.ReflTransGen rel' (f u) (f v) := by
  induction p with
  | nil _ => exact .refl
  | @cons a b c m B hab tail ih =>
    have he := h a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem tail.start_mem) hab
    exact (ih (fun u hu v hv => h u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))).head he

end SiteWalkTo

namespace RectangleContour

private def verticalFlux (F : Flow) (x y : ℕ) : ZMod 2 :=
  ∑ i ∈ Finset.range x, F (vertical i y)

private theorem sum_divergence (F : Flow) (w y : ℕ) :
    (∑ x ∈ Finset.range w, divergence F (x, y)) =
      (if w = 0 then 0 else F (horizontal (w - 1) y)) +
        (verticalFlux F w y + if y = 0 then 0 else verticalFlux F w (y - 1)) := by
  unfold verticalFlux
  rw [← sum_horizontal_incidence (fun x => F (horizontal x y)) w]
  by_cases hy : y = 0
  · simp only [hy, ite_true, add_zero, ← Finset.sum_add_distrib, divergence]
  · simp only [hy, ite_false, ← Finset.sum_add_distrib, divergence]

private theorem sum_pointBit (w a b y : ℕ) :
    (∑ i ∈ Finset.range w, pointBit (a,b) (i,y)) = if a < w ∧ b = y then 1 else 0 := by
  by_cases hb : b = y <;> simp [pointBit, Prod.mk.injEq, hb]

private theorem bit_eq_of_add_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have he := congrArg (· + b) h
  rwa [add_assoc, bit_add_self, add_zero, zero_add] at he

private theorem full_vertical_flux (F : Flow) (W H a b : ℕ) (hW : 0 < W) (ha : a < W)
    (hdiv : ∀ v, divergence F v = pointBit (a, 0) v + pointBit (b, H + 1) v)
    (hzero : ∀ y, F (horizontal (W - 1) y) = 0) :
    ∀ y ≤ H, verticalFlux F W y = 1 := by
  intro y
  induction y with
  | zero =>
    intro _
    have hs := sum_divergence F W 0
    simp only [hW.ne', ite_false, hzero, zero_add, ite_true, add_zero] at hs
    rw [← hs]
    simp_rw [hdiv]
    rw [Finset.sum_add_distrib, sum_pointBit, sum_pointBit]
    simp [ha]
  | succ y ih =>
    intro hy
    have hs := sum_divergence F W (y + 1)
    simp only [hW.ne', ite_false, hzero, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel] at hs
    have hz : (∑ x ∈ Finset.range W, divergence F (x, y + 1)) = 0 := by
      simp_rw [hdiv]
      rw [Finset.sum_add_distrib, sum_pointBit, sum_pointBit]
      simp [show H ≠ y by omega]
    exact (bit_eq_of_add_zero (hs.symm.trans hz)).trans (ih (by omega))

private theorem vertical_flux_unchanged (F : Flow) (H a b x y : ℕ)
    (hy : y + 1 ≤ H)
    (hdiv : ∀ v, divergence F v = pointBit (a, 0) v + pointBit (b, H + 1) v)
    (hzero : F (horizontal (x - 1) (y + 1)) = 0 ∨ x = 0) :
    verticalFlux F x (y + 1) = verticalFlux F x y := by
  have hs := sum_divergence F x (y + 1)
  have he : (if x = 0 then 0 else F (horizontal (x - 1) (y + 1))) = 0 := by
    rcases hzero with h | h <;> simp [h]
  rw [he, zero_add, ite_eq_right (Nat.succ_ne_zero y), Nat.add_sub_cancel] at hs
  have hz : (∑ i ∈ Finset.range x, divergence F (i, y + 1)) = 0 := by
    simp_rw [hdiv]
    rw [Finset.sum_add_distrib, sum_pointBit, sum_pointBit]
    simp [show H ≠ y by omega]
  exact bit_eq_of_add_zero (hs.symm.trans hz)

end RectangleContour

/-- Ordinary nearest-neighbor walks between opposite sides of a
rectangle, in perpendicular directions, share a site. -/
theorem perpendicular_crossings_meet {W H : ℕ} {p q u v : RectangleSite W H}
    {k m : ℕ} {A B : Finset (RectangleSite W H)}
    (lr : SiteWalkTo rectangleNearest p q k A) (bt : SiteWalkTo rectangleNearest u v m B)
    (hp : p.1.val = 0) (hq : q.1.val + 1 = W) (hu : u.2.val = 0) (hv : v.2.val + 1 = H) :
    ∃ z, z ∈ A ∧ z ∈ B := by
  by_contra! hdis
  let lift (a : RectangleSite W H) : GridPoint := (a.1.val, a.2.val + 1)
  let bottom : GridPoint := (u.1.val, 0)
  let top : GridPoint := (v.1.val, H + 1)
  let support (a : GridPoint) : Prop := (∃ i ∈ B, lift i = a) ∨ a = bottom ∨ a = top
  have hsupp (a : RectangleSite W H) (ha : a ∈ B) : support (lift a) := Or.inl ⟨a, ha, rfl⟩
  have hw (a : GridPoint) (ha : support a) : a.1 < W := by
    rcases ha with ⟨i, _, rfl⟩ | rfl | rfl
    · exact i.1.isLt
    · exact u.1.isLt
    · exact v.1.isLt
  have hav (a : RectangleSite W H) (ha : a ∈ A) : ¬support (lift a) := by
    rintro (⟨b, hb, hab⟩ | he | he)
    · have h₁ := congrArg Prod.fst hab
      have h₂ := congrArg Prod.snd hab
      change b.1.val = a.1.val at h₁
      change b.2.val + 1 = a.2.val + 1 at h₂
      have he : b = a := Prod.ext (Fin.ext h₁) (Fin.ext (Nat.add_right_cancel h₂))
      exact hdis a ha (he ▸ hb)
    · have h := congrArg Prod.snd he
      change a.2.val + 1 = 0 at h
      omega
    · have h := congrArg Prod.snd he
      change a.2.val + 1 = H + 1 at h
      have ha := a.2.isLt
      omega
  have hWalk : Relation.ReflTransGen (fun a b => gridNearest a b ∧ support a ∧ support b) bottom top := by
    have mid : Relation.ReflTransGen (fun a b => gridNearest a b ∧ support a ∧ support b) (lift u) (lift v) := by
      apply bt.lift_reach lift
      intro a ha b hb hab
      refine ⟨?_, hsupp a ha, hsupp b hb⟩
      unfold rectangleNearest gridNearest at hab
      unfold gridNearest
      dsimp [lift]
      omega
    have hstart : gridNearest bottom (lift u) := Or.inl ⟨rfl, Or.inl (by simp [bottom, lift, hu])⟩
    have hend : gridNearest (lift v) top := Or.inl ⟨rfl, Or.inl (by simp [top, lift, hv])⟩
    exact (mid.head ⟨hstart, Or.inr (Or.inl rfl), hsupp u bt.start_mem⟩).tail
      ⟨hend, hsupp v bt.end_mem, Or.inr (Or.inr rfl)⟩
  obtain ⟨F, hF, hs⟩ := exists_flow_of_walk hWalk
  have hvzero (z : GridPoint) (hz : ¬support z) (e : Edge) (he : e.2 = z ∨ upper e = z) : F e = 0 := by
    by_contra hn
    obtain ⟨hl, hh⟩ := hs e hn
    exact hz (he.elim (fun h => h ▸ hl) (fun h => h ▸ hh))
  have hb (y : ℕ) : F (horizontal (W - 1) y) = 0 := by
    by_contra hn
    have hx := hw _ (hs _ hn).2
    change W - 1 + 1 < W at hx
    have hW := q.1.isLt
    omega
  let tag (a : RectangleSite W H) : ZMod 2 := verticalFlux F a.1.val (a.2.val + 1)
  have hhoriz (x y : ℕ) (hx : ¬support (x,y)) :
      verticalFlux F x y = verticalFlux F (x + 1) y := by
    unfold verticalFlux
    rw [Finset.sum_range_succ, hvzero (x,y) hx _ (Or.inl rfl), add_zero]
  have hvert (x y : ℕ) (hy : y + 1 ≤ H) (hn : ¬support (x,y + 1)) :
      verticalFlux F x y = verticalFlux F x (y + 1) := by
    apply (vertical_flux_unchanged F H u.1.val v.1.val x y hy hF ?_).symm
    by_cases hz : x = 0
    · exact Or.inr hz
    · apply Or.inl
      apply hvzero (x,y + 1) hn
      right
      exact Prod.ext (by change x - 1 + 1 = x; omega) rfl
  have htag : Relation.ReflTransGen (fun a b : ZMod 2 => a = b) (tag p) (tag q) := by
    apply lr.lift_reach tag
    intro a ha b hb' he
    have haH := a.2.isLt
    have hbH := b.2.isLt
    dsimp only [rectangleNearest, gridNearest, Prod.fst, Prod.snd] at he
    rcases he with ⟨hx, h | h⟩ | ⟨hy, h | h⟩
    · dsimp [tag]
      rw [← hx, ← h]
      exact hvert _ _ (by omega) (by simpa only [lift, hx, h] using hav b hb')
    · dsimp [tag]
      rw [hx, ← h]
      exact (hvert _ _ (by omega) (by simpa only [lift, hx, h] using hav a ha)).symm
    · dsimp [tag]
      rw [← hy, ← h]
      exact hhoriz _ _ (hav a ha)
    · dsimp [tag]
      rw [hy, ← h]
      exact (hhoriz _ _ (hav b hb')).symm
  have eq_of_walk {a b : ZMod 2} (walk : Relation.ReflTransGen (fun u v => u = v) a b) : a = b := by
    induction walk with
    | refl => rfl
    | tail _ h ih => exact ih.trans h
  have htags := eq_of_walk htag
  have h₀ : tag p = 0 := by dsimp [tag, verticalFlux]; simp [hp]
  have h₁ : tag q = 1 := by
    have qH := q.2.isLt
    have he := full_vertical_flux F W H u.1.val v.1.val (by omega) u.1.isLt hF hb
      (q.2.val + 1) (by omega)
    calc
      tag q = verticalFlux F (q.1.val + 1) (q.2.val + 1) := hhoriz _ _ (hav q lr.end_mem)
      _ = verticalFlux F W (q.2.val + 1) := congrArg (fun w => verticalFlux F w (q.2.val + 1)) hq
      _ = 1 := he
  rw [h₀, h₁] at htags
  exact zero_ne_one htags

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.RectangleCrossingsMeet

-- P1 SOURCE PaperA.RelayCavityIndependence block
/-
module

public import PaperA.RelayCavityFactorization

/-! Two independent sector samples remain independent cavity samples after
conditioning on the whole marked components in each coordinate. -/

@[expose] public section
namespace PaperA.Relay.Marked
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.FiniteBadEvents PaperA.Cubical
open PaperA.Relay.Current PaperA.Relay.Exchange

section FiniteMass
variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

theorem eventMass_product (f : Ω → ℝ) (g : Ξ → ℝ) (A : Ω → Prop) (B : Ξ → Prop) :
    eventMass (fun p : Ω × Ξ => f p.1 * g p.2) (fun p => A p.1 ∧ B p.2) =
      eventMass f A * eventMass g B := by
  unfold eventMass
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : A a <;> by_cases hb : B b <;>
    simp only [ha,hb,ite_true,ite_false,and_true,and_false,mul_zero,zero_mul]

theorem eventMass_singleton (f : Ω → ℝ) (a : Ω) : eventMass f (fun w => w = a) = f a := by
  unfold eventMass
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
  · intro w _ hw
    rw [ite_eq_right hw]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem eventMass_push (μ : Ω → ℝ) (T : Ω → Ξ) (A : Ω → Prop) (B : Ξ → Prop) :
    eventMass μ (fun x => A x ∧ B (T x)) =
      ∑ y, if B y then eventMass μ (fun x => A x ∧ T x = y) else 0 := by
  have dist :
      (∑ y, if B y then eventMass μ (fun x => A x ∧ T x = y) else 0) =
        ∑ y, ∑ x, if A x ∧ T x = y ∧ B y then μ x else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    unfold eventMass
    by_cases h : B y
    · rw [ite_eq_left h]
      apply Finset.sum_congr rfl
      intro x _
      by_cases k : A x ∧ T x = y <;> simp [h,k]
    · simp [h]
  rw [dist]
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (T x)]
  · by_cases hA : A x <;> by_cases hB : B (T x) <;> simp [hA,hB]
  · intro y _ h
    rw [ite_eq_right (fun hs => h hs.2.1.symm)]
  · exact fun h => (h (Finset.mem_univ _)).elim

end FiniteMass

variable {V E : Type*} [Fintype E]

def productLaw {Ω Ξ : Type*} (μ : Ω → ℝ) (ν : Ξ → ℝ) (p : Ω × Ξ) : ℝ :=
  μ p.1 * ν p.2

def bothMarked (G : Graph V E) (marks₁ marks₂ : Finset (Finset E))
    (p : Finset E × Finset E) : Prop :=
  HasMarks G marks₁ p.1 ∧ HasMarks G marks₂ p.2

def strippedPair (marks₁ marks₂ : Finset (Finset E)) (p : Finset E × Finset E) :
    Finset E × Finset E :=
  (removeMark p.1 (markUnion marks₁),removeMark p.2 (markUnion marks₂))

theorem marked_cavity_pair_mass_eq (G : Graph V E) (W : Bits E →ₗ[Bit] Bits (Fin 4))
    (marks₁ marks₂ : Finset (Finset E))
    (n₁ : NullSubgraph G W (markUnion marks₁)) (n₂ : NullSubgraph G W (markUnion marks₂))
    (w₁ : HasMarks G marks₁ (markUnion marks₁)) (w₂ : HasMarks G marks₂ (markUnion marks₂))
    {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (A : Finset E × Finset E → Prop) :
    eventMass (productLaw (nullSubgraphLaw G x W) (nullSubgraphLaw G x W))
      (fun p => bothMarked G marks₁ marks₂ p ∧ A (strippedPair marks₁ marks₂ p)) =
      (eventMass (nullSubgraphLaw G x W) (HasMarks G marks₁) *
        eventMass (nullSubgraphLaw G x W) (HasMarks G marks₂)) *
        eventMass (productLaw
          (nullSubgraphLaw G (cavityActivity (cavity G (markUnion marks₁)) x) W)
          (nullSubgraphLaw G (cavityActivity (cavity G (markUnion marks₂)) x) W)) A := by
  let μ := nullSubgraphLaw G x W
  let μ₁ := nullSubgraphLaw G (cavityActivity (cavity G (markUnion marks₁)) x) W
  let μ₂ := nullSubgraphLaw G (cavityActivity (cavity G (markUnion marks₂)) x) W
  let r₁ := eventMass μ (HasMarks G marks₁)
  let r₂ := eventMass μ (HasMarks G marks₂)
  have fibre (b : Finset E × Finset E) :
      eventMass (productLaw μ μ) (fun p =>
        bothMarked G marks₁ marks₂ p ∧ strippedPair marks₁ marks₂ p = b) =
          (r₁ * r₂) * productLaw μ₁ μ₂ b := by
    have shape : (fun p => bothMarked G marks₁ marks₂ p ∧ strippedPair marks₁ marks₂ p = b) =
        (fun p => (HasMarks G marks₁ p.1 ∧ removeMark p.1 (markUnion marks₁) = b.1) ∧
          (HasMarks G marks₂ p.2 ∧ removeMark p.2 (markUnion marks₂) = b.2)) := by
      funext p
      apply propext
      constructor
      · rintro ⟨⟨a,b'⟩,eq⟩
        exact ⟨⟨a,congrArg Prod.fst eq⟩,⟨b',congrArg Prod.snd eq⟩⟩
      · rintro ⟨⟨a,ea⟩,⟨b',eb⟩⟩
        exact ⟨⟨a,b'⟩,Prod.ext ea eb⟩
    rw [shape]
    unfold productLaw
    rw [eventMass_product μ μ (fun X => HasMarks G marks₁ X ∧ removeMark X (markUnion marks₁) = b.1)
      (fun Y => HasMarks G marks₂ Y ∧ removeMark Y (markUnion marks₂) = b.2),
      marked_background_event_eq G W marks₁ n₁ w₁ hx (fun X => X = b.1),
      marked_background_event_eq G W marks₂ n₂ w₂ hx (fun Y => Y = b.2),
      eventMass_singleton,eventMass_singleton]
    change (r₁ * μ₁ b.1) * (r₂ * μ₂ b.2) = _
    ring
  change _ = (r₁ * r₂) * eventMass (productLaw μ₁ μ₂) A
  rw [eventMass_push _ (strippedPair marks₁ marks₂) (bothMarked G marks₁ marks₂) A]
  change _ = (r₁ * r₂) * ∑ b, if A b then productLaw μ₁ μ₂ b else 0
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hA : A b
  · simpa only [hA,ite_true] using fibre b
  · simp only [hA,ite_false,mul_zero]

omit [Fintype E] in
theorem markUnion_two (A B : Finset E) : markUnion {A,B} = unionEdges (A,B) := by
  ext e
  simp [mem_markUnion,mem_unionEdges_iff]

omit [Fintype E] in
theorem markUnion_empty : markUnion (∅ : Finset (Finset E)) = ∅ := by
  ext e
  simp [mem_markUnion]

theorem pair_marks_null_of_cycles (G : Graph V E) (W : Bits E →ₗ[Bit] Bits (Fin 4))
    {X A B : Finset E} (nullX : NullSubgraph G W X)
    (a : Whole G X A) (b : Whole G X B) (sep : A ≠ B)
    (classes : W (edgeBits A) = W (edgeBits B)) : NullSubgraph G W (markUnion {A,B}) := by
  have ha := boundary_of_closed_subset a.subset a.closed nullX.1
  have hb := boundary_of_closed_subset b.subset b.closed nullX.1
  have disj : Disjoint A B := Finset.disjoint_left.mpr fun _ he hf =>
    sep (whole_eq_of_shared_edge a b he hf)
  rw [markUnion_two]
  unfold NullSubgraph
  simp only [edgeBits_disjoint_union disj,map_add,ha,hb,classes,ZModModule.add_self,and_self]

section Torus
variable {L : ℕ} [NeZero L]

theorem cavityActivity_exp_eq (H : Finset (Bond L)) {w : ℝ} (hw : 0 < w) :
    cavityActivity H (fun _ => Real.exp (-w)) = maskedTanh H (fun _ => currentCoupling w) := by
  funext e
  simp only [cavityActivity,maskedTanh,tanh_currentCoupling hw]

theorem marked_cavity_failure_le (marks₁ marks₂ : Finset (Finset (Bond L)))
    (n₁ : NullSubgraph (graph L) h (markUnion marks₁)) (n₂ : NullSubgraph (graph L) h (markUnion marks₂))
    (w₁ : HasMarks (graph L) marks₁ (markUnion marks₁)) (w₂ : HasMarks (graph L) marks₂ (markUnion marks₂))
    {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (τ : ℕ)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v)) :
    let μ := nullSubgraphLaw (graph L) (fun _ => Real.exp (-w)) h
    eventMass (productLaw μ μ) (fun P => bothMarked (graph L) marks₁ marks₂ P ∧
        ¬GoodCavities P (markUnion marks₁,markUnion marks₂) τ) ≤
      (eventMass μ (HasMarks (graph L) marks₁) * eventMass μ (HasMarks (graph L) marks₂)) *
        cavityTail L (τ + 1) C c := by
  let H₁ := cavity (graph L) (markUnion marks₁)
  let H₂ := cavity (graph L) (markUnion marks₂)
  let A (P : Finset (Bond L) × Finset (Bond L)) : Prop :=
    (Large (graph L) supDistance (τ + 1) P.1 ∨ Large (graph L) supDistance (τ + 1) P.2) ∨
      CommonLarge (graph L) supDistance (τ + 1) H₁ H₂ P
  have eq (P : Finset (Bond L) × Finset (Bond L)) :
      ¬ GoodCavities P (markUnion marks₁,markUnion marks₂) τ ↔ A (strippedPair marks₁ marks₂ P) := by
    constructor
    · intro h
      by_contra no
      dsimp only [A] at no
      push Not at no
      exact h ⟨no.1.1,no.1.2,no.2⟩
    · intro bad good
      rcases bad with (left | right) | common
      · exact good.left left
      · exact good.right right
      · exact good.common common
  dsimp only
  simp_rw [eq]
  rw [marked_cavity_pair_mass_eq (graph L) h marks₁ marks₂ n₁ n₂ w₁ w₂ (fun e => (Real.exp_pos _).le)]
  have nonneg (X : Finset (Bond L)) :
      0 ≤ nullSubgraphLaw (graph L) (fun _ => Real.exp (-w)) h X :=
    nullSubgraphLaw_nonneg _ _ (fun _ => (Real.exp_pos _).le) _ _
  have enon (B : Finset (Bond L) → Prop) : 0 ≤
      eventMass (nullSubgraphLaw (graph L) (fun _ => Real.exp (-w)) h) B := by
    unfold eventMass
    exact Finset.sum_nonneg fun X _ => by split <;> first | exact nonneg X | rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (enon _) (enon _))
  rw [cavityActivity_exp_eq _ hw,cavityActivity_exp_eq _ hw]
  exact torus_uniform_cavity_tails H₁ H₂ hw hC hc (τ + 1) decay

/-- Sum over all allowable choices of marks. Repeated choices are permitted,
as with the spectator orbit in the manuscript. -/
theorem marked_failure_union_bound {J : Type*} (choices : Finset J)
    (marks₁ marks₂ : J → Finset (Finset (Bond L)))
    (n₁ : ∀ j ∈ choices, NullSubgraph (graph L) h (markUnion (marks₁ j)))
    (n₂ : ∀ j ∈ choices, NullSubgraph (graph L) h (markUnion (marks₂ j)))
    (w₁ : ∀ j ∈ choices, HasMarks (graph L) (marks₁ j) (markUnion (marks₁ j)))
    (w₂ : ∀ j ∈ choices, HasMarks (graph L) (marks₂ j) (markUnion (marks₂ j)))
    {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (τ : ℕ)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v)) (A : Finset (Bond L) × Finset (Bond L) → Prop)
    (cover : ∀ P, A P → ∃ j ∈ choices, bothMarked (graph L) (marks₁ j) (marks₂ j) P ∧
      ¬GoodCavities P (markUnion (marks₁ j),markUnion (marks₂ j)) τ) :
    let μ := nullSubgraphLaw (graph L) (fun _ => Real.exp (-w)) h
    eventMass (productLaw μ μ) A ≤ (∑ j ∈ choices, eventMass μ (HasMarks (graph L) (marks₁ j)) *
      eventMass μ (HasMarks (graph L) (marks₂ j))) * cavityTail L (τ + 1) C c := by
  intro μ
  have m0 (p : Finset (Bond L) × Finset (Bond L)) : 0 ≤ productLaw μ μ p := by
    unfold productLaw
    exact mul_nonneg (nullSubgraphLaw_nonneg _ _ (fun _ => (Real.exp_pos _).le) _ _)
      (nullSubgraphLaw_nonneg _ _ (fun _ => (Real.exp_pos _).le) _ _)
  refine (eventMass_le_sum m0 choices A
    (fun j P => bothMarked (graph L) (marks₁ j) (marks₂ j) P ∧
      ¬GoodCavities P (markUnion (marks₁ j),markUnion (marks₂ j)) τ) cover).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => marked_cavity_failure_le _ _ (n₁ j hj) (n₂ j hj) (w₁ j hj) (w₂ j hj)
    hw hC hc τ decay

end Torus
end
end PaperA.Relay.Marked
-/
-- P1 END PaperA.RelayCavityIndependence

-- P1 SOURCE PaperA.RelayFourSourceTransport block
/-
module

public import PaperA.RelayCavityIndependence
public import PaperA.RelayGoodSchedule

/-! Finite switching for a pair of high-temperature supports. A path in
their symmetric difference swaps the colours of exactly the edges that
occur in a single copy. -/

@[expose] public section
namespace PaperA.Relay.Exchange
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.FK PaperA.Ising PaperA.FiniteBadEvents

variable {V E : Type*} [Fintype V] [Fintype E]

theorem clusterCharge_boundary_zero (G : Graph V E) (A : Finset E) :
    clusterCharge G A ((incident G).mulVecLin (edgeBits A)) = 0 := by
  rw [← LinearMap.mem_ker, ← range_columns_eq_ker_clusterCharge]
  refine ⟨fun _ => 1, ?_⟩
  rw [← extend_boundary]
  congr 1

/-- In the graph carrying the combined four sources, the first source
shares its component with at least one of the three other sources. -/
theorem first_source_reach_of_four_boundary {G : Graph V E} {A : Finset E}
    {a b c d : V}
    (h : (incident G).mulVecLin (edgeBits A) = twoSource a b + twoSource c d) :
    Reach G A a b ∨ Reach G A a c ∨ Reach G A a d := by
  by_contra absent
  obtain ⟨hb,hcd⟩ := not_or.mp absent
  obtain ⟨hc,hd⟩ := not_or.mp hcd
  let k := componentOf G A a
  have different (v : V) (notReach : ¬ Reach G A a v) : componentOf G A v ≠ k :=
    fun eq => notReach ((componentOf_eq_iff_reach G A a v).mp eq.symm)
  have single (v : V) : clusterCharge G A (Pi.single v 1) k =
      if componentOf G A v = k then 1 else 0 := by
    simp [clusterCharge,Pi.single,Function.update]
  have zero := clusterCharge_boundary_zero G A
  rw [h] at zero
  have atFirst := congrFun zero k
  simp only [twoSource,map_add,Pi.add_apply,single,show componentOf G A a = k from rfl,
    different b hb,different c hc,different d hd,ite_true,ite_false,add_zero,Pi.zero_apply] at atFirst
  exact one_ne_zero atFirst

omit [Fintype V] [Fintype E] in
def pathSwitchMask (G : Graph V E) (u v : V) (A : Finset E) : Finset E :=
  if path : Reach G A u v then path.exists_simplePath.choose else ∅

omit [Fintype V] [Fintype E] in
theorem pathSwitchMask_subset (G : Graph V E) (u v : V) (A : Finset E) :
    pathSwitchMask G u v A ⊆ A := by
  by_cases path : Reach G A u v
  · rw [pathSwitchMask,dite_eq_left path]
    obtain ⟨_,sub,_⟩ := path.exists_simplePath.choose_spec
    exact sub
  · rw [pathSwitchMask,dite_eq_right path]
    exact Finset.empty_subset _

omit [Fintype V] in
theorem pathSwitchMask_boundary {G : Graph V E} {u v : V} {A : Finset E}
    (path : Reach G A u v) :
    (incident G).mulVecLin (edgeBits (pathSwitchMask G u v A)) = twoSource u v := by
  rw [pathSwitchMask,dite_eq_left path]
  obtain ⟨_,_,simple⟩ := path.exists_simplePath.choose_spec
  exact simple.boundary

def sourcePair (G : Graph V E) (ξ ζ : Bits V) (P : Finset E × Finset E) : Prop :=
  (incident G).mulVecLin (edgeBits P.1) = ξ ∧ (incident G).mulVecLin (edgeBits P.2) = ζ

def sourcePairWeight (x : E → ℝ) (P : Finset E × Finset E) : ℝ :=
  sourceWeight x P.1 * sourceWeight x P.2

omit [Fintype E] in
theorem sourcePairWeight_nonneg (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (P : Finset E × Finset E) :
    0 ≤ sourcePairWeight x P := by
  unfold sourcePairWeight sourceWeight
  exact mul_nonneg (Finset.prod_nonneg fun e _ => hx e) (Finset.prod_nonneg fun e _ => hx e)

theorem sourcePair_mass (G : Graph V E) (x : E → ℝ) (ξ ζ : Bits V) :
    eventMass (sourcePairWeight x) (sourcePair G ξ ζ) = sourceSum G x ξ * sourceSum G x ζ := by
  let boundary (q : Bits V) (A : Finset E) := (incident G).mulVecLin (edgeBits A) = q
  have one (q : Bits V) : eventMass (sourceWeight x) (boundary q) = sourceSum G x q := by
    unfold eventMass sourceSum
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : (incident G).mulVecLin (edgeBits A) = q <;> simp only [boundary,h,ite_false,ite_true]
  calc
    _ = eventMass (sourceWeight x) (boundary ξ) * eventMass (sourceWeight x) (boundary ζ) :=
      PaperA.Relay.Marked.eventMass_product (sourceWeight x) (sourceWeight x) (boundary ξ) (boundary ζ)
    _ = _ := by rw [one,one]

omit [Fintype V] in
theorem connected_source_pair_mass_le (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (ξ ζ : Bits V) (u v : V) :
    eventMass (sourcePairWeight x) (fun P => sourcePair G ξ ζ P ∧ Reach G (P.1 ∆ P.2) u v) ≤
      eventMass (sourcePairWeight x) (sourcePair G (ξ + twoSource u v) (ζ + twoSource u v)) := by
  let mask := pathSwitchMask G u v
  apply PaperA.Relay.eventMass_le_of_transport _ (sourcePairWeight_nonneg x hx) _ _ (toggle mask)
    (toggle_involutive mask).injective.injOn
  · intro P _
    exact toggle_product_weight x mask P (pathSwitchMask_subset G u v _)
  · intro P ⟨⟨hl,hr⟩,path⟩
    have b := pathSwitchMask_boundary path
    change (incident G).mulVecLin (edgeBits (P.1 ∆ pathSwitchMask G u v (P.1 ∆ P.2))) = _ ∧
      (incident G).mulVecLin (edgeBits (P.2 ∆ pathSwitchMask G u v (P.1 ∆ P.2))) = _
    simp only [edgeBits_xor,map_add,hl,hr,b,and_self]

end
end PaperA.Relay.Exchange
-/
-- P1 END PaperA.RelayFourSourceTransport

-- P1 SOURCE PaperA.RelaySlotPartnerMass block
/-
module

public import PaperA.RelayScanSlotTransport

/-! Partner masses at the six rows of the fixed-slot density table.
The active relay partner retains an actual whole winding component. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

def windingPartnerMass (L : ℕ) [NeZero L] (x : ℝ) : ℝ :=
  eventMass (sectorLaw L x) hasNonzeroWindingComponent

theorem windingPartnerMass_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ windingPartnerMass L x :=
  eventMass_nonneg_sector hx _

theorem Lane.relayMass_le_windingPartnerMass (lane : Lane L) {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    lane.relayMass x m ≤ windingPartnerMass L x := by
  apply eventMass_mono (sectorLaw_nonneg L hx)
  rintro X ⟨t, ⟨a,b⟩⟩
  exact ⟨b.edges,b.whole,fun zero => lane.class_ne_zero (b.winding.symm.trans zero)⟩

theorem Lane.nucleationMass_le_one (lane : Lane L) {x : ℝ} (hx : 0 ≤ x) :
    lane.nucleationMass x ≤ 1 :=
  (eventMass_mono (sectorLaw_nonneg L hx) (B := fun _ => True) (fun _ _ => trivial)).trans_eq
    (eventMass_sector_unrestricted x hx)

def Lane.scanPartnerType (lane : Lane L) (i j : Fin (lane.M + 2)) (X : Finset (Bond L)) : Prop :=
  if j = i then
    if i.val = 0 ∨ i.val = lane.M + 1 then True else hasNonzeroWindingComponent X
  else lane.partnerTypeAt i.val j X

def Lane.scanActiveMass (lane : Lane L) (x : ℝ) (i : Fin (lane.M + 2)) : ℝ :=
  if i.val = 0 ∨ i.val = lane.M + 1 then 1 else windingPartnerMass L x

theorem Lane.scanActiveMass_nonneg (lane : Lane L) {x : ℝ} (hx : 0 ≤ x) (i : Fin (lane.M + 2)) :
    0 ≤ lane.scanActiveMass x i := by
  unfold Lane.scanActiveMass
  split
  · positivity
  · exact windingPartnerMass_nonneg hx

set_option maxHeartbeats 850000 in
theorem Lane.scanAt_partner_type (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b)
    (i j : Fin (lane.M + 2)) {budget : ℕ} {mask : Finset (Bond L) → Finset (Bond L)}
    (scan : ScanPrefix lane τ i budget mask) {t : LaneTuple lane} (d : lane.densityDomain τ t) :
    lane.scanPartnerType i j ((lane.scanAt i mask t).2 j) := by
  let s := lane.run i.val t
  have pre := (lane.density_prefix hL cut gap 0 d i.val i.isLt.le).2.1
  by_cases active : j = i
  · subst j
    by_cases ends : i.val = 0 ∨ i.val = lane.M + 1
    · simp only [Lane.scanPartnerType,ite_true,ends]
    · obtain ⟨left,right⟩ := not_or.mp ends
      have type : lane.relayType i.val (s.2 i) := by
        simpa only [Lane.partnerTypeAt,left,right,lt_irrefl,ite_false] using pre.2 i
      obtain ⟨id,⟨a,b⟩⟩ := type
      have h := relay_scan_image_has_winding lane (by omega) id b (scan.band t d left right)
      have image : (lane.scanAt i mask t).2 i =
          scanDifference (s.2 i) (mask (scanDifference s.1 (s.2 i))) :=
        congrArg Prod.snd (lane.scanAt_active i mask t)
      simp only [Lane.scanPartnerType,ite_true,ends,ite_false]
      rw [image]
      exact h
  · simp only [Lane.scanPartnerType,active,ite_false,lane.scanAt_other i j active mask t]
    exact pre.2 j

theorem Lane.scan_partner_product (lane : Lane L) (x : ℝ) (hx : 0 ≤ x) (i : Fin (lane.M + 2)) :
    (∏ j, eventMass (sectorLaw L x) (lane.scanPartnerType i j)) =
      lane.scanActiveMass x i * lane.inactiveMass x i := by
  have active : eventMass (sectorLaw L x) (lane.scanPartnerType i i) = lane.scanActiveMass x i := by
    by_cases ends : i.val = 0 ∨ i.val = lane.M + 1
    · have eq : lane.scanPartnerType i i = fun _ => True := by
        funext P
        simp only [Lane.scanPartnerType,ends,ite_true]
      rw [eq,eventMass_sector_unrestricted x hx,Lane.scanActiveMass,ite_eq_left ends]
    · have eq : lane.scanPartnerType i i = hasNonzeroWindingComponent := by
        funext P
        simp only [Lane.scanPartnerType,ends,ite_true,ite_false]
      rw [eq,Lane.scanActiveMass,ite_eq_right ends,windingPartnerMass]
  have inactive (j : Fin (lane.M + 2)) (hj : j ∈ Finset.univ.erase i) :
      lane.scanPartnerType i j = lane.partnerTypeAt i.val j := by
    funext P
    simp only [Lane.scanPartnerType,(Finset.mem_erase.mp hj).1,ite_false]
  calc
    _ = eventMass (sectorLaw L x) (lane.scanPartnerType i i) *
        ∏ j ∈ Finset.univ.erase i, eventMass (sectorLaw L x) (lane.scanPartnerType i j) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    _ = _ := by
      rw [active]
      congr 1
      exact Finset.prod_congr rfl fun j hj => congrArg (eventMass (sectorLaw L x)) (inactive j hj)

def Lane.boundaryPartnerMass (lane : Lane L) (x : ℝ) (n : ℕ) : ℝ :=
  ∏ j, eventMass (sectorLaw L x) (lane.partnerTypeAt n j)

theorem Lane.boundary_partner_mass_at_endpoints (lane : Lane L) (hL : 5 ≤ L) (x : ℝ) (hx : 0 ≤ x)
    {n : ℕ} (ends : n = 0 ∨ n = lane.M + 2) :
    lane.boundaryPartnerMass x n = eventMass (tupleLaw x) (lane.typeAt 0) := by
  rcases ends with rfl | rfl
  · exact (lane_initial_type_mass lane x hx).symm
  · exact (lane_terminal_partner_mass lane hL x).symm.trans (lane_initial_type_mass lane x hx).symm

theorem Lane.boundary_partner_mass_interior (lane : Lane L) (hL : 5 ≤ L) (x : ℝ) (hx : 0 ≤ x)
    {n : ℕ} (hn : 0 < n) (last : n ≤ lane.M + 1) :
    lane.nucleationMass x * lane.boundaryPartnerMass x n = eventMass (tupleLaw x) (lane.typeAt 0) := by
  let i : Fin (lane.M + 2) := ⟨0,by omega⟩
  let p n (j : Fin (lane.M + 2)) := eventMass (sectorLaw L x) (lane.partnerTypeAt n j)
  have init : p 0 i = lane.nucleationMass x := by
    have eq : lane.partnerTypeAt 0 i = lane.nucleationType := by
      funext P
      simp [Lane.partnerTypeAt,i]
    dsimp only [p]
    rw [eq,Lane.nucleationMass]
  have used : p n i = 1 := by
    have eq : lane.partnerTypeAt n i = fun _ => True := by
      funext P
      simp [Lane.partnerTypeAt,i,ne_of_gt hn]
    dsimp only [p]
    rw [eq,eventMass_sector_unrestricted x hx]
  have inactive :
      (∏ j ∈ Finset.univ.erase i, p n j) = ∏ j ∈ Finset.univ.erase i, p 0 j := by
    apply Finset.prod_congr rfl
    intro j hj
    have jn : j.val ≠ 0 := fun eq => (Finset.mem_erase.mp hj).1 (Fin.ext eq)
    exact lane_inactive_partner_mass_eq lane hL x last j jn
  have splitN := Finset.mul_prod_erase Finset.univ (p n) (Finset.mem_univ i)
  have split0 := Finset.mul_prod_erase Finset.univ (p 0) (Finset.mem_univ i)
  rw [used,one_mul,inactive] at splitN
  rw [init] at split0
  change lane.nucleationMass x * (∏ j, p n j) = _
  rw [← splitN,split0]
  exact (lane_initial_type_mass lane x hx).symm

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelaySlotPartnerMass
