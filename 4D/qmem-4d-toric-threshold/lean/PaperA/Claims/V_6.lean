module

public import PaperA.NativeOrderedTwoSidedLifetime

/-!
# V.6 · Two-sided exponential thermal-frame memory

Paper label: cor:two-sided.

Checked Lean declarations:
- `PaperA.LowTemperature.native_ordered_two_sided_exponential_lifetime`
- `PaperA.LowTemperature.native_ordered_log_lifetime_linear`
- `PaperA.LowTemperature.native_ordered_memory_and_two_sided_lifetime`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKHalfBoxBoundaryLaw block
/-
module

public import PaperA.FKSurfaceHalfBoxCoordinates

/-! The two standard half-box laws with a common wired base. The other
faces are free in the lower law and wired in the upper law. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.FK.LocalArmDensity PaperA.NativeCellGap

/-- Zero inward height is the base face. -/
def halfBoxBase (k : ℕ) (v : HalfBoxVertex k) : Prop :=
  (v (Fin.last 3)).val = 0

def halfBoxCore (k : ℕ) (v : HalfBoxVertex k) : Prop :=
  (∀ j : Fin 3, 0 < (v j.castSucc).val ∧ (v j.castSucc).val < 2*k) ∧
  (v (Fin.last 3)).val < k

def halfBoxBoundary (k : ℕ) : BoundaryVertex (halfBoxBase k) → Prop :=
  Sum.elim (fun _ => True) (fun v => ¬ halfBoxCore k v.val)

def halfBoxMixedGraph (k : ℕ) : Graph (BoundaryVertex (halfBoxBase k)) (HalfBoxBond k) :=
  (halfBoxGraph k).collapseBoundary (halfBoxBase k)

def halfBoxWiredGraph (k : ℕ) : Graph (BoundaryVertex (halfBoxBoundary k)) (HalfBoxBond k) :=
  (halfBoxMixedGraph k).collapseBoundary (halfBoxBoundary k)

def halfBoxFaceBonds (k : ℕ) : Finset (HalfBoxBond k) :=
  Finset.univ.filter (fun e => halfBoxBase k ((halfBoxGraph k).src e) ∨
    halfBoxBase k ((halfBoxGraph k).dst e))

def halfBoxParameter (k : ℕ) (p t : ℝ) : HalfBoxBond k → ℝ :=
  markedParameter (halfBoxFaceBonds k) (fun _ => p) t

def halfBoxBaseCenter (k : ℕ) : HalfBoxVertex k := fun j =>
  ⟨if j = Fin.last 3 then 0 else k,by
    by_cases h : j = Fin.last 3 <;> simp only [halfBoxWidth,h,ite_true,ite_false] <;> omega⟩

/-- The inward bond emanating from the center of the base. -/
def halfBoxContact {k : ℕ} (hk : 0 < k) : HalfBoxBond k :=
  ⟨(Fin.last 3,halfBoxBaseCenter k),by
    simpa only [halfBoxBaseCenter,halfBoxWidth,ite_true] using hk⟩

theorem halfBoxContact_marked {k : ℕ} (hk : 0 < k) :
    halfBoxContact hk ∈ halfBoxFaceBonds k := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,Or.inl rfl⟩

/-- Index zero already uses a half-box of positive depth. -/
def halfBoxOccupationGap (n : ℕ) (p t : ℝ) : ℝ :=
  let k := n+1
  let e := halfBoxContact (Nat.succ_pos n)
  graphEvent (halfBoxWiredGraph k) (halfBoxParameter k p t) (fun ω => e ∈ ω) -
    graphEvent (halfBoxMixedGraph k) (halfBoxParameter k p t) (fun ω => e ∈ ω)

variable {T L d k : ℕ} {u : SurfaceVertex T L d}

theorem surfaceHalfBoxBase_relabel (fits : SurfaceHalfBoxFits u k) (hk : 0 < k)
    (upper : Bool) (x : HalfBoxVertex k) :
    surfaceHalfBoxBase u k upper ((surfaceHalfBoxVertexEquiv fits upper) x) ↔ halfBoxBase k x := by
  let j := Fin.last 3
  have coord := surfaceHalfBoxVertexEquiv_coord fits upper x j
  have depth := fits.depth_le
  have size := fits.normal_le
  have last : (x j).val ≤ k := by
    have := (x j).isLt
    simpa only [j,halfBoxWidth,ite_true,Nat.lt_succ_iff] using this
  change (((surfaceHalfBoxVertexEquiv fits upper x).val.val j).val = T-d ∨
    ((surfaceHalfBoxVertexEquiv fits upper x).val.val j).val = T+d) ↔ (x j).val = 0
  rw [coord]
  cases upper <;> simp only [j,surfaceHalfBoxMin,surfaceHalfBoxReflect,halfBoxPosition,halfBoxWidth,
    ite_true,ite_false,Bool.false_eq_true,true_and,false_and] at last ⊢ <;> omega

theorem surfaceHalfBoxCore_relabel (fits : SurfaceHalfBoxFits u k) (hk : 0 < k)
    (upper : Bool) (x : HalfBoxVertex k) :
    surfaceHalfBoxCore u k upper ((surfaceHalfBoxVertexEquiv fits upper x).val) ↔ halfBoxCore k x := by
  unfold surfaceHalfBoxCore halfBoxCore
  apply and_congr
  · apply forall_congr'
    intro j
    rw [surfaceHalfBoxVertexEquiv_coord]
    have space := (fits.clearance j).1
    simp only [nearPort,surfaceHalfBoxMin,surfaceHalfBoxReflect,halfBoxPosition,
      halfBoxWidth,Fin.castSucc_ne_last,and_false,ite_false]
    omega
  · rw [surfaceHalfBoxVertexEquiv_coord]
    have depth := fits.depth_le
    have size := fits.normal_le
    have bound : (x (Fin.last 3)).val ≤ k := by
      have := (x (Fin.last 3)).isLt
      simpa only [halfBoxWidth,ite_true,Nat.lt_succ_iff] using this
    cases upper <;> simp only [surfaceHalfBoxMin,surfaceHalfBoxReflect,halfBoxPosition,halfBoxWidth,
      ite_true,ite_false,Bool.false_eq_true,true_and,false_and] <;> omega

/-- The bottom-wired graph is the same at every translated or reflected face patch. -/
def surfaceHalfBoxMixedRelabel (fits : SurfaceHalfBoxFits u k) (hk : 0 < k) (upper : Bool) :
    GraphRelabel (halfBoxMixedGraph k) (surfaceHalfBoxMixedGraph u k upper) :=
  (surfaceHalfBoxRelabel fits upper).collapseBoundary (halfBoxBase k)
    (surfaceHalfBoxBase u k upper) (surfaceHalfBoxBase_relabel fits hk upper)

/-- The graph with all boundary vertices wired also transports exactly. -/
def surfaceHalfBoxWiredRelabel (fits : SurfaceHalfBoxFits u k) (hk : 0 < k) (upper : Bool) :
    GraphRelabel (halfBoxWiredGraph k) (surfaceHalfBoxWiredGraph u k upper) := by
  let i := surfaceHalfBoxMixedRelabel fits hk upper
  refine i.collapseBoundary (halfBoxBoundary k) (surfaceHalfBoxBoundary u k upper) ?_
  rintro (ghost | v)
  · exact Iff.rfl
  · change (¬ surfaceHalfBoxCore u k upper (surfaceHalfBoxVertexEquiv fits upper v.val).val) ↔
      ¬ halfBoxCore k v.val
    exact not_congr (surfaceHalfBoxCore_relabel fits hk upper v.val)

private theorem halfBoxMarked_relabel (fits : SurfaceHalfBoxFits u k) (hk : 0 < k) (upper : Bool)
    (e : HalfBoxBond k) :
    ((surfaceHalfBoxRelabel fits upper).edge e).val ∈ surfaceFaceBonds T L d ↔
      e ∈ halfBoxFaceBonds k := by
  let i := surfaceHalfBoxRelabel fits upper
  let f := i.edge e
  have faces :
      f.val ∈ surfaceFaceBonds T L d ↔
        surfaceHalfBoxBase u k upper ((surfaceHalfBoxGraph u k upper).src f) ∨
          surfaceHalfBoxBase u k upper ((surfaceHalfBoxGraph u k upper).dst f) := by
    simp only [surfaceFaceBonds,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨which,src | dst⟩
      · exact Or.inl (by cases which; exacts [Or.inl src,Or.inr src])
      · exact Or.inr (by cases which; exacts [Or.inl dst,Or.inr dst])
    · rintro ((src | src) | (dst | dst))
      · exact ⟨false,Or.inl src⟩
      · exact ⟨true,Or.inl src⟩
      · exact ⟨false,Or.inr dst⟩
      · exact ⟨true,Or.inr dst⟩
  change f.val ∈ surfaceFaceBonds T L d ↔ _
  rw [faces]
  simp only [halfBoxFaceBonds,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases i.ends e with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · rw [hs,hd]
    exact or_congr (surfaceHalfBoxBase_relabel fits hk upper _) (surfaceHalfBoxBase_relabel fits hk upper _)
  · rw [hs,hd]
    exact (or_congr (surfaceHalfBoxBase_relabel fits hk upper _)
      (surfaceHalfBoxBase_relabel fits hk upper _)).trans or_comm

theorem surfaceHalfBoxParameter_relabel (fits : SurfaceHalfBoxFits u k) (hk : 0 < k)
    (upper : Bool) (p t : ℝ) :
    (markedParameter (surfaceFaceBonds T L d) (fun _ => p) t ∘ Subtype.val) ∘
      (surfaceHalfBoxRelabel fits upper).edge = halfBoxParameter k p t := by
  funext e
  simp only [Function.comp_apply,halfBoxParameter,markedParameter,halfBoxMarked_relabel fits hk upper]

/-- Exact equality of upper minus lower occupation after normalizing coordinates. -/
theorem surfaceHalfBox_occupationGap_eq (fits : SurfaceHalfBoxFits u (k+1)) (upper : Bool)
    (p t : ℝ) :
    let e := (surfaceHalfBoxRelabel fits upper).edge (halfBoxContact (Nat.succ_pos k))
    let q := markedParameter (surfaceFaceBonds T L d) (fun _ => p) t ∘
      (Subtype.val : SurfaceHalfBoxBond u (k+1) upper → SurfaceBond T L d)
    graphEvent (surfaceHalfBoxWiredGraph u (k+1) upper) q (fun ω => e ∈ ω) -
      graphEvent (surfaceHalfBoxMixedGraph u (k+1) upper) q (fun ω => e ∈ ω) =
      halfBoxOccupationGap k p t := by
  dsimp only
  let hk := Nat.succ_pos k
  let iw := surfaceHalfBoxWiredRelabel fits hk upper
  let im := surfaceHalfBoxMixedRelabel fits hk upper
  let q := markedParameter (surfaceFaceBonds T L d) (fun _ => p) t ∘
    (Subtype.val : SurfaceHalfBoxBond u (k+1) upper → SurfaceBond T L d)
  let e := halfBoxContact hk
  change graphEvent _ q (fun ω => iw.edge e ∈ ω) - graphEvent _ q (fun ω => im.edge e ∈ ω) = _
  rw [iw.graphEvent_occupied_map,im.graphEvent_occupied_map]
  change graphEvent _ (q ∘ (surfaceHalfBoxRelabel fits upper).edge) (fun ω => e ∈ ω) -
    graphEvent _ (q ∘ (surfaceHalfBoxRelabel fits upper).edge) (fun ω => e ∈ ω) = _
  rw [surfaceHalfBoxParameter_relabel fits hk upper]
  rfl

theorem halfBoxOccupationGap_measurable (n : ℕ) (p : ℝ) :
    Measurable (halfBoxOccupationGap n p) :=
  (measurable_graphEvent_marked (halfBoxWiredGraph (n+1)) (halfBoxFaceBonds (n+1)) (fun _ => p)
    (fun ω => halfBoxContact (Nat.succ_pos n) ∈ ω)).sub
  (measurable_graphEvent_marked (halfBoxMixedGraph (n+1)) (halfBoxFaceBonds (n+1)) (fun _ => p)
    (fun ω => halfBoxContact (Nat.succ_pos n) ∈ ω))

theorem halfBoxOccupationGap_bounds (n : ℕ) {p t : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ halfBoxOccupationGap n p t ∧ halfBoxOccupationGap n p t ≤ t := by
  let k := n+1
  let e := halfBoxContact (Nat.succ_pos n)
  let q := halfBoxParameter k p t
  let G := halfBoxMixedGraph k
  let A (ω : Finset (HalfBoxBond k)) := e ∈ ω
  have ha : admissible q := markedParameter_admissible _ (fun _ => hp) ht
  have lower : graphEvent G q A ≤ graphEvent (halfBoxWiredGraph k) q A :=
    graphEvent_le_collapseBoundary G (halfBoxBoundary k) (.inl ()) trivial ha A
      (fun _ _ h ha => h ha)
  have nonneg : 0 ≤ graphEvent G q A := by
    unfold graphEvent
    exact Finset.sum_nonneg (fun ω _ => by split; exacts [graphLaw_nonneg G ha ω,le_rfl])
  have upper := graphEvent_occupied_le_parameter (halfBoxWiredGraph k) ha e
  have param : q e = t := by
    exact ite_eq_left (halfBoxContact_marked (Nat.succ_pos n))
  rw [param] at upper
  exact ⟨sub_nonneg.mpr lower,(sub_le_self _ nonneg).trans upper⟩

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKHalfBoxBoundaryLaw

-- P1 SOURCE PaperA.FKHaloSubgraphComparison block
/-
module

public import PaperA.FKHaloQuotient

/-! Compare an increasing event of a physical subgraph under its free FK
law and under the quotient law produced by fixing an enclosing exterior. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped Classical

variable {V E W F X Y : Type*}
  [Fintype V] [Fintype E] [Fintype W] [Fintype F] [Fintype Y]
  {G : Graph V E} {H : Graph W F} {K : Graph X Y}

/-- Boundary identifications affect the sampling law. The event still reads
the original physical bonds of the smaller free graph. -/
theorem graphEvent_inducedHalo_ge_of_range (halo : K.Embedding H) (i : G.Embedding H)
    (hinside : ∀ e, i.edge e ∈ Set.range halo.edge)
    {p : F → ℝ} (hp : admissible p) (outside : Finset F)
    (B : Finset E → Prop) (hB : ∀ a b, a ⊆ b → B a → B b) :
    let inside := (· ∈ Set.range halo.edge)
    let lift : {f // inside f} ↪ F := ⟨Subtype.val, Subtype.val_injective⟩
    graphEvent G (p ∘ i.edge) B ≤
      graphEvent (inducedHaloGraph H inside outside) (p ∘ Subtype.val)
        (fun ω => B (i.restrict (ω.map lift))) := by
  let inside := (· ∈ Set.range halo.edge)
  let lift : {f // inside f} ↪ F := ⟨Subtype.val, Subtype.val_injective⟩
  let q := halo.exteriorParameter p outside
  have hr (ω : Finset F) : i.restrict ((restrictTo inside ω).map lift) = i.restrict ω := by
    ext e
    simp only [Graph.Embedding.mem_restrict, Finset.mem_map]
    constructor
    · rintro ⟨⟨f, hf⟩, hmem, rfl⟩
      exact (mem_restrictTo _ _ _).mp hmem
    · intro he
      exact ⟨⟨i.edge e, hinside e⟩, (mem_restrictTo _ _ _).mpr he, rfl⟩
  have heq : q ∘ i.edge = p ∘ i.edge := by
    funext e
    simp [q, Graph.Embedding.exteriorParameter, hinside e]
  have hcompare := graphEvent_restrict_ge i (halo.exteriorParameter_admissible hp outside) B hB
  change graphEvent G (q ∘ i.edge) B ≤ graphEvent H q (B ∘ i.restrict) at hcompare
  rw [heq] at hcompare
  have hpinned := graphEvent_pinned_eq_on_induced_halo halo p outside
    (fun ω : Finset {f // inside f} => B (i.restrict (ω.map lift)))
  change graphEvent H q (fun ω => B (i.restrict ((restrictTo inside ω).map lift))) = _ at hpinned
  simp_rw [hr] at hpinned
  exact hcompare.trans (le_of_eq hpinned)

end
end PaperA.FK
-/
-- P1 END PaperA.FKHaloSubgraphComparison

-- P1 SOURCE PaperA.FKSurfaceBulkConnection block
/-
module

public import PaperA.FKSurfaceMagnetizationConnection
public import PaperA.IsingXiBoxOffsets
public import PaperA.RelayLatticeSharpnessBoxes

/-! A path from a point to the boundary of a larger wired cube has to meet
the local rectangular boundary. Exterior conditioning compares its probability
to the fully wired law in that local rectangle. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped Classical
open PaperA.Ising PaperA.Ising.FreeLatticeBox

variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
variable {G : Graph V E} {H : Graph W F}

omit [Fintype V] [Fintype E] in
private theorem reverse_reach (G : Graph V E) (ω : Finset E) {u v : V}
    (h : Reach G ω u v) : Reach G ω v u :=
  (componentOf_eq_iff_reach G ω v u).mp ((componentOf_eq_iff_reach G ω u v).mpr h).symm

omit [Fintype V] [Fintype W] [Fintype F] in
/-- The image of the local interior is separated from the exterior bonds.
An ambient path to a vertex outside the image therefore hits the local boundary. -/
theorem reach_wiredBoundary_of_reach_outside (i : G.Embedding H) (Q : V → Prop)
    (exposed : ∀ f ∉ Set.range i.edge, ∀ x, ¬ Q x →
      H.src f ≠ i.vertex x ∧ H.dst f ≠ i.vertex x)
    (ω : Finset F) (v : V) {z : W} (outside : z ∉ Set.range i.vertex)
    (path : Reach H ω (i.vertex v) z) :
    Reach (G.collapseBoundary Q) (i.restrict ω) (boundaryVertex Q v) (.inl ()) := by
  let J := G.collapseBoundary Q
  let A := i.restrict ω
  let B := Reach J A (boundaryVertex Q v) (.inl ())
  have follows (w : W) (hw : Reach H ω (i.vertex v) w) :
      B ∨ ∃ x, i.vertex x = w ∧ Reach J A (boundaryVertex Q v) (boundaryVertex Q x) := by
    induction hw with
    | refl => exact Or.inr ⟨v,rfl,.refl⟩
    | @tail a b _ step ih =>
      rcases ih with ok | ⟨x,xeq,localPath⟩
      · exact Or.inl ok
      obtain ⟨f,hf,ends⟩ := step
      by_cases inside : f ∈ Set.range i.edge
      · obtain ⟨e,rfl⟩ := inside
        have he : e ∈ A := (i.mem_restrict _ _).mpr hf
        rw [i.src_eq,i.dst_eq,← xeq] at ends
        rcases ends with ⟨src,dst⟩ | ⟨src,dst⟩
        · have eq : G.src e = x := i.vertex.injective src
          refine Or.inr ⟨G.dst e,dst,localPath.tail ⟨e,he,Or.inl ⟨?_,rfl⟩⟩⟩
          exact congrArg (boundaryVertex Q) eq
        · have eq : G.dst e = x := i.vertex.injective dst
          refine Or.inr ⟨G.src e,src,localPath.tail ⟨e,he,Or.inr ⟨rfl,?_⟩⟩⟩
          exact congrArg (boundaryVertex Q) eq
      · left
        have boundary : Q x := by
          by_contra hn
          rcases ends with ⟨src,_⟩ | ⟨_,dst⟩
          · exact (exposed f inside x hn).1 (src.trans xeq.symm)
          · exact (exposed f inside x hn).2 (dst.trans xeq.symm)
        simpa only [boundaryVertex_eq_wired boundary] using localPath
  exact (follows z path).elim id (fun ⟨x,hx,_⟩ => (outside ⟨x,hx⟩).elim)

/-- The connection from an embedded point to an exterior vertex of the
ambient graph has probability at most its local fully wired boundary arm. -/
theorem graphEvent_reach_outside_le_wiredBoundary (i : G.Embedding H) (Q : V → Prop)
    (exposed : ∀ f ∉ Set.range i.edge, ∀ x, ¬ Q x →
      H.src f ≠ i.vertex x ∧ H.dst f ≠ i.vertex x)
    (v : V) (z : W) (outside : z ∉ Set.range i.vertex)
    {p : F → ℝ} (hp : ∀ f, 0 < p f ∧ p f < 1) :
    graphEvent H p (fun ω => Reach H ω z (i.vertex v)) ≤
      graphEvent (G.collapseBoundary Q) (p ∘ i.edge)
        (fun ω => Reach (G.collapseBoundary Q) ω (.inl ()) (boundaryVertex Q v)) := by
  let J := G.collapseBoundary Q
  let P (w : W) := ¬ ∃ x, i.vertex x = w ∧ ¬ Q x
  let A (ω : Finset E) := Reach J ω (.inl ()) (boundaryVertex Q v)
  have compatible (u : V) : P (i.vertex u) ↔ Q u := by
    constructor
    · intro h
      by_contra hn
      exact h ⟨u,rfl,hn⟩
    · intro h
      rintro ⟨x,hx,hn⟩
      exact hn ((i.vertex.injective hx).symm ▸ h)
  have hub : P z := fun ⟨x,hx,_⟩ => outside ⟨x,hx⟩
  have exterior (f : F) (hf : f ∉ Set.range i.edge) :
      P (H.src f) ∧ P (H.dst f) := by
    constructor <;> rintro ⟨x,hx,hn⟩
    · exact (exposed f hf x hn).1 hx.symm
    · exact (exposed f hf x hn).2 hx.symm
  have localLaw := graphEvent_restrict_le_wired i hp Q P compatible z hub exterior A
    (fun _ _ h hA => reach_mono _ h hA)
  have first : graphEvent H p (fun ω => Reach H ω z (i.vertex v)) ≤
      graphEvent H p (A ∘ i.restrict) := by
    apply graphEvent_mono_event H (fun f => ⟨(hp f).1.le,(hp f).2.le⟩)
    intro ω path
    have reversed : Reach H ω (i.vertex v) z := reverse_reach H ω path
    have hit := reach_wiredBoundary_of_reach_outside i Q exposed ω v outside reversed
    exact reverse_reach J (i.restrict ω) hit
  exact first.trans localLaw

end
end PaperA.FK

namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.LocalArmDensity PaperA.NativeCellGap PaperA.Ising.Xi

/-- The vertex boundary of the centered nearest-neighbor cube. -/
abbrev wiredCubeBoundary (R : ℕ) : BoxVertex R → Prop := (· ∈ boxOuterBoundary R)

/-- The center-to-boundary connection in the fully wired cube. -/
def wiredCubeConnection (R : ℕ) (p : ℝ) : ℝ :=
  let B := wiredCubeBoundary R
  let J := (boxGraph R).collapseBoundary B
  graphEvent J (fun _ => p) (fun ω => Reach J ω (.inl ()) (boundaryVertex B (center R)))

private theorem boundaryVertex_inj_of_free {X : Type*} {B : X → Prop} {u v : X}
    (free : ¬ B v) (eq : boundaryVertex B u = boundaryVertex B v) : u = v := by
  rw [boundaryVertex_eq_free free] at eq
  by_cases hu : B u
  · rw [boundaryVertex_eq_wired hu] at eq
    cases eq
  · rw [boundaryVertex_eq_free hu] at eq
    exact congrArg Subtype.val (Sum.inr.inj eq)

private theorem offsetVertex_not_cubeBoundary {T R : ℕ} (off : Axis → ℕ)
    (room : ∀ j, off j+2*T < 2*R) (positive : ∀ j, 0 < off j) (u : BoxVertex T) :
    ¬ wiredCubeBoundary R (offsetVertices off (fun j => (room j).le) u) := by
  apply (not_mem_boxOuterBoundary_iff _).mpr
  intro j
  rw [offsetVertices_val]
  have bound := (u j).isLt
  have low := positive j
  have high := room j
  omega

private def surfaceIntoWiredCube {T L d R : ℕ} (off : Axis → ℕ)
    (room : ∀ j, off j+2*T < 2*R) (positive : ∀ j, 0 < off j) :
    (surfaceRectangleGraph T L d).Embedding ((boxGraph R).collapseBoundary (wiredCubeBoundary R)) := by
  let fit := fun j => (room j).le
  let i := offsetEmbedding off fit
  refine ⟨⟨fun u => boundaryVertex (wiredCubeBoundary R) (i.vertex u.val), ?_⟩,
    (surfaceRectangleEmbedding T L d).edge.trans i.edge, fun _ => rfl, ?_⟩
  · intro u v eq
    exact Subtype.ext (i.vertex.injective (boundaryVertex_inj_of_free
      (offsetVertex_not_cubeBoundary off room positive v.val) eq))
  · intro e
    exact congrArg (boundaryVertex (wiredCubeBoundary R)) (i.dst_eq e.val)

private theorem surfaceOffset_neighbor {T L d R : ℕ} {off : Axis → ℕ}
    (fit : ∀ j, off j+2*T ≤ 2*R) {x : SurfaceVertex T L d}
    (hL : L ≤ T) (hd : d ≤ T) (lpos : 0 < L) (dpos : 0 < d)
    (hx : ¬ surfaceFullBoundary T L d x) (w : BoxVertex R)
    (near : ∀ j, nearPort 1 ((offsetVertices off fit x.val j).val) (w j).val) :
    ∃ y : SurfaceVertex T L d, offsetVertices off fit y.val = w := by
  have hi := (not_surfaceFullBoundary_iff_inner hL hd lpos dpos x).mp hx
  have coord (j : Axis) : off j ≤ (w j).val ∧ (w j).val-off j ≤ 2*T ∧
      nearPort (if j = Fin.last 3 then d else L) T ((w j).val-off j) := by
    let r := if j = Fin.last 3 then d else L
    have rpos : 0 < r := by unfold r; split <;> assumption
    have rfit : r ≤ T := by unfold r; split <;> assumption
    have old : nearPort (r-1) T (x.val j).val := by
      have h := hi j
      dsimp only [r]
      split <;> rename_i eq <;> simpa only [eq,ite_true,ite_false,CubeCoord] using h
    have adj := near j
    simp only [offsetVertices_val,nearPort] at adj
    change off j ≤ (w j).val ∧ (w j).val-off j ≤ 2*T ∧ nearPort r T ((w j).val-off j)
    unfold nearPort at old ⊢
    omega
  let y : BoxVertex T := fun j => ⟨(w j).val-off j, by have := (coord j).2.1; omega⟩
  refine ⟨⟨y,fun j => (coord j).2.2⟩,?_⟩
  funext j
  apply Fin.ext
  exact Nat.sub_add_cancel (coord j).1

private theorem surfaceOffset_edge_of_endpoints {T L d R : ℕ} {off : Axis → ℕ}
    (fit : ∀ j, off j+2*T ≤ 2*R) (e : BoxBond R) (x y : SurfaceVertex T L d)
    (src : offsetVertices off fit x.val = (boxGraph R).src e)
    (dst : offsetVertices off fit y.val = (boxGraph R).dst e) :
    ∃ f : SurfaceBond T L d, offsetEdges off fit f.val = e := by
  have delta (j : Axis) : (y.val j).val = (x.val j).val + if j = e.val.1 then 1 else 0 := by
    have a := congrArg (fun u : BoxVertex R => (u j).val) src
    have b := congrArg (fun u : BoxVertex R => (u j).val) dst
    simp only [offsetVertices_val,boxGraph_src_val,boxGraph_dst_val] at a b
    omega
  let f : BoxBond T := ⟨(e.val.1,x.val),by
    change (x.val e.val.1).val < 2*T
    have h := delta e.val.1
    rw [ite_eq_left rfl] at h
    have bound := (y.val e.val.1).isLt
    omega⟩
  have ends : (boxGraph T).dst f = y.val := by
    funext j
    apply Fin.ext
    rw [boxGraph_dst_val]
    exact (delta j).symm
  let g : SurfaceBond T L d := ⟨f,x.property,by rw [ends]; exact y.property⟩
  exact ⟨g,Subtype.ext (Prod.ext rfl src)⟩

private theorem surfaceIntoWiredCube_exposed {T L d R : ℕ}
    (hL : L ≤ T) (hd : d ≤ T) (lpos : 0 < L) (dpos : 0 < d)
    (off : Axis → ℕ) (room : ∀ j, off j+2*T < 2*R) (positive : ∀ j, 0 < off j) :
    let i := surfaceIntoWiredCube (T:=T) (L:=L) (d:=d) (R:=R) off room positive
    let J := (boxGraph R).collapseBoundary (wiredCubeBoundary R)
    ∀ e ∉ Set.range i.edge, ∀ x, ¬ surfaceFullBoundary T L d x →
      J.src e ≠ i.vertex x ∧ J.dst e ≠ i.vertex x := by
  dsimp only
  intro e outside x hx
  let fit := fun j => (room j).le
  let u := offsetVertices off fit x.val
  have free : ¬ wiredCubeBoundary R u := offsetVertex_not_cubeBoundary off room positive x.val
  have adj : Step (boxGraph R) ({e} : Finset (BoxBond R)) ((boxGraph R).src e) ((boxGraph R).dst e) :=
    ⟨e,Finset.mem_singleton_self _,Or.inl ⟨rfl,rfl⟩⟩
  constructor
  · intro eq
    have src : (boxGraph R).src e = u := boundaryVertex_inj_of_free free eq
    have unit := boxStep_unit _ _ adj
    rw [src] at unit
    obtain ⟨y,dst⟩ := surfaceOffset_neighbor fit hL hd lpos dpos hx ((boxGraph R).dst e) unit
    exact outside (surfaceOffset_edge_of_endpoints fit e x y src.symm dst)
  · intro eq
    have dst : (boxGraph R).dst e = u := boundaryVertex_inj_of_free free eq
    have unit := boxStep_unit _ _ (step_symm _ _ adj)
    rw [dst] at unit
    obtain ⟨y,src⟩ := surfaceOffset_neighbor fit hL hd lpos dpos hx ((boxGraph R).src e) unit
    exact outside (surfaceOffset_edge_of_endpoints fit e y x src dst.symm)

/-- In an enclosing wired cube centered at the chosen point, reaching the
outer boundary is bounded by the local rectangle's wired connection probability. -/
theorem wiredCubeConnection_le_surfaceWiredConnection_of_offset {T L d R : ℕ}
    (hL : L ≤ T) (hd : d ≤ T) (lpos : 0 < L) (dpos : 0 < d)
    (off : Axis → ℕ) (room : ∀ j, off j+2*T < 2*R) (positive : ∀ j, 0 < off j)
    (x : SurfaceVertex T L d) (atCenter : ∀ j, (x.val j).val+off j = R)
    {p : ℝ} (hp : 0 < p ∧ p < 1) :
    wiredCubeConnection R p ≤ surfaceWiredConnection T L d p x := by
  let i := surfaceIntoWiredCube (T:=T) (L:=L) (d:=d) (R:=R) off room positive
  have outside : (.inl () : BoundaryVertex (wiredCubeBoundary R)) ∉ Set.range i.vertex := by
    rintro ⟨u,eq⟩
    change boundaryVertex (wiredCubeBoundary R)
      (offsetVertices off (fun j => (room j).le) u.val) = .inl () at eq
    rw [boundaryVertex_eq_free (offsetVertex_not_cubeBoundary off room positive u.val)] at eq
    cases eq
  have position : i.vertex x = boundaryVertex (wiredCubeBoundary R) (center R) := by
    change boundaryVertex (wiredCubeBoundary R) (offsetVertices off (fun j => (room j).le) x.val) = _
    congr 1
    funext j
    exact Fin.ext (atCenter j)
  have compare := graphEvent_reach_outside_le_wiredBoundary i (surfaceFullBoundary T L d)
    (surfaceIntoWiredCube_exposed hL hd lpos dpos off room positive) x (.inl ()) outside
    (p:=fun _ => p) (fun _ => hp)
  rw [position] at compare
  exact compare

/-- A cube of radius `2T+1` can be centered around any vertex of the
rectangle. The same cube-center probability therefore bounds every local site. -/
theorem wiredCubeConnection_le_surfaceWiredConnection {T L d : ℕ}
    (hL : L ≤ T) (hd : d ≤ T) (lpos : 0 < L) (dpos : 0 < d)
    (x : SurfaceVertex T L d) {p : ℝ} (hp : 0 < p ∧ p < 1) :
    wiredCubeConnection (2*T+1) p ≤ surfaceWiredConnection T L d p x := by
  let off (j : Axis) := 2*T+1-(x.val j).val
  apply wiredCubeConnection_le_surfaceWiredConnection_of_offset hL hd lpos dpos off
    (fun j => ?_) (fun j => ?_) x (fun j => ?_) hp <;>
    have h := (x.val j).isLt <;> dsimp only [off] <;> omega

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKSurfaceBulkConnection

-- P1 SOURCE PaperA.FKSurfaceIncidentIsing block
/-
module

public import PaperA.FKSurfaceIsingOrder

/-! Removing boundary-to-boundary interactions turns the induced rectangle
into an incident-edge finite volume while preserving the upper bound. -/

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in
/-- Set the interaction on the specified edges to zero. -/
def removeIsingCouplings (K : E → ℝ) (S : Finset E) (e : E) : ℝ :=
  @ite ℝ (e ∈ S) (Classical.propDecidable _) 0 (K e)

/-- Edges with both endpoints fixed contribute only a known factor.
Removing them can only increase the opposite-to-equal partition ratio. -/
theorem isingTwoFacePartition_ratio_le_of_remove_fixedEdges (G : Graph V E) (K : E → ℝ)
    (u v : V) (hne : u ≠ v) (S : Finset E)
    (ends : ∀ e ∈ S, (G.src e = u ∨ G.src e = v) ∧ (G.dst e = u ∨ G.dst e = v))
    (hK : ∀ e ∈ S, 0 ≤ K e) :
    let K' := removeIsingCouplings K S
    isingTwoFacePartition G K u v 0 1 / isingTwoFacePartition G K u v 0 0 ≤
      isingTwoFacePartition G K' u v 0 1 / isingTwoFacePartition G K' u v 0 0 := by
  let K' := removeIsingCouplings K S
  let spin (a b : Bit) (x : V) := if x = u then a else b
  let C (a b : Bit) := ∑ e, if e ∈ S then
    K e * spinSign (spin a b (G.src e)+spin a b (G.dst e)) else 0
  have fixed (s : Bits V) {a b : Bit} (hs : s u = a ∧ s v = b)
      {x : V} (hx : x = u ∨ x = v) : s x = spin a b x := by
    rcases hx with rfl | rfl
    · simpa only [spin,ite_eq_left rfl] using hs.1
    · simpa only [spin,ite_eq_right hne.symm] using hs.2
  have weight (s : Bits V) {a b : Bit} (hs : s u = a ∧ s v = b) :
      isingWeight G K s = Real.exp (C a b)*isingWeight G K' s := by
    rw [isingWeight,isingWeight,← Real.exp_add,add_comm]
    unfold C
    rw [← Finset.sum_add_distrib]
    apply congrArg Real.exp
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : e ∈ S
    · simp only [K',removeIsingCouplings,h,ite_true,zero_mul,zero_add,
        fixed s hs (ends e h).1,fixed s hs (ends e h).2]
    · simp only [K',removeIsingCouplings,h,ite_false,add_zero]
  have partition (a b : Bit) :
      isingTwoFacePartition G K u v a b =
        Real.exp (C a b) * isingTwoFacePartition G K' u v a b := by
    unfold isingTwoFacePartition
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s u = a ∧ s v = b
    · rw [ite_eq_left hs,ite_eq_left hs]
      exact weight s hs
    · rw [ite_eq_right hs,ite_eq_right hs,mul_zero]
  have spin_le (a : Bit) : spinSign a ≤ 1 := by
    unfold spinSign
    split <;> norm_num
  have order : C 0 1 ≤ C 0 0 := by
    unfold C
    apply Finset.sum_le_sum
    intro e _
    by_cases h : e ∈ S
    · simp only [h,ite_true,spin,ite_self,add_zero,spinSign_zero]
      exact mul_le_mul_of_nonneg_left (spin_le _) (hK e h)
    · simp only [h,ite_false,le_rfl]
  have nonneg (a b : Bit) : 0 ≤ isingTwoFacePartition G K' u v a b := by
    unfold isingTwoFacePartition
    exact Finset.sum_nonneg (fun _ _ => by split; exacts [(Real.exp_pos _).le,le_rfl])
  change _ ≤ isingTwoFacePartition G K' u v 0 1 / isingTwoFacePartition G K' u v 0 0
  rw [partition,partition,← div_mul_div_comm]
  exact (mul_le_mul_of_nonneg_right ((div_le_one (Real.exp_pos _)).mpr (Real.exp_le_exp.mpr order))
      (div_nonneg (nonneg 0 1) (nonneg 0 0))).trans_eq (one_mul _)

end

namespace FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.NativeCellGap

/-- Within the outer rectangle, avoiding its boundary means lying in the
rectangle with all radii reduced by one. -/
theorem not_surfaceFullBoundary_iff_inner {T L d : ℕ} (hL : L ≤ T) (hd : d ≤ T)
    (lpos : 0 < L) (dpos : 0 < d) (v : SurfaceVertex T L d) :
    ¬ surfaceFullBoundary T L d v ↔ surfaceInRectangle T (L-1) (d-1) v.val := by
  have tang (j : Fin 3) : T-L ≤ (v.val j.castSucc).val ∧ (v.val j.castSucc).val ≤ T+L := by
    have q := v.property j.castSucc
    simp only [Fin.castSucc_ne_last,ite_false,nearPort] at q
    change (v.val j.castSucc).val ≤ T+L ∧ T ≤ (v.val j.castSucc).val+L at q
    omega
  have norm : T-d ≤ (v.val (Fin.last 3)).val ∧ (v.val (Fin.last 3)).val ≤ T+d := by
    have q := v.property (Fin.last 3)
    change nearPort d T (v.val (Fin.last 3)).val at q
    unfold nearPort at q
    omega
  constructor
  · intro non j
    induction j using Fin.lastCases with
    | last =>
      have avoid : ¬ ((v.val (Fin.last 3)).val = T-d ∨ (v.val (Fin.last 3)).val = T+d) :=
        fun h => non (Or.inl h)
      change nearPort (d-1) T (v.val (Fin.last 3)).val
      unfold nearPort
      omega
    | cast j =>
      have low : (v.val j.castSucc).val ≠ T-L := fun h =>
        non (Or.inr ⟨(j,true),(surfaceLateralStrip_zero_iff (j,true) v.val).2 ⟨tang,norm,h⟩⟩)
      have high : (v.val j.castSucc).val ≠ T+L := fun h =>
        non (Or.inr ⟨(j,false),(surfaceLateralStrip_zero_iff (j,false) v.val).2 ⟨tang,norm,h⟩⟩)
      have range := tang j
      simp only [Fin.castSucc_ne_last,ite_false]
      change nearPort (L-1) T (v.val j.castSucc).val
      unfold nearPort
      omega
  · intro inside boundary
    rcases boundary with (lower | upper) | ⟨⟨j,o⟩,lateral⟩
    · have h := inside (Fin.last 3)
      change nearPort (d-1) T (v.val (Fin.last 3)).val at h
      change (v.val (Fin.last 3)).val = T-d at lower
      unfold nearPort at h
      omega
    · have h := inside (Fin.last 3)
      change nearPort (d-1) T (v.val (Fin.last 3)).val at h
      change (v.val (Fin.last 3)).val = T+d at upper
      unfold nearPort at h
      omega
    · have face := ((surfaceLateralStrip_zero_iff (j,o) v.val).1 lateral).2.2
      have h := inside j.castSucc
      simp only [Fin.castSucc_ne_last,ite_false] at h
      change nearPort (L-1) T (v.val j.castSucc).val at h
      unfold nearPort at h
      cases o <;> simp only [Bool.false_eq_true,ite_true,ite_false] at face <;> omega

/-- The cut discards only interactions between two fixed boundary sites. -/
def surfaceBoundaryOnlyBonds (T L d : ℕ) : Finset (SurfaceBond T L d) :=
  Finset.univ.filter (fun e => surfaceFullBoundary T L d ((surfaceRectangleGraph T L d).src e) ∧
    surfaceFullBoundary T L d ((surfaceRectangleGraph T L d).dst e))

/-- The ratio with only edges incident to the interior rectangle active. -/
def surfaceIncidentIsingRatio (T L d : ℕ) (β : ℝ) : ℝ :=
  let J := surfaceSplitBoundaryGraph T L d
  let K := removeIsingCouplings (fun _ => β) (surfaceBoundaryOnlyBonds T L d)
  isingTwoFacePartition J K (.inl false) (.inl true) 0 1 /
    isingTwoFacePartition J K (.inl false) (.inl true) 0 0

/-- The active edges in the incident convention are exactly those with
at least one endpoint in the smaller rectangle. -/
theorem surfaceBoundaryOnlyBonds_notMem_iff_incident {T L d : ℕ}
    (hL : L ≤ T) (hd : d ≤ T) (lpos : 0 < L) (dpos : 0 < d) (e : SurfaceBond T L d) :
    e ∉ surfaceBoundaryOnlyBonds T L d ↔
      surfaceInRectangle T (L-1) (d-1) ((surfaceRectangleGraph T L d).src e).val ∨
      surfaceInRectangle T (L-1) (d-1) ((surfaceRectangleGraph T L d).dst e).val := by
  simp only [surfaceBoundaryOnlyBonds,Finset.mem_filter,Finset.mem_univ,true_and,
    not_and_or,not_surfaceFullBoundary_iff_inner hL hd lpos dpos]

/-- Every ambient box bond incident to the inner rectangle already lies
in the outer rectangle. The active bond labels omit no such ambient bond. -/
theorem exists_surfaceBond_of_incident_inner {T L d : ℕ} (lpos : 0 < L) (dpos : 0 < d)
    (e : BoxBond T)
    (touches : surfaceInRectangle T (L-1) (d-1) ((boxGraph T).src e) ∨
      surfaceInRectangle T (L-1) (d-1) ((boxGraph T).dst e)) :
    ∃ f : SurfaceBond T L d, f.val = e := by
  let G := boxGraph T
  have preserve {u v : BoxVertex T} (inside : surfaceInRectangle T (L-1) (d-1) u)
      (unit : ∀ j, nearPort 1 (u j).val (v j).val) : surfaceInRectangle T L d v := by
    intro j
    have hu := inside j
    have hv := unit j
    change nearPort (if j = Fin.last 3 then d-1 else L-1) T (u j).val at hu
    change nearPort (if j = Fin.last 3 then d else L) T (v j).val
    by_cases h : j = Fin.last 3 <;> simp only [h,ite_true,ite_false,nearPort] at hu hv ⊢ <;> omega
  have step : Step G ({e} : Finset (BoxBond T)) (G.src e) (G.dst e) :=
    ⟨e,Finset.mem_singleton_self _,Or.inl ⟨rfl,rfl⟩⟩
  have unit := PaperA.FK.LocalArmDensity.boxStep_unit (G.src e) (G.dst e) step
  rcases touches with src | dst
  · exact ⟨⟨e,preserve src (fun _ => ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩),
      preserve src unit⟩,rfl⟩
  · exact ⟨⟨e,preserve dst (fun j => ⟨(unit j).2,(unit j).1⟩),
      preserve dst (fun _ => ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩)⟩,rfl⟩

private theorem surfaceBoundaryOnlyBonds_mem {T L d : ℕ} (e : SurfaceBond T L d) :
    e ∈ surfaceBoundaryOnlyBonds T L d ↔
      surfaceFullBoundary T L d ((surfaceRectangleGraph T L d).src e) ∧
        surfaceFullBoundary T L d ((surfaceRectangleGraph T L d).dst e) := by
  simp only [surfaceBoundaryOnlyBonds,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem splitSurfaceEndpoint {T L d : ℕ} (v : SurfaceVertex T L d)
    (h : surfaceFullBoundary T L d v) :
    splitBoundaryVertex (surfaceFullBoundary T L d) surfaceBoundarySide v = .inl false ∨
      splitBoundaryVertex (surfaceFullBoundary T L d) surfaceBoundarySide v = .inl true := by
  rw [splitBoundaryVertex_eq_side _ h]
  cases surfaceBoundarySide v
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem splitSurfaceFixedEdges {T L d : ℕ} (e : SurfaceBond T L d)
    (h : e ∈ surfaceBoundaryOnlyBonds T L d) :
    (((surfaceSplitBoundaryGraph T L d).src e = .inl false) ∨
      ((surfaceSplitBoundaryGraph T L d).src e = .inl true)) ∧
    (((surfaceSplitBoundaryGraph T L d).dst e = .inl false) ∨
      ((surfaceSplitBoundaryGraph T L d).dst e = .inl true)) := by
  have both := (surfaceBoundaryOnlyBonds_mem e).mp h
  exact ⟨splitSurfaceEndpoint _ both.1,splitSurfaceEndpoint _ both.2⟩

private theorem splitSurfaceRoots_ne (T L d : ℕ) :
    (Sum.inl false : SplitBoundaryVertex (surfaceFullBoundary T L d)) ≠ .inl true := by
  intro eq
  cases eq

/-- The incident-edge ratio bounds the full induced-rectangle ratio. -/
theorem surfaceSplitIsingRatio_le_incident (T L d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    surfaceSplitIsingRatio T L d β ≤ surfaceIncidentIsingRatio T L d β :=
  isingTwoFacePartition_ratio_le_of_remove_fixedEdges (surfaceSplitBoundaryGraph T L d)
    (fun _ => β) (.inl false) (.inl true) (splitSurfaceRoots_ne T L d)
    (surfaceBoundaryOnlyBonds T L d) splitSurfaceFixedEdges (fun _ _ => hβ)

end
end FreeLatticeBox
end PaperA.Ising

namespace PaperA.FK.LocalArmDensity

open PaperA.Ising.FreeLatticeBox Set

/-- A common incident-volume ratio exponent supplies the split-volume
hypothesis, with the same exponent. -/
theorem splitIsingSurfaceOrder_of_incident {β b : ℝ} (hβ : 0 ≤ β)
    (ratio : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ L₀ : ℕ, ∃ L ≥ L₀,
      surfaceIncidentIsingRatio L L ⌊δ*(L : ℝ)⌋₊ β ≤ Real.exp (-(b*(L : ℝ)^3))) :
    SplitIsingSurfaceOrder β b := by
  intro δ hδ L₀
  obtain ⟨L,hL,r⟩ := ratio δ hδ L₀
  exact ⟨L,hL,(surfaceSplitIsingRatio_le_incident L L _ hβ).trans r⟩

end PaperA.FK.LocalArmDensity

namespace PaperA.FK.SlabEnlargement

open PaperA.FK.LocalArmDensity PaperA.Ising.FreeLatticeBox Set

/-- D.1 from an incident-edge Ising surface estimate and the two
half-space inputs. The finite change of boundary convention is internal. -/
theorem exists_admissibleTriple_of_incidentIsing_and_analytic_halfSpace {β q b : ℝ} (hβ : 0 < β)
    (below : isingBondIntens β < q) (hq : q < 1) (hb : 0 < b)
    (ratio : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ L₀ : ℕ, ∃ L ≥ L₀,
      surfaceIncidentIsingRatio L L ⌊δ*(L : ℝ)⌋₊ β ≤ Real.exp (-(b*(L : ℝ)^3)))
    (aFree : AnalyticOnNhd ℝ (halfBoxContactSpinLimit false β) (Ioi 0))
    (aWired : AnalyticOnNhd ℝ (halfBoxContactSpinLimit true β) (Ioi 0))
    (high : ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ :=
  exists_admissibleTriple_of_splitIsing_and_analytic_halfSpace hβ below hq hb
    (splitIsingSurfaceOrder_of_incident hβ.le ratio) aFree aWired high

end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSurfaceIncidentIsing

-- P1 SOURCE PaperA.GibbsRegionalExponentialFlow block
/-
module

public import PaperA.GibbsRegionalProtection
public import PaperA.GibbsRegionalChannelKraus
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Matrix.Normed

/-! The finite-dimensional exponential of the physical generator
commutes with reference amplification and solves the stated ODE. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator
open Matrix NormedSpace PaperA.DiamondNorm PaperA.TraceNorm PaperA.QuantumChannels

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev MatrixEnd (n : Type*) [Fintype n] [DecidableEq n] :=
  (n → n → ℂ) →L[ℂ] (n → n → ℂ)

local instance : NormedAlgebra ℚ (MatrixEnd n) :=
  NormedAlgebra.restrictScalars ℚ ℂ (MatrixEnd n)

def matrixEndOfLinear (M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : MatrixEnd n :=
  (show (n → n → ℂ) →ₗ[ℂ] (n → n → ℂ) from M).toContinuousLinearMap

/-- The exponentially evolved linear map, expressed on the same matrix
coordinates as the generator. -/
def linearExponential (M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (exp (t • (matrixEndOfLinear M))).toLinearMap

theorem linearExponential_zero (M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    linearExponential M 0 = LinearMap.id := by
  change (exp ((0 : ℝ) • matrixEndOfLinear M)).toLinearMap =
    (LinearMap.id : (n → n → ℂ) →ₗ[ℂ] (n → n → ℂ))
  have hs : (0 : ℝ) • matrixEndOfLinear M = (0 : MatrixEnd n) :=
    zero_smul ℝ (matrixEndOfLinear M)
  have he : exp ((0 : ℝ) • matrixEndOfLinear M) = (1 : MatrixEnd n) :=
    (congrArg (fun T : MatrixEnd n => exp T) hs).trans NormedSpace.exp_zero
  exact congrArg ContinuousLinearMap.toLinearMap he

def amplifyMatrixEnd (R : Type*) [Fintype R] [DecidableEq R] :
    MatrixEnd n →ₐ[ℂ] MatrixEnd (n × R) where
  toFun M := matrixEndOfLinear (amplify R M.toLinearMap)
  map_zero' := by ext Y i j; rfl
  map_one' := by ext Y i j; rfl
  map_add' M N := by ext Y i j; rfl
  map_mul' M N := by ext Y i j; rfl
  commutes' z := by ext Y i j; rfl

theorem amplify_linearExponential {R : Type*} [Fintype R] [DecidableEq R]
    (M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (t : ℝ) :
    amplify R (linearExponential M t) = linearExponential (amplify R M) t := by
  let A : MatrixEnd n →ₐ[ℂ] MatrixEnd (n × R) := amplifyMatrixEnd R
  have continuousA : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  have h := NormedSpace.map_exp A continuousA (t • (matrixEndOfLinear M))
  have scalar : A (t • (matrixEndOfLinear M)) =
      t • matrixEndOfLinear (amplify R M) := by
    ext Y i j
    rfl
  rw [scalar] at h
  exact congrArg ContinuousLinearMap.toLinearMap h

theorem linearExponential_hasDerivAt (M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Y : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun t => linearExponential M t Y) (linearExponential M s (M Y)) s := by
  let A := matrixEndOfLinear M
  let ev : MatrixEnd n →L[ℝ] (n → n → ℂ) :=
    (ContinuousLinearMap.apply ℂ (n → n → ℂ) (show n → n → ℂ from Y)).restrictScalars ℝ
  have h := ev.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const A s)
  exact h

theorem linearExponential_hasDerivAt_left (M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Y : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun t => linearExponential M t Y) (M (linearExponential M s Y)) s := by
  let A := matrixEndOfLinear M
  let ev : MatrixEnd n →L[ℝ] (n → n → ℂ) :=
    (ContinuousLinearMap.apply ℂ (n → n → ℂ) (show n → n → ℂ from Y)).restrictScalars ℝ
  exact ev.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s)

theorem amplified_linearExponential_hasDerivAt (M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (d : ℕ) (Y : Matrix (n × Fin d) (n × Fin d) ℂ) (s : ℝ) :
    HasDerivAt (fun t => amplify (Fin d) (linearExponential M t) Y)
      (amplify (Fin d) (linearExponential M s) (amplify (Fin d) M Y)) s := by
  simp_rw [amplify_linearExponential]
  exact linearExponential_hasDerivAt (amplify (Fin d) M) Y s

/-- The amplified evolution with no derivative or norm assumption beyond
complete positivity and trace preservation of the displayed exponential. -/
def exponentialEvolutionOfChannels (M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (channels : ∀ t ≥ 0, IsChannel (linearExponential M t)) :
    AmplifiedEvolution n where
  generator := M
  atTime := linearExponential M
  initial := linearExponential_zero M
  derivative := amplified_linearExponential_hasDerivAt M
  contraction d s hs Y := traceNorm_amplify_of_isChannel _ (channels s hs) Y

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalExponentialFlow

-- P1 SOURCE PaperA.GibbsRegionalNativeAmplified block
/-
module

public import PaperA.GibbsRegionalNative
public import PaperA.GibbsRegionalAmplifiedColumn
public import PaperA.GibbsRegionalKrausContraction
public import PaperA.R1BFullAgreement
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! The physical local-generator bound for the original six-qubit
encoder, with the full reference system in the same trace-norm test. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
open Matrix PaperA.TraceNorm PaperA.DiamondNorm PaperA.PauliBlockChannel
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.NativeCorrection
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift PaperA.NativeSyndromeResolution

section LinearGenerator
variable {n ι : Type*} [Fintype n] [Fintype ι]

def commutatorLinear (H : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  mulLeftLinearMap n ℂ H - mulRightLinearMap n ℂ H

def dissipatorLinear (S : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  sandwich S - (1 / 2 : ℂ) •
    (mulLeftLinearMap n ℂ (Sᴴ * S) + mulRightLinearMap n ℂ (Sᴴ * S))

def regionalGeneratorLinear (H₀ : Matrix n n ℂ) (H S : ι → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (-Complex.I) • commutatorLinear H₀ +
    ∑ a, ((-Complex.I) • commutatorLinear (H a) + dissipatorLinear (S a))

theorem regionalGeneratorLinear_apply (H₀ : Matrix n n ℂ) (H S : ι → Matrix n n ℂ)
    (Y : Matrix n n ℂ) :
    regionalGeneratorLinear H₀ H S Y = generatorAction H₀ H S Y := by
  simp only [regionalGeneratorLinear,commutatorLinear,dissipatorLinear,generatorAction,commutator,
    daviesDissipator,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    mulLeftLinearMap_apply,mulRightLinearMap_apply]
  rfl

end LinearGenerator

variable {L : ℕ} [NeZero L]

/-- The regional Hamiltonians and dissipators use a common pair of
primal and shifted-dual boxes for each term. Stationarity is imposed on
their sum for the native Gibbs state. -/
structure NativeRegionalBath (hL : 5 ≤ L) (r : ℕ)
    (wX wZ : Edge (Fin L) → ℝ) (ι : Type*) [Fintype ι] where
  stabilizer : NativeOperator L
  stabilizer_mem : stabilizer ∈ nativeStabilizerAlgebra hL
  stabilizer_hermitian : stabilizerᴴ = stabilizer
  correction : ι → NativeOperator L
  jump : ι → NativeOperator L
  correction_hermitian : ∀ a, (correction a)ᴴ = correction a
  primalBox : ι → ShortBox L
  dualBox : ι → ShortBox L
  primal_width : ∀ a i, (primalBox a).width i ≤ r
  dual_width : ∀ a i, (dualBox a).width i ≤ r
  correction_local : ∀ a, correction a ∈ boxCoreSpan hL r (primalBox a) (dualBox a)
  jump_local : ∀ a, jump a ∈ boxCoreSpan hL r (primalBox a) (dualBox a)
  stationary : generatorAction (nativeHamiltonian hL wX wZ + stabilizer) correction jump
    (gibbsBlockPart hL (syndromeGibbsLaw wX wZ) Finset.univ) = 0

def NativeRegionalBath.generator {hL : 5 ≤ L} {r : ℕ} {wX wZ : Edge (Fin L) → ℝ}
    {ι : Type*} [Fintype ι] (B : NativeRegionalBath hL r wX wZ ι) :
    NativeOperator L →ₗ[ℂ] NativeOperator L :=
  regionalGeneratorLinear (nativeHamiltonian hL wX wZ + B.stabilizer) B.correction B.jump

def NativeRegionalBath.strength {hL : 5 ≤ L} {r : ℕ} {wX wZ : Edge (Fin L) → ℝ}
    {ι : Type*} [Fintype ι] (B : NativeRegionalBath hL r wX wZ ι) : ℝ :=
  ∑ a, (3 * ‖B.jump a‖^2 + 2 * ‖B.correction a‖)

theorem NativeRegionalBath.strength_nonneg {hL : 5 ≤ L} {r : ℕ} {wX wZ : Edge (Fin L) → ℝ}
    {ι : Type*} [Fintype ι] (B : NativeRegionalBath hL r wX wZ ι) : 0 ≤ B.strength := by
  unfold NativeRegionalBath.strength
  positivity

def regionalBadWeight (wX wZ : Edge (Fin L) → ℝ) (τ : ℕ) : ℝ :=
  ∑ s ∈ (goodSyndromes τ)ᶜ, (syndromeGibbsLaw wX wZ).weight s

theorem regionalBadWeight_nonneg (wX wZ : Edge (Fin L) → ℝ) (τ : ℕ) :
    0 ≤ regionalBadWeight wX wZ τ :=
  Finset.sum_nonneg fun s _ => (syndromeGibbsLaw wX wZ).weight_nonneg s

def canonicalRegionalFrame (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome) :
    NativeBitstringFrameGeometry L :=
  nativeFrameGeometryOfCodeSpace (canonicalR1BFullData hL) hL V hV hCode (nativeSyndromeProjectors_complete hL)

theorem canonicalRegionalFrame_encoder_eq_native (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome) :
    thermalEncoderKrausMap (canonicalRegionalFrame hL V hV hCode) (syndromeGibbsLaw wX wZ) =
      thermalEncoder hL (canonicalR1BFullData hL) wX wZ V := by
  apply LinearMap.ext
  intro X
  rw [thermalEncoderKrausMap_apply]
  exact (thermalEncoder_eq_frame hL (canonicalR1BFullData hL) wX wZ V hV hCode X).symm

theorem native_regional_reference_drift (hL : 5 ≤ L)
    {r : ℕ} (τ : ℕ) (hcut : 2 * (2 * τ + r) < L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    {wX wZ : Edge (Fin L) → ℝ} {ι : Type*} [Fintype ι]
    (B : NativeRegionalBath hL r wX wZ ι) (d : ℕ)
    (Y : Matrix (Fin 64 × Fin d) (Fin 64 × Fin d) ℂ) (hY : traceNorm Y ≤ 1) :
    let E := thermalEncoderKrausMap (canonicalRegionalFrame hL V hV hCode) (syndromeGibbsLaw wX wZ)
    traceNorm (amplify (Fin d) (B.generator.comp E) Y) ≤ 4096 * B.strength * regionalBadWeight wX wZ τ := by
  let E := thermalEncoderKrausMap (canonicalRegionalFrame hL V hV hCode) (syndromeGibbsLaw wX wZ)
  let bound := B.strength * regionalBadWeight wX wZ τ
  have hB : 0 ≤ bound := mul_nonneg B.strength_nonneg (regionalBadWeight_nonneg _ _ _)
  have column (A : Matrix (Fin 64) (Fin 64) ℂ) (hA : ‖A‖ ≤ 1) :
      traceNorm ((B.generator.comp E) ((1 / (Fintype.card (Fin 64) : ℂ)) • A)) ≤ bound := by
    rw [Fintype.card_fin,LinearMap.comp_apply,thermalEncoderKrausMap_apply,NativeRegionalBath.generator,
      regionalGeneratorLinear_apply]
    exact native_thermal_column_budget hL physicalFaceOrder (canonicalR1BFullData hL)
      (canonicalR1BFullData_singletonLaw hL) τ hcut V hV hCode wX wZ A hA B.stabilizer B.stabilizer_mem
      B.correction B.jump B.primalBox B.dualBox B.primal_width B.dual_width
      B.correction_local B.jump_local B.stationary
  have hb := traceNorm_amplify_le_dim_sq_of_normalized_column (B.generator.comp E) hB column Y
  rw [Fintype.card_fin] at hb
  calc
    _ ≤ (64 : ℝ)^2 * bound * traceNorm Y := hb
    _ ≤ (64 : ℝ)^2 * bound := mul_le_of_le_one_right (by positivity) hY
    _ = _ := by unfold bound; ring

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalNativeAmplified

-- P1 SOURCE PaperA.IsingProjectionTail block
/-
module

public import PaperA.IsingTorusShell

/-! From the absence of a shell connection to the decoder's actual
projection-good condition, including components touching at a vertex. -/

@[expose] public section
namespace PaperA.Ising.Torus
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.Cubical PaperA.Cubical.Grid PaperA.Components

variable {L : ℕ} [NeZero L]

def hasShellConnection (k : ℕ) (ω : Finset (Bond L)) : Prop :=
  ∃ u v, v ∈ supShell u k ∧ Reach (graph L) ω u v

private theorem reach_symm {ω : Finset (Bond L)} {u v : Vertex L} (h : Reach (graph L) ω u v) :
    Reach (graph L) ω v u :=
  (componentOf_eq_iff_reach (graph L) ω v u).mp
    ((componentOf_eq_iff_reach (graph L) ω u v).mpr h).symm

private theorem step_coord (ω : Finset (Bond L)) {x y : Vertex L}
    (h : Step (graph L) ω x y) (i : Axis) : x i = y i ∨ neighbors (x i) (y i) := by
  obtain ⟨e, _, ends⟩ := h
  have h := bond_coord_step e i
  rcases ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · simpa only [hs, hd] using h
  · rw [hs, hd] at h
    exact h.imp Eq.symm Or.symm

private theorem no_arm_close (hL : 5 ≤ L) (τ : ℕ) {ω : Finset (Bond L)}
    (h : ¬ hasShellConnection (τ + 1) ω) {u v : Vertex L}
    (p : Reach (graph L) ω u v) (i : Axis) :
    coordDistance (u i) (v i) ≤ τ := by
  by_contra hn
  have hfar : v ∉ supBall u (τ + 1 - 1) := by simpa using fun hv => hn (mem_supBall.mp hv i)
  obtain ⟨q, hq, hp⟩ := first_hit_supShell hL (Nat.succ_pos τ) p hfar
  exact h ⟨u, q, hq, hp⟩

private theorem offset_difference {a x y : Fin L}
    (h : (x - a).val ≤ (y - a).val) :
    (y - x).val = (y - a).val - (x - a).val := by
  rw [show y - x = (y - a) - (x - a) by abel,
    Fin.sub_val_of_le (show x - a ≤ y - a from h)]

private theorem distance_eq_forward {x y : Fin L} {k : ℕ}
    (h : (y - x).val = k) (hk : 0 < k) (hshort : 2 * k < L) :
    coordDistance x y = k := by
  have hn : y - x ≠ 0 := by
    intro hn
    rw [hn, Fin.val_zero] at h
    omega
  rw [coordDistance, cycleNorm, Fin.val_neg, ite_eq_right hn, h]
  omega

theorem cluster_shortBox_of_no_shell (hL : 5 ≤ L) {τ : ℕ} (hcut : 4 * τ + 2 < L)
    {ω : Finset (Bond L)} (hn : ¬ hasShellConnection (τ + 1) ω) (root : Vertex L) :
    ∃ B : ShortBox L, (∀ i, B.width i = τ) ∧
      ∀ v, Reach (graph L) ω root v → ∀ i, B.inside i (v i) := by
  let wide : ShortBox L := ⟨fun i => root i - (τ : Fin L), fun _ => 2 * τ, by intro i; omega⟩
  let z (i : Axis) (v : Vertex L) := (v i - wide.origin i).val
  have hWide {v : Vertex L} (hv : Reach (graph L) ω root v) (i : Axis) : wide.inside i (v i) :=
    (coordDistance_le_iff_offset (root i) (v i) (by omega : 2 * τ < L)).mp
      (no_arm_close hL τ hn hv i)
  have pick (i : Axis) : ∃ a : Vertex L, Reach (graph L) ω root a ∧
      ∀ v, Reach (graph L) ω root v → z i a ≤ z i v := by
    let T := (Finset.univ : Finset (Vertex L)).filter (fun v => Reach (graph L) ω root v)
    let I := T.image (z i)
    have hT : root ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    have hI : I.Nonempty := ⟨z i root, Finset.mem_image_of_mem _ hT⟩
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp (I.min'_mem hI)
    refine ⟨a, (Finset.mem_filter.mp ha).2, fun v hv => ?_⟩
    rw [heq]
    exact I.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
  choose lower lowerReach lowerBound using pick
  have upperBound (i : Axis) (v : Vertex L) (hv : Reach (graph L) ω (lower i) v) :
      z i v ≤ z i (lower i) + τ := by
    induction hv with
    | refl => omega
    | @tail x y px hxy ih =>
      have hx := (lowerReach i).trans px
      have hy := hx.tail hxy
      by_cases hle : z i y ≤ z i (lower i) + τ
      · exact hle
      · have stepBound : z i y ≤ z i x + 1 := by
          rcases step_coord ω hxy i with he | he
          · simp only [z, ← he]
            omega
          · rcases wide.inside_neighbors_unit_step hL i (hWide hx i) (hWide hy i) he with h | h <;>
              change (y i - wide.origin i).val ≤ (x i - wide.origin i).val + 1 <;> omega
        have hGap : (y i - lower i i).val = τ + 1 := by
          rw [offset_difference (show z i (lower i) ≤ z i y from lowerBound i y hy)]
          change z i y - z i (lower i) = τ + 1
          omega
        have hdist := distance_eq_forward hGap (by omega) (by omega)
        have hclose := no_arm_close hL τ hn (px.tail hxy) i
        omega
  let B : ShortBox L := ⟨fun i => lower i i, fun _ => τ, by intro i; omega⟩
  refine ⟨B, fun _ => rfl, fun v hv i => ?_⟩
  change (v i - lower i i).val ≤ τ
  rw [offset_difference (show z i (lower i) ≤ z i v from lowerBound i v hv)]
  have h := upperBound i v ((reach_symm (lowerReach i)).trans hv)
  change z i v - z i (lower i) ≤ τ
  omega

private theorem corner_is_bond_endpoint (e : Bond L) {v : Vertex L} (h : corner e.val.shape v) :
    v = (graph L).src e ∨ v = (graph L).dst e := by
  rcases h e.val.axis with h₁ | h₂
  · left
    funext i
    by_cases hi : i = e.val.axis
    · subst i; exact h₁
    · have hEq := (e.property i).2.2 hi
      change v i = (e.val.shape i).1
      exact (h i).elim id (fun h => h.trans hEq.symm)
  · right
    funext i
    by_cases hi : i = e.val.axis
    · subst i; exact h₂
    · have hEq := (e.property i).2.2 hi
      change v i = (e.val.shape i).2
      exact (h i).elim (fun h => h.trans hEq) id

private theorem reach_bond_endpoint {ω : Finset (Bond L)} {e : Bond L} (he : e ∈ ω)
    {v : Vertex L} (hv : corner e.val.shape v) : Reach (graph L) ω ((graph L).src e) v := by
  rcases corner_is_bond_endpoint e hv with rfl | rfl
  · exact .refl
  · exact .single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

private def shapeSrc (e : Edge (Fin L)) : Vertex L := fun i => (e.shape i).1

private theorem occupiedBond_mem {ω : Finset (Bond L)} (s : cycles (graph L) ω)
    {e : Edge (Fin L)} (he : e ∈ (edgeEncoding s.val).support) :
    (⟨e, encoding_legal s.val e he⟩ : Bond L) ∈ ω := by
  let b : Bond L := ⟨e, encoding_legal s.val e he⟩
  have hne := Finsupp.mem_support_iff.mp he
  rw [show (edgeEncoding s.val) e = s.val b from edgeEncoding_read _ b] at hne
  by_contra h
  exact hne (s.property.2 b h)

private theorem component_reach {ω : Finset (Bond L)} (s : cycles (graph L) ω)
    {a b : Edge (Fin L)} (h : Connected meet (edgeEncoding s.val).support a b) :
    Reach (graph L) ω (shapeSrc a) (shapeSrc b) := by
  induction h with
  | rel a b h =>
    obtain ⟨ha, hb, v, hva, hvb⟩ := h
    let A : Bond L := ⟨a, encoding_legal s.val a ha⟩
    let B : Bond L := ⟨b, encoding_legal s.val b hb⟩
    have hA := reach_bond_endpoint (e := A) (occupiedBond_mem s ha) hva
    have hB := reach_bond_endpoint (e := B) (occupiedBond_mem s hb) hvb
    exact hA.trans (reach_symm hB)
  | refl => exact .refl
  | symm _ _ _ ih => exact reach_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every syndrome supported in an open graph without a shell connection
has the projection-good property in the fixed decoder. -/
theorem good_of_no_shell (hL : 5 ≤ L) {τ : ℕ} (hcut : 4 * τ + 2 < L)
    {ω : Finset (Bond L)} (s : cycles (graph L) ω)
    (hn : ¬ hasShellConnection (τ + 1) ω) : good (edgeEncoding s.val) τ := by
  intro C hC
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨B, hB, hbox⟩ := cluster_shortBox_of_no_shell hL hcut hn (shapeSrc a)
  refine ⟨B, fun i => (hB i).le, fun e he i => ?_⟩
  obtain ⟨he, hconn⟩ := Finset.mem_filter.mp he
  let b : Bond L := ⟨e, encoding_legal s.val e he⟩
  have hs := component_reach s hconn
  have hd : Reach (graph L) ω (shapeSrc e) ((graph L).dst b) :=
    .single ⟨b, occupiedBond_mem s he, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨hbox _ hs i, hbox _ (hs.trans hd) i⟩

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingProjectionTail

-- P1 SOURCE PaperA.NativeLowTemperatureSheetEndpoints block
/-
module

public import PaperA.NativeLowTemperatureSheetLabels

/-! The completed row-major words represent the exact native membrane
basis. Identify the same sheets in the established one-layer slab model. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.LogicalSignDecomposition
open PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.PauliSlabFilling
open PaperA.PauliSlabReindex PaperA.PauliQuotient PaperA.SlabNetworkFilms

variable {L : ℕ} [NeZero L]

private def zeroMembraneBlock (hL : 5 ≤ L) : SlabBlock L 1 :=
  fun _ => ⟨0, by rw [Nat.div_one]; omega⟩

private theorem zero_membrane_arc_start (hL : 5 ≤ L) (i : Fin 2) :
    (slabScanArcs (zeroMembraneBlock hL) (by decide : 0 < 1) (by omega : 1 < L) i).start = 0 := by
  apply Fin.ext
  rfl

private theorem membrane_root_in_slab (hL : 5 ≤ L) :
    ScanMesh.transverseRoot (slabScanArcs (zeroMembraneBlock hL)
      (by decide : 0 < 1) (by omega : 1 < L)) = (membraneRoot : Word L 2) := by
  unfold ScanMesh.transverseRoot membraneRoot
  rw [zero_membrane_arc_start,zero_membrane_arc_start]

private theorem membrane_prefix_in_slab (hL : 5 ≤ L) (j : SlabDirection) (n : ℕ) :
    (membranePrefixChain j n : TwoChain L).val ∈
      SlabFaceChains j (zeroMembraneBlock hL) (by decide : 0 < 1) (by omega : 1 < L) := by
  change recode (axisWordEquiv (slabAxisFrame j)) (sheetPrefix membraneRoot n) ∈ _
  rw [sheetPrefix_eq_sum,map_sum]
  apply Submodule.sum_mem
  intro m _
  rw [recode_atom]
  intro v hv
  have eq : v = framedSheetFaceWord j m := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
  subst v
  constructor
  · rw [← four_tiles (framedSheetFaceWord j m),insideProduct_four_iff]
    intro i
    by_cases h : ∃ t, transverseAxis (tangentDirection j) t = i
    · rw [slabProduct,dite_eq_left h]
      let t := Classical.choose h
      have hi : i = slabAxisFrame j (Fin.natAdd 2 t) :=
        (Classical.choose_spec h).symm.trans (slabAxisFrame_transverse j t).symm
      change insideTile (slabScanArcs (zeroMembraneBlock hL)
        (by decide : 0 < 1) (by omega : 1 < L) t) (tiles (framedSheetFaceWord j m) i)
      rw [hi,framedSheetFaceWord,axisWordEquiv_tiles]
      have ht (u : Fin 2) : tiles (sheetFaceWord (L := L) membraneRoot m) (Fin.natAdd 2 u) = vertex 0 := by
        fin_cases u <;> rfl
      rw [ht t]
      change (0 - (slabScanArcs (zeroMembraneBlock hL) (by decide : 0 < 1)
        (by omega : 1 < L) t).start).val ≤ _
      simp [zero_membrane_arc_start]
    · simp [slabProduct,h,insideAxis]
  · rw [degree_dirs,framed_sheet_face_dirs]
    exact (tangentDirection j).property

theorem membrane_word_ends (hL : 5 ≤ L) (j : SlabDirection) :
    faceWordPrefix hL (membraneLabel hL j) (L^2) = (logicalMembraneBasis hL j).val := by
  rw [membrane_word_prefix]
  let B := zeroMembraneBlock hL
  have hk : 0 < 1 := by decide
  have hsize : 1 < L := by omega
  have hfull : framedSheetClass hL j B hk hsize =
      placeMembraneChain j (membranePrefixChain j (L^2)) := by
    change quotientTranslationMap hL j B hk hsize
      (slabScanMove j B hk hsize (recode (axisWordEquiv (slabAxisFrame j))
        (sweep (0 : Fin L) L (sweep 0 L (atom (ScanMesh.transverseRoot (slabScanArcs B hk hsize))))))) = _
    rw [show ScanMesh.transverseRoot (slabScanArcs B hk hsize) = membraneRoot from membrane_root_in_slab hL,
      ← sheetPrefix_full]
    change quotientTranslationMap hL j B hk hsize
      (slabScanMove j B hk hsize (membranePrefixChain j (L^2)).val) = _
    let c := membranePrefixChain (L := L) j (L^2)
    have hc : c.val ∈ SlabFaceChains j B hk hsize := membrane_prefix_in_slab hL j (L^2)
    rw [slabScanMove_eq_mkQ j B hk hsize hc]
    change translationOnChains j B hk hsize ⟨c.val,hc⟩ = placeMembraneChain j c
    cases j <;> rfl
  exact hfull.symm.trans (framedSheetClass_eq_logicalMembraneBasis hL j B hk hsize)

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureSheetEndpoints

-- P1 SOURCE PaperA.NativeOrderedTwoSidedLifetime block
/-
module

public import PaperA.NativeExponentialUpperScale
public import PaperA.NativeOrderedPaper

/-! The two-sided exponential scale (V.6) for the canonical thermal
frame at fixed homogeneous penalties in the entire ordered phase. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped ENNReal
open Filter PaperA.GibbsRegional PaperA.Ising.Xi PaperA.Targets

/-- The lower endpoint uses the same constants and size threshold as V.4. -/
theorem native_ordered_two_sided_exponential_lifetime {w : ℝ} (cold : plusCriticalPenalty < w) :
    ∃ (L₀ : ℕ) (C c : ℝ), 32 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        ∀ (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) {g ε : ℝ},
          0 < g → NativeHomogeneousBathFloor hL F w g → admissible ε →
          ENNReal.ofReal (ε * Real.exp (c * (L : ℝ)) / (C * F.rates.gamma0 * (L : ℝ)^8)) ≤
            lifetime (nativeLowTemperatureError hL F w .prescribed) ε ∧
          lifetime (nativeLowTemperatureError hL F w .prescribed) ε ≤
            lifetime (nativeLowTemperatureError hL F w .optimal) ε ∧
          lifetime (nativeLowTemperatureError hL F w .optimal) ε ≤
            ENNReal.ofReal ((L : ℝ)^2 * Real.exp (2*w*((L : ℝ)+1)) / (2*g) *
              Real.log (Real.sqrt 4095 / (replacementThreshold - ε))) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, ordered⟩ := native_paper_ordered_phase_memory cold
  refine ⟨L₀, C, c, hL₀, hC, hc, ?_⟩
  intro L hNe size hL F g ε hg floor hε
  refine ⟨?_, ?_, (native_all_temperature_exponential_upper_scale hL F
    (paper_ordered_coupling cold).1 hg floor).2.2 ε hε⟩
  · let scale := C * F.rates.gamma0 * (L : ℝ)^8
    let time := ε * Real.exp (c * (L : ℝ)) / scale
    have hSize : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hScale : 0 < scale := by dsimp [scale]; positivity [F.rates.gamma0_pos]
    have hTime : 0 ≤ time := by dsimp [time]; positivity [hε.1]
    change ENNReal.ofReal time ≤ _
    apply lifetime_lower_of_interval_bound _ _ _ hTime
    intro t ht
    have control := ordered L size hL F (fun _ => w) (fun _ => w)
      (fun _ => le_rfl) (fun _ => le_rfl) t ht.1
    have decoded : nativeLowTemperatureError hL F w .prescribed t ≤
        C * F.rates.gamma0 * t * (L : ℝ)^8 * Real.exp (-(c * (L : ℝ))) :=
      (le_max_right _ _).trans (control.trans (min_le_right _ _))
    calc
      _ ≤ C * F.rates.gamma0 * t * (L : ℝ)^8 * Real.exp (-(c * (L : ℝ))) := decoded
      _ ≤ C * F.rates.gamma0 * time * (L : ℝ)^8 * Real.exp (-(c * (L : ℝ))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hC.le F.rates.gamma0_pos.le))
            (pow_nonneg hSize.le 8)) (Real.exp_pos _).le
      _ = ε := by
        dsimp [time, scale]
        rw [Real.exp_neg]
        field_simp [hC.ne', F.rates.gamma0_pos.ne', hSize.ne', (Real.exp_pos _).ne']
  · unfold lifetime
    refine iSup_le fun T => iSup_le fun hT => iSup_le fun hgood => ?_
    exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le
      (fun t ht => (native_low_temperature_error_le_prescribed hL F w .optimal t).trans
        (hgood t ht)) le_rfl))

/-- Theorems V.4 and V.6 with one shared choice of `L₀`, `C` and `c`: the
lower lifetime endpoint of V.6 uses exactly the constants and the size
threshold of the ordered-phase memory bound V.4, which is exported here
alongside it. -/
theorem native_ordered_memory_and_two_sided_lifetime {w : ℝ} (cold : plusCriticalPenalty < w) :
    ∃ (L₀ : ℕ) (C c : ℝ), 32 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
      (∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        ∀ (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
          (wX wZ : PaperA.Cubical.Edge (Fin L) → ℝ),
          (∀ e : PaperA.FK.Torus.Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wX e) →
          (∀ e : PaperA.FK.Torus.Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wZ e) →
          ∀ t ≥ 0, max (PaperA.Ising.Xi.nativeOrderedPhysicalError hL F wX wZ t)
            (PaperA.Ising.Xi.nativeOrderedDecodedError hL F wX wZ t) ≤
              min 2 (C * F.rates.gamma0 * t * (L : ℝ)^8 * Real.exp (-(c * L)))) ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        ∀ (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) {g ε : ℝ},
          0 < g → NativeHomogeneousBathFloor hL F w g → admissible ε →
          ENNReal.ofReal (ε * Real.exp (c * (L : ℝ)) / (C * F.rates.gamma0 * (L : ℝ)^8)) ≤
            lifetime (nativeLowTemperatureError hL F w .prescribed) ε ∧
          lifetime (nativeLowTemperatureError hL F w .prescribed) ε ≤
            lifetime (nativeLowTemperatureError hL F w .optimal) ε ∧
          lifetime (nativeLowTemperatureError hL F w .optimal) ε ≤
            ENNReal.ofReal ((L : ℝ)^2 * Real.exp (2*w*((L : ℝ)+1)) / (2*g) *
              Real.log (Real.sqrt 4095 / (replacementThreshold - ε))) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, ordered⟩ := native_paper_ordered_phase_memory cold
  refine ⟨L₀, C, c, hL₀, hC, hc, ordered, ?_⟩
  intro L hNe size hL F g ε hg floor hε
  refine ⟨?_, ?_, (native_all_temperature_exponential_upper_scale hL F
    (paper_ordered_coupling cold).1 hg floor).2.2 ε hε⟩
  · let scale := C * F.rates.gamma0 * (L : ℝ)^8
    let time := ε * Real.exp (c * (L : ℝ)) / scale
    have hSize : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hScale : 0 < scale := by dsimp [scale]; positivity [F.rates.gamma0_pos]
    have hTime : 0 ≤ time := by dsimp [time]; positivity [hε.1]
    change ENNReal.ofReal time ≤ _
    apply lifetime_lower_of_interval_bound _ _ _ hTime
    intro t ht
    have control := ordered L size hL F (fun _ => w) (fun _ => w)
      (fun _ => le_rfl) (fun _ => le_rfl) t ht.1
    have decoded : nativeLowTemperatureError hL F w .prescribed t ≤
        C * F.rates.gamma0 * t * (L : ℝ)^8 * Real.exp (-(c * (L : ℝ))) :=
      (le_max_right _ _).trans (control.trans (min_le_right _ _))
    calc
      _ ≤ C * F.rates.gamma0 * t * (L : ℝ)^8 * Real.exp (-(c * (L : ℝ))) := decoded
      _ ≤ C * F.rates.gamma0 * time * (L : ℝ)^8 * Real.exp (-(c * (L : ℝ))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hC.le F.rates.gamma0_pos.le))
            (pow_nonneg hSize.le 8)) (Real.exp_pos _).le
      _ = ε := by
        dsimp [time, scale]
        rw [Real.exp_neg]
        field_simp [hC.ne', F.rates.gamma0_pos.ne', hSize.ne', (Real.exp_pos _).ne']
  · unfold lifetime
    refine iSup_le fun T => iSup_le fun hT => iSup_le fun hgood => ?_
    exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le
      (fun t ht => (native_low_temperature_error_le_prescribed hL F w .optimal t).trans
        (hgood t ht)) le_rfl))

/-- Both native readouts have positive, finite lifetimes with log-linear
growth in the box period, for fixed positive bath scales and tolerance. -/
theorem native_ordered_log_lifetime_linear (F : NativeLowTemperatureFamily) {w γ₀ g ε : ℝ}
    (cold : plusCriticalPenalty < w) (hγ₀ : 0 < γ₀) (hg : 0 < g) (hε : admissible ε)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ₀)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g)
    (X : Readout) :
    ∃ cLower > 0, ∃ cUpper > 0, ∀ᶠ L : ℕ in atTop,
      0 < nativeLowTemperatureLife F w ε X L ∧ nativeLowTemperatureLife F w ε X L < ⊤ ∧
      cLower * (L : ℝ) ≤ Real.log (nativeLowTemperatureLife F w ε X L).toReal ∧
      Real.log (nativeLowTemperatureLife F w ε X L).toReal ≤ cUpper * (L : ℝ) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, bounds⟩ := native_ordered_two_sided_exponential_lifetime cold
  let logFactor := Real.log (Real.sqrt 4095 / (replacementThreshold - ε))
  let upper := Real.exp (2*w) * logFactor / (2*g)
  have hUpper : 0 < upper := by dsimp [upper, logFactor]; positivity [replacement_log_pos hε]
  have hW := (paper_ordered_coupling cold).1
  have envelopes : ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (ε / (C*γ₀) * Real.exp (c*(L : ℝ)) / (L : ℝ)^8) ≤
        nativeLowTemperatureLife F w ε X L ∧
      nativeLowTemperatureLife F w ε X L ≤
        ENNReal.ofReal (upper * Real.exp (2*w*(L : ℝ)) * (L : ℝ)^2) := by
    filter_upwards [eventually_ge_atTop L₀] with L size
    have hL : 5 ≤ L := by omega
    let : NeZero L := ⟨by omega⟩
    obtain ⟨lower, comparison, higher⟩ := bounds L size hL (F w L hL) hg (floor L hL) hε
    rw [cap L hL] at lower
    rw [nativeLowTemperatureLife, dite_eq_left hL]
    have lowerX : ENNReal.ofReal (ε * Real.exp (c * (L : ℝ)) / (C*γ₀*(L : ℝ)^8)) ≤
        lifetime (nativeLowTemperatureError hL (F w L hL) w X) ε := by
      cases X
      · exact lower
      · exact lower.trans comparison
    have higherX : lifetime (nativeLowTemperatureError hL (F w L hL) w X) ε ≤
        ENNReal.ofReal ((L : ℝ)^2 * Real.exp (2*w*((L : ℝ)+1)) / (2*g) * logFactor) := by
      cases X
      · exact comparison.trans higher
      · exact higher
    refine ⟨?_, higherX.trans_eq (congrArg ENNReal.ofReal ?_)⟩
    · simpa only [div_mul_eq_mul_div, div_div] using lowerX
    · rw [show 2*w*((L : ℝ)+1) = 2*w*(L : ℝ)+2*w by ring, Real.exp_add]
      dsimp [upper, logFactor]
      ring
  have rate := log_lifetime_linear_of_envelopes (nativeLowTemperatureLife F w ε X)
    (div_pos hε.1 (mul_pos hC hγ₀)) hUpper hc (by positivity : 0 ≤ 2*w)
    (by norm_num : (0 : ℝ) < 1)
    (envelopes.mono fun _ h => h.1) (envelopes.mono fun _ h => h.2)
  simpa only [one_mul] using rate

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeOrderedTwoSidedLifetime

-- P1 SOURCE PaperA.NativeProtectionNativeResidual block
/-
module

public import PaperA.NativeProtectionFiniteError
public import PaperA.NativeProtectionSectorMass
public import PaperA.IsingStaticProtectionFiniteEnvelope

/-! Appendix T's finite decoded error on the actual native generator,
with the remaining local filling geometry stated explicitly. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical Matrix
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.LogicalFiber
open PaperA.Ising.StaticWinding PaperA.Relay PaperA.DiamondNorm

variable {L : ℕ} [NeZero L]

def selectedNonliftable (a : SingleFaceLabel L) (s : Syndrome (L := L)) : Prop :=
  NonliftableSupport (nativeSectorSupport a.kind s)

/-- The only geometric input at the activity step is the projected
common filling for the selected sector at each actual physical label. -/
def NativeFillingCompatibility (hL : 5 ≤ L) (K : SyndromeSection hL) : Prop :=
  ∀ s a, ¬ selectedNonliftable a s → ¬ selectedNonliftable a (updateSyndrome hL a s) →
    Nonempty (LocalFillingLift hL K s a)

theorem native_prescribed_error_le_nativeResidual (hL : 5 ≤ L)
    (w : ℝ) (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (K : SyndromeSection hL) (hLift : NativeFillingCompatibility hL K)
    (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL (fun _ => w) (fun _ => w) rates.rate HLS R V t) - LinearMap.id) ≤
      min 2 (4*syndromeEventMass (fun _ => w) (fun _ => w)
          (sectionMismatch hL (correctionRepresentative hL R) K) +
        48*rates.gamma0*(L : ℝ)^4*t*nativeProtectionResidual w L) := by
  refine native_prescribed_error_le_filling_envelope hL _ _ rates HLS ha hs R V hV hCode K
    selectedNonliftable _ ?_ (fun a => (selected_nonliftable_mass_eq_nativeResidual hL w a).le) t ht
  intro s a hS hT
  exact sectionIncrement_eq_zero_of_localFillingLift hL K s a ((hLift s a hS hT).some)

theorem native_reference_error_le_axial_envelope (hL : 5 ≤ L)
    (w : ℝ) {γ C c : ℝ} (hγ : 0 < γ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (K : SyndromeSection hL) (hLift : NativeFillingCompatibility hL K)
    (hAxial : nativeProtectionResidual w L ≤ nativeProtectionAxialEnvelope w C c L)
    (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL (fun _ => w) (fun _ => w) (referenceRelayRates γ hγ).rate HLS R V t) -
        LinearMap.id) ≤
      min 2 (4*syndromeEventMass (fun _ => w) (fun _ => w)
          (sectionMismatch hL (correctionRepresentative hL R) K) +
        48*γ*(L : ℝ)^4*t*nativeProtectionAxialEnvelope w C c L) := by
  refine (native_prescribed_error_le_nativeResidual hL w (referenceRelayRates γ hγ) HLS ha hs
    R V hV hCode K hLift t ht).trans (min_le_min le_rfl ?_)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hAxial (by
    change 0 ≤ 48*γ*(L : ℝ)^4*t
    positivity)) _

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionNativeResidual

-- P1 SOURCE PaperA.OrderedCriticalPlusExistence block
/-
module

public import PaperA.OrderedCriticalPlanarArm
public import PaperA.OrderedCriticalSmallCoupling
public import PaperA.RelayDeletionAssociation

/-! A planar section of every plus-boundary cube has a uniform open-arm
probability at one finite coupling. Outgoing planar bonds are assigned to
their lower endpoint, so distinct bad sites use disjoint bonds. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section

open scoped BigOperators Classical NNReal
open PaperA.Cubical PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.FiniteBadEvents
open PaperA.Relay.Tube PaperA.Relay.Marked PaperA.CompletePauliLift

section MarkedBonds

variable {V E S : Type*} [Fintype V] [Fintype E]

private theorem marked_closed_mass_le (G : Graph V E) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (D : Finset E) :
    graphEvent G (bondFromActivity fun _ => x) (fun ω => ∀ e ∈ D, e ∉ ω) ≤ (1-x)^D.card := by
  let H := Finset.univ \ D
  have event : (fun ω : Finset E => ∀ e ∈ D, e ∉ ω) = (fun ω => ω ⊆ H) := by
    funext ω
    apply propext
    simp only [H, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro h e hω hD
      exact h e hD hω
    · intro h e hD hω
      exact h hω hD
  have prefactor : closedOutsideFactor (fun _ : E => x) H = (1-x)^D.card := by
    unfold closedOutsideFactor
    calc
      _ = ∏ e : E, if e ∈ D then 1-x else 1 := by
        apply Finset.prod_congr rfl
        intro e _
        by_cases he : e ∈ D <;> simp [H,he]
      _ = ∏ _e ∈ D, (1-x) := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = _ := by simp
  rw [event, fk_closed_graphEvent_activity G _ (fun _ => hx) H, prefactor]
  have weights : sourceSum G (cavityActivity H (fun _ => x)) 0 ≤ sourceSum G (fun _ => x) 0 := by
    unfold sourceSum
    apply Finset.sum_le_sum
    intro A _
    split
    · unfold sourceWeight
      apply Finset.prod_le_prod₀
      · intro e _
        exact cavityActivity_nonneg H (fun _ => hx.1) e
      · intro e _
        by_cases he : e ∈ H <;> simp [cavityActivity,he,hx.1]
    · exact le_rfl
  have ratio := (div_le_one (sourceSum_zero_pos G _ (fun _ => hx.1))).2 weights
  exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hx.2) _) ratio

private theorem all_marked_bad_le (G : Graph V E) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    (marks : S → Finset E) (apart : Pairwise fun u v => Disjoint (marks u) (marks v))
    (two : ∀ u, (marks u).card ≤ 2) (A : Finset S) :
    graphEvent G (bondFromActivity fun _ => x)
      (allBad (fun u ω => ∃ e ∈ marks u, e ∉ ω) A) ≤ (2*(1-x))^A.card := by
  let I := ∀ u : A, (marks u.val : Type _)
  let p : E → ℝ := bondFromActivity (fun _ => x)
  let select (f : I) : A ↪ E := ⟨fun u => (f u).val, by
    intro u v eq
    apply Subtype.ext
    by_contra hn
    change (f u).val = (f v).val at eq
    exact Finset.disjoint_left.mp (apart hn) (f u).property (eq.symm ▸ (f v).property)⟩
  let chosen (f : I) := (Finset.univ : Finset A).map (select f)
  let Ev (f : I) (ω : Finset E) := ∀ e ∈ chosen f, e ∉ ω
  have cover (ω : Finset E) (h : allBad (fun u ω => ∃ e ∈ marks u, e ∉ ω) A ω) :
      ∃ f ∈ (Finset.univ : Finset I), Ev f ω := by
    have choices : ∀ u : A, ∃ e : marks u.val, e.val ∉ ω := by
      intro u
      obtain ⟨e,he,hn⟩ := h u.val u.property
      exact ⟨⟨e,he⟩,hn⟩
    choose f closed using choices
    refine ⟨f,Finset.mem_univ _,?_⟩
    intro e he
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp he
    exact closed u
  have count : Fintype.card I ≤ 2 ^ A.card := by
    change Fintype.card (∀ u : A, ↥(marks u.val)) ≤ 2 ^ A.card
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _u : A, 2 := by
        apply Finset.prod_le_prod
        intro u _
        simpa using two u.val
      _ = _ := by simp
  have each (f : I) : graphEvent G p (Ev f) ≤ (1-x)^A.card := by
    simpa [p,Ev,chosen] using marked_closed_mass_le G hx (chosen f)
  calc
    _ ≤ ∑ f : I, graphEvent G p (Ev f) :=
      eventMass_le_sum (graphLaw_nonneg G (bondFromActivity_mem _ (fun _ => hx)))
        Finset.univ _ _ cover
    _ ≤ ∑ _f : I, (1-x)^A.card := Finset.sum_le_sum (fun f _ => each f)
    _ = (Fintype.card I : ℝ) * (1-x)^A.card := by simp
    _ ≤ 2^A.card * (1-x)^A.card :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast count) (pow_nonneg (sub_nonneg.mpr hx.2) _)
    _ = _ := (mul_pow ..).symm

end MarkedBonds

private abbrev PlaneSite (R : ℕ) := RectangleSite (R+1) (R+1)

private def planeVertex (R : ℕ) (u : PlaneSite R) : BoxVertex R := fun i =>
  if i = 0 then ⟨R+u.1.val, by have := u.1.isLt; omega⟩
  else if i = 1 then ⟨R+u.2.val, by have := u.2.isLt; omega⟩
  else center R i

private theorem planeVertex_inj (R : ℕ) : Function.Injective (planeVertex R) := by
  intro u v eq
  have h₀ := congrArg (fun z : BoxVertex R => (z 0).val) eq
  have h₁ := congrArg (fun z : BoxVertex R => (z 1).val) eq
  simp [planeVertex, show (1 : Axis) ≠ 0 by decide] at h₀ h₁
  exact Prod.ext (Fin.ext h₀) (Fin.ext h₁)

private theorem planeVertex_near (R : ℕ) : planeVertex R (nearCorner R) = center R := by
  funext i
  apply Fin.ext
  by_cases h₀ : i = 0 <;> by_cases h₁ : i = 1 <;> simp [planeVertex,h₀,h₁,nearCorner,center]

private theorem planeVertex_far_boundary (R : ℕ) : planeVertex R (farCorner R) ∈ boxOuterBoundary R := by
  simp only [boxOuterBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨0,Or.inr (by simp [planeVertex,farCorner]; omega)⟩

private def planarOutgoing (R : ℕ) (u : PlaneSite R) : Finset (BoxBond R) :=
  Finset.univ.filter fun e => e.val.2 = planeVertex R u ∧
    ((e.val.1 = 0 ∧ u.1.val < R) ∨ (e.val.1 = 1 ∧ u.2.val < R))

private theorem planar_outgoing_card (R : ℕ) (u : PlaneSite R) : (planarOutgoing R u).card ≤ 2 := by
  have bound : (planarOutgoing R u).card ≤ ({(0 : Axis),1} : Finset Axis).card := by
    apply Finset.card_le_card_of_injOn (fun e : BoxBond R => e.val.1)
    · intro e he
      change e ∈ planarOutgoing R u at he
      change e.val.1 ∈ ({(0 : Axis),1} : Finset Axis)
      simp only [planarOutgoing,Finset.mem_filter,Finset.mem_univ,true_and] at he
      simpa only [Finset.mem_insert, Finset.mem_singleton] using he.2.elim
        (fun h => Or.inl (b := e.val.1 = 1) h.1) (fun h => Or.inr (a := e.val.1 = 0) h.1)
    · intro e he f hf eq
      change e ∈ planarOutgoing R u at he
      change f ∈ planarOutgoing R u at hf
      simp only [planarOutgoing,Finset.mem_filter,Finset.mem_univ,true_and] at he hf
      exact Subtype.ext (Prod.ext eq (he.1.trans hf.1.symm))
  exact bound.trans (by decide)

private theorem planar_outgoing_apart (R : ℕ) :
    Pairwise fun u v : PlaneSite R => Disjoint (planarOutgoing R u) (planarOutgoing R v) := by
  intro u v ne
  apply Finset.disjoint_left.mpr
  intro e he hf
  simp only [planarOutgoing,Finset.mem_filter,Finset.mem_univ,true_and] at he hf
  exact ne (planeVertex_inj R (he.1.symm.trans hf.1))

private theorem planar_outgoing_far (R : ℕ) : planarOutgoing R (farCorner R) = ∅ := by
  ext e
  simp [planarOutgoing,farCorner]

private def planarBad (R : ℕ) (u : PlaneSite R) (ω : Finset (BoxBond R)) : Prop :=
  ∃ e ∈ planarOutgoing R u, e ∉ ω

private theorem plane_horizontal_step {R : ℕ} {u v : PlaneSite R} {ω : Finset (BoxBond R)}
    (hx : u.1.val+1 = v.1.val) (hy : u.2.val = v.2.val) (good : ¬planarBad R u ω) :
    Step (boxGraph R) ω (planeVertex R u) (planeVertex R v) := by
  have inside : u.1.val < R := by have := v.1.isLt; omega
  let e : BoxBond R := ⟨(0,planeVertex R u), by simp [planeVertex]; omega⟩
  have marked : e ∈ planarOutgoing R u := by simp [planarOutgoing,e,inside]
  have openBond : e ∈ ω := by by_contra h; exact good ⟨e,marked,h⟩
  refine ⟨e,openBond,Or.inl ⟨rfl,?_⟩⟩
  funext i
  apply Fin.ext
  by_cases h₀ : i = 0
  · subst i
    simp [boxGraph,e,planeVertex]
    omega
  · by_cases h₁ : i = 1
    · subst i
      simp [boxGraph,e,planeVertex,h₀,hy]
    · simp [boxGraph,e,planeVertex,h₀,h₁]

private theorem plane_vertical_step {R : ℕ} {u v : PlaneSite R} {ω : Finset (BoxBond R)}
    (hx : u.1.val = v.1.val) (hy : u.2.val+1 = v.2.val) (good : ¬planarBad R u ω) :
    Step (boxGraph R) ω (planeVertex R u) (planeVertex R v) := by
  have inside : u.2.val < R := by have := v.2.isLt; omega
  have ne : (1 : Axis) ≠ 0 := by decide
  let e : BoxBond R := ⟨(1,planeVertex R u), by simp [planeVertex,ne]; omega⟩
  have marked : e ∈ planarOutgoing R u := by simp [planarOutgoing,e,inside]
  have openBond : e ∈ ω := by by_contra h; exact good ⟨e,marked,h⟩
  refine ⟨e,openBond,Or.inl ⟨rfl,?_⟩⟩
  funext i
  apply Fin.ext
  by_cases h₁ : i = 1
  · subst i
    simp [boxGraph,e,planeVertex,ne]
    omega
  · by_cases h₀ : i = 0
    · subst i
      simp [boxGraph,e,planeVertex,h₁,hx]
    · simp [boxGraph,e,planeVertex,h₀,h₁]

private theorem plane_corner_connection_implies_arm {R : ℕ} {ω : Finset (BoxBond R)}
    (h : goodReach rectangleNearest (planarBad R) ω (nearCorner R) (farCorner R)) :
    reachSet (boxGraph R) (boxOuterBoundary R) ω (center R) := by
  refine ⟨planeVertex R (farCorner R), planeVertex_far_boundary R, ?_⟩
  rw [← planeVertex_near R]
  apply Relation.ReflTransGen.lift (planeVertex R) _ _ _ h
  rintro u v ⟨near,gu,gv⟩
  unfold rectangleNearest gridNearest at near
  rcases near with ⟨hx,hy | hy⟩ | ⟨hy,hx | hx⟩
  · exact plane_vertical_step hx hy gu
  · exact step_symm _ _ (plane_vertical_step hx.symm hy gv)
  · exact plane_horizontal_step hx hy gu
  · exact step_symm _ _ (plane_horizontal_step hx hy.symm gv)

set_option maxHeartbeats 1300000 in
/-- Uniform probability in the free cube of reaching its true boundary,
at high activity. The plus-boundary magnetization is at least this large. -/
theorem lattice_plus_ge_of_large_activity (K : ℝ≥0)
    (large : 511/512 ≤ Real.tanh (K : ℝ)) (r : ℕ) :
    (63/64 : ℝ) ≤ latticeBoxPlus K r := by
  let R := r+1
  let x := Real.tanh (K : ℝ)
  let p : BoxBond R → ℝ := bondFromActivity (fun _ => x)
  let μ := graphLaw (boxGraph R) p
  let arm (ω : Finset (BoxBond R)) := reachSet (boxGraph R) (boxOuterBoundary R) ω (center R)
  have x0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 511/512).trans large
  have x1 : x ≤ 1 := (Real.tanh_lt_one _).le
  have goodP := bondFromActivity_mem (fun _ : BoxBond R => x) (fun _ => ⟨x0,x1⟩)
  have joint (A : Finset (PlaneSite R)) :
      eventMass μ (allBad (planarBad R) A) ≤ (1/256 : ℝ)^A.card := by
    exact (all_marked_bad_le (boxGraph R) ⟨x0,x1⟩ (planarOutgoing R)
      (planar_outgoing_apart R) (planar_outgoing_card R) A).trans
      (pow_le_pow_left₀ (by dsimp [x] at *; linarith) (by change 2*(1-x) ≤ _; linarith) _)
  have failure := corner_connection_failure_le (R := R) (by dsimp [R]; omega)
    μ (graphLaw_nonneg (boxGraph R) goodP) (planarBad R) joint
    (by intro ω; simp [planarBad,planar_outgoing_far])
  have complement := eventMass_compl μ
    (fun ω => goodReach rectangleNearest (planarBad R) ω (nearCorner R) (farCorner R))
  rw [graphLaw_sum (boxGraph R) goodP] at complement
  have compare : eventMass μ
      (fun ω => goodReach rectangleNearest (planarBad R) ω (nearCorner R) (farCorner R)) ≤
      eventMass μ arm := eventMass_mono (graphLaw_nonneg (boxGraph R) goodP)
        (fun _ => plane_corner_connection_implies_arm)
  exact (show (63/64 : ℝ) ≤ eventMass μ arm by linarith).trans (box_free_arm_le_latticeBoxPlus K r)

/-- The set defining the critical coupling contains a finite coupling. -/
theorem positivePlusCouplings_nonempty : positivePlusCouplings.Nonempty := by
  have t : (511/512 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have z : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have h : 0 < Real.artanh (511/512 : ℝ) := by
    simpa only [Real.artanh_zero] using
      (Real.artanh_lt_artanh_iff z t).mpr (by norm_num : (0 : ℝ) < 511/512)
  let K : ℝ≥0 := ⟨Real.artanh (511/512 : ℝ),h.le⟩
  have large : (511/512 : ℝ) ≤ Real.tanh (K : ℝ) := by
    change _ ≤ Real.tanh (Real.artanh (511/512 : ℝ))
    rw [Real.tanh_artanh t]
  refine ⟨(K : ℝ),K.property, (by norm_num : (0 : ℝ) < 63/64).trans_le ?_⟩
  exact le_ciInf (lattice_plus_ge_of_large_activity K large)

theorem plusCriticalCoupling_pos : 0 < plusCriticalCoupling :=
  plusCriticalCoupling_pos_of_nonempty positivePlusCouplings_nonempty

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.OrderedCriticalPlusExistence

-- P1 SOURCE PaperA.RectangleJunctionCrossing block
/-
module

public import PaperA.RectangleCrossingsMeet

/-! A corridor crossing contains a subcrossing of every full-height column
interval. Thus it meets the vertical crossing of each endpoint junction. -/

@[expose] public section
namespace PaperA.FiniteBadEvents

noncomputable section
open scoped Classical

namespace SiteWalkTo

variable {S : Type*} {rel : S → S → Prop} {u v : S} {k : ℕ} {A : Finset S}

theorem snoc (p : SiteWalkTo rel u v k A) {w : S} (step : rel v w) :
    SiteWalkTo rel u w (k + 1) (insert w A) := by
  induction p with
  | nil a => exact (Finset.insert_comm a w ∅) ▸ (.cons step (.nil w))
  | cons link _ ih => simpa only [Finset.insert_comm] using SiteWalkTo.cons link (ih step)

theorem reverse (p : SiteWalkTo rel u v k A) (hsymm : ∀ {a b}, rel a b → rel b a) : SiteWalkTo rel v u k A := by
  induction p with
  | nil a => exact .nil a
  | cons link _ ih => exact ih.snoc (hsymm link)

/-- Map an observed walk, retaining its exact visited support. -/
theorem map {T : Type*} [dt : DecidableEq T] {rel' : T → T → Prop} (p : SiteWalkTo rel u v k A)
    (f : S → T) (h : ∀ a ∈ A, ∀ b ∈ A, rel a b → rel' (f a) (f b)) :
    SiteWalkTo rel' (f u) (f v) k (A.image f) := by
  induction p with
  | nil a => simpa only [Finset.image_singleton] using SiteWalkTo.nil (f a)
  | @cons a b c n B hab p ih =>
    rw [Finset.image_insert]
    have he : @insert T (Finset T) (@Finset.instInsert T (Classical.decEq T)) (f a) (B.image f) =
        insert (f a) (B.image f) := by
      ext z
      exact (@Finset.mem_insert T (Classical.decEq T) (B.image f) z (f a)).trans
        (@Finset.mem_insert T dt (B.image f) z (f a)).symm
    have hp : SiteWalkTo rel' (f a) (f c) (n + 1)
        (@insert T (Finset T) (@Finset.instInsert T (Classical.decEq T)) (f a) (B.image f)) :=
      .cons (h a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem p.start_mem) hab)
        (ih (fun x hx y hy => h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)))
    exact he ▸ hp

/-- The first visit to a prescribed level leaves the initial path on the
near side of that level. -/
theorem first_level_prefix (p : SiteWalkTo rel u v k A) (height : S → ℕ)
    (step : ∀ a b, rel a b → height b ≤ height a + 1)
    (level : ℕ) (hstart : height u ≤ level) (hend : level ≤ height v) :
    ∃ b n B, B ⊆ A ∧ height b = level ∧ (∀ x ∈ B, height x ≤ level) ∧ SiteWalkTo rel u b n B := by
  induction p with
  | nil a =>
    exact ⟨a, 0, {a}, Finset.Subset.rfl, by omega, by simpa using hstart, .nil a⟩
  | @cons a b c m T hab tail ih =>
    by_cases h : height a = level
    · exact ⟨a, 0, {a}, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), h,
        by simpa using hstart, .nil a⟩
    · have hstep := step a b hab
      obtain ⟨v, n, B, hB, hv, hl, hw⟩ := ih (by omega) hend
      refine ⟨v, n + 1, insert a B, Finset.insert_subset_insert a hB, hv, ?_, .cons hab hw⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hstart
      · exact hl x hx

/-- An end-to-end walk restricts to a subwalk across any interval of
levels. It stays between the first required and last required levels. -/
theorem interval_subcrossing (p : SiteWalkTo rel u v k A) (height : S → ℕ)
    (step : ∀ a b, rel a b → height b ≤ height a + 1) (hsymm : ∀ {a b}, rel a b → rel b a)
    (lo hi : ℕ) (h₁ : height u ≤ lo) (h₂ : lo ≤ hi) (h₃ : hi ≤ height v) :
    ∃ a b n B, B ⊆ A ∧ height a = lo ∧ height b = hi ∧
      (∀ x ∈ B, lo ≤ height x ∧ height x ≤ hi) ∧ SiteWalkTo rel a b n B := by
  obtain ⟨b, _, C, hC, hb, hmax, up⟩ := p.first_level_prefix height step hi (h₁.trans h₂) h₃
  have step' (a b : S) (hab : rel a b) : hi - height b ≤ hi - height a + 1 := by
    have h := step b a (hsymm hab)
    omega
  obtain ⟨a, n, B, hB, ha, hrev, down⟩ := (up.reverse hsymm).first_level_prefix
    (fun x => hi - height x) step' (hi - lo) (by omega) (by omega)
  have ha' := hmax a (hB down.end_mem)
  refine ⟨a, b, n, B, hB.trans hC, by omega, hb, ?_, down.reverse hsymm⟩
  intro x hx
  have hu := hmax x (hB hx)
  have hl := hrev x hx
  exact ⟨by omega, hu⟩

end SiteWalkTo

theorem rectangleNearest_symm {W H : ℕ} {a b : RectangleSite W H} (h : rectangleNearest a b) :
    rectangleNearest b a := by
  rcases h with ⟨hh, hs⟩ | ⟨hh, hs⟩
  · exact Or.inl ⟨hh.symm, hs.symm⟩
  · exact Or.inr ⟨hh.symm, hs.symm⟩

theorem rectangleNearest_column_step {W H : ℕ} (a b : RectangleSite W H)
    (h : rectangleNearest a b) : b.1.val ≤ a.1.val + 1 := by
  unfold rectangleNearest gridNearest at h
  omega

/-- A column interval of a rectangle, keeping all of the original rows. -/
def rectangleColumnEmbedding {W H w : ℕ} (lo : ℕ) (h : lo + w ≤ W) :
    RectangleSite w H ↪ RectangleSite W H where
  toFun x := (⟨lo + x.1.val, by have := x.1.isLt; omega⟩, x.2)
  inj' := by
    intro a b e
    have hx := congrArg (fun z : RectangleSite W H => z.1.val) e
    change lo + a.1.val = lo + b.1.val at hx
    exact Prod.ext (Fin.ext (Nat.add_left_cancel hx)) (congrArg (fun z : RectangleSite W H => z.2) e)

/-- A corridor's horizontal crossing meets the vertical crossing in every
full-height column interval, including either endpoint junction. -/
theorem corridor_crossing_meets_vertical_junction {W H w : ℕ}
    (lo : ℕ) (hw : 0 < w) (hfit : lo + w ≤ W)
    {p q : RectangleSite W H} {u v : RectangleSite w H}
    {k m : ℕ} {A : Finset (RectangleSite W H)} {B : Finset (RectangleSite w H)}
    (lr : SiteWalkTo rectangleNearest p q k A) (bt : SiteWalkTo rectangleNearest u v m B)
    (hp : p.1.val = 0) (hq : q.1.val + 1 = W) (hu : u.2.val = 0) (hv : v.2.val + 1 = H) :
    ∃ z ∈ B, rectangleColumnEmbedding lo hfit z ∈ A := by
  let hi := lo + w - 1
  obtain ⟨a, b, n, C, hC, ha, hb, hcol, hp'⟩ := lr.interval_subcrossing
    (fun v => v.1.val) rectangleNearest_column_step rectangleNearest_symm lo hi
    (by omega) (by dsimp [hi]; omega) (by dsimp [hi]; omega)
  let restr (x : RectangleSite W H) : RectangleSite w H :=
    (⟨(x.1.val - lo) % w, Nat.mod_lt _ hw⟩, x.2)
  have hx (x : RectangleSite W H) (h : x ∈ C) : (restr x).1.val = x.1.val - lo :=
    Nat.mod_eq_of_lt (by have hc := (hcol x h).2; dsimp [hi] at hc; omega)
  have hw' : SiteWalkTo rectangleNearest (restr a) (restr b) n (C.image restr) := by
    apply hp'.map restr
    intro x hxc y hyc hxy
    dsimp only [rectangleNearest, gridNearest, Prod.fst, Prod.snd] at hxy ⊢
    rw [hx x hxc, hx y hyc]
    change (x.1.val - lo = y.1.val - lo ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
      (x.2.val = y.2.val ∧ (x.1.val - lo + 1 = y.1.val - lo ∨ y.1.val - lo + 1 = x.1.val - lo))
    have h' := (hcol x hxc).1
    have h'' := (hcol y hyc).1
    omega
  have hleft : (restr a).1.val = 0 := (hx a hp'.start_mem).trans (by omega)
  have hright : (restr b).1.val + 1 = w := by
    rw [hx b hp'.end_mem]
    dsimp [hi] at hb
    omega
  obtain ⟨z, hz, hzB⟩ := perpendicular_crossings_meet hw' bt hleft hright hu hv
  obtain ⟨x, hxc, rfl⟩ := Finset.mem_image.mp hz
  have he : rectangleColumnEmbedding lo hfit (restr x) = x := by
    apply Prod.ext
    · apply Fin.ext
      change lo + (restr x).1.val = x.1.val
      rw [hx x hxc]
      have h' := (hcol x hxc).1
      omega
    · rfl
  exact ⟨restr x, hzB, he.symm ▸ hC hxc⟩

end
end PaperA.FiniteBadEvents
-/
-- P1 END PaperA.RectangleJunctionCrossing

-- P1 SOURCE PaperA.RelayDensityNativeGibbs block
/-
module

public import PaperA.RelayDensityJointSector
public import PaperA.IsingSyndromeMass

/-! Identify the support-law density bound with the actual joint native
syndrome Gibbs weight. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical
open PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

private theorem gibbsWeight_edgeBits_eq_sourceWeight (w : ℝ) (A : Finset (Bond L)) :
    FK.gibbsWeight (fun _ => w) (edgeBits A) = sourceWeight (fun _ => Real.exp (-w)) A := by
  have eq : (Finset.univ.filter fun e => e ∈ A) = A := by ext e; simp
  rw [FK.gibbsWeight,sourceWeight,← eq,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  by_cases mem : e ∈ A <;> simp [edgeBits,mem]

theorem nullPartition_eq_native_physicalMass (hL : 5 ≤ L) (w : ℝ) :
    nullPartition (graph L) (fun _ => Real.exp (-w)) h =
      physicalMass (fun _ : Bond L => w) (fun _ => True) := by
  unfold nullPartition physicalMass
  rw [← Equiv.sum_comp (edgeBitsEquiv (E := Bond L))]
  apply Finset.sum_congr rfl
  intro A _
  simp only [show edgeBitsEquiv A = edgeBits A from rfl,and_true]
  change nullPoint (graph L) (fun _ => Real.exp (-w)) h A =
    if physical (edgeBits A) then FK.gibbsWeight (fun _ => w) (edgeBits A) else 0
  rw [nullPoint_eq_weight_ite,gibbsWeight_edgeBits_eq_sourceWeight]
  by_cases phys : physical (edgeBits A)
  · have valid : NullSubgraph (graph L) h A := (physical_iff hL _).mp phys
    simp only [valid,phys,ite_true]
  · have valid : ¬ NullSubgraph (graph L) h A := fun assumed => phys ((physical_iff hL _).mpr assumed)
    simp only [valid,phys,ite_false]

theorem support_sectorLaw_eq_native (hL : 5 ≤ L) (w : ℝ) (A : Finset (Bond L))
    (phys : physical (edgeBits A)) :
    sectorLaw L (Real.exp (-w)) A = Ising.Torus.sectorLaw (fun _ => w) ⟨edgeBits A,phys⟩ := by
  rw [sectorLaw_physical_weight hL _ A phys,Ising.Torus.sectorLaw,
    nullPartition_eq_native_physicalMass hL,gibbsWeight_edgeBits_eq_sourceWeight]

theorem physical_productSector_eq_native_gibbs (hL : 5 ≤ L) (w : ℝ) (A B : Finset (Bond L))
    (physA : physical (edgeBits A)) (physB : physical (edgeBits B)) :
    sectorLaw L (Real.exp (-w)) A * sectorLaw L (Real.exp (-w)) B =
      (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
        (Ising.Torus.physicalSectorsEquiv (⟨edgeBits A,physA⟩,⟨edgeBits B,physB⟩)) := by
  rw [Ising.Torus.syndromeLaw_eq_twoSector,support_sectorLaw_eq_native hL w A physA,
    support_sectorLaw_eq_native hL w B physB]
  rfl

theorem Lane.conditioned_joint_density_native (lane : Lane L) (hL : 5 ≤ L) (w : ℝ) (τ : ℕ)
    (T : LaneTuple lane → LaneTuple lane) (s u : Finset (Bond L))
    (physS : physical (edgeBits s)) (physU : physical (edgeBits u)) {D : ℝ}
    (bound : lane.conditionedFirstMass (Real.exp (-w)) τ T s ≤ D * sectorLaw L (Real.exp (-w)) s) :
    lane.conditionedJointMass (Real.exp (-w)) τ T (sectorLaw L (Real.exp (-w))) s u ≤ D *
      (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight
        (Ising.Torus.physicalSectorsEquiv (⟨edgeBits s,physS⟩,⟨edgeBits u,physU⟩)) := by
  rw [← physical_productSector_eq_native_gibbs hL]
  have hx : 0 ≤ Real.exp (-w) := (Real.exp_pos _).le
  have mass := eventMass_sector_unrestricted (L := L) (Real.exp (-w)) hx
  exact lane.conditioned_joint_density τ T _ (by simpa only [PaperA.FiniteBadEvents.eventMass,ite_true] using mass)
    s u (sectorLaw_nonneg L hx u) bound

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayDensityNativeGibbs

-- P1 SOURCE PaperA.RelayGoodPositive block
/-
module

public import PaperA.RelayTubeRate
public import PaperA.RelayColdConsequences

/-! The winding weight lower bound makes the initial type mass positive.
At the logarithmic scale the good-schedule event then contains a tuple. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Ising.Xi PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L m : ℕ} [NeZero L]

private theorem exists_pos_of_eventMass_pos {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {S : Ω → Prop}
    (positive : 0 < eventMass μ S) : ∃ t, S t ∧ 0 < μ t := by
  by_contra absent
  have zero : eventMass μ S ≤ 0 := by
    unfold eventMass
    apply Finset.sum_nonpos
    intro t _
    by_cases h : S t
    · rw [ite_eq_left h]
      exact le_of_not_gt (fun yes => absent ⟨t,h,yes⟩)
    · rw [ite_eq_right h]
  exact (not_lt_of_ge zero) positive

theorem physicalTuple_of_pos_mass {I : Type*} [Fintype I] (hL : 5 ≤ L) (x : ℝ)
    (t : Tuple (Bond L) I) (pos : 0 < tupleLaw x t) : physicalTuple t := by
  constructor
  · by_contra absent
    rw [tupleLaw,sectorLaw_zero_of_not_physical hL x _ absent,zero_mul] at pos
    exact (lt_irrefl _) pos
  · intro j
    by_contra absent
    have zero : (∏ k, sectorLaw L x (t.2 k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (sectorLaw_zero_of_not_physical hL x _ absent)
    rw [tupleLaw,zero,mul_zero] at pos
    exact (lt_irrefl _) pos

theorem lane_initial_type_mass_pos_of_pairs (lane : Lane L) {x c C W : ℝ} (hx : 0 ≤ x)
    (hc : 0 < c) (hW : 0 < W) (pair : lane.PairEstimates x c C W) :
    0 < eventMass (tupleLaw x) (lane.typeAt 0) := by
  have cap : 0 < c * W ^ 2 := mul_pos hc (pow_pos hW _)
  rw [lane_initial_type_mass lane x hx]
  apply Finset.prod_pos
  intro j _
  by_cases first : j.val = 0
  · have eq : lane.partnerTypeAt 0 j = lane.nucleationType := by
      funext P
      simp [Lane.partnerTypeAt,first]
    rw [eq]
    exact cap.trans_le pair.lowerNucleation
  · by_cases last : j.val = lane.M + 1
    · have eq : lane.partnerTypeAt 0 j = fun _ => True := by
        funext P
        simp [Lane.partnerTypeAt,last]
      rw [eq,eventMass_sector_unrestricted x hx]
      norm_num
    · have eq : lane.partnerTypeAt 0 j = lane.relayType j.val := by
        funext P
        simp [Lane.partnerTypeAt,first,last]
      rw [eq]
      exact cap.trans_le (pair.lowerRelay hx j.val (by have := j.isLt; omega))

set_option maxHeartbeats 850000 in
theorem ColdScale.good_schedule_exists (scale : ColdScale L m w C c A)
    (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (hA : 40 ≤ c * A) (f : Directions) (a : Vertex L)
    (positive : 0 < windingWeight (Real.exp (-w)) (tube f.long (m + logRadius A L) a) (Pi.single f.long 1))
    (large : let K := 32 * C + 256 * C ^ 2
      let ratio : ℝ := 257 / (1 / 512)
      3 * (K + K * (2 * ratio + ratio ^ 2)) < (L : ℝ)) :
    let lane := laneOfSizes f a scale.sizes
    let r := logRadius A L
    ∃ t : LaneTuple lane, physicalTuple t ∧ lane.typeAt 0 t ∧
      (∀ i, lane.goodAt (r - 1) i (lane.run i.val t)) ∧
      ¬Large (graph L) supDistance r (lane.run (lane.M + 2) t).1 ∧
      (∀ D, Whole (graph L) t.1 D → D.card ≤ lane.b) ∧
      (∀ D, Whole (graph L) (lane.run (lane.M + 2) t).1 D → D.card ≤ lane.b) := by
  intro lane r
  let x := Real.exp (-w)
  let τ := r - 1
  let ratio : ℝ := 257 / (1 / 512)
  let ε := individualTail L r C c + cavityTail L r C c * (2 * ratio + lane.M * L * ratio ^ 2)
  let K := 32 * C + 256 * C ^ 2
  let k := K + K * (2 * ratio + ratio ^ 2)
  have kn : 0 ≤ k := by dsimp [k,K,ratio]; positivity
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have size := scale.sizes
  have hL := size.torus
  have gap : τ + 2 < 3 * lane.b := size.separation_margin
  have room : 2 * τ < L := by have := size.room_box; dsimp [τ,r]; omega
  have bg : boxEdgeBound τ ≤ lane.b := boxEdgeBound_mono (Nat.sub_le _ _)
  have small : 4 * (2 * τ + 1) ^ 4 < L := bg.trans_lt size.background_smaller
  have tail : individualTail L (τ + 1) C c ≤ 1 / 32 := by rw [show τ + 1 = r from scale.radius_eq]; exact scale.tail_small
  have four := fourPointCrossBound_of_nonneg (L := L) hx
  have rect := lane_even_rectangle_upper_from_four_point lane size.torus gap hw hC hc scale.homogeneous_decay four tail
  have pair := lane_pair_estimates_from_even_upper lane size.torus (by omega) room small hw hC hc
    scale.homogeneous_decay rect (tail.trans (by norm_num))
  have mass := lane_initial_type_mass_pos_of_pairs lane hx (by norm_num : (0 : ℝ) < 1 / 512) positive pair
  have width : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have lp : 0 < (L : ℝ) := by linarith
  have len : (lane.M : ℝ) ≤ L := by
    change (stationCount L : ℝ) ≤ L
    exact_mod_cast (Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨lp.le,by nlinarith only [mul_nonneg lp.le (sub_nonneg.mpr width)]⟩))
  have loss := scale.good_schedule hw hC hc hA f a
  have lossSmall : ε < 1 := by
    have errorBound : ε ≤ k * ((lane.M : ℝ) + 2) / (L : ℝ) ^ 29 := loss.2
    apply errorBound.trans_lt
    apply (div_lt_iff₀ (pow_pos lp _)).mpr
    change 3 * k < (L : ℝ) at large
    calc
      _ ≤ k * (3 * L) := mul_le_mul_of_nonneg_left (by linarith only [len,width]) kn
      _ = (3 * k) * L := by ring
      _ < (L : ℝ) ^ 2 := by rw [pow_two]; exact mul_lt_mul_of_pos_right large lp
      _ ≤ (L : ℝ) ^ 29 := pow_le_pow_right₀ width (by decide)
      _ = _ := by ring
  have positiveGood := (mul_pos (sub_pos.mpr lossSmall) mass).trans_le loss.1
  obtain ⟨t,good,weight⟩ := exists_pos_of_eventMass_pos positiveGood
  exact ⟨t,physicalTuple_of_pos_mass hL x t weight,good⟩

theorem relay_good_schedule_eventually_exists_of_free_limit {w : ℝ} (hw : 0 < w)
    (freeDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (f : Directions) :
    ∃ (m : ℕ), 0 < m ∧ ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      40 < c * A ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
        ∃ s : ColdScale L m w C c A, ∀ a : Vertex L,
          let lane := laneOfSizes f a s.sizes
          let r := logRadius A L
          ∃ t : LaneTuple lane, physicalTuple t ∧ lane.typeAt 0 t ∧
            (∀ i, lane.goodAt (r - 1) i (lane.run i.val t)) ∧
            ¬Large (graph L) supDistance r (lane.run (lane.M + 2) t).1 ∧
            (∀ D, Whole (graph L) t.1 D → D.card ≤ lane.b) ∧
            (∀ D, Whole (graph L) (lane.run (lane.M + 2) t).1 D → D.card ≤ lane.b) := by
  obtain ⟨m,hm,A,hA,C,hC,c,hc,k,hk,fast,weight⟩ :=
    relay_tube_weight_eventually_of_free_limit hw freeDecay f.long (α := 1) (by norm_num)
  let K := 32 * C + 256 * C ^ 2
  let ratio : ℝ := 257 / (1 / 512)
  let B := 3 * (K + K * (2 * ratio + ratio ^ 2))
  have large : ∀ᶠ L : ℕ in atTop, B + 1 ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine ⟨m,hm,A,hA,C,hC,c,hc,fast,?_⟩
  filter_upwards [weight,large] with L tower hL
  intro _
  obtain ⟨s,winding⟩ := tower
  refine ⟨s,fun a => ?_⟩
  exact s.good_schedule_exists hw hC.le hc.le fast.le f a
    ((mul_pos hk (Real.exp_pos _)).trans_le (winding a))
    ((lt_add_of_pos_right B zero_lt_one).trans_le hL)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayGoodPositive

-- P1 SOURCE PaperA.RelayLaneMass block
/-
module

public import PaperA.RelayLaneProtocol
public import PaperA.RelayCavityIndependence

/-! Initial and terminal partner type classes have exactly the same
product mass. The terminal diameter test therefore costs one sector tail. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

theorem eventMass_independent_coords {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (μ : Ω → ℝ) (types : I → Ω → Prop) :
    eventMass (fun t : I → Ω => ∏ i, μ (t i)) (fun t => ∀ i, types i (t i)) =
      ∏ i, eventMass μ (types i) := by
  have point (t : I → Ω) :
      (if ∀ i, types i (t i) then ∏ i, μ (t i) else 0) =
        ∏ i, if types i (t i) then μ (t i) else 0 := by
    by_cases h : ∀ i, types i (t i)
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [ite_eq_right h]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  unfold eventMass
  calc
    _ = ∑ t : I → Ω, ∏ i, if types i (t i) then μ (t i) else 0 :=
      Finset.sum_congr rfl fun t _ => by
        by_cases ht : ∀ i, types i (t i) <;> simpa only [ht,ite_true,ite_false] using point t
    _ = _ := by
      simpa using Finset.sum_prod_piFinset (ι := I) (Finset.univ : Finset Ω)
        (fun i a => if types i a then μ a else 0)

theorem tupleLaw_type_mass {I : Type*} [Fintype I] [DecidableEq I] (x : ℝ)
    (phys : Finset (Bond L) → Prop) (types : I → Finset (Bond L) → Prop) :
    eventMass (tupleLaw x) (fun t : Tuple (Bond L) I => phys t.1 ∧ ∀ i, types i (t.2 i)) =
      eventMass (sectorLaw L x) phys * ∏ i, eventMass (sectorLaw L x) (types i) := by
  calc
    _ = eventMass (sectorLaw L x) phys * eventMass
          (fun t : I → Finset (Bond L) => ∏ i, sectorLaw L x (t i)) (fun t => ∀ i, types i (t i)) :=
      eventMass_product (sectorLaw L x) (fun t : I → Finset (Bond L) => ∏ i, sectorLaw L x (t i))
        phys (fun t => ∀ i, types i (t i))
    _ = _ := by rw [eventMass_independent_coords]

theorem lane_terminal_partner_mass (lane : Lane L) (hL : 5 ≤ L) (x : ℝ) :
    (∏ j, eventMass (sectorLaw L x) (lane.partnerTypeAt 0 j)) =
      ∏ j, eventMass (sectorLaw L x) (lane.partnerTypeAt (lane.M + 2) j) := by
  let first : Fin (lane.M + 2) := ⟨0,by omega⟩
  let last : Fin (lane.M + 2) := ⟨lane.M + 1,by omega⟩
  have zf : first.val = 0 := rfl
  have zl : last.val = lane.M + 1 := rfl
  apply Fintype.prod_equiv (Equiv.swap first last)
  intro j
  by_cases hf : j = first
  · subst j
    rw [Equiv.swap_apply_left]
    congr 1
    funext P
    simp [Lane.partnerTypeAt,zf,zl]
  · by_cases hl : j = last
    · subst j
      rw [Equiv.swap_apply_right]
      congr 1
      funext P
      simp [Lane.partnerTypeAt,zf,zl]
    · rw [Equiv.swap_apply_of_ne_of_ne hf hl]
      have noZero : j.val ≠ 0 := fun h => hf (Fin.ext h)
      have noLast : j.val ≠ lane.M + 1 := fun h => hl (Fin.ext h)
      have n : (j.val - 1) + 1 = j.val := by omega
      have h := relay_partner_type_mass_eq lane hL (j.val - 1) x
      rw [n] at h
      have before : lane.partnerTypeAt 0 j = lane.relayType j.val := by
        funext P
        simp [Lane.partnerTypeAt,noZero,noLast]
      have after : lane.partnerTypeAt (lane.M + 2) j = lane.relayType (j.val-1) := by
        funext P
        simp [Lane.partnerTypeAt,noZero,noLast,j.isLt]
      rw [before,after]
      exact h

set_option maxHeartbeats 1000000 in
theorem lane_initial_type_mass (lane : Lane L) (x : ℝ) (hx : 0 ≤ x) :
    eventMass (tupleLaw x) (lane.typeAt 0) =
      ∏ j, eventMass (sectorLaw L x) (lane.partnerTypeAt 0 j) := by
  have mass : eventMass (sectorLaw L x) (lane.physicalTypeAt 0) = 1 := by
    unfold eventMass
    simp only [Lane.physicalTypeAt,true_or,ite_true,sectorLaw,
      nullSubgraphLaw_sum (graph L) (fun _ => x) (fun _ => hx) h]
  have shape : lane.typeAt 0 = (fun t : LaneTuple lane =>
      lane.physicalTypeAt 0 t.1 ∧ ∀ j, lane.partnerTypeAt 0 j (t.2 j)) := rfl
  rw [shape]
  calc
    _ = eventMass (sectorLaw L x) (lane.physicalTypeAt 0) *
        ∏ j, eventMass (sectorLaw L x) (lane.partnerTypeAt 0 j) :=
      tupleLaw_type_mass (L := L) (I := Fin (lane.M + 2)) x (lane.physicalTypeAt 0) (lane.partnerTypeAt 0)
    _ = _ := by rw [mass,one_mul]

set_option maxHeartbeats 1000000 in
/-- Every terminal partner type pays exactly its initial mass. In particular,
the bad terminal physical event contributes only its own single-copy tail. -/
theorem lane_terminal_bad_mass_eq (lane : Lane L) (hL : 5 ≤ L) (x : ℝ) (hx : 0 ≤ x)
    (bad : Finset (Bond L) → Prop) :
    eventMass (tupleLaw x) (fun t => lane.typeAt (lane.M + 2) t ∧ bad t.1) =
      eventMass (tupleLaw x) (lane.typeAt 0) * eventMass (sectorLaw L x) bad := by
  have h : (fun t => lane.typeAt (lane.M + 2) t ∧ bad t.1) =
      (fun t : LaneTuple lane => bad t.1 ∧ ∀ j, lane.partnerTypeAt (lane.M + 2) j (t.2 j)) := by
    funext t
    apply propext
    simp [Lane.typeAt,Lane.physicalTypeAt,and_comm]
  rw [h]
  calc
    _ = eventMass (sectorLaw L x) bad * ∏ j, eventMass (sectorLaw L x) (lane.partnerTypeAt (lane.M+2) j) :=
      tupleLaw_type_mass (L := L) (I := Fin (lane.M+2)) x bad (lane.partnerTypeAt (lane.M+2))
    _ = _ := by
      rw [lane_initial_type_mass lane x hx,← lane_terminal_partner_mass lane hL x,mul_comm]

theorem single_sector_diameter_tail {w C c : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (radius : ℕ) (decay : ∀ u v : Vertex L,
      sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤ C * Real.exp (-c * supDistance u v)) :
    eventMass (sectorLaw L (Real.exp (-w))) (Large (graph L) supDistance radius) ≤
      individualTail L radius C c := by
  have hx (e : Bond L) : 0 ≤ Real.exp (-w) ∧ Real.exp (-w) ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)⟩
  have b := far_pair_event_le (sectorLaw L (Real.exp (-w))) (sectorLaw_nonneg L (Real.exp_pos _).le)
    supDistance radius (fun u v A => Reach (graph L) A u v) (16 * C * Real.exp (-c * radius))
    (by positivity) (fun u v dist => by
      refine (single_connection_null_le (graph L) _ hx h u v).trans ?_
      have weak : Real.exp (-c * supDistance u v) ≤ Real.exp (-c * radius) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr dist) (neg_nonpos.mpr hc))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((decay u v).trans (mul_le_mul_of_nonneg_left weak hC)) (by norm_num))
  have card : (Fintype.card (Vertex L) : ℝ) ^ 2 = (L : ℝ) ^ 8 := by
    have v : Fintype.card (Vertex L) = L ^ 4 := by simp [Vertex,Axis]
    rw [v,Nat.cast_pow,← pow_mul]
  rw [card] at b
  exact b.trans (le_of_eq (by unfold individualTail; ring))

set_option maxHeartbeats 1000000 in
/-- The first-failure estimate with concrete prefix and terminal types.
Only the separate, quantitative bounds for the pre-exchange bad classes
are required as inputs. -/
theorem lane_good_probability (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b)
    (x : ℝ) (hx : 0 ≤ x) (η ratio T₀ : ℝ)
    (bad : Finset (Bond L) → Prop)
    (stage_mass : ∀ i : Fin (lane.M + 2), eventMass (tupleLaw x)
      (fun t => lane.typeAt i.val t ∧ ¬lane.goodAt τ i t) ≤
      scheduleStageError lane.M L η ratio i * eventMass (tupleLaw x) (lane.typeAt 0))
    (bad_mass : eventMass (sectorLaw L x) bad ≤ T₀) :
    (1 - (T₀ + η * (2 * ratio + lane.M * L * ratio ^ 2))) *
      eventMass (tupleLaw x) (lane.typeAt 0) ≤ eventMass (tupleLaw x)
      (fun t => lane.typeAt 0 t ∧ (∀ i, lane.goodAt τ i (lane.run i.val t)) ∧
        ¬bad (lane.run (lane.M + 2) t).1) := by
  have wherePhysical (P : Finset (Bond L)) (notPhys : ¬physical (edgeBits P)) : sectorLaw L x P = 0 := by
    have n : ¬NullSubgraph (graph L) h P := fun n => notPhys ((physical_iff hL _).mpr n)
    unfold sectorLaw nullSubgraphLaw
    rw [nullPoint_eq_weight_ite,ite_eq_right n,zero_div]
  have zeroTuple (t : LaneTuple lane) (notPhys : ¬physicalTuple t) : tupleLaw x t = 0 := by
    by_cases first : physical (edgeBits t.1)
    · have nex : ¬∀ j, physical (edgeBits (t.2 j)) := fun h => notPhys ⟨first,h⟩
      obtain ⟨j,hj⟩ := not_forall.mp nex
      have hp : (∏ k, sectorLaw L x (t.2 k)) = 0 :=
        Finset.prod_eq_zero (f := fun k : Fin (lane.M+2) => sectorLaw L x (t.2 k))
          (Finset.mem_univ j) (wherePhysical (t.2 j) hj)
      rw [tupleLaw,hp,mul_zero]
    · rw [tupleLaw,wherePhysical _ first,zero_mul]
  have physicalMass (A : LaneTuple lane → Prop) :
      eventMass (tupleLaw x) (fun t => physicalTuple t ∧ A t) = eventMass (tupleLaw x) A := by
    unfold eventMass
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : physicalTuple t <;> by_cases ha : A t
    · simp [ht,ha]
    · simp [ht,ha]
    · simp [ht,ha,zeroTuple t ht]
    · simp [ht,ha]
  let initial (t : LaneTuple lane) := physicalTuple t ∧ lane.typeAt 0 t
  let badClass (i : Fin (lane.M + 2)) (t : LaneTuple lane) := lane.typeAt i.val t ∧ ¬lane.goodAt τ i t
  let badOutput (t : LaneTuple lane) := lane.typeAt (lane.M + 2) t ∧ bad t.1
  have initialEq : eventMass (tupleLaw x) initial = eventMass (tupleLaw x) (lane.typeAt 0) :=
    physicalMass (lane.typeAt 0)
  have result := good_schedule_of_actual_prefix (I := Fin (lane.M+2)) hL x hx lane.M η ratio T₀ lane.partner lane.activeTubes
    initial (fun t => ¬bad t.1) (lane.goodAt τ) badClass badOutput (fun _ h => h.1)
    (fun i (t : LaneTuple lane) pre good => by
      rw [lane.partner_at i]
      have result := lane_pair_step lane hL cut gap i (P := (t.1,t.2 i)) pre.1 (pre.2 i) good
      exact tubeSlot_physical i (lane.activeTubes i.val) t pre result.1)
    (fun i t hf => ⟨(lane_run_has_types lane hL cut gap t hf.1 i.val i.isLt.le
      (fun j hj => hf.2.1 j hj)).2,hf.2.2⟩)
    (fun i => by
      rw [initialEq]
      exact stage_mass i)
    (fun t hf => ⟨(lane_run_has_types lane hL cut gap t hf.1 (lane.M + 2) le_rfl
      (fun j _ => hf.2.1 j)).2,not_not.mp hf.2.2⟩)
    (by
      rw [initialEq]
      calc
        _ = eventMass (tupleLaw x) (lane.typeAt 0) * eventMass (sectorLaw L x) bad :=
          lane_terminal_bad_mass_eq lane hL x hx bad
        _ ≤ _ := by
          rw [mul_comm (eventMass (tupleLaw x) (lane.typeAt 0))]
          apply mul_le_mul_of_nonneg_right bad_mass
          unfold eventMass
          exact Finset.sum_nonneg fun t _ => by split <;> first | exact tupleLaw_nonneg hx t | rfl)
  rw [initialEq] at result
  have comm : (fun t => initial t ∧ (∀ i, lane.goodAt τ i (lane.run i.val t)) ∧ ¬bad (lane.run (lane.M+2) t).1) =
      (fun t => physicalTuple t ∧ (lane.typeAt 0 t ∧ (∀ i, lane.goodAt τ i (lane.run i.val t)) ∧
        ¬bad (lane.run (lane.M+2) t).1)) := by
    funext t
    exact propext (by simp only [initial]; tauto)
  change _ ≤ eventMass (tupleLaw x)
    (fun t => lane.typeAt 0 t ∧ (∀ i, lane.goodAt τ i (lane.run i.val t)) ∧ ¬bad (lane.run (lane.M+2) t).1)
  rw [← physicalMass (fun t => lane.typeAt 0 t ∧ (∀ i, lane.goodAt τ i (lane.run i.val t)) ∧
    ¬bad (lane.run (lane.M+2) t).1),← comm]
  exact result

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayLaneMass

-- P1 SOURCE PaperA.RelayLayerCanonicalConnector block
/-
module

public import PaperA.RelayLayerConnector
public import Mathlib.Order.PiLex

/-! A canonical transverse connector from a finite endpoint set in a
lifted rectangle of width less than one period on each axis. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical
open PaperA.Relay.Marked PaperA.NativeCellGap

variable {L : ℕ} [NeZero L]

abbrev OrderedLiftedVertex := Lex LiftedVertex

def projectOrderedVertex (frame : Equiv.Perm Axis) (p : OrderedLiftedVertex) : Vertex L :=
  projectLiftedVertex frame (ofLex p)

def LiftedInBox (low high : LiftedVertex) (p : OrderedLiftedVertex) : Prop :=
  ∀ j, low j ≤ (ofLex p) j ∧ (ofLex p) j ≤ high j

private theorem nat_eq_of_short_interval_residue {L lo hi a b : ℕ}
    (width : hi - lo < L) (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (residue : a % L = b % L) : a = b := by
  have forward {a b : ℕ} (aI : lo ≤ a ∧ a ≤ hi) (bI : lo ≤ b ∧ b ≤ hi)
      (ab : a ≤ b) (same : Nat.ModEq L a b) : a = b := by
    by_contra neq
    have len : 0 < b - a := by omega
    have ge := Nat.le_of_dvd len ((Nat.modEq_iff_dvd' ab).mp same)
    omega
  rcases le_total a b with ab | ba
  · exact forward ha hb ab residue
  · exact (forward hb ha ba residue.symm).symm

theorem projectOrderedVertex_injective_on_rectangle (frame : Equiv.Perm Axis)
    (low high : LiftedVertex) (width : ∀ j, high j - low j < L) :
    Set.InjOn (projectOrderedVertex (L := L) frame) {p | LiftedInBox low high p} := by
  intro p hp q hq same
  apply ofLex.injective
  funext j
  have read := congrFun same (frame j)
  have read' : (((ofLex p) j : ℕ) : Fin L) = (((ofLex q) j : ℕ) : Fin L) := by
    simpa only [projectOrderedVertex,projectLiftedVertex_frame] using read
  exact nat_eq_of_short_interval_residue (width j) (hp j) (hq j)
    (by simpa only [Fin.val_natCast] using congrArg Fin.val read')

def canonicalConnector (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (S : Finset OrderedLiftedVertex) :
    Finset (Bond L) :=
  matchingMask (fun a b => layerCoordinatePath hL frame (ofLex a) (ofLex b))
    (canonicalLayerMatching S (fun a b => liftedManhattan (ofLex a) (ofLex b)))

theorem canonicalConnector_boundary (hL : 5 ≤ L) (frame : Equiv.Perm Axis)
    (S : Finset OrderedLiftedVertex) (parity : Even S.card) (low high : LiftedVertex)
    (width : ∀ j, high j - low j < L) (box : ∀ p ∈ S, LiftedInBox low high p) :
    (incident (graph L)).mulVecLin (edgeBits (canonicalConnector hL frame S)) =
      edgeBits (S.image (projectOrderedVertex frame)) := by
  let dist := fun a b : OrderedLiftedVertex => liftedManhattan (ofLex a) (ofLex b)
  let vertices := canonicalLayerMatching S dist
  let project := projectOrderedVertex (L := L) frame
  have perm : List.Perm vertices S.toList := (canonicalLayerMatching_spec S dist).1
  have mem (p : OrderedLiftedVertex) (hp : p ∈ vertices) : p ∈ S :=
    Finset.mem_toList.mp (perm.mem_iff.mp hp)
  have evenVertices : Even vertices.length := by simpa only [perm.length_eq,Finset.length_toList] using parity
  have unique : (vertices.map project).Nodup := by
    apply List.Nodup.map_on _ (perm.nodup_iff.mpr (Finset.nodup_toList _))
    intro p hp q hq same
    exact projectOrderedVertex_injective_on_rectangle frame low high width (box p (mem p hp)) (box q (mem q hq)) same
  have projected : @List.toFinset _ (Classical.decEq _) (vertices.map project) = S.image project := by
    ext p
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, perm.mem_iff, Finset.mem_toList]
  unfold canonicalConnector
  have b := matchingMask_boundary_of_nodup (graph L) project
    (fun p q => layerCoordinatePath hL frame (ofLex p) (ofLex q))
    (fun p q => layerCoordinatePath_boundary hL frame (ofLex p) (ofLex q)) vertices evenVertices unique
  exact b.trans (congrArg edgeBits projected)

theorem canonicalConnector_supported (hL : 5 ≤ L) (frame : Equiv.Perm Axis)
    (S : Finset OrderedLiftedVertex) (low high : LiftedVertex)
    (box : ∀ p ∈ S, LiftedInBox low high p) :
    ∀ e ∈ canonicalConnector hL frame S,
      Inside (graph L) {v | ∃ p : LiftedVertex, projectLiftedVertex frame p = v ∧
        ∀ j, low j ≤ p j ∧ p j ≤ high j} e := by
  let dist := fun a b : OrderedLiftedVertex => liftedManhattan (ofLex a) (ofLex b)
  have perm := (canonicalLayerMatching_spec S dist).1
  unfold canonicalConnector
  apply matchingMask_supported
  intro a ha b hb
  exact layerCoordinatePath_inside hL frame low high (ofLex a) (ofLex b)
    (box a (Finset.mem_toList.mp (perm.mem_iff.mp ha))) (box b (Finset.mem_toList.mp (perm.mem_iff.mp hb)))

theorem canonicalConnector_card_le_of_two_odd_sets (hL : 5 ≤ L) (frame : Equiv.Perm Axis)
    (A B : Finset OrderedLiftedVertex) (apart : Disjoint A B) (oddA : Odd A.card) (oddB : Odd B.card)
    {a b : OrderedLiftedVertex} (ha : a ∈ A) (hb : b ∈ B) {D₁ D₂ : ℕ}
    (diamA : ∀ u ∈ A, ∀ v ∈ A, liftedManhattan (ofLex u) (ofLex v) ≤ D₁)
    (diamB : ∀ u ∈ B, ∀ v ∈ B, liftedManhattan (ofLex u) (ofLex v) ≤ D₂) :
    (canonicalConnector hL frame (A ∪ B)).card ≤
      liftedManhattan (ofLex a) (ofLex b) + ((A.card - 1) / 2) * D₁ + ((B.card - 1) / 2) * D₂ := by
  unfold canonicalConnector
  refine (matchingMask_card_le _ _ (fun u v => layerCoordinatePath_card_le hL frame (ofLex u) (ofLex v)) _).trans ?_
  have cap := canonicalLayerMatching_cost_of_two_odd_sets A B _ apart oddA oddB ha hb diamA diamB
  have unionEq : @max (Finset OrderedLiftedVertex) (@Finset.instMax _ LinearOrder.toDecidableEq) A B = A ∪ B := by
    ext p
    simp only [Finset.mem_union]
  rw [← unionEq]
  exact cap

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLayerCanonicalConnector

-- P1 SOURCE PaperA.RelayTubeCutConnector block
/-
module

public import PaperA.RelayLayerCanonicalConnector
public import PaperA.RelayWindingCutCharges

/-! Feed the two odd endpoint sets of a good tube exchange into the
canonical connector in any supplied short lifted rectangle. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical
open PaperA.Relay.Tube PaperA.Relay.Exchange PaperA.Relay.Marked PaperA.NativeCellGap

variable {L : ℕ} [NeZero L]

theorem canonicalConnector_two_cut_sets (hL : 5 ≤ L) (frame : Equiv.Perm Axis)
    (A B : Finset (Vertex L)) (apart : Disjoint A B) (oddA : Odd A.card) (oddB : Odd B.card)
    (lift : Vertex L → OrderedLiftedVertex) (low high : LiftedVertex)
    (short : ∀ j, high j - low j < L)
    (origin : ∀ v ∈ A ∪ B, projectOrderedVertex frame (lift v) = v)
    (box : ∀ v ∈ A ∪ B, LiftedInBox low high (lift v))
    (δ₁ δ₂ g : ℕ)
    (diamA : ∀ u ∈ A, ∀ v ∈ A, liftedManhattan (ofLex (lift u)) (ofLex (lift v)) ≤ δ₁)
    (diamB : ∀ u ∈ B, ∀ v ∈ B, liftedManhattan (ofLex (lift u)) (ofLex (lift v)) ≤ δ₂)
    (crossing : ∀ u ∈ A, ∀ v ∈ B, liftedManhattan (ofLex (lift u)) (ofLex (lift v)) ≤ g) :
    let M := canonicalConnector hL frame ((A ∪ B).image lift)
    (incident (graph L)).mulVecLin (edgeBits M) = edgeBits (A ∪ B) ∧
      M.card ≤ g + ((A.card - 1) / 2) * δ₁ + ((B.card - 1) / 2) * δ₂ ∧
      ∀ e ∈ M, Inside (graph L) {v | ∃ p : LiftedVertex, projectLiftedVertex frame p = v ∧
        ∀ j, low j ≤ p j ∧ p j ≤ high j} e := by
  intro M
  have onA {v : Vertex L} (hv : v ∈ A) : v ∈ A ∪ B := Finset.mem_union.mpr (.inl hv)
  have onB {v : Vertex L} (hv : v ∈ B) : v ∈ A ∪ B := Finset.mem_union.mpr (.inr hv)
  have same {u v : Vertex L} (hu : u ∈ A ∪ B) (hv : v ∈ A ∪ B) (eq : lift u = lift v) : u = v :=
    (origin u hu).symm.trans ((congrArg (projectOrderedVertex (L := L) frame) eq).trans (origin v hv))
  have countA : (A.image lift).card = A.card := Finset.card_image_of_injOn (fun _ x _ y eq => same (onA x) (onA y) eq)
  have countB : (B.image lift).card = B.card := Finset.card_image_of_injOn (fun _ x _ y eq => same (onB x) (onB y) eq)
  have count : ((A ∪ B).image lift).card = (A ∪ B).card := Finset.card_image_of_injOn (fun _ x _ y => same x y)
  have liftedApart : Disjoint (A.image lift) (B.image lift) := by
    apply Finset.disjoint_left.mpr
    intro p hp₁ hp₂
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hp₂
    exact Finset.disjoint_left.mp apart hu (same (onB hv) (onA hu) eq ▸ hv)
  have parity : Even ((A ∪ B).image lift).card := by
    rw [count,Finset.card_union_of_disjoint apart]
    exact oddA.add_odd oddB
  have within : ∀ p ∈ (A ∪ B).image lift, LiftedInBox low high p := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    exact box v hv
  have back : ((A ∪ B).image lift).image (projectOrderedVertex frame) = A ∪ B := by
    ext v
    constructor
    · intro hv
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
      rw [origin u hu]
      exact hu
    · intro hv
      exact Finset.mem_image.mpr ⟨lift v,Finset.mem_image_of_mem _ hv,origin v hv⟩
  refine ⟨(canonicalConnector_boundary hL frame _ parity low high short within).trans
      (congrArg edgeBits back),?_,canonicalConnector_supported hL frame _ low high within⟩
  have neA : A.Nonempty := Finset.card_pos.mp (by rw [Nat.odd_iff] at oddA; omega)
  have neB : B.Nonempty := Finset.card_pos.mp (by rw [Nat.odd_iff] at oddB; omega)
  obtain ⟨a,ha⟩ := neA
  obtain ⟨b,hb⟩ := neB
  have liftedDiam {S : Finset (Vertex L)} {δ : ℕ}
      (diam : ∀ u ∈ S, ∀ v ∈ S, liftedManhattan (ofLex (lift u)) (ofLex (lift v)) ≤ δ) :
      ∀ p ∈ S.image lift, ∀ q ∈ S.image lift, liftedManhattan (ofLex p) (ofLex q) ≤ δ := by
    intro p hp q hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    exact diam u hu v hv
  have candidate := canonicalConnector_card_le_of_two_odd_sets hL frame
    (A.image lift) (B.image lift) liftedApart (countA ▸ oddA) (countB ▸ oddB)
    (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
    (liftedDiam diamA) (liftedDiam diamB)
  rw [← Finset.image_union,countA,countB] at candidate
  exact candidate.trans (by have := crossing a ha b hb; omega)

theorem good_tube_cut_has_canonical_connector (hL : 5 ≤ L) (f : Equiv.Perm Axis) (i : Axis)
    (k : Fin L) (upper : Bool) {P : Finset (Bond L) × Finset (Bond L)}
    {U W otherU otherW : Set (Vertex L)} {τ : ℕ} {wind : Bits (Fin 4)}
    (exchange : TubeExchange P U W otherU otherW τ wind)
    (nonzero : wind i = 1) (phys₁ : physical (edgeBits P.1)) (phys₂ : physical (edgeBits P.2)) :
    let A := cutEndpointSet i k upper (selected (graph L) P U)
    let B := cutEndpointSet i k upper (selected (graph L) P W)
    ∀ (lift : Vertex L → OrderedLiftedVertex) (low high : LiftedVertex),
      (∀ j, high j - low j < L) →
      (∀ v ∈ A ∪ B, projectOrderedVertex f (lift v) = v) →
      (∀ v ∈ A ∪ B, LiftedInBox low high (lift v)) →
      ∀ (δ₁ δ₂ g : ℕ),
        (∀ u ∈ A, ∀ v ∈ A, liftedManhattan (ofLex (lift u)) (ofLex (lift v)) ≤ δ₁) →
        (∀ u ∈ B, ∀ v ∈ B, liftedManhattan (ofLex (lift u)) (ofLex (lift v)) ≤ δ₂) →
        (∀ u ∈ A, ∀ v ∈ B, liftedManhattan (ofLex (lift u)) (ofLex (lift v)) ≤ g) →
        let M := canonicalConnector hL f ((A ∪ B).image lift)
        (incident (graph L)).mulVecLin (edgeBits M) = edgeBits (A ∪ B) ∧
          M.card ≤ g + ((A.card - 1) / 2) * δ₁ + ((B.card - 1) / 2) * δ₂ ∧
          ∀ e ∈ M, Inside (graph L) {v | ∃ p : LiftedVertex, projectLiftedVertex f p = v ∧
            ∀ j, low j ≤ p j ∧ p j ≤ high j} e := by
  intro A B
  obtain ⟨apart,oddA,oddB,_,_⟩ := tube_exchange_cut_endpoints hL i k upper exchange nonzero phys₁ phys₂
  exact canonicalConnector_two_cut_sets hL f A B apart oddA oddB

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayTubeCutConnector
