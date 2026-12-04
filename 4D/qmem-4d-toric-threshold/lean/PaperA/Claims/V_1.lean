module

public import PaperA.GibbsRegionalProtection
public import PaperA.NativeOrderedPaper

/-!
# V.1 · Normalized Gibbs-preserving memory

Paper label: thm:A-cold-local-kernels.

Checked Lean declarations:
- `PaperA.GibbsRegional.normalized_gibbs_memory_of_static_and_drift`
- `PaperA.Ising.Xi.native_paper_normalized_local_memory`
- `PaperA.GibbsRegional.native_local_gibbs_memory_exponential_of_finite_certificate`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKSurfaceHalfBox block
/-
module

public import PaperA.FKLocalBoundaryComparison
public import PaperA.FKSurfaceWiredTransfer

/-! Localize a face bond in the actual mixed rectangle to a half-box.
The plate containing the bond stays wired and the other local boundaries
give the extremal free and wired occupation bounds. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.FK PaperA.Ising PaperA.FK.LocalArmDensity PaperA.NativeCellGap

variable {T L d : ℕ}

/-- Tangential radius and inward normal depth are both k. -/
def surfaceHalfBoxInside (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool)
    (v : SurfaceVertex T L d) : Prop :=
  (∀ j : Fin 3, nearPort k (u.val j.castSucc).val (v.val j.castSucc).val) ∧
  (if upper then T+d-k ≤ (v.val (Fin.last 3)).val
    else (v.val (Fin.last 3)).val ≤ T-d+k)

theorem surface_normal_bounds (v : SurfaceVertex T L d) :
    T-d ≤ (v.val (Fin.last 3)).val ∧ (v.val (Fin.last 3)).val ≤ T+d := by
  have bounds := v.property (Fin.last 3)
  change (v.val (Fin.last 3)).val ≤ T+d ∧ T ≤ (v.val (Fin.last 3)).val+d at bounds
  omega

/-- Strictly away from the exposed artificial sides and back of the patch. -/
def surfaceHalfBoxCore (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool)
    (v : SurfaceVertex T L d) : Prop :=
  (∀ j : Fin 3, nearPort (k-1) (u.val j.castSucc).val (v.val j.castSucc).val) ∧
  (if upper then T+d-k < (v.val (Fin.last 3)).val
    else (v.val (Fin.last 3)).val < T-d+k)

private theorem surfaceHalfBoxCore.inside {u v : SurfaceVertex T L d} {k : ℕ} {upper : Bool}
    (h : surfaceHalfBoxCore u k upper v) : surfaceHalfBoxInside u k upper v := by
  refine ⟨fun j => ?_,?_⟩
  · have fits := h.1 j
    unfold nearPort at fits ⊢
    omega
  · have fits := h.2
    cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true] at fits ⊢ <;> omega

private theorem surfaceHalfBoxCore.neighbor {u v w : SurfaceVertex T L d}
    {k : ℕ} (hk : 0 < k) {upper : Bool} (h : surfaceHalfBoxCore u k upper v)
    (step : ∀ j, nearPort 1 (v.val j).val (w.val j).val) :
    surfaceHalfBoxInside u k upper w := by
  refine ⟨fun j => ?_,?_⟩
  · have fits := h.1 j
    have unit := step j.castSucc
    unfold nearPort at fits unit ⊢
    omega
  · have fits := h.2
    have unit := step (Fin.last 3)
    unfold nearPort at unit
    cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true] at fits ⊢ <;> omega

abbrev SurfaceHalfBoxVertex (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool) :=
  {v : SurfaceVertex T L d // surfaceHalfBoxInside u k upper v}

abbrev SurfaceHalfBoxBond (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool) :=
  {e : SurfaceBond T L d //
    surfaceHalfBoxInside u k upper ((surfaceRectangleGraph T L d).src e) ∧
    surfaceHalfBoxInside u k upper ((surfaceRectangleGraph T L d).dst e)}

def surfaceHalfBoxGraph (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool) :
    Graph (SurfaceHalfBoxVertex u k upper) (SurfaceHalfBoxBond u k upper) where
  src e := ⟨(surfaceRectangleGraph T L d).src e,e.property.1⟩
  dst e := ⟨(surfaceRectangleGraph T L d).dst e,e.property.2⟩

def surfaceHalfBoxEmbedding (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool) :
    (surfaceHalfBoxGraph u k upper).Embedding (surfaceRectangleGraph T L d) :=
  ⟨Function.Embedding.subtype _,Function.Embedding.subtype _,fun _ => rfl,fun _ => rfl⟩

/-- The original normal face is already wired in the lower local law. -/
def surfaceHalfBoxBase (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool)
    (v : SurfaceHalfBoxVertex u k upper) : Prop := surfaceNormalBoundary T L d v.val

def surfaceHalfBoxMixedGraph (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool) :
    Graph (BoundaryVertex (surfaceHalfBoxBase u k upper)) (SurfaceHalfBoxBond u k upper) :=
  (surfaceHalfBoxGraph u k upper).collapseBoundary (surfaceHalfBoxBase u k upper)

def surfaceHalfBoxMixedEmbedding (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool) :
    (surfaceHalfBoxMixedGraph u k upper).Embedding (surfaceMixedGraph T L d) :=
  (surfaceHalfBoxEmbedding u k upper).collapseBoundary (surfaceHalfBoxBase u k upper)
    (surfaceNormalBoundary T L d) (fun _ => Iff.rfl)

/-- In the upper local law the ghost and the exterior-facing vertex set
are identified, including all ambient vertices outside the patch. -/
def surfaceHalfBoxExposed (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool) :
    SurfaceMixedVertex T L d → Prop :=
  Sum.elim (fun _ => True) (fun v => ¬ surfaceHalfBoxCore u k upper v.val)

def surfaceHalfBoxBoundary (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool)
    (v : BoundaryVertex (surfaceHalfBoxBase u k upper)) : Prop :=
  surfaceHalfBoxExposed u k upper ((surfaceHalfBoxMixedEmbedding u k upper).vertex v)

def surfaceHalfBoxWiredGraph (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool) :
    Graph (BoundaryVertex (surfaceHalfBoxBoundary u k upper)) (SurfaceHalfBoxBond u k upper) :=
  (surfaceHalfBoxMixedGraph u k upper).collapseBoundary (surfaceHalfBoxBoundary u k upper)

private theorem surfaceHalfBox_edgeStep (e : SurfaceBond T L d) :
    ∀ j, nearPort 1 (((surfaceRectangleGraph T L d).src e).val j).val
      (((surfaceRectangleGraph T L d).dst e).val j).val :=
  boxStep_unit _ _ ⟨e.val,Finset.mem_singleton_self e.val,Or.inl ⟨rfl,rfl⟩⟩

/-- A bond with a face endpoint at the patch center is fully retained. -/
theorem surfaceHalfBox_bond_of_faceEndpoint {u : SurfaceVertex T L d} {k : ℕ}
    (hk : 0 < k) (kd : k ≤ d) (upper : Bool)
    (face : surfaceNormalFace T d upper u.val) (e : SurfaceBond T L d)
    (touches : (surfaceRectangleGraph T L d).src e = u ∨
      (surfaceRectangleGraph T L d).dst e = u) :
    ∃ f : SurfaceHalfBoxBond u k upper, f.val = e := by
  have core : surfaceHalfBoxCore u k upper u := by
    refine ⟨fun _ => ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩,?_⟩
    change (u.val (Fin.last 3)).val = (if upper then T+d else T-d) at face
    rw [face]
    cases upper <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
  rcases touches with src | dst
  · refine ⟨⟨e,src ▸ core.inside,?_⟩,rfl⟩
    have step := surfaceHalfBox_edgeStep e
    rw [src] at step
    exact core.neighbor hk step
  · refine ⟨⟨e,?_,dst ▸ core.inside⟩,rfl⟩
    have step := surfaceHalfBox_edgeStep e
    rw [dst] at step
    exact core.neighbor hk (fun j => ⟨(step j).2,(step j).1⟩)

private theorem surfaceHalfBox_exterior_endpoints (u : SurfaceVertex T L d) {k : ℕ} (hk : 0 < k)
    (upper : Bool) (f : SurfaceBond T L d)
    (hf : f ∉ Set.range (surfaceHalfBoxMixedEmbedding u k upper).edge) :
    surfaceHalfBoxExposed u k upper ((surfaceMixedGraph T L d).src f) ∧
      surfaceHalfBoxExposed u k upper ((surfaceMixedGraph T L d).dst f) := by
  let G := surfaceRectangleGraph T L d
  let P := surfaceNormalBoundary T L d
  have src : ¬ surfaceHalfBoxCore u k upper (G.src f) := by
    intro h
    exact hf ⟨⟨f,h.inside,h.neighbor hk (surfaceHalfBox_edgeStep f)⟩,rfl⟩
  have dst : ¬ surfaceHalfBoxCore u k upper (G.dst f) := by
    intro h
    have rev j : nearPort 1 ((G.dst f).val j).val ((G.src f).val j).val :=
      ⟨(surfaceHalfBox_edgeStep f j).2,(surfaceHalfBox_edgeStep f j).1⟩
    exact hf ⟨⟨f,h.neighbor hk rev,h.inside⟩,rfl⟩
  have exposed (v : SurfaceVertex T L d) (nv : ¬ surfaceHalfBoxCore u k upper v) :
      surfaceHalfBoxExposed u k upper (boundaryVertex P v) := by
    by_cases h : P v
    · rw [boundaryVertex_eq_wired h]
      trivial
    · rw [boundaryVertex_eq_free h]
      exact nv
  exact ⟨exposed _ src,exposed _ dst⟩

private theorem surfaceHalfBox_inside_event_exterior (u : SurfaceVertex T L d) (k : ℕ)
    (upper : Bool) {r : ℕ} (hd : d ≤ T) (sep : r+k < d) {a b : Finset (SurfaceBond T L d)}
    (agree : (surfaceHalfBoxMixedEmbedding u k upper).agreesOutside a b) :
    surfaceInnerFailure T L (by omega : r ≤ d) a ↔ surfaceInnerFailure T L (by omega : r ≤ d) b := by
  let i := surfaceNestedEmbedding T L (by omega : r ≤ d)
  have no_overlap (e : SurfaceBond T L r) :
      i.edge e ∉ Set.range (surfaceHalfBoxMixedEmbedding u k upper).edge := by
    rintro ⟨f,eq⟩
    change f.val = i.edge e at eq
    have hf := f.property.1
    rw [eq] at hf
    have nr := surface_normal_bounds ((surfaceRectangleGraph T L r).src e)
    have hnormal := hf.2
    let z := (((surfaceRectangleGraph T L r).src e).val (Fin.last 3)).val
    change T-r ≤ z ∧ z ≤ T+r at nr
    change (if upper then T+d-k ≤ z else z ≤ T-d+k) at hnormal
    cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hnormal <;> omega
  have eq : i.restrict a = i.restrict b := by
    ext e
    rw [i.mem_restrict,i.mem_restrict]
    exact (agree (i.edge e) (no_overlap e)).symm
  change (¬ surfaceRectangleCrossing T L r (i.restrict a)) ↔
    (¬ surfaceRectangleCrossing T L r (i.restrict b))
  rw [eq]

/-- Every mixed-rectangle conditioning on inner failure has occupation
drop bounded by the gap between the two laws on the actual half-box. -/
theorem surfaceHalfBox_occupationDrop_le {u : SurfaceVertex T L d} {k r : ℕ}
    (hk : 0 < k) (hr : 0 < r) (hd : d ≤ T) (sep : r+k < d) (upper : Bool)
    {p : SurfaceBond T L d → ℝ} (hp : ∀ f, 0 < p f ∧ p f < 1)
    (e : SurfaceHalfBoxBond u k upper) :
    occupationDrop (surfaceMixedGraph T L d) p (surfaceInnerFailure T L (by omega : r ≤ d)) e.val ≤
      graphEvent (surfaceHalfBoxWiredGraph u k upper) (p ∘ Subtype.val) (fun ω => e ∈ ω) -
        graphEvent (surfaceHalfBoxMixedGraph u k upper) (p ∘ Subtype.val) (fun ω => e ∈ ω) := by
  let i := surfaceHalfBoxMixedEmbedding u k upper
  let D := surfaceInnerFailure T L (by omega : r ≤ d)
  have positive : 0 < graphEvent (surfaceMixedGraph T L d) p D :=
    graphEvent_pos_of_empty _ (fun f => ⟨(hp f).1.le,(hp f).2⟩) D
      (surfaceInnerFailure_empty (by omega) (by omega) hr)
  exact occupationDrop_le_localBoundaryGap i hp (surfaceHalfBoxBoundary u k upper)
    (surfaceHalfBoxExposed u k upper) (fun _ => Iff.rfl) (.inl ()) trivial
    (surfaceHalfBox_exterior_endpoints u hk upper) D
    (fun _ _ => surfaceHalfBox_inside_event_exterior u k upper hd sep) positive e

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKSurfaceHalfBox

-- P1 SOURCE PaperA.FKSurfaceIsingRatio block
/-
module

public import PaperA.FKBoundaryBipartition
public import PaperA.FKClosedEdgesCost
public import PaperA.FKSurfaceWiredCrossing
public import PaperA.IsingTwoFacePartition

/-! On the actual finite rectangle, the Ising split-boundary partition
ratio controls normal-face FK disconnection with a lateral-bond cost. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising

/-- All six lateral faces, including their intersections with the end faces. -/
def surfaceLateralBoundary (T L d : ℕ) (v : SurfaceVertex T L d) : Prop :=
  ∃ k, surfaceLateralStrip T L d 0 k v.val

def surfaceFullBoundary (T L d : ℕ) (v : SurfaceVertex T L d) : Prop :=
  surfaceNormalBoundary T L d v ∨ surfaceLateralBoundary T L d v

/-- The nonnegative half of the boundary, in coordinates centered at T. -/
def surfaceBoundarySide {T L d : ℕ} (v : SurfaceVertex T L d) : Bool :=
  decide (T ≤ (v.val (Fin.last 3)).val)

def surfaceSplitBoundaryCrossing (T L d : ℕ) (ω : Finset (SurfaceBond T L d)) : Prop :=
  ∃ u v, surfaceFullBoundary T L d u ∧ surfaceBoundarySide u = false ∧
    surfaceFullBoundary T L d v ∧ surfaceBoundarySide v = true ∧
    Reach (surfaceRectangleGraph T L d) ω u v

def surfaceSplitBoundaryGraph (T L d : ℕ) :
    Graph (SplitBoundaryVertex (surfaceFullBoundary T L d)) (SurfaceBond T L d) :=
  (surfaceRectangleGraph T L d).splitBoundary (surfaceFullBoundary T L d) surfaceBoundarySide

/-- Opposite to equal Ising partition ratio, using the two height classes
of the finite rectangle boundary. -/
def surfaceSplitIsingRatio (T L d : ℕ) (β : ℝ) : ℝ :=
  let J := surfaceSplitBoundaryGraph T L d
  isingTwoFacePartition J (fun _ => β) (.inl false) (.inl true) 0 1 /
    isingTwoFacePartition J (fun _ => β) (.inl false) (.inl true) 0 0

set_option maxHeartbeats 600000 in
/-- The physical bond marginal of the wired rectangle is exactly the law
with its full boundary collapsed to one vertex. -/
theorem surfaceWired_eq_fullBoundary (T L d : ℕ) (p : SurfaceBond T L d → ℝ)
    (A : Finset (SurfaceBond T L d) → Prop) :
    graphEvent (surfaceWiredGraph T L d) (Sum.elim p (fun _ => 1))
      (fun ω => A ω.toLeft) =
    graphEvent ((surfaceRectangleGraph T L d).collapseBoundary (surfaceFullBoundary T L d)) p A := by
  let G := surfaceRectangleGraph T L d
  let P := surfaceNormalBoundary T L d
  let Q := surfaceLateralBoundary T L d
  let W := SurfaceLateralWire T L d
  let w := surfaceLateralWires T L d
  let labels : W ≃ {x : SurfaceVertex T L d // ¬ P x ∧ Q x} :=
    Equiv.subtypeEquivRight (fun _ => Iff.rfl)
  have hw (b : W) : w b = extendBoundaryStar P Q (labels b) := rfl
  unfold surfaceWiredGraph surfaceMixedGraph surfaceFullBoundary
  exact graphEvent_extendBoundaryStar_eq G P Q w labels hw p A

set_option maxHeartbeats 1300000 in
/-- The split-boundary ratio is the probability of no original-bond
connection between the two height classes in the fully wired law. -/
theorem surfaceSplitIsingRatio_eq_wired_disconnection (T L d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    surfaceSplitIsingRatio T L d β =
      graphEvent (surfaceWiredGraph T L d) (Sum.elim (fun _ => 1-Real.exp (-2*β)) (fun _ => 1))
        (fun ω => ¬ surfaceSplitBoundaryCrossing T L d ω.toLeft) := by
  let G := surfaceRectangleGraph T L d
  let B := surfaceFullBoundary T L d
  let side := @surfaceBoundarySide T L d
  let J := surfaceSplitBoundaryGraph T L d
  let p (_ : SurfaceBond T L d) := 1-Real.exp (-2*β)
  let A (ω : Finset (SurfaceBond T L d)) := ¬ surfaceSplitBoundaryCrossing T L d ω
  let w (_ : Unit) : SplitBoundaryVertex B × SplitBoundaryVertex B := (.inl false,.inl true)
  have read : (fun ω : Finset (SurfaceBond T L d ⊕ Unit) =>
      ¬ Reach J ω.toLeft (.inl false) (.inl true)) = fun ω => A ω.toLeft := by
    funext ω
    exact propext (not_congr (reach_splitBoundary_iff G B side ω.toLeft))
  have ratio := isingTwoFacePartition_ratio_eq_wired_disconnection J (fun _ => β)
    (fun _ => hβ) (.inl false) (.inl true)
  change surfaceSplitIsingRatio T L d β =
    graphEvent (J.addWires w) (Sum.elim p (fun _ => 1))
      (fun ω => ¬ Reach J ω.toLeft (.inl false) (.inl true)) at ratio
  rw [read] at ratio
  exact ratio.trans ((graphEvent_splitBoundary_merge G B side p A).trans
    (surfaceWired_eq_fullBoundary T L d p A).symm)

/-- All original bonds incident to the lateral boundary. -/
def surfaceLateralBonds (T L d : ℕ) : Finset (SurfaceBond T L d) :=
  Finset.univ.filter (fun e => surfaceLateralBoundary T L d ((surfaceRectangleGraph T L d).src e) ∨
    surfaceLateralBoundary T L d ((surfaceRectangleGraph T L d).dst e))

private theorem reach_eq_if_isolated {V E : Type*} (G : Graph V E) {ω : Finset E} {u v : V}
    (isolated : ∀ e ∈ ω, G.src e ≠ u ∧ G.dst e ≠ u) (path : Reach G ω u v) : u = v := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨e,he,ends⟩ := step
    rcases ends with ⟨hs,_⟩ | ⟨_,hd⟩
    · exact ((isolated e he).1 (hs.trans ih.symm)).elim
    · exact ((isolated e he).2 (hd.trans ih.symm)).elim

private theorem reach_rev {V E : Type*} (G : Graph V E) {ω : Finset E} {u v : V}
    (path : Reach G ω u v) : Reach G ω v u := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.head (step_symm G ω step)

theorem surfaceSplitBoundaryCrossing.normal_of_closedLateral {T L d : ℕ} (hd : d ≤ T)
    (dpos : 0 < d) {ω : Finset (SurfaceBond T L d)}
    (closed : closedOn (surfaceLateralBonds T L d) ω)
    (crossing : surfaceSplitBoundaryCrossing T L d ω) :
    surfaceRectangleCrossing T L d ω := by
  let G := surfaceRectangleGraph T L d
  obtain ⟨u,v,bU,lo,bV,hi,path⟩ := crossing
  have different : u ≠ v := by
    intro same
    rw [same,hi] at lo
    cases lo
  have isolated (x : SurfaceVertex T L d) (hx : surfaceLateralBoundary T L d x)
      (e : SurfaceBond T L d) (he : e ∈ ω) : G.src e ≠ x ∧ G.dst e ≠ x := by
    constructor
    · intro same
      exact closed e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (same.symm ▸ hx)⟩) he
    · intro same
      exact closed e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (same.symm ▸ hx)⟩) he
  have normalU := bU.resolve_right (fun h => different (reach_eq_if_isolated G (isolated u h) path))
  have normalV := bV.resolve_right (fun h =>
    different (reach_eq_if_isolated G (isolated v h) (reach_rev G path)).symm)
  have lower : surfaceNormalFace T d false u.val := by
    rcases normalU with lower | upper
    · exact lower
    · have h := of_decide_eq_false lo
      change ¬ T ≤ (u.val (Fin.last 3)).val at h
      change (u.val (Fin.last 3)).val = T+d at upper
      omega
  have upper : surfaceNormalFace T d true v.val := by
    rcases normalV with lower | upper
    · have h := of_decide_eq_true hi
      change T ≤ (v.val (Fin.last 3)).val at h
      change (v.val (Fin.last 3)).val = T-d at lower
      omega
    · exact upper
  exact ⟨u,v,lower,upper,path⟩

set_option maxHeartbeats 1300000 in
/-- A split-boundary Ising estimate controls end-face disconnection.
Only the bonds touching lateral faces enter the finite-energy cost. -/
theorem surfaceWired_disconnection_mul_le_splitIsingRatio {T L d : ℕ} (hd : d ≤ T)
    (dpos : 0 < d) {β : ℝ} (hβ : 0 ≤ β) :
    (Real.exp (-2*β))^(surfaceLateralBonds T L d).card *
      graphEvent (surfaceWiredGraph T L d) (Sum.elim (fun _ => 1-Real.exp (-2*β)) (fun _ => 1))
        (fun ω => ¬ surfaceRectangleCrossing T L d ω.toLeft) ≤ surfaceSplitIsingRatio T L d β := by
  let S := surfaceLateralBonds T L d
  let C := (surfaceRectangleGraph T L d).collapseBoundary (surfaceFullBoundary T L d)
  let p := 1-Real.exp (-2*β)
  let D (ω : Finset (SurfaceBond T L d)) := ¬ surfaceRectangleCrossing T L d ω
  let B (ω : Finset (SurfaceBond T L d)) := ¬ surfaceSplitBoundaryCrossing T L d ω
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    unfold p
    have low := Real.exp_pos (-2*β)
    have high := Real.exp_le_one_iff.mpr (by linarith : -2*β ≤ 0)
    constructor <;> linarith
  have forced := graphEvent_mul_closedOn_le C hp S D
    (fun _ _ h no yes => no (surfaceRectangleCrossing.mono h yes))
  have inclusion : graphEvent C (fun _ => p) (fun ω => closedOn S ω ∧ D ω) ≤
      graphEvent C (fun _ => p) B :=
    graphEvent_mono_event C (fun _ => hp) (fun _ both cross =>
      both.2 (surfaceSplitBoundaryCrossing.normal_of_closedLateral hd dpos both.1 cross))
  have residue : 1-p = Real.exp (-2*β) := by simp [p]
  rw [residue] at forced
  rw [surfaceSplitIsingRatio_eq_wired_disconnection T L d hβ,
    surfaceWired_eq_fullBoundary T L d _ D,surfaceWired_eq_fullBoundary T L d _ B]
  exact forced.trans inclusion

/-- At most eight marked edges per lateral vertex. -/
theorem surfaceLateralBonds_card_le {T L d : ℕ} :
    (surfaceLateralBonds T L d).card ≤
      8 * Fintype.card {v : BoxVertex T // ∃ k, surfaceLateralStrip T L d 0 k v} := by
  let G := surfaceRectangleGraph T L d
  let S := {e : SurfaceBond T L d // e ∈ surfaceLateralBonds T L d}
  let R := {v : BoxVertex T // ∃ k, surfaceLateralStrip T L d 0 k v}
  let X := Axis × Bool × R
  let encode (e : S) : X := (e.val.val.val.1,
    if h : surfaceLateralBoundary T L d (G.src e.val) then
      (true,⟨(G.src e.val).val,h⟩)
    else (false,⟨(G.dst e.val).val,((Finset.mem_filter.mp e.property).2).resolve_left h⟩))
  have inj : Function.Injective encode := by
    intro a b eq
    have axis := congrArg (fun c : X => c.1) eq
    have side := congrArg (fun c : X => c.2.1) eq
    have pos := congrArg (fun c : X => c.2.2.val) eq
    apply Subtype.ext
    by_cases ha : surfaceLateralBoundary T L d (G.src a.val) <;>
      by_cases hb : surfaceLateralBoundary T L d (G.src b.val)
    · have h : (G.src a.val).val = (G.src b.val).val := by simpa [encode,ha,hb] using pos
      exact Subtype.ext (Subtype.ext (Prod.ext axis h))
    · simp [encode,ha,hb] at side
    · simp [encode,ha,hb] at side
    · apply surfaceBond_eq_of_axis_dst axis
      exact Subtype.ext (by simpa [encode,ha,hb] using pos)
  calc
    (surfaceLateralBonds T L d).card = Fintype.card S := (Fintype.card_coe _).symm
    _ ≤ Fintype.card X := Fintype.card_le_of_injective encode inj
    _ = 8*Fintype.card R := by simp [X]; omega

theorem surfaceLateralBonds_card_le_surfaceOrder {T L d : ℕ}
    (hL : L ≤ T) (hd : d ≤ T) {δ : ℝ} (Lpos : 1 ≤ L)
    (scale : 1 ≤ δ*(L : ℝ)) (aspect : (d : ℝ) ≤ δ*(L : ℝ)) :
    ((surfaceLateralBonds T L d).card : ℝ) ≤ 1296*δ*(L : ℝ)^3 := by
  have h : ((surfaceLateralBonds T L d).card : ℝ) ≤
      8 * (Fintype.card {v : BoxVertex T // ∃ k, surfaceLateralStrip T L d 0 k v} : ℝ) := by
    exact_mod_cast surfaceLateralBonds_card_le (T := T) (L := L) (d := d)
  have q := surfaceLateralRim_card_le_surfaceOrder hL hd Lpos scale aspect
  linarith only [h,q]

/-- At thin aspect ratio the cost is at most 2592 β δ L³ in the exponent. -/
theorem surfaceWired_disconnection_le_exp_of_splitIsingRatio {T L d : ℕ} (hL : L ≤ T)
    (hd : d ≤ T) (dpos : 0 < d) {δ β b : ℝ} (Lpos : 1 ≤ L)
    (scale : 1 ≤ δ*(L : ℝ)) (aspect : (d : ℝ) ≤ δ*(L : ℝ)) (hβ : 0 ≤ β)
    (ratio : surfaceSplitIsingRatio T L d β ≤ Real.exp (-(b*(L : ℝ)^3))) :
    graphEvent (surfaceWiredGraph T L d) (Sum.elim (fun _ => 1-Real.exp (-2*β)) (fun _ => 1))
      (fun ω => ¬ surfaceRectangleCrossing T L d ω.toLeft) ≤
    Real.exp (-(b*(L : ℝ)^3) + 2592*β*δ*(L : ℝ)^3) := by
  let s := (surfaceLateralBonds T L d).card
  let M := graphEvent (surfaceWiredGraph T L d) (Sum.elim (fun _ => 1-Real.exp (-2*β)) (fun _ => 1))
    (fun ω => ¬ surfaceRectangleCrossing T L d ω.toLeft)
  have est : (Real.exp (-2*β))^s*M ≤ Real.exp (-(b*(L : ℝ)^3)) :=
    (surfaceWired_disconnection_mul_le_splitIsingRatio hd dpos hβ).trans ratio
  have power : (Real.exp (-2*β))^s = Real.exp (-2*β*(s:ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [power,mul_comm] at est
  have count := surfaceLateralBonds_card_le_surfaceOrder hL hd Lpos scale aspect
  have cost := mul_le_mul_of_nonneg_left count (show 0 ≤ 2*β by positivity)
  change M ≤ _
  calc
    M ≤ Real.exp (-(b*(L : ℝ)^3)) / Real.exp (-2*β*(s:ℝ)) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr est
    _ = Real.exp (-(b*(L : ℝ)^3) - (-2*β*(s:ℝ))) := (Real.exp_sub _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [s]; linarith only [cost])

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKSurfaceIsingRatio

-- P1 SOURCE PaperA.FKSurfaceVerticalColumns block
/-
module

public import PaperA.FKSurfaceTensionLimit

/-! A finite-column lower bound for the incident-edge surface free energy. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.FK.LocalArmDensity PaperA.NativeCellGap

private theorem sum_column_differences {n : ℕ} (r : Fin (n+1) → ℝ) :
    (∑ j : Fin n, (r j.castSucc - r j.succ)) = r 0 - r (Fin.last n) := by
  induction n with
  | zero =>
    simp [show Fin.last 0 = (0 : Fin 1) by rfl]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have shift (j : Fin n) : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    simp_rw [shift]
    have shorter := ih (fun j => r j.castSucc)
    change (∑ j : Fin n, (r j.castSucc.castSucc - r j.succ.castSucc)) =
      r ((0 : Fin (n+1)).castSucc) - r (Fin.last n).castSucc at shorter
    rw [shorter, show (Fin.last n).succ = Fin.last (n+1) from Fin.ext rfl,
      show (0 : Fin (n+1)).castSucc = (0 : Fin (n+2)) from Fin.ext rfl]
    ring

/-- An aligned magnetization bounded below by `m` gives a `2*m²` lower
bound on the sum of absolute Ginibre determinants along one column. -/
theorem sum_column_ginibre_ge {n : ℕ} (a b : Fin (n+1) → ℝ) {m : ℝ} (hm : 0 < m)
    (lower : ∀ j, m ≤ a j) (bottom : b 0 / a 0 = 1)
    (top : b (Fin.last n) / a (Fin.last n) = -1) :
    2*m^2 ≤ ∑ j : Fin n, |a j.castSucc*b j.succ - b j.castSucc*a j.succ| := by
  let r (j : Fin (n+1)) := b j / a j
  have total : (∑ j : Fin n, (r j.castSucc-r j.succ)) = 2 := by
    rw [sum_column_differences]
    change b 0/a 0 - b (Fin.last n)/a (Fin.last n) = 2
    rw [bottom,top]
    norm_num
  have step (j : Fin n) :
      m^2 * (r j.castSucc - r j.succ) ≤ |a j.castSucc*b j.succ - b j.castSucc*a j.succ| := by
    have hu := hm.trans_le (lower j.castSucc)
    have hv := hm.trans_le (lower j.succ)
    have prod_le : m^2 ≤ a j.castSucc*a j.succ := by
      rw [pow_two]
      exact mul_le_mul (lower _) (lower _) hm.le hu.le
    have eq : a j.castSucc*a j.succ*(r j.castSucc-r j.succ) =
        b j.castSucc*a j.succ-a j.castSucc*b j.succ := by
      unfold r
      field_simp [hu.ne',hv.ne']
    calc
      _ ≤ m^2 * |r j.castSucc - r j.succ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ a j.castSucc*a j.succ * |r j.castSucc - r j.succ| :=
        mul_le_mul_of_nonneg_right prod_le (abs_nonneg _)
      _ = _ := by
        rw [← abs_of_nonneg (mul_nonneg hu.le hv.le), ← abs_mul, eq, abs_sub_comm]
  calc
    2*m^2 = ∑ j : Fin n, m^2*(r j.castSucc-r j.succ) := by
      rw [← Finset.mul_sum,total,mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun j _ => step j

private def surfaceColumnVertex {L d : ℕ} (hd : d ≤ L)
    (x : Fin 3 → Fin L) (j : Fin (2*d+1)) : SurfaceVertex L L d :=
  ⟨Fin.lastCases ⟨L-d+j.val, by have := j.isLt; omega⟩
      (fun i => ⟨(x i).val+1, by have := (x i).isLt; omega⟩), by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last,ite_true,CubeCoord,nearPort]
      have := j.isLt
      omega
    | cast i =>
      simp only [Fin.castSucc_ne_last,ite_false,Fin.lastCases_castSucc,CubeCoord,nearPort]
      have := (x i).isLt
      omega⟩

private theorem surfaceColumnVertex_height {L d : ℕ} (hd : d ≤ L)
    (x : Fin 3 → Fin L) (j : Fin (2*d+1)) :
    ((surfaceColumnVertex hd x j).val (Fin.last 3)).val = L-d+j.val := by
  simp only [surfaceColumnVertex,Fin.lastCases_last]

private theorem surfaceColumnVertex_lateral {L d : ℕ} (hd : d ≤ L)
    (x : Fin 3 → Fin L) (j : Fin (2*d+1)) (i : Fin 3) :
    ((surfaceColumnVertex hd x j).val i.castSucc).val = (x i).val+1 := by
  simp [surfaceColumnVertex]

private theorem surfaceColumnVertex_inner {L d : ℕ} (hd : d ≤ L)
    (x : Fin 3 → Fin L) (j : Fin (2*d+1)) (lo : 0 < j.val) (hi : j.val < 2*d) :
    surfaceInRectangle L (L-1) (d-1) (surfaceColumnVertex hd x j).val := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [ite_true, CubeCoord, surfaceColumnVertex_height, nearPort]
    omega
  | cast i =>
    simp only [Fin.castSucc_ne_last, ite_false, CubeCoord, surfaceColumnVertex_lateral, nearPort]
    have := (x i).isLt
    omega

private def surfaceColumnBoxBond {L d : ℕ} (hd : d ≤ L)
    (x : Fin 3 → Fin L) (j : Fin (2*d)) : BoxBond L :=
  ⟨(Fin.last 3,(surfaceColumnVertex hd x j.castSucc).val), by
    change ((surfaceColumnVertex hd x j.castSucc).val (Fin.last 3)).val < 2*L
    rw [surfaceColumnVertex_height]
    have := j.isLt
    simp only [Fin.val_castSucc]
    omega⟩

private theorem surfaceColumnBoxBond_dst {L d : ℕ} (hd : d ≤ L)
    (x : Fin 3 → Fin L) (j : Fin (2*d)) :
    (boxGraph L).dst (surfaceColumnBoxBond hd x j) = (surfaceColumnVertex hd x j.succ).val := by
  funext i
  apply Fin.ext
  rw [boxGraph_dst_val]
  change ((surfaceColumnVertex hd x j.castSucc).val i).val +
    (if i = Fin.last 3 then 1 else 0) = ((surfaceColumnVertex hd x j.succ).val i).val
  induction i using Fin.lastCases with
  | last => simp only [ite_true, surfaceColumnVertex_height, Fin.val_castSucc,Fin.val_succ]; omega
  | cast i => simp only [surfaceColumnVertex_lateral,Fin.castSucc_ne_last,ite_false,add_zero]

private def surfaceColumnBond {L d : ℕ} (hd : d ≤ L)
    (x : Fin 3 → Fin L) (j : Fin (2*d)) : SurfaceBond L L d :=
  ⟨surfaceColumnBoxBond hd x j,
    (surfaceColumnVertex hd x j.castSucc).property,
    surfaceColumnBoxBond_dst hd x j ▸ (surfaceColumnVertex hd x j.succ).property⟩

private theorem surfaceColumnBond_src {L d : ℕ} (hd : d ≤ L)
    (x : Fin 3 → Fin L) (j : Fin (2*d)) :
    (surfaceRectangleGraph L L d).src (surfaceColumnBond hd x j) =
      surfaceColumnVertex hd x j.castSucc := rfl

private theorem surfaceColumnBond_dst {L d : ℕ} (hd : d ≤ L)
    (x : Fin 3 → Fin L) (j : Fin (2*d)) :
    (surfaceRectangleGraph L L d).dst (surfaceColumnBond hd x j) =
      surfaceColumnVertex hd x j.succ :=
  Subtype.ext (surfaceColumnBoxBond_dst hd x j)

private theorem surfaceColumnBond_active {L d : ℕ} (hd : d ≤ L) (dpos : 0 < d)
    (x : Fin 3 → Fin L) (j : Fin (2*d)) :
    surfaceColumnBond hd x j ∉ surfaceBoundaryOnlyBonds L L d := by
  rw [surfaceBoundaryOnlyBonds_notMem_iff_incident le_rfl hd (dpos.trans_le hd) dpos,
    surfaceColumnBond_src, surfaceColumnBond_dst]
  have bound := j.isLt
  by_cases hj : 0 < j.val
  · exact Or.inl (surfaceColumnVertex_inner hd x j.castSucc hj bound)
  · exact Or.inr (surfaceColumnVertex_inner hd x j.succ (by simp) (by simp only [Fin.val_succ]; omega))

/-- The selected columns use lateral coordinates in `{1,…,L}³`. Their
labels stay disjoint even though the two end faces are collapsed. -/
private def surfaceColumnBonds {L d : ℕ} (hd : d ≤ L) :
    ((Fin 3 → Fin L) × Fin (2*d)) ↪ SurfaceBond L L d where
  toFun p := surfaceColumnBond hd p.1 p.2
  inj' := by
    intro p q eq
    have anchor := congrArg (fun e : SurfaceBond L L d => e.val.val.2) eq
    change (surfaceColumnVertex hd p.1 p.2.castSucc).val =
      (surfaceColumnVertex hd q.1 q.2.castSucc).val at anchor
    apply Prod.ext
    · funext i
      apply Fin.ext
      have coordinate := congrArg (fun v : BoxVertex L => (v i.castSucc).val) anchor
      simp only [surfaceColumnVertex_lateral] at coordinate
      omega
    · apply Fin.ext
      have coordinate := congrArg (fun v : BoxVertex L => (v (Fin.last 3)).val) anchor
      simp only [surfaceColumnVertex_height,Fin.val_castSucc] at coordinate
      omega

private theorem surfaceColumnVertex_split_bottom {L d : ℕ} (hd : d ≤ L) (hpos : 0 < d)
    (x : Fin 3 → Fin L) :
    splitBoundaryVertex (surfaceFullBoundary L L d) surfaceBoundarySide (surfaceColumnVertex hd x 0) =
      .inl false := by
  have boundary : surfaceFullBoundary L L d (surfaceColumnVertex hd x 0) := by
    left
    left
    simp only [surfaceNormalFace,surfaceColumnVertex_height,Bool.false_eq_true,ite_false,Fin.val_zero,add_zero]
  rw [splitBoundaryVertex_eq_side _ boundary]
  congr 1
  simp only [surfaceBoundarySide,surfaceColumnVertex_height,Fin.val_zero,add_zero,decide_eq_false_iff_not]
  omega

private theorem surfaceColumnVertex_split_top {L d : ℕ} (hd : d ≤ L) (x : Fin 3 → Fin L) :
    splitBoundaryVertex (surfaceFullBoundary L L d) surfaceBoundarySide
      (surfaceColumnVertex hd x (Fin.last (2*d))) = .inl true := by
  have boundary : surfaceFullBoundary L L d (surfaceColumnVertex hd x (Fin.last (2*d))) := by
    left
    right
    simp only [surfaceNormalFace,surfaceColumnVertex_height,Fin.val_last,ite_true]
    omega
  rw [splitBoundaryVertex_eq_side _ boundary]
  congr 1
  simp only [surfaceBoundarySide,surfaceColumnVertex_height,Fin.val_last,decide_eq_true_eq]
  omega

private theorem twoFaceSite_at_first {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (K : E → ℝ) {u v : V} (hne : u ≠ v) (b : Bit) :
    isingTwoFaceSiteExpectation G K u v b u = 1 := by
  have num : (∑ s : Bits V, if s u = 0 ∧ s v = b then
      spinSign (s u)*isingWeight G K s else 0) = isingTwoFacePartition G K u v 0 b := by
    unfold isingTwoFacePartition
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s u = 0 ∧ s v = b
    · rw [ite_eq_left h,ite_eq_left h,h.1,spinSign_zero,one_mul]
    · simp only [h,ite_false]
  unfold isingTwoFaceSiteExpectation
  rw [num,div_self (isingTwoFacePartition_pos G K hne 0 b).ne']

private theorem twoFaceSite_at_second {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (K : E → ℝ) {u v : V} (hne : u ≠ v) (b : Bit) :
    isingTwoFaceSiteExpectation G K u v b v = spinSign b := by
  have num : (∑ s : Bits V, if s u = 0 ∧ s v = b then
      spinSign (s v)*isingWeight G K s else 0) =
      spinSign b * isingTwoFacePartition G K u v 0 b := by
    unfold isingTwoFacePartition
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s u = 0 ∧ s v = b
    · rw [ite_eq_left h,ite_eq_left h,h.2]
    · simp only [h,ite_false,mul_zero]
  unfold isingTwoFaceSiteExpectation
  rw [num,mul_div_assoc,div_self (isingTwoFacePartition_pos G K hne 0 b).ne',mul_one]

/-- Site magnetization on the actual incident-edge rectangle, with the
lower height class fixed plus and the upper class fixed to bit `b`. -/
def incidentSurfaceMagnetization (T L d : ℕ) (β : ℝ) (b : Bit) (v : SurfaceVertex T L d) : ℝ :=
  isingTwoFaceSiteExpectation (surfaceSplitBoundaryGraph T L d)
    (removeIsingCouplings (fun _ => β) (surfaceBoundaryOnlyBonds T L d))
    (.inl false) (.inl true) b (splitBoundaryVertex (surfaceFullBoundary T L d) surfaceBoundarySide v)

set_option maxHeartbeats 850000 in
/-- Each selected column contributes at least `2*m²` to the derivative
sum. The `L³` distinct columns cancel the surface normalization. -/
theorem incidentSurfaceResponse_ge_of_magnetization {L d : ℕ} (hpos : 0 < d) (hd : d ≤ L)
    {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 < m)
    (lower : ∀ v, m ≤ incidentSurfaceMagnetization L L d β 0 v) :
    2*m^2 ≤ incidentSurfaceResponse L L d β := by
  let G := surfaceSplitBoundaryGraph L L d
  let S := surfaceBoundaryOnlyBonds L L d
  let K := removeIsingCouplings (fun _ => β) S
  let w := removeIsingCouplings (fun _ => 1) S
  let M (b : Bit) := isingTwoFaceSiteExpectation G K (.inl false) (.inl true) b
  let a (x : Fin 3 → Fin L) (j : Fin (2*d+1)) :=
    incidentSurfaceMagnetization L L d β 0 (surfaceColumnVertex hd x j)
  let b (x : Fin 3 → Fin L) (j : Fin (2*d+1)) :=
    incidentSurfaceMagnetization L L d β 1 (surfaceColumnVertex hd x j)
  have different : (Sum.inl false : SplitBoundaryVertex (surfaceFullBoundary L L d)) ≠ .inl true := by
    intro h
    cases h
  have bottom (x : Fin 3 → Fin L) (spin : Bit) :
      incidentSurfaceMagnetization L L d β spin (surfaceColumnVertex hd x 0) = 1 := by
    unfold incidentSurfaceMagnetization
    rw [surfaceColumnVertex_split_bottom hd hpos x]
    exact twoFaceSite_at_first G K different spin
  have top (x : Fin 3 → Fin L) (spin : Bit) :
      incidentSurfaceMagnetization L L d β spin (surfaceColumnVertex hd x (Fin.last (2*d))) =
        spinSign spin := by
    unfold incidentSurfaceMagnetization
    rw [surfaceColumnVertex_split_top hd x]
    exact twoFaceSite_at_second G K different spin
  have col (x : Fin 3 → Fin L) : 2*m^2 ≤
      ∑ j : Fin (2*d), |a x j.castSucc*b x j.succ - b x j.castSucc*a x j.succ| := by
    apply sum_column_ginibre_ge (a x) (b x) hm (fun j => lower (surfaceColumnVertex hd x j))
    · simp only [a,b,bottom,div_one]
    · simp only [a,b,top,spinSign_zero,spinSign_one,div_one]
  let selected := Finset.univ.map (surfaceColumnBonds hd)
  have sum_eq :
      (∑ e ∈ selected, w e * |M 0 (G.src e)*M 1 (G.dst e) - M 1 (G.src e)*M 0 (G.dst e)|) =
        ∑ x : Fin 3 → Fin L, ∑ j : Fin (2*d),
          |a x j.castSucc*b x j.succ - b x j.castSucc*a x j.succ| := by
    simp only [selected,Finset.sum_map,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro j _
    let e := surfaceColumnBond hd x j
    change w e * |M 0 (G.src e)*M 1 (G.dst e) - M 1 (G.src e)*M 0 (G.dst e)| = _
    have weight : w e = 1 := by
      exact ite_eq_right (surfaceColumnBond_active hd hpos x j)
    rw [weight,one_mul]
    change |incidentSurfaceMagnetization L L d β 0 ((surfaceRectangleGraph L L d).src e) *
        incidentSurfaceMagnetization L L d β 1 ((surfaceRectangleGraph L L d).dst e) -
      incidentSurfaceMagnetization L L d β 1 ((surfaceRectangleGraph L L d).src e) *
        incidentSurfaceMagnetization L L d β 0 ((surfaceRectangleGraph L L d).dst e)| = _
    rw [surfaceColumnBond_src hd x j,surfaceColumnBond_dst hd x j]
  have area : (0 : ℝ) < (L : ℝ)^3 := by
    exact pow_pos (by exact_mod_cast hpos.trans_le hd) _
  have bound : (L : ℝ)^3*(2*m^2) ≤ ∑ e ∈ selected,
      w e * |M 0 (G.src e)*M 1 (G.dst e) - M 1 (G.src e)*M 0 (G.dst e)| := by
    rw [sum_eq]
    calc
      _ = ∑ _ : Fin 3 → Fin L, (2*m^2) := by
        simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => col x
  have ginibre := incidentSurfaceResponse_ge_selectedBonds L L d hβ selected
  exact ((le_div_iff₀ area).2 (by simpa only [mul_comm (2*m^2)] using bound)).trans ginibre

private theorem incidentSurfaceLogRate_nonneg (T L d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ incidentSurfaceLogRate T L d β := by
  let G := surfaceSplitBoundaryGraph T L d
  let K := removeIsingCouplings (fun _ => β) (surfaceBoundaryOnlyBonds T L d)
  let H := G.addWires (fun _ : Unit => (.inl false,.inl true))
  let p : SurfaceBond T L d ⊕ Unit → ℝ :=
    Sum.elim (fun e => 1 - Real.exp (-2*K e)) (fun _ => 1)
  have nonneg (e) : 0 ≤ K e := by
    unfold K removeIsingCouplings
    split
    · exact le_rfl
    · exact hβ
  have hp : admissible p := by
    rintro (e | b)
    · change 0 ≤ 1 - Real.exp (-2*K e) ∧ 1 - Real.exp (-2*K e) ≤ 1
      refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [nonneg e])),?_⟩
      linarith [Real.exp_pos (-2*K e)]
    · exact ⟨zero_le_one,le_rfl⟩
  have ratio : surfaceIncidentIsingRatio T L d β =
      graphEvent H p (fun ω => ¬ Reach G ω.toLeft (.inl false) (.inl true)) :=
    isingTwoFacePartition_ratio_eq_wired_disconnection G K nonneg (.inl false) (.inl true)
  have one : surfaceIncidentIsingRatio T L d β ≤ 1 := by
    rw [ratio, ← show graphEvent H p (fun _ => True) = 1 from by
      simp only [graphEvent,ite_true,graphLaw_sum H hp]]
    exact graphEvent_mono_event H hp (fun _ _ => trivial)
  exact div_nonneg (neg_nonneg.mpr
    (Real.log_nonpos (surfaceIncidentIsingRatio_pos T L d β).le one)) (by positivity)

set_option maxHeartbeats 850000 in
/-- Uniform positive aligned magnetization throughout an interval produces
a finite surface-order bound in every centered rectangle. -/
theorem surfaceIncidentIsingRatio_le_exp_of_magnetization {L d : ℕ} (hpos : 0 < d) (hd : d ≤ L)
    {β₀ β m : ℝ} (hβ₀ : 0 ≤ β₀) (hspan : β₀ ≤ β) (hm : 0 < m)
    (lower : ∀ t ∈ Set.Icc β₀ β, ∀ v, m ≤ incidentSurfaceMagnetization L L d t 0 v) :
    surfaceIncidentIsingRatio L L d β ≤ Real.exp (-(2*m^2*(β-β₀)*(L : ℝ)^3)) := by
  let f := incidentSurfaceLogRate L L d
  have df (t : ℝ) : HasDerivAt f (incidentSurfaceResponse L L d t) t :=
    hasDerivAt_incidentSurfaceLogRate L L d t
  have deriv_lower (t : ℝ) (ht : t ∈ interior (Set.Icc β₀ β)) : 2*m^2 ≤ deriv f t := by
    rw [(df t).deriv]
    have interval := interior_subset ht
    exact incidentSurfaceResponse_ge_of_magnetization hpos hd (hβ₀.trans interval.1) hm (lower t interval)
  have diff := (convex_Icc β₀ β).mul_sub_le_image_sub_of_le_deriv
    (fun t _ => (df t).continuousAt.continuousWithinAt)
    (fun t _ => (df t).differentiableAt.differentiableWithinAt) deriv_lower
    β₀ (Set.left_mem_Icc.mpr hspan) β (Set.right_mem_Icc.mpr hspan) hspan
  have rate : 2*m^2*(β-β₀) ≤ f β := by
    have nonneg := incidentSurfaceLogRate_nonneg L L d hβ₀
    change 0 ≤ f β₀ at nonneg
    linarith only [diff, nonneg]
  have area : (0 : ℝ) < (L : ℝ)^3 := pow_pos (by exact_mod_cast hpos.trans_le hd) _
  change 2*m^2*(β-β₀) ≤ -Real.log (surfaceIncidentIsingRatio L L d β)/(L : ℝ)^3 at rate
  have log_bound := (le_div_iff₀ area).mp rate
  apply (Real.log_le_iff_le_exp (surfaceIncidentIsingRatio_pos L L d β)).mp
  linarith only [log_bound]

/-- A common magnetization lower bound on the same inverse-temperature
interval, across all centered rectangles of positive depth. -/
def UniformIncidentMagnetization (β₀ β m : ℝ) : Prop :=
  ∀ L d : ℕ, 0 < d → d ≤ L → ∀ t ∈ Set.Icc β₀ β,
    ∀ v, m ≤ incidentSurfaceMagnetization L L d t 0 v

/-- The finite estimate supplies a coefficient independent of the positive
aspect ratio and works for all large enough widths at that ratio. -/
theorem incident_surface_exponent_of_uniform_magnetization {β₀ β m : ℝ}
    (hβ₀ : 0 ≤ β₀) (hspan : β₀ ≤ β) (hm : 0 < m)
    (lower : UniformIncidentMagnetization β₀ β m) :
    ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ L₀ : ℕ, ∃ L ≥ L₀,
      surfaceIncidentIsingRatio L L ⌊δ*(L : ℝ)⌋₊ β ≤
        Real.exp (-(2*m^2*(β-β₀)*(L : ℝ)^3)) := by
  intro δ hδ L₀
  let L := max L₀ ⌈1/δ⌉₊
  have enough : (1:ℝ)/δ ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right L₀ _))
  have pos : 0 < ⌊δ*(L : ℝ)⌋₊ := by
    apply (Nat.one_le_floor_iff _).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hδ.1).mp enough
  have le : ⌊δ*(L : ℝ)⌋₊ ≤ L := by
    have fit : δ*(L : ℝ) ≤ (L : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ.2 (Nat.cast_nonneg L)
    simpa only [Nat.floor_natCast] using Nat.floor_mono fit
  exact ⟨L,le_max_left L₀ _,surfaceIncidentIsingRatio_le_exp_of_magnetization pos le
    hβ₀ hspan hm (lower L _ pos le)⟩

end
end PaperA.Ising.FreeLatticeBox

namespace PaperA.FK.SlabEnlargement

open PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity Set

/-- A uniform positive aligned magnetization on a finite temperature
interval supplies the surface branch of the slab-network proof. -/
theorem exists_admissibleTriple_of_uniform_incident_magnetization {β₀ β q m : ℝ}
    (hβ₀ : 0 ≤ β₀) (hspan : β₀ < β) (below : isingBondIntens β < q) (hq : q < 1)
    (hm : 0 < m) (lower : UniformIncidentMagnetization β₀ β m)
    (aFree : AnalyticOnNhd ℝ (halfBoxContactSpinLimit false β) (Ioi 0))
    (aWired : AnalyticOnNhd ℝ (halfBoxContactSpinLimit true β) (Ioi 0))
    (high : ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ := by
  have coefficient : 0 < 2*m^2*(β-β₀) := by
    exact mul_pos (by positivity) (sub_pos.mpr hspan)
  exact exists_admissibleTriple_of_incidentIsing_and_analytic_halfSpace
    (hβ₀.trans_lt hspan) below hq coefficient
    (incident_surface_exponent_of_uniform_magnetization hβ₀ hspan.le hm lower) aFree aWired high

end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSurfaceVerticalColumns

-- P1 SOURCE PaperA.GibbsRegionalEulerApproximation block
/-
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

/-! A differentiable approximation at one step converges to the
noncommutative exponential under repeated positive-time subdivision. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped Topology
open Filter Asymptotics NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem norm_pow_le_of_bound (hOne : ‖(1 : A)‖ ≤ 1) {C : ℝ} (hC : 1 ≤ C)
    (a : A) (ha : ‖a‖ ≤ C) (k : ℕ) : ‖a^k‖ ≤ C^k := by
  cases k with
  | zero => simpa only [pow_zero] using hOne
  | succ k =>
    exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) ha _)

theorem norm_pow_difference_le (hOne : ‖(1 : A)‖ ≤ 1) {C : ℝ} (hC : 1 ≤ C)
    (a b : A) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) (k : ℕ) :
    ‖a^k-b^k‖ ≤ (k : ℝ) * C^k * ‖a-b‖ := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  induction k with
  | zero => simp
  | succ k ih =>
    have split : a^(k+1)-b^(k+1) = (a^k-b^k)*a + b^k*(a-b) := by
      simp only [pow_succ,sub_mul,mul_sub]
      abel
    rw [split]
    calc
      _ ≤ ‖a^k-b^k‖ * ‖a‖ + ‖b^k‖ * ‖a-b‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ((k : ℝ) * C^k * ‖a-b‖) * C + C^k * ‖a-b‖ := by
        exact add_le_add
          (mul_le_mul ih ha (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (norm_pow_le_of_bound hOne hC b hb k) (norm_nonneg _))
      _ ≤ ((k : ℝ) * C^k * ‖a-b‖) * C + (C^k * ‖a-b‖) * C := by
        apply add_le_add_right
        exact le_mul_of_one_le_right (by positivity) hC
      _ = _ := by push_cast; simp only [pow_succ]; ring

private theorem norm_step_bound (hOne : ‖(1 : A)‖ ≤ 1)
    (f : ℝ → A) (M : A) (h0 : f 0 = 1) (hf : HasDerivAt f M 0) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ‖f h‖ ≤ 1 + (‖M‖+1) * ‖h‖ := by
  have rem : (fun h => f h - 1 - h • M) =o[𝓝 (0 : ℝ)] (fun h => h) := by
    simpa only [zero_add,h0] using hasDerivAt_iff_isLittleO_nhds_zero.mp hf
  filter_upwards [rem.bound one_pos] with h hh
  have join : f h = (f h-1-h • M) + (h • M) + 1 := by abel
  calc
    ‖f h‖ ≤ (‖f h-1-h • M‖ + ‖h • M‖) + ‖(1 : A)‖ := by
      conv_lhs => rw [join]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (1 * ‖h‖ + ‖h‖ * ‖M‖) + 1 := by
      rw [norm_smul]
      exact add_le_add (add_le_add_left hh _) hOne
    _ = _ := by ring

/-- If a one-step family has derivative (M) at zero and starts at the
identity, its repeated steps at time (t/(n+1)) converge to (e^{tM}). -/
theorem tendsto_pow_timeStep (hOne : ‖(1 : A)‖ ≤ 1)
    (f : ℝ → A) (M : A) (h0 : f 0 = 1) (hf : HasDerivAt f M 0)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => f (t / ((n+1 : ℕ) : ℝ)) ^ (n+1)) atTop (𝓝 (exp (t • M))) := by
  let g (h : ℝ) := exp (h • M)
  let step (n : ℕ) := t / ((n+1 : ℕ) : ℝ)
  let C := ‖M‖+1
  let cap := Real.exp (C*t)
  have hC : 0 ≤ C := by positivity
  have hCap : 0 < cap := Real.exp_pos _
  have g0 : g 0 = 1 := by simp [g]
  have hg : HasDerivAt g M 0 := by
    simpa only [g,zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const M (0 : ℝ)
  have error : (fun h => f h-g h) =o[𝓝 (0 : ℝ)] (fun h => h) := by
    have hfg : HasDerivAt (fun h => f h - g h) (M - M) 0 := HasDerivAt.sub hf hg
    simpa only [zero_add,h0,g0,sub_self,sub_zero,smul_zero] using
      hasDerivAt_iff_isLittleO_nhds_zero.mp hfg
  have stepLimit : Tendsto step atTop (𝓝 0) := by
    unfold step
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have exp_step (n : ℕ) : (g (step n))^(n+1) = exp (t • M) := by
    unfold g
    letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    rw [← exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ (n+1),smul_smul]
    have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
    rw [show ((n+1 : ℕ) : ℝ) * step n = t by unfold step; field_simp]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (2 * cap * (t + 1))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [stepLimit.eventually (norm_step_bound hOne f M h0 hf),
    stepLimit.eventually (norm_step_bound hOne g M g0 hg), stepLimit.eventually (error.bound hη)]
    with n hn hm herr
  let N := ((n+1 : ℕ) : ℝ)
  let h := step n
  let R := 1+C*h
  have hN : 0 < N := by unfold N; positivity
  have hh : 0 ≤ h := div_nonneg ht hN.le
  have times : N * h = t := by unfold N h step; field_simp
  have hR : 1 ≤ R := by unfold R; linarith [mul_nonneg hC hh]
  have hn0 : ‖step n‖ = step n := Real.norm_of_nonneg hh
  have norm_f : ‖f h‖ ≤ R := by simpa only [hn0] using hn
  have norm_g : ‖g h‖ ≤ R := by simpa only [hn0] using hm
  have d : ‖f h-g h‖ ≤ η*h := by simpa only [hn0] using herr
  have powBound : R^(n+1) ≤ cap := by
    have hExp : R ≤ Real.exp (C*h) := by simpa only [R,add_comm] using Real.add_one_le_exp (C*h)
    calc
      _ ≤ Real.exp (C*h)^(n+1) := pow_le_pow_left₀ (le_trans zero_le_one hR) hExp _
      _ = _ := by
        rw [← Real.exp_nat_mul]
        change Real.exp (N * (C*h)) = Real.exp (C*t)
        rw [show N * (C*h) = C*(N*h) by ring,times]
  change dist (f h ^ (n+1)) (exp (t • M)) < ε
  rw [← exp_step n,dist_eq_norm]
  calc
    _ ≤ N * R^(n+1) * ‖f h-g h‖ :=
      norm_pow_difference_le hOne hR _ _ norm_f norm_g _
    _ ≤ N * cap * (η*h) :=
      mul_le_mul (mul_le_mul_of_nonneg_left powBound hN.le) d (norm_nonneg _) (by positivity)
    _ = cap * η * t := by rw [show N*cap*(η*h) = cap*η*(N*h) by ring,times]
    _ ≤ ε/2 := by
      have hh' : cap * η * (t+1) = ε/2 := by unfold η; field_simp
      rw [← hh']
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ < ε := by linarith

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalEulerApproximation

-- P1 SOURCE PaperA.GibbsRegionalFlow block
/-
module

public import PaperA.DiamondNorm
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Matrix.Normed

/-! A trace-norm Duhamel estimate using the real trace-pairing dual
characterization. The reference dimension remains arbitrary. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.TraceNorm PaperA.DiamondNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

private def tracePairingLinear (V : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := tracePairing V
      map_add' := by
        intro X Y
        simp only [tracePairing, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := by
        intro c X
        change (Matrix.trace (Vᴴ * ((c : ℂ) • X))).re =
          c * (Matrix.trace (Vᴴ * X)).re
        simp [Matrix.trace_smul, Complex.mul_re] }

theorem traceNorm_sub_le_of_hasDerivAt (f df : ℝ → Matrix n n ℂ)
    (hderiv : ∀ s, HasDerivAt f (df s) s) (t M : ℝ) (ht : 0 ≤ t)
    (hM : ∀ s ∈ Set.Icc 0 t, traceNorm (df s) ≤ M) :
    traceNorm (f t - f 0) ≤ t * M := by
  rcases ht.eq_or_lt with ht0 | ht
  · simp [← ht0]
  obtain ⟨V, hV, hpair⟩ := exists_contraction_tracePairing (f t - f 0)
  let T := tracePairingLinear V
  let g (s : ℝ) := T (f s)
  have hg (s : ℝ) : HasDerivAt g (T (df s)) s :=
    T.hasFDerivAt.comp_hasDerivAt s (hderiv s)
  obtain ⟨s, hs, hmean⟩ := exists_deriv_eq_slope g ht
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
  have hgs : tracePairing V (df s) = (g t - g 0) / t := by
    rw [(hg s).deriv, sub_zero] at hmean
    exact hmean
  have hdiff : g t - g 0 = traceNorm (f t - f 0) := by
    rw [← hpair]
    exact (T.map_sub (f t) (f 0)).symm
  have hle := (tracePairing_le_traceNorm V (df s) hV).trans (hM s ⟨hs.1.le, hs.2.le⟩)
  rw [hgs, hdiff, div_le_iff₀ ht] at hle
  simpa only [mul_comm] using hle

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

/-- The physical output estimate follows from the trace-norm derivative
bound at time zero and contraction of the amplified full semigroup. -/
theorem diamondNorm_evolution_drift
    (E : Matrix I I ℂ →ₗ[ℂ] Matrix P P ℂ)
    (M : Matrix P P ℂ →ₗ[ℂ] Matrix P P ℂ)
    (T : ℝ → Matrix P P ℂ →ₗ[ℂ] Matrix P P ℂ)
    (h0 : T 0 = LinearMap.id)
    (hderiv : ∀ d Y s,
      HasDerivAt (fun v => amplify (Fin d) (T v) Y)
        (amplify (Fin d) (T s) (amplify (Fin d) M Y)) s)
    (hT : ∀ d s, 0 ≤ s → ∀ Y,
      traceNorm (amplify (Fin d) (T s) Y) ≤ traceNorm Y)
    (hE : ∀ d Y, traceNorm (amplify (Fin d) E Y) ≤ traceNorm Y)
    (B t : ℝ) (ht : 0 ≤ t)
    (hB : ∀ d Y, traceNorm Y ≤ 1 → traceNorm (amplify (Fin d) (M.comp E) Y) ≤ B) :
    diamondNorm ((T t).comp E - E) ≤ min 2 (t * B) := by
  apply diamondNorm_le
  intro d Y hY
  let Z := amplify (Fin d) E Y
  let f (s : ℝ) := amplify (Fin d) (T s) Z
  have hf0 : f 0 = Z := by
    unfold f
    rw [h0]
    ext i j
    rfl
  have hdiff : amplify (Fin d) ((T t).comp E - E) Y = f t - Z := by
    rw [amplify_sub, amplify_comp]
    rfl
  rw [hdiff]
  apply le_min
  · have hz := (hE d Y).trans hY
    rw [sub_eq_add_neg, ← neg_one_smul ℂ Z]
    refine (traceNorm_add_le _ _).trans ?_
    rw [traceNorm_smul, norm_neg, norm_one, one_mul]
    linarith [(hT d t ht Z).trans hz]
  · rw [← hf0]
    apply traceNorm_sub_le_of_hasDerivAt f (fun s => amplify (Fin d) (T s) (amplify (Fin d) M Z))
      (fun s => hderiv d Z s) t B ht
    intro s hs
    apply (hT d s hs.1 _).trans
    simpa only [Z, amplify_comp, LinearMap.comp_apply] using hB d Y hY

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalFlow

-- P1 SOURCE PaperA.GibbsRegionalLifetimeEnvelope block
/-
module

public import PaperA.GibbsRegionalLifetime

/-! A finite exponential upper envelope for one admitted bath is
sufficient for the worst-class order of growth. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open Filter
open scoped ENNReal Topology

theorem log_lifetime_linear_of_envelopes (time : ℕ → ℝ≥0∞)
    {a b c d J : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) (hJ : 0 < J)
    (low : ∀ᶠ L : ℕ in atTop,
      ENNReal.ofReal (a*Real.exp (c*(L : ℝ))/(L : ℝ)^8) ≤ time L)
    (high : ∀ᶠ L : ℕ in atTop,
      time L ≤ ENNReal.ofReal (b*Real.exp (d*(L : ℝ))*(L : ℝ)^2)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ L : ℕ in atTop,
      0 < time L ∧ time L < ⊤ ∧
        c₁*(L : ℝ) ≤ Real.log (J*(time L).toReal) ∧
        Real.log (J*(time L).toReal) ≤ c₂*(L : ℝ) := by
  let lo (L : ℕ) := a*Real.exp (c*(L : ℝ))/(L : ℝ)^8
  let hi (L : ℕ) := b*Real.exp (d*(L : ℝ))*(L : ℝ)^2
  have Ja : 0 < J*a := mul_pos hJ ha
  have Jb : 0 < J*b := mul_pos hJ hb
  have tend : Tendsto (fun L : ℕ => Real.log ((J*a)*Real.exp (c*(L : ℝ))/(L : ℝ)^8)/(L : ℝ))
      atTop (𝓝 c) := log_poly_exp_rate (J*a) c Ja 8
  have eventual : ∀ᶠ L : ℕ in atTop,
      c/2 < Real.log ((J*a)*Real.exp (c*(L : ℝ))/(L : ℝ)^8)/(L : ℝ) :=
    (tendsto_order.mp tend).1 (c/2) (by linarith)
  refine ⟨c/2,by positivity,|Real.log (J*b)|+d+2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),low,high,eventual] with L hL hLo hHi hlog
  have one : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have pos : 0 < (L : ℝ) := zero_lt_one.trans_le one
  have lo_pos : 0 < lo L := by dsimp [lo]; positivity
  have hi_pos : 0 < hi L := by dsimp [hi]; positivity
  have hFin : time L < ⊤ := hHi.trans_lt ENNReal.ofReal_lt_top
  have hLower := ENNReal.toReal_mono hFin.ne hLo
  have hUpper := ENNReal.toReal_mono ENNReal.ofReal_ne_top hHi
  change (ENNReal.ofReal (lo L)).toReal ≤ _ at hLower
  change _ ≤ (ENNReal.ofReal (hi L)).toReal at hUpper
  rw [ENNReal.toReal_ofReal lo_pos.le] at hLower
  rw [ENNReal.toReal_ofReal hi_pos.le] at hUpper
  have floor := Real.log_le_log (mul_pos hJ lo_pos) (mul_le_mul_of_nonneg_left hLower hJ.le)
  have ceiling := Real.log_le_log (mul_pos hJ (lo_pos.trans_le hLower))
    (mul_le_mul_of_nonneg_left hUpper hJ.le)
  have eqLo : J*lo L = (J*a)*Real.exp (c*(L : ℝ))/(L : ℝ)^8 := by dsimp [lo]; ring
  have eqHi : J*hi L = (J*b)*Real.exp (d*(L : ℝ))*(L : ℝ)^2 := by dsimp [hi]; ring
  refine ⟨(ENNReal.ofReal_pos.mpr lo_pos).trans_le hLo,hFin,?_,?_⟩
  · rw [eqLo] at floor
    exact ((lt_div_iff₀ pos).mp hlog).le.trans floor
  · apply ceiling.trans
    rw [eqHi,Real.log_mul (mul_pos Jb (Real.exp_pos _)).ne' (pow_pos pos 2).ne',
      Real.log_mul Jb.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_pow]
    have abs : Real.log (J*b) ≤ |Real.log (J*b)| * (L : ℝ) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) one)
    norm_num
    linarith only [abs, Real.log_le_sub_one_of_pos pos]

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalLifetimeEnvelope

-- P1 SOURCE PaperA.GibbsRegionalLindbladFlow block
/-
module

public import PaperA.GibbsRegionalExponentialFlow
public import PaperA.GibbsRegionalEulerApproximation
public import PaperA.GibbsRegionalNativeAmplified
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Instances.Matrix

/-! The finite physical Lindblad generator has a channel-valued
exponential. Each positive step is an explicit Kraus sum, and a
positive-time limit of such steps proves complete positivity. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix Matrix.Norms.Operator Topology
open Filter Matrix NormedSpace PaperA.DiamondNorm PaperA.QuantumChannels PaperA.PauliBlockChannel
open PaperA.NativeDavies

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

theorem linearExponential_isChannel_of_positive_steps
    (M : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (trace_zero : ∀ Y, Matrix.trace (M Y) = 0)
    (step : ℝ → MatrixEnd n) (step_zero : step 0 = 1)
    (step_derivative : HasDerivAt step (matrixEndOfLinear M) 0)
    (step_positive : ∀ h ≥ 0, ∀ d (Y : Matrix (n × Fin d) (n × Fin d) ℂ),
      Y.PosSemidef → (amplify (Fin d) (step h).toLinearMap Y).PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) : IsChannel (linearExponential M t) := by
  constructor
  · intro Y
    let tr : Matrix n n ℂ →L[ℝ] ℂ :=
      (Matrix.traceLinearMap (n := n) (α := ℂ) (R := ℂ)).toContinuousLinearMap.restrictScalars ℝ
    have dtr (s : ℝ) : HasDerivAt (fun u => Matrix.trace (linearExponential M u Y)) 0 s := by
      have h := tr.hasFDerivAt.comp_hasDerivAt s (linearExponential_hasDerivAt_left M Y s)
      change HasDerivAt (fun u => Matrix.trace (linearExponential M u Y))
        (Matrix.trace (M (linearExponential M s Y))) s at h
      rw [trace_zero] at h
      exact h
    simpa only [linearExponential_zero,LinearMap.id_apply] using
      is_const_of_deriv_eq_zero (fun s => (dtr s).differentiableAt) (fun s => (dtr s).deriv) t 0
  · intro d Y hY
    let A : MatrixEnd n →ₐ[ℂ] MatrixEnd (n × Fin d) := amplifyMatrixEnd (Fin d)
    let eval : MatrixEnd n → Matrix (n × Fin d) (n × Fin d) ℂ := fun T => A T Y
    have continuousA : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
    have continuousEval : Continuous eval := continuousA.clm_apply continuous_const
    have hlim := tendsto_pow_timeStep (A := MatrixEnd n)
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := n → n → ℂ)) step
      (matrixEndOfLinear M) step_zero step_derivative ht
    have evaluated := continuousEval.continuousAt.tendsto.comp hlim
    have hclosed : IsClosed {X : Matrix (n × Fin d) (n × Fin d) ℂ | X.PosSemidef} :=
      isClosed_setOfPred_posSemidef
    have goal_eq : eval (exp (t • matrixEndOfLinear M)) =
        amplify (Fin d) (linearExponential M t) Y := rfl
    rw [← goal_eq]
    apply hclosed.mem_of_tendsto evaluated
    filter_upwards with k
    change Matrix.PosSemidef (A ((step (t / ((k+1 : ℕ) : ℝ))) ^ (k+1)) Y)
    rw [map_pow]
    have pow_positive (h : ℝ) (hh : 0 ≤ h) (m : ℕ) : Matrix.PosSemidef (((A (step h))^m) Y) := by
      induction m with
      | zero =>
        rw [pow_zero]
        exact hY
      | succ m hm =>
        rw [pow_succ']
        exact step_positive h hh d _ hm
    exact pow_positive _ (div_nonneg ht (by positivity)) _

private def lindbladDrift (H₀ : Matrix n n ℂ) (H S : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • (H₀ + ∑ a, H a) - (1 / 2 : ℂ) • ∑ a, (S a)ᴴ * S a

private theorem lindbladDrift_adjoint (H₀ : Matrix n n ℂ) (H S : ι → Matrix n n ℂ)
    (hH₀ : H₀ᴴ = H₀) (hH : ∀ a, (H a)ᴴ = H a) :
    (lindbladDrift H₀ H S)ᴴ =
      Complex.I • (H₀ + ∑ a, H a) - (1 / 2 : ℂ) • ∑ a, (S a)ᴴ * S a := by
  unfold lindbladDrift
  simp [Matrix.conjTranspose_sub,Matrix.conjTranspose_sum,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,hH₀,hH,Complex.star_def]

private theorem regionalGeneratorLinear_drift (H₀ : Matrix n n ℂ) (H S : ι → Matrix n n ℂ)
    (hH₀ : H₀ᴴ = H₀) (hH : ∀ a, (H a)ᴴ = H a) (Y : Matrix n n ℂ) :
    regionalGeneratorLinear H₀ H S Y = lindbladDrift H₀ H S * Y + Y * (lindbladDrift H₀ H S)ᴴ +
      ∑ a, sandwich (S a) Y := by
  rw [regionalGeneratorLinear_apply,generatorAction,lindbladDrift_adjoint H₀ H S hH₀ hH]
  simp only [lindbladDrift,commutator,daviesDissipator,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.sum_mul,Matrix.mul_sum,
    smul_add,smul_sub,Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    neg_smul,Matrix.neg_mul,Matrix.mul_neg,Finset.sum_neg_distrib]
  change _ = _ + ∑ a, S a * Y * (S a)ᴴ
  abel

theorem regionalGeneratorLinear_trace_zero (H₀ : Matrix n n ℂ) (H S : ι → Matrix n n ℂ)
    (Y : Matrix n n ℂ) : Matrix.trace (regionalGeneratorLinear H₀ H S Y) = 0 := by
  rw [regionalGeneratorLinear_apply,generatorAction,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sum]
  have commute (K : Matrix n n ℂ) : Matrix.trace (commutator K Y) = 0 := by
    simp [commutator,Matrix.trace_sub,Matrix.trace_mul_comm K Y]
  rw [commute,smul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro a _
  rw [Matrix.trace_add,Matrix.trace_smul,commute,smul_zero,zero_add]
  let K := S a
  change Matrix.trace (daviesDissipator K Y) = 0
  unfold daviesDissipator
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_add,
    Matrix.trace_mul_comm (K * Y) Kᴴ,← Matrix.mul_assoc,
    ← Matrix.trace_mul_comm (Kᴴ * K) Y]
  ring

/-- The locally supported native generator uses the same finite
Hamiltonian-plus-jump expression as the standard Lindblad channel. -/
theorem regionalGeneratorLinear_exponential_isChannel
    (H₀ : Matrix n n ℂ) (H S : ι → Matrix n n ℂ)
    (hH₀ : H₀ᴴ = H₀) (hH : ∀ a, (H a)ᴴ = H a) {t : ℝ} (ht : 0 ≤ t) :
    IsChannel (linearExponential (regionalGeneratorLinear H₀ H S) t) := by
  let M := regionalGeneratorLinear H₀ H S
  let A := lindbladDrift H₀ H S
  let T (h : ℝ) : MatrixEnd n :=
    1 + h • (matrixEndOfLinear M) + h^2 • (matrixEndOfLinear (sandwich A))
  have zeroAct (B : MatrixEnd n) : (0 : ℝ) • B = (0 : MatrixEnd n) := zero_smul ℝ B
  have zeroT : T 0 = 1 := by
    unfold T
    simp only [zero_pow (by decide : 2 ≠ 0), zeroAct, add_zero]
  refine linearExponential_isChannel_of_positive_steps M
    (regionalGeneratorLinear_trace_zero H₀ H S) T zeroT ?_ ?_ ht
  · have hM := (hasDerivAt_id (0 : ℝ)).smul_const (matrixEndOfLinear M)
    have hquad : HasDerivAt (fun h : ℝ => h^2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hA := hquad.smul_const (matrixEndOfLinear (sandwich A))
    have hT : HasDerivAt T
        ((1 : ℝ) • matrixEndOfLinear M + (0 : ℝ) • matrixEndOfLinear (sandwich A)) 0 :=
      (hM.const_add (1 : MatrixEnd n)).add hA
    have hderiv_eq :
        (1 : ℝ) • matrixEndOfLinear M + (0 : ℝ) • matrixEndOfLinear (sandwich A) =
          matrixEndOfLinear M := by
      simp only [one_smul,zeroAct,add_zero]
    exact hderiv_eq ▸ hT
  · intro h hh d Y hY
    have step_form :
        (T h).toLinearMap = sandwich (1 + (h : ℂ) • A) + (h : ℂ) • ∑ a, sandwich (S a) := by
      apply LinearMap.ext
      intro X₀
      let X : Matrix n n ℂ := X₀
      have hd : M X = A * X + X * Aᴴ + ∑ a, sandwich (S a) X :=
        regionalGeneratorLinear_drift H₀ H S hH₀ hH X
      have expansion : X + (h : ℂ) • M X + ((h^2 : ℝ) : ℂ) • (A * X * Aᴴ) =
          (1 + (h : ℂ) • A) * X * (1 + (h : ℂ) • A)ᴴ +
            (h : ℂ) • ∑ a, sandwich (S a) X := by
        rw [hd]
        simp only [Complex.ofReal_pow,Complex.ofReal_mul,Matrix.conjTranspose_add,Matrix.conjTranspose_one,
          Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.add_mul,Matrix.mul_add,
          Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_add,smul_smul,pow_two]
        abel
      have rhs : (show Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ from
          sandwich (1 + (h : ℂ) • A) + (h : ℂ) • ∑ a, sandwich (S a)) X =
          (1 + (h : ℂ) • A) * X * (1 + (h : ℂ) • A)ᴴ +
            (h : ℂ) • ∑ a, sandwich (S a) X := by
        rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply]
        rfl
      exact expansion.trans rhs.symm
    rw [step_form]
    change (amplify (Fin d) (sandwich (1 + (h : ℂ) • A)) Y +
      amplify (Fin d) ((h : ℂ) • ∑ a, sandwich (S a)) Y).PosSemidef
    rw [amplify_smul_apply,amplify_sum_apply,amplify_sandwich]
    refine (hY.mul_mul_conjTranspose_same _).add ((Matrix.posSemidef_sum _ fun a _ => ?_).smul
      (RCLike.ofReal_nonneg.mpr hh))
    rw [amplify_sandwich]
    exact hY.mul_mul_conjTranspose_same _

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalLindbladFlow

-- P1 SOURCE PaperA.GibbsRegionalProtection block
/-
module

public import PaperA.GibbsRegionalFlow
public import PaperA.GibbsRegionalTail
public import PaperA.DiamondBounds

/-! Conditional operational conclusions for the two Gibbs-stationary
protection estimates. Each external static or dynamical estimate appears
as an explicit premise. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section
open scoped Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.DiamondNorm PaperA.TraceNorm

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

/-- Linear maps with arbitrary finite references left untouched. -/
structure AmplifiedEvolution (P : Type*) [Fintype P] [DecidableEq P] where
  generator : Matrix P P ℂ →ₗ[ℂ] Matrix P P ℂ
  atTime : ℝ → Matrix P P ℂ →ₗ[ℂ] Matrix P P ℂ
  initial : atTime 0 = LinearMap.id
  derivative : ∀ d Y s, HasDerivAt (fun v => amplify (Fin d) (atTime v) Y)
    (amplify (Fin d) (atTime s) (amplify (Fin d) generator Y)) s
  contraction : ∀ d s, 0 ≤ s → ∀ Y,
    traceNorm (amplify (Fin d) (atTime s) Y) ≤ traceNorm Y

theorem diamondNorm_recovery_le
    (E : Matrix I I ℂ →ₗ[ℂ] Matrix P P ℂ)
    (D : Matrix P P ℂ →ₗ[ℂ] Matrix I I ℂ)
    (T : Matrix P P ℂ →ₗ[ℂ] Matrix P P ℂ)
    (hDE : D.comp E = LinearMap.id)
    (hD : ∀ d Y, traceNorm (amplify (Fin d) D Y) ≤ traceNorm Y)
    (B : ℝ) (hB : diamondNorm (T.comp E - E) ≤ B) :
    diamondNorm (D.comp (T.comp E) - LinearMap.id) ≤ B := by
  apply diamondNorm_le
  intro d Y hY
  have he : D.comp (T.comp E) - LinearMap.id = D.comp (T.comp E - E) := by
    apply LinearMap.ext
    intro X
    have h := LinearMap.congr_fun hDE X
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.id_apply] at h ⊢
    rw [h]
  rw [he, amplify_comp, LinearMap.comp_apply]
  exact (hD d _).trans ((PaperA.DiamondBounds.test_le_diamondNorm _ d Y hY).trans hB)

/-- The exact finite-range constant and the two operational bounds, given
the finite-torus bad mass and the amplified generator drift. -/
theorem normalized_gibbs_memory_of_static_and_drift
    (T : AmplifiedEvolution P)
    (E : Matrix I I ℂ →ₗ[ℂ] Matrix P P ℂ) (D : Matrix P P ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hDE : D.comp E = LinearMap.id)
    (hE : ∀ d Y, traceNorm (amplify (Fin d) E Y) ≤ traceNorm Y)
    (hD : ∀ d Y, traceNorm (amplify (Fin d) D Y) ≤ traceNorm Y)
    {L r R : ℕ} (hL : 2 * r + 4 ≤ L)
    {α pB strength J t : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (hpB : 0 ≤ pB) (hJ : 0 ≤ J) (ht : 0 ≤ t) (hstrength : strength ≤ J * (L : ℝ) ^ 4)
    (hstatic : let k := regionalCutoff L r + 1
      pB ≤ 32 * (L : ℝ) ^ 4 * shell k * α ^ (k / R))
    (hdrift : ∀ d Y, traceNorm Y ≤ 1 →
      traceNorm (amplify (Fin d) (T.generator.comp E) Y) ≤ 4096 * strength * pB) :
    let lam := isingDecay α R
    let envelope := 4096 * regionalTailConstant α lam r * J * t * (L : ℝ) ^ 8 *
      Real.exp (-(lam * L / 8))
    diamondNorm ((T.atTime t).comp E - E) ≤ min 2 (4096 * t * strength * pB) ∧
    diamondNorm ((T.atTime t).comp E - E) ≤ min 2 envelope ∧
    diamondNorm (D.comp ((T.atTime t).comp E) - LinearMap.id) ≤ min 2 envelope := by
  let k := regionalCutoff L r + 1
  let lam := isingDecay α R
  let C := regionalTailConstant α lam r
  let envelope := 4096 * C * J * t * (L : ℝ) ^ 8 * Real.exp (-(lam * L / 8))
  have hm : pB ≤ C * (L : ℝ) ^ 4 * Real.exp (-(lam * L / 8)) :=
    regional_mass_envelope hα hα1 hR (k := k) (by omega) (regionalCutoff_bounds L r hL).2.2 hstatic
  have hb : 4096 * t * strength * pB ≤ envelope := by
    calc
      _ = (4096 * t) * (strength * pB) := by ring
      _ ≤ (4096 * t) * ((J * (L : ℝ) ^ 4) * pB) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstrength hpB) (by positivity)
      _ ≤ (4096 * t) * ((J * (L : ℝ) ^ 4) * (C * (L : ℝ) ^ 4 * Real.exp (-(lam * L / 8)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
      _ = _ := by unfold envelope; ring
  have hphys := diamondNorm_evolution_drift E T.generator T.atTime T.initial T.derivative
    T.contraction hE (4096 * strength * pB) t ht hdrift
  have hphys' : diamondNorm ((T.atTime t).comp E - E) ≤ min 2 (4096 * t * strength * pB) := by
    convert hphys using 2
    ring
  have henv := hphys'.trans (min_le_min_left _ hb)
  exact ⟨hphys', henv, diamondNorm_recovery_le E D (T.atTime t) hDE hD _ henv⟩

def inducedTraceBound (K : Matrix P P ℂ →ₗ[ℂ] Matrix P P ℂ) (a : ℝ) : Prop :=
  ∀ Y, traceNorm (K Y) ≤ a * traceNorm Y

omit [Fintype I] [DecidableEq I] in
/-- Exact truncation budget per column. `hfactor` is the equality of
good-part output norms of the local factorization, including coherences. -/
theorem quasilocal_column_budget
    (E EG EB : Matrix I I ℂ →ₗ[ℂ] Matrix P P ℂ)
    (K Dlt : Matrix P P ℂ →ₗ[ℂ] Matrix P P ℂ)
    (A₀ A : Matrix I I ℂ) {W eps pB : ℝ}
    (hW : 0 ≤ W) (heps : 0 ≤ eps)
    (hE : E = EG + EB) (hstationary : K (E A₀) + Dlt (E A₀) = 0)
    (hK : inducedTraceBound K (W * (1 + eps))) (hDlt : inducedTraceBound Dlt (W * eps))
    (hEB₀ : traceNorm (EB A₀) ≤ pB) (hEB : traceNorm (EB A) ≤ pB)
    (hE₀ : traceNorm (E A₀) ≤ 1) (hEA : traceNorm (E A) ≤ 1)
    (hfactor : traceNorm (K (EG A)) = traceNorm (K (EG A₀))) :
    traceNorm (K (E A) + Dlt (E A)) ≤ 2 * W * (eps + (1 + eps) * pB) := by
  have hsplit (X : Matrix I I ℂ) : K (E X) = K (EG X) + K (EB X) := by
    rw [hE, LinearMap.add_apply, map_add]
  have he : K (EG A₀) = -(Dlt (E A₀) + K (EB A₀)) := by
    have hs := hstationary
    rw [hsplit A₀] at hs
    exact eq_neg_of_add_eq_zero_left (by convert hs using 1; abel)
  have hnorm_neg (Y : Matrix P P ℂ) : traceNorm (-Y) = traceNorm Y := by
    rw [← neg_one_smul ℂ Y, traceNorm_smul, norm_neg, norm_one, one_mul]
  have hk₀ := (hK (EB A₀)).trans (mul_le_mul_of_nonneg_left hEB₀ (by positivity))
  have hk := (hK (EB A)).trans (mul_le_mul_of_nonneg_left hEB (by positivity))
  have hd₀ := (hDlt (E A₀)).trans (mul_le_mul_of_nonneg_left hE₀ (by positivity))
  have hd := (hDlt (E A)).trans (mul_le_mul_of_nonneg_left hEA (by positivity))
  have hg : traceNorm (K (EG A)) ≤ W * eps + W * (1 + eps) * pB := by
    rw [hfactor, he, hnorm_neg]
    exact (traceNorm_add_le _ _).trans (add_le_add (by simpa only [mul_one] using hd₀) hk₀)
  rw [hsplit A]
  refine (traceNorm_add_le _ _).trans ((add_le_add ((traceNorm_add_le _ _).trans (add_le_add hg hk)) hd).trans_eq ?_)
  ring

theorem quasilocal_drift_envelope {L r R : ℕ} (hL : 4 * r + 8 ≤ L)
    {α A a J pB : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (hA : 0 ≤ A) (ha : 0 < a) (hJ : 0 ≤ J) (hpB : 0 ≤ pB)
    (hstatic : let k := regionalCutoff L (r + 2 * (L / 8)) + 1
      pB ≤ 32 * (L : ℝ) ^ 4 * shell k * α ^ (k / R)) :
    let eps := A * Real.exp (-a * ((L / 8 : ℕ) : ℝ))
    let lam := isingDecay α R
    let rate := min (lam / 16) (a / 8)
    let C := 8192 * (A * Real.exp a + (1 + A) * regionalTailConstant α lam r)
    8192 * J * (L : ℝ) ^ 4 * (eps + (1 + eps) * pB) ≤
      C * J * (L : ℝ) ^ 8 * Real.exp (-(rate * L)) := by
  let eps := A * Real.exp (-a * ((L / 8 : ℕ) : ℝ))
  let lam := isingDecay α R
  let rate := min (lam / 16) (a / 8)
  let C₀ := regionalTailConstant α lam r
  let q := Real.exp (-(rate * L))
  have hlam : 0 < lam := isingDecay_pos hα hα1 hR
  have hC₀ : 0 ≤ C₀ := by unfold C₀ regionalTailConstant; positivity
  have hL₁ : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have heA : eps ≤ A := by
    have h : Real.exp (-a * ((L / 8 : ℕ) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (by positivity))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hA
  have he : eps ≤ A * Real.exp a * q := by
    refine (quasilocal_exponential_remainder (L := L) hA ha.le).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hr : rate ≤ a / 8 := min_le_right _ _
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℝ) ≤ L by positivity)]
  have hp : pB ≤ C₀ * (L : ℝ) ^ 4 * q := by
    refine (quasilocal_mass_envelope hL hα hα1 hR hstatic).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC₀ (by positivity))
    apply Real.exp_le_exp.mpr
    have hr : rate ≤ lam / 16 := min_le_left _ _
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℝ) ≤ L by positivity)]
  have hpoly : A * Real.exp a * q ≤ A * Real.exp a * ((L : ℝ) ^ 4 * q) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hL₁ (n := 4)) (by unfold q; positivity)
  have hsum : eps + (1 + eps) * pB ≤
      (A * Real.exp a + (1 + A) * C₀) * (L : ℝ) ^ 4 * q := by
    calc
      _ ≤ A * Real.exp a * ((L : ℝ) ^ 4 * q) + (1 + A) * (C₀ * (L : ℝ) ^ 4 * q) :=
        add_le_add (he.trans hpoly) (mul_le_mul (add_le_add le_rfl heA) hp hpB (by positivity))
      _ = _ := by ring
  change 8192 * J * (L : ℝ) ^ 4 * (eps + (1 + eps) * pB) ≤ _
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  ring

/-- The two operational quasi-local bounds, given the static bad-mass
estimate and the amplified drift estimate of the truncation. -/
theorem quasilocal_gibbs_memory_of_static_and_drift
    (T : AmplifiedEvolution P)
    (E : Matrix I I ℂ →ₗ[ℂ] Matrix P P ℂ) (D : Matrix P P ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hDE : D.comp E = LinearMap.id)
    (hE : ∀ d Y, traceNorm (amplify (Fin d) E Y) ≤ traceNorm Y)
    (hD : ∀ d Y, traceNorm (amplify (Fin d) D Y) ≤ traceNorm Y)
    {L r R : ℕ} (hL : 4 * r + 8 ≤ L)
    {α A a J pB t : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (hA : 0 ≤ A) (ha : 0 < a) (hJ : 0 ≤ J) (hpB : 0 ≤ pB) (ht : 0 ≤ t)
    (hstatic : let k := regionalCutoff L (r + 2 * (L / 8)) + 1
      pB ≤ 32 * (L : ℝ) ^ 4 * shell k * α ^ (k / R))
    (hdrift : let eps := A * Real.exp (-a * ((L / 8 : ℕ) : ℝ))
      ∀ d Y, traceNorm Y ≤ 1 → traceNorm (amplify (Fin d) (T.generator.comp E) Y) ≤
        8192 * J * (L : ℝ) ^ 4 * (eps + (1 + eps) * pB)) :
    let lam := isingDecay α R
    let rate := min (lam / 16) (a / 8)
    let C := 8192 * (A * Real.exp a + (1 + A) * regionalTailConstant α lam r)
    let envelope := C * J * t * (L : ℝ) ^ 8 * Real.exp (-(rate * L))
    diamondNorm ((T.atTime t).comp E - E) ≤ min 2 envelope ∧
      diamondNorm (D.comp ((T.atTime t).comp E) - LinearMap.id) ≤ min 2 envelope := by
  let eps := A * Real.exp (-a * ((L / 8 : ℕ) : ℝ))
  let B := 8192 * J * (L : ℝ) ^ 4 * (eps + (1 + eps) * pB)
  have hb := quasilocal_drift_envelope hL hα hα1 hR hA ha hJ hpB hstatic
  have h := diamondNorm_evolution_drift E T.generator T.atTime T.initial T.derivative
    T.contraction hE B t ht hdrift
  dsimp only at hb ⊢
  have hphys := h.trans (min_le_min_left (2 : ℝ) (mul_le_mul_of_nonneg_left hb ht))
  have hphysical : diamondNorm ((T.atTime t).comp E - E) ≤ min 2
      (8192 * (A * Real.exp a + (1 + A) * regionalTailConstant α (isingDecay α R) r) *
        J * t * (L : ℝ) ^ 8 * Real.exp (-(min (isingDecay α R / 16) (a / 8) * L))) := by
    convert hphys using 2
    ring
  exact ⟨hphysical, diamondNorm_recovery_le E D (T.atTime t) hDE hD _ hphysical⟩

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalProtection

-- P1 SOURCE PaperA.IsingStaticCollisionProjection block
/-
module

public import PaperA.IsingStaticCollisionUnion

/-! Rooted projection of the free exploration box onto the physical torus.
It preserves bond endpoints, including seam crossings, and distinct
lattice vertices with the same projection are separated by a period. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi

variable {L R : ℕ} [NeZero L]

def rootedBoxProjection (a : Vertex L) (v : BoxVertex R) : Vertex L :=
  fun i => a i + (ZMod.finEquiv L).symm (cubeLatticePoint R v i : ZMod L)

theorem rootedBoxProjection_center (a : Vertex L) :
    rootedBoxProjection a (center R) = a := by
  funext i
  simp [rootedBoxProjection, cubeLatticePoint_center]

theorem rootedBoxProjection_dst (a : Vertex L) (e : BoxBond R) :
    rootedBoxProjection a ((boxGraph R).dst e) =
      forwardVertex e.val.1 (rootedBoxProjection a e.val.2) := by
  funext i
  by_cases h : i = e.val.1
  · subst i
    have hs : cubeLatticePoint R ((boxGraph R).dst e) e.val.1 =
        cubeLatticePoint R e.val.2 e.val.1 + 1 := by
      simp only [cubeLatticePoint, boxGraph, Function.update_self, Nat.cast_add, Nat.cast_one]
      ring
    simp only [rootedBoxProjection, forwardVertex, Function.update_self, hs,
      Int.cast_add, Int.cast_one, map_add, map_one, add_assoc]
  · have hs : cubeLatticePoint R ((boxGraph R).dst e) i =
        cubeLatticePoint R e.val.2 i := by
      simp [cubeLatticePoint, boxGraph, Function.update_of_ne h]
    simp [rootedBoxProjection, forwardVertex, Function.update_of_ne h, hs]

def rootedBondProjection (hL : 5 ≤ L) (a : Vertex L) (e : BoxBond R) : Bond L :=
  bondOfAnchor hL e.val.1 (rootedBoxProjection a e.val.2)

theorem rootedBondProjection_endpoints (hL : 5 ≤ L) (a : Vertex L) (e : BoxBond R) :
    ({(graph L).src (rootedBondProjection hL a e),
      (graph L).dst (rootedBondProjection hL a e)} : Finset (Vertex L)) =
      {rootedBoxProjection a ((boxGraph R).src e), rootedBoxProjection a ((boxGraph R).dst e)} := by
  rw [rootedBoxProjection_dst, rootedBondProjection, graph_endpoints_bondOfAnchor]
  rfl

theorem collisionSeparated_of_eq_rootedBoxProjection (a : Vertex L)
    {u v : BoxVertex (L^4)} (hne : u ≠ v)
    (hproj : rootedBoxProjection a u = rootedBoxProjection a v) :
    CollisionSeparated L u v := by
  apply collisionSeparated_of_distinct_congruent L hne
  intro i
  have he := congrFun hproj i
  have hc : (cubeLatticePoint (L^4) u i : ZMod L) = (cubeLatticePoint (L^4) v i : ZMod L) :=
    (ZMod.finEquiv L).symm.injective (add_left_cancel he)
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp hc

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCollisionProjection

-- P1 SOURCE PaperA.IsingTwoFacePartition block
/-
module

public import PaperA.FKWiringCost
public import PaperA.IsingBoltzmann
public import PaperA.IsingStaticDoubleCover

/-! The finite opposite-face Ising partition ratio and its FK
disconnection representation. The faces are already collapsed within
each face to their two designated boundary vertices. -/

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped BigOperators Classical
open PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Partition function with prescribed spins at the two boundary vertices. -/
def isingTwoFacePartition (G : Graph V E) (K : E → ℝ) (u v : V) (a b : Bit) : ℝ :=
  ∑ s : Bits V, if s u = a ∧ s v = b then isingWeight G K s else 0

omit [Fintype V] in
private theorem isingWeight_flip (G : Graph V E) (K : E → ℝ) (s : Bits V) :
    isingWeight G K (s+1) = isingWeight G K s := by
  unfold isingWeight
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  change K e * spinSign ((s (G.src e)+1)+(s (G.dst e)+1)) = _
  have pair : (s (G.src e)+1)+(s (G.dst e)+1) =
      s (G.src e)+s (G.dst e)+((1:Bit)+1) := by abel
  rw [pair,ZModModule.add_self,add_zero]

/-- Spin magnetization with the reference vertex fixed to the plus spin. -/
def isingFixedSpinMagnetization (G : Graph V E) (K : E → ℝ) (u v : V) : ℝ :=
  (∑ s : Bits V, if s u = 0 then spinSign (s v)*isingWeight G K s else 0) /
    (∑ s : Bits V, if s u = 0 then isingWeight G K s else 0)

private theorem sum_eq_two_fixedSpin (u : V) (F : Bits V → ℝ)
    (flip : ∀ s, F (s+1) = F s) :
    (∑ s, F s) = 2*∑ s : Bits V, if s u = 0 then F s else 0 := by
  let plus (s : Bits V) := if s u = 0 then F s else 0
  let minus (s : Bits V) := if s u = 1 then F s else 0
  have split (s : Bits V) : F s = plus s + minus s := by
    rcases StaticWinding.bit_eq_zero_or_one (s u) with hs | hs <;> simp [plus,minus,hs]
  have point (s : Bits V) : plus (s+1) = minus s := by
    change (if s u+1 = 0 then F (s+1) else 0) = (if s u = 1 then F s else 0)
    rw [flip]
    rcases StaticWinding.bit_eq_zero_or_one (s u) with hs | hs
    · simp [hs]
    · simp [hs,ZModModule.add_self]
  have eq : (∑ s, minus s) = ∑ s, plus s := by
    have swap := Equiv.sum_comp (Equiv.addRight (1 : Bits V)) plus
    change (∑ s, plus (s+1)) = _ at swap
    simpa only [point] using swap
  change _ = 2*∑ s, plus s
  have mass : (∑ s, F s) = ∑ s, (plus s + minus s) :=
    Finset.sum_congr rfl (fun s _ => split s)
  rw [mass,Finset.sum_add_distrib,eq]
  ring

/-- Spin-flip symmetry turns a two-point function into the magnetization
measured with one of its endpoints fixed to plus. -/
theorem isingCorrelation_eq_fixedSpinMagnetization (G : Graph V E) (K : E → ℝ) (u v : V) :
    isingCorrelation G K u v = isingFixedSpinMagnetization G K u v := by
  let F (s : Bits V) := spinSign (s u+s v)*isingWeight G K s
  have symmetric (s : Bits V) : F (s+1) = F s := by
    change spinSign ((s u+1)+(s v+1))*isingWeight G K (s+1) = _
    rw [isingWeight_flip]
    have sum : (s u+1)+(s v+1) = s u+s v+((1:Bit)+1) := by abel
    rw [sum,ZModModule.add_self,add_zero]
  have num := sum_eq_two_fixedSpin u F symmetric
  have den := sum_eq_two_fixedSpin u (isingWeight G K) (isingWeight_flip G K)
  have read (s : Bits V) :
      (if s u = 0 then F s else 0) = if s u = 0 then spinSign (s v)*isingWeight G K s else 0 := by
    by_cases h : s u = 0 <;> simp [F,h]
  simp_rw [read] at num
  change (∑ s, F s)/(∑ s, isingWeight G K s) = _
  rw [num,den,isingFixedSpinMagnetization,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

private theorem isingTwoFacePartition_flip (G : Graph V E) (K : E → ℝ) (u v : V) (a b : Bit) :
    isingTwoFacePartition G K u v (a+1) (b+1) = isingTwoFacePartition G K u v a b := by
  let f (s : Bits V) := if s u = a+1 ∧ s v = b+1 then isingWeight G K s else 0
  have sum := Equiv.sum_comp (Equiv.addRight (1 : Bits V)) f
  change (∑ s : Bits V, f (s+1)) = isingTwoFacePartition G K u v (a+1) (b+1) at sum
  rw [← sum]
  unfold isingTwoFacePartition
  apply Finset.sum_congr rfl
  intro s _
  change (if s u+1 = a+1 ∧ s v+1 = b+1 then isingWeight G K (s+1) else 0) = _
  have left : s u+1 = a+1 ↔ s u = a :=
    ⟨add_right_cancel,fun h => congrArg (· + 1) h⟩
  have right : s v+1 = b+1 ↔ s v = b :=
    ⟨add_right_cancel,fun h => congrArg (· + 1) h⟩
  simp only [left,right,isingWeight_flip]

set_option maxHeartbeats 1500000 in
/-- The opposite-spin to equal-spin partition ratio is the probability of no
connection by the original bonds under the FK law with both faces
wired together. The deterministic wire itself is excluded from the event. -/
theorem isingTwoFacePartition_ratio_eq_wired_disconnection (G : Graph V E) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (u v : V) :
    let p (e : E) := 1 - Real.exp (-2*K e)
    isingTwoFacePartition G K u v 0 1 / isingTwoFacePartition G K u v 0 0 =
      graphEvent (G.addWires (fun _ : Unit => (u,v))) (Sum.elim p (fun _ => 1))
        (fun ω => ¬ Reach G ω.toLeft u v) := by
  let p := bondFromActivity (fun e => Real.tanh (K e))
  let plus := isingTwoFacePartition G K u v 0 0
  let opp := isingTwoFacePartition G K u v 0 1
  have pEq : p = fun e => 1 - Real.exp (-2*K e) := funext (fk_parameter_tanh K)
  have hp : admissible p := by
    rw [pEq]
    intro e
    change 0 ≤ 1 - Real.exp (-2*K e) ∧ 1 - Real.exp (-2*K e) ≤ 1
    refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hK e])),?_⟩
    linarith [Real.exp_pos (-2*K e)]
  have allPlus : isingTwoFacePartition G K u v 1 1 = plus := by
    simpa [plus] using isingTwoFacePartition_flip G K u v 0 0
  have oppFlip : isingTwoFacePartition G K u v 1 0 = opp := by
    simpa [opp,ZModModule.add_self] using isingTwoFacePartition_flip G K u v 0 1
  have denom : (∑ s : Bits V, isingWeight G K s) =
      plus + opp + isingTwoFacePartition G K u v 1 0 + isingTwoFacePartition G K u v 1 1 := by
    simp only [plus,opp,isingTwoFacePartition, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rcases StaticWinding.bit_eq_zero_or_one (s u) with hu | hu <;>
      rcases StaticWinding.bit_eq_zero_or_one (s v) with hv | hv <;> simp [hu,hv]
  have numer : (∑ s : Bits V, spinSign (s u+s v)*isingWeight G K s) =
      plus + isingTwoFacePartition G K u v 1 1 - (opp + isingTwoFacePartition G K u v 1 0) := by
    simp only [plus,opp,isingTwoFacePartition, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rcases StaticWinding.bit_eq_zero_or_one (s u) with hu | hu <;>
      rcases StaticWinding.bit_eq_zero_or_one (s v) with hv | hv <;>
      simp [hu,hv,spinSign_zero,spinSign_one,ZModModule.add_self]
  have plusPos : 0 < plus := by
    unfold plus isingTwoFacePartition
    apply Finset.sum_pos'
    · intro s _
      split
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · refine ⟨0,Finset.mem_univ _,?_⟩
      simp only [Pi.zero_apply,true_and,ite_true]
      exact Real.exp_pos _
  have oppNonneg : 0 ≤ opp := by
    unfold opp isingTwoFacePartition
    apply Finset.sum_nonneg
    intro s _
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have plusOpp : 0 < plus+opp := add_pos_of_pos_of_nonneg plusPos oppNonneg
  have corr : isingCorrelation G K u v = (plus-opp)/(plus+opp) := by
    rw [isingCorrelation,numer,denom,allPlus,oppFlip]
    field_simp
    ring
  have coupled : isingCorrelation G K u v = graphEvent G p (fun ω => Reach G ω u v) := by
    rw [isingCorrelation_eq_spinBond,spinCorrelation_eq_fk_connected]
  have fail : graphEvent G p (fun ω => ¬ Reach G ω u v) = (2*opp)/(plus+opp) := by
    rw [graphEvent_compl G hp, ← coupled, corr]
    field_simp
    ring
  have denomRatio : 2-graphEvent G p (fun ω => ¬ Reach G ω u v) = (2*plus)/(plus+opp) := by
    rw [fail]
    field_simp
    ring
  change opp/plus = graphEvent (G.addWires (fun _ : Unit => (u,v)))
    (Sum.elim (fun e => 1-Real.exp (-2*K e)) (fun _ => 1)) (fun ω => ¬ Reach G ω.toLeft u v)
  rw [← pEq,graphEvent_singleWire_disconnection G hp,denomRatio,fail]
  field_simp

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingTwoFacePartition

-- P1 SOURCE PaperA.IsingTwoFaceResponse block
/-
module

public import PaperA.IsingTwoFacePartition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Differentiate the finite-volume surface-tension partition ratio
with prescribed spins on the two faces. -/

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped BigOperators Classical
open PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Spin product at the ends of the indicated edge with both face
spins held fixed. -/
def isingTwoFaceEdgeExpectation (G : Graph V E) (K : E → ℝ)
    (u v : V) (a b : Bit) (e : E) : ℝ :=
  (∑ s : Bits V, if s u = a ∧ s v = b then
    spinSign (s (G.src e)+s (G.dst e))*isingWeight G K s else 0) /
      isingTwoFacePartition G K u v a b

/-- Distinct fixed roots admit a spin configuration for either assignment. -/
theorem isingTwoFacePartition_pos (G : Graph V E) (K : E → ℝ)
    {u v : V} (hne : u ≠ v) (a b : Bit) :
    0 < isingTwoFacePartition G K u v a b := by
  let s : Bits V := Function.update (fun _ => a) v b
  have hu : s u = a := by simp [s,hne]
  have hv : s v = b := by simp [s]
  unfold isingTwoFacePartition
  apply Finset.sum_pos'
  · intro x _
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · refine ⟨s,Finset.mem_univ _,?_⟩
    rw [ite_eq_left ⟨hu,hv⟩]
    exact Real.exp_pos _

private theorem hasDerivAt_log_isingTwoFacePartition (G : Graph V E) (J : E → ℝ)
    {u v : V} (hne : u ≠ v) (a b : Bit) (β : ℝ) :
    HasDerivAt (fun t => Real.log (isingTwoFacePartition G (fun e => t*J e) u v a b))
      (∑ e, J e * isingTwoFaceEdgeExpectation G (fun f => β*J f) u v a b e) β := by
  let K (t : ℝ) (e : E) := t*J e
  let W (t : ℝ) (s : Bits V) := isingWeight G (K t) s
  let energy (s : Bits V) := ∑ e, J e*spinSign (s (G.src e)+s (G.dst e))
  let dZ := ∑ s : Bits V, if s u = a ∧ s v = b then W β s*energy s else 0
  have exponential (t : ℝ) (s : Bits V) : W t s = Real.exp (t*energy s) := by
    unfold W isingWeight K energy
    simp only [Finset.mul_sum,mul_assoc]
  have derivative (s : Bits V) : HasDerivAt (fun t => W t s) (W β s*energy s) β := by
    simp only [exponential]
    have h := ((hasDerivAt_id β).mul_const (energy s)).exp
    simpa only [id_eq,one_mul,mul_comm] using h
  have total : HasDerivAt (fun t => isingTwoFacePartition G (K t) u v a b) dZ β := by
    apply HasDerivAt.fun_sum
    intro s _
    by_cases h : s u = a ∧ s v = b
    · simp only [h,true_and,ite_true]
      exact derivative s
    · simpa only [h,ite_false] using hasDerivAt_const β (0:ℝ)
  have rearrange : dZ = ∑ e, J e * ∑ s : Bits V, if s u = a ∧ s v = b then
      spinSign (s (G.src e)+s (G.dst e))*W β s else 0 := by
    unfold dZ
    have point (s : Bits V) :
        (if s u = a ∧ s v = b then W β s*energy s else 0) =
          ∑ e, J e*(if s u = a ∧ s v = b then spinSign (s (G.src e)+s (G.dst e))*W β s else 0) := by
      by_cases h : s u = a ∧ s v = b
      · simp only [h,true_and,ite_true,energy,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      · simp [h]
    simp_rw [point,Finset.mul_sum]
    rw [Finset.sum_comm]
  have ratio : dZ/isingTwoFacePartition G (K β) u v a b =
      ∑ e, J e * isingTwoFaceEdgeExpectation G (K β) u v a b e := by
    rw [rearrange,Finset.sum_div]
    simp only [isingTwoFaceEdgeExpectation,W,mul_div_assoc]
  have deriv := total.log (isingTwoFacePartition_pos G (K β) hne a b).ne'
  rw [ratio] at deriv
  exact deriv

/-- The derivative of the positive-face over opposite-face log
partition ratio is the weighted difference of the edge correlations. -/
theorem hasDerivAt_log_isingTwoFacePartition_ratio (G : Graph V E) (J : E → ℝ)
    {u v : V} (hne : u ≠ v) (β : ℝ) :
    HasDerivAt (fun t => Real.log (isingTwoFacePartition G (fun e => t*J e) u v 0 0 /
      isingTwoFacePartition G (fun e => t*J e) u v 0 1))
      (∑ e, J e * (isingTwoFaceEdgeExpectation G (fun f => β*J f) u v 0 0 e -
        isingTwoFaceEdgeExpectation G (fun f => β*J f) u v 0 1 e)) β := by
  have ratio : (fun t => Real.log (isingTwoFacePartition G (fun e => t*J e) u v 0 0 /
      isingTwoFacePartition G (fun e => t*J e) u v 0 1)) =
      (fun t => Real.log (isingTwoFacePartition G (fun e => t*J e) u v 0 0) -
        Real.log (isingTwoFacePartition G (fun e => t*J e) u v 0 1)) := by
    funext t
    exact Real.log_div (isingTwoFacePartition_pos G (fun e => t*J e) hne 0 0).ne'
      (isingTwoFacePartition_pos G (fun e => t*J e) hne 0 1).ne'
  rw [ratio]
  have h := (hasDerivAt_log_isingTwoFacePartition G J hne 0 0 β).sub
    (hasDerivAt_log_isingTwoFacePartition G J hne 0 1 β)
  simp only [← Finset.sum_sub_distrib,← mul_sub] at h
  exact h

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingTwoFaceResponse

-- P1 SOURCE PaperA.RelayActiveFailure block
/-
module

public import PaperA.RelayPairMarks

/-! The three active-pair failure classes in the good-schedule proof.
The inactive coordinates are factored out in the following module. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def Lane.parkMarkSum (lane : Lane L) (x : ℝ) (m : ℕ) : ℝ :=
  pairMarkSum x lane.parked (lane.moving m) lane.class

def Lane.spectatorMarkSum (lane : Lane L) (x : ℝ) (m : ℕ) (t : Fin L) : ℝ :=
  pairMarkSum x (lane.moving m) (lane.spectator t) lane.class

def Lane.activeMarkSum (lane : Lane L) (x : ℝ) (i : Fin (lane.M + 2)) : ℝ :=
  if i.val = 0 ∨ i.val = lane.M + 1 then lane.parkMarkSum x 0
  else lane.parkMarkSum x (i.val - 1) * ∑ t, lane.spectatorMarkSum x i.val t

def Lane.activeFailure (lane : Lane L) (τ : ℕ) (i : Fin (lane.M + 2)) (P : SupportPair L) : Prop :=
  lane.physicalTypeAt i.val P.1 ∧ lane.partnerTypeAt i.val i P.2 ∧ ¬lane.goodPairAt τ i.val P

def physicalPair (P : SupportPair L) : Prop :=
  physical (edgeBits P.1) ∧ physical (edgeBits P.2)

theorem sectorLaw_zero_of_not_physical (hL : 5 ≤ L) (x : ℝ) (A : Finset (Bond L))
    (hn : ¬physical (edgeBits A)) : sectorLaw L x A = 0 := by
  have hnull : ¬NullSubgraph (graph L) h A := fun hn' => hn ((physical_iff hL _).mpr hn')
  rw [sectorLaw,nullSubgraphLaw,nullPoint_eq_weight_ite,ite_eq_right hnull,zero_div]

theorem active_mass_restrict_to_physical (hL : 5 ≤ L) (x : ℝ) (A : SupportPair L → Prop) :
    eventMass (productLaw (sectorLaw L x) (sectorLaw L x)) A =
      eventMass (productLaw (sectorLaw L x) (sectorLaw L x)) (fun P => physicalPair P ∧ A P) := by
  unfold eventMass
  apply Finset.sum_congr rfl
  intro P _
  by_cases hA : A P
  · by_cases hphys : physicalPair P
    · simp [hA,hphys]
    · have hzero : productLaw (sectorLaw L x) (sectorLaw L x) P = 0 := by
        unfold productLaw
        by_cases hp : physical (edgeBits P.1)
        · have nh : ¬physical (edgeBits P.2) := fun hn => hphys ⟨hp,hn⟩
          rw [sectorLaw_zero_of_not_physical hL x P.2 nh,mul_zero]
        · rw [sectorLaw_zero_of_not_physical hL x P.1 hp,zero_mul]
      simp [hA,hphys,hzero]
  · simp [hA]

theorem ok_catalogue {U W : Set (Vertex L)} {wind : Bits (Fin 4)}
    {q : SupportPair L} (hq : q ∈ pairCatalogue U W wind) :
    NullSubgraph (graph L) h (markUnion (pairFamily q)) ∧
      HasMarks (graph L) (pairFamily q) (markUnion (pairFamily q)) :=
  (mem_pairCatalogue.mp hq).2

set_option maxHeartbeats 600000 in
theorem active_stage_failure_le (lane : Lane L) (hL : 5 ≤ L) (positiveB : 0 < lane.b)
    {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C) (hc : 0 ≤ c) (τ : ℕ)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C * Real.exp (-c * supDistance u v)) (i : Fin (lane.M + 2)) :
    let μ := sectorLaw L (Real.exp (-w))
    eventMass (productLaw μ μ) (lane.activeFailure τ i) ≤
      lane.activeMarkSum (Real.exp (-w)) i * cavityTail L (τ + 1) C c := by
  intro μ
  let x := Real.exp (-w)
  let A (P : SupportPair L) := physicalPair P ∧ lane.activeFailure τ i P
  rw [active_mass_restrict_to_physical hL x]
  change eventMass (productLaw μ μ) A ≤ _
  by_cases atStart : i.val = 0
  · let pairs := pairCatalogue lane.parked (lane.moving 0) lane.class
    have covered : ∀ P, A P → ∃ a ∈ (Finset.univ : Finset Unit), ∃ q ∈ pairs,
        bothMarked (graph L) ∅ (pairFamily q) P ∧
          ¬GoodCavities P (markUnion ∅,markUnion (pairFamily q)) τ := by
      intro P hP
      obtain ⟨phys,_,partner,fail⟩ := hP
      have tp : PairType lane.parked (lane.moving 0) lane.class P.2 := by
        simpa [Lane.partnerTypeAt,atStart,Lane.nucleationType] using partner
      obtain ⟨a,b⟩ := tp
      refine ⟨(),Finset.mem_univ _,(a.edges,b.edges),
        tube_components_in_catalogue hL (lane_park_moving_disjoint lane positiveB 0) phys.2 a b,
        ⟨empty_marks_whole P.1,has_pair_marks a.whole b.whole⟩,?_⟩
      intro ok
      apply fail
      simp only [Lane.goodPairAt,atStart,ite_true]
      exact ⟨a,b,by simpa only [markUnion_empty,pairFamily,markUnion_two] using ok⟩
    have bd := product_catalogue_failure_le (Finset.univ : Finset Unit) pairs (fun _ => ∅) pairFamily
      (fun _ _ => ⟨empty_marks_null,empty_marks_whole _⟩) (fun _ hq => ok_catalogue hq)
      hw hC hc τ decay A covered
    simpa only [pairs,x,μ,Fintype.sum_unique,empty_marks_mass _ (Real.exp_pos _).le,one_mul,
      Lane.activeMarkSum,atStart,true_or,ite_true,Lane.parkMarkSum,pairMarkSum] using bd
  · by_cases atEnd : i.val = lane.M + 1
    · let pairs := pairCatalogue lane.parked (lane.moving lane.M) lane.class
      have covered : ∀ P, A P → ∃ q ∈ pairs, ∃ a ∈ (Finset.univ : Finset Unit),
          bothMarked (graph L) (pairFamily q) ∅ P ∧
            ¬GoodCavities P (markUnion (pairFamily q),markUnion ∅) τ := by
        intro P hP
        obtain ⟨phys,ptype,_,fail⟩ := hP
        have notLast : i.val ≠ lane.M + 2 := by omega
        have idx : i.val - 1 = lane.M := by omega
        have tp : PairType lane.parked (lane.moving lane.M) lane.class P.1 := by
          simpa only [Lane.physicalTypeAt,atStart,notLast,false_or,ite_false,idx] using ptype
        obtain ⟨a,b⟩ := tp
        refine ⟨(a.edges,b.edges),
          tube_components_in_catalogue hL (lane_park_moving_disjoint lane positiveB _) phys.1 a b,
          (),Finset.mem_univ _,⟨has_pair_marks a.whole b.whole,empty_marks_whole P.2⟩,?_⟩
        intro ok
        apply fail
        simp only [Lane.goodPairAt,atEnd,ite_true]
        exact ⟨a,b,by simpa only [markUnion_empty,pairFamily,markUnion_two] using ok⟩
      have bd := product_catalogue_failure_le pairs (Finset.univ : Finset Unit) pairFamily (fun _ => ∅)
        (fun _ hq => ok_catalogue hq) (fun _ _ => ⟨empty_marks_null,empty_marks_whole _⟩)
        hw hC hc τ decay A covered
      simpa only [pairs,x,μ,Fintype.sum_unique,empty_marks_mass _ (Real.exp_pos _).le,mul_one,
        Lane.activeMarkSum,atEnd,or_true,ite_true,Lane.parkMarkSum,lane.moving_closed,pairMarkSum] using bd
    · let left := pairCatalogue lane.parked (lane.moving (i.val - 1)) lane.class
      let right := spectatorCatalogue lane i.val
      have covered : ∀ P, A P → ∃ a ∈ left, ∃ b ∈ right,
          bothMarked (graph L) (pairFamily a) (pairFamily b.2) P ∧
            ¬GoodCavities P (markUnion (pairFamily a),markUnion (pairFamily b.2)) τ := by
        intro P hP
        obtain ⟨phys,ptype,rtype,fail⟩ := hP
        have notLast : i.val ≠ lane.M + 2 := by omega
        have tp : PairType lane.parked (lane.moving (i.val - 1)) lane.class P.1 := by
          simpa only [Lane.physicalTypeAt,atStart,notLast,false_or,ite_false] using ptype
        have tr : lane.relayType i.val P.2 := by
          simpa only [Lane.partnerTypeAt,atStart,atEnd,lt_irrefl,ite_false] using rtype
        obtain ⟨a,b⟩ := tp
        obtain ⟨t,c,d⟩ := tr
        refine ⟨(a.edges,b.edges),
          tube_components_in_catalogue hL (lane_park_moving_disjoint lane positiveB _) phys.1 a b,
          ⟨t,(c.edges,d.edges)⟩,
          (mem_spectatorCatalogue lane _ _).mpr
            (tube_components_in_catalogue hL (lane_move_spectator_disjoint lane positiveB _ t) phys.2 c d),
          ⟨has_pair_marks a.whole b.whole,has_pair_marks c.whole d.whole⟩,?_⟩
        intro ok
        apply fail
        simp only [Lane.goodPairAt,atStart,atEnd,ite_false]
        have marks : unionEdges (b.edges,a.edges) =
            markUnion (pairFamily (a.edges,b.edges)) :=
          (unionEdges_swap (a.edges,b.edges)).trans (markUnion_two a.edges b.edges).symm
        exact ⟨t,a,b,c,d,by
          rw [marks,← markUnion_two c.edges d.edges]
          exact ok⟩
      have bd := product_catalogue_failure_le left right pairFamily (fun b => pairFamily b.2)
        (fun _ hq => ok_catalogue hq)
        (fun b hb => ok_catalogue ((mem_spectatorCatalogue lane i.val b).mp hb))
        hw hC hc τ decay A covered
      change eventMass (productLaw μ μ) A ≤
        lane.activeMarkSum x i * cavityTail L (τ + 1) C c
      simp only [Lane.activeMarkSum,atStart,atEnd,false_or,ite_false]
      exact bd.trans (le_of_eq (by
        rw [show (∑ b ∈ right, eventMass μ (HasMarks (graph L) (pairFamily b.2))) =
            ∑ t, lane.spectatorMarkSum x i.val t from sum_spectatorCatalogue lane i.val x]
        rfl))

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayActiveFailure

-- P1 SOURCE PaperA.RelayColdScale block
/-
module

public import PaperA.RelayFreeLimitDecay
public import PaperA.RelayPairsFromDecay
public import PaperA.RelayLaneScale

/-! Fixed decay constants and the logarithmic schedule parameters work
simultaneously for all sufficiently large tori. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Topology
open Filter PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Xi PaperA.Cubical
open PaperA.Relay.Current

structure ColdScale (L m : ℕ) [NeZero L] (w C c A : ℝ) : Prop where
  sizes : LaneSizes L (m + logRadius A L) (boxEdgeBound (logRadius A L)) (stationCount L) (logRadius A L)
  tail_small : individualTail L (logRadius A L) C c ≤ 1 / 32
  decay : ∀ y : Bond L → ℝ, (∀ e, 0 ≤ y e) → (∀ e, y e ≤ Real.exp (-w)) →
    ∀ u v : Vertex L, sourceCorrelation (graph L) y u v ≤ C * Real.exp (-c * supDistance u v)

theorem eventually_cold_scale_of_free_limit (m : ℕ) {w : ℝ} (hw : 0 < w)
    (freeDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) :
    ∃ (C c A : ℝ), 0 < C ∧ 0 < c ∧ 0 < A ∧ 40 < c * A ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ColdScale L m w C c A := by
  have hx : 0 < Real.exp (-w) := Real.exp_pos _
  have hx₁ : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  obtain ⟨C,hC,c,hc,L₀,decay⟩ := deleted_torus_two_point_of_free_limit hx hx₁ freeDecay
  let A : ℝ := 41 / c
  have hA : 0 < A := div_pos (by norm_num) hc
  have mulA : c * A = 41 := by dsimp only [A]; field_simp
  have mA : 40 < c * A := by rw [mulA]; norm_num
  refine ⟨C,c,A,hC,hc,hA,mA,?_⟩
  have largeReal : ∀ᶠ L : ℕ in atTop, 32 * (32 * C + 256 * C ^ 2) ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_lane_sizes m hA,eventually_ge_atTop L₀,largeReal] with L sizes large realLarge
  intro _
  have Lpos : 0 < L := by have := sizes.torus; omega
  have one : (1 : ℝ) ≤ L := by exact_mod_cast Lpos
  have hp : (L : ℝ) ≤ (L : ℝ) ^ 30 := by
    simpa only [pow_one] using (pow_le_pow_right₀ one (by decide : 1 ≤ (30 : ℕ)))
  exact ⟨sizes,individualTail_small_at_log_radius L Lpos hC.le hc.le mA.le (realLarge.trans hp),
    decay L large⟩

theorem eventually_cold_scale_of_seven_activity_lt_one (m : ℕ) {w : ℝ} (hw : 0 < w)
    (small : 7 * Real.exp (-w) < 1) :
    ∃ (C c A : ℝ), 0 < C ∧ 0 < c ∧ 0 < A ∧ 40 < c * A ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ColdScale L m w C c A :=
  eventually_cold_scale_of_free_limit m hw
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos _) small)

variable {L m : ℕ} [NeZero L] {w C c A : ℝ}

theorem ColdScale.homogeneous_decay (scale : ColdScale L m w C c A) (u v : Vertex L) :
    sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤ C * Real.exp (-c * supDistance u v) :=
  scale.decay _ (fun _ => (Real.exp_pos _).le) (fun _ => le_rfl) u v

theorem ColdScale.radius_eq (scale : ColdScale L m w C c A) :
    logRadius A L - 1 + 1 = logRadius A L :=
  Nat.sub_add_cancel scale.sizes.radius_pos

theorem boxEdgeBound_mono : Monotone boxEdgeBound := by
  intro a b h
  unfold boxEdgeBound
  gcongr

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayColdScale

-- P1 SOURCE PaperA.RelayFramedNativeSweep block
/-
module

public import PaperA.RelayCylinderFaceWord
public import PaperA.RelayNativeMaskLift

/-! Return from the cylinder coordinate frame to actual native face
labels, preserving length, completion, and the bound at every prefix. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile
open PaperA.FK PaperA.FK.Torus PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

def relabelFaceSlot (f : Equiv.Perm Axis) :
    Option {p : Face (Fin L) // legalFace p} → Option {p : Face (Fin L) // legalFace p}
  | none => none
  | some p => decodeBatchFace (axisWordEquiv f (faceKey p.val))

theorem decodeBatchFace_single_lift (hL : 5 ≤ L) (u : Grid.Word L 4) (q : degree u = 2) :
    recode faceKey (faceWordChain [decodeBatchFace u]) = atom u := by
  have h := decodeBatchFace_chain hL [u] (by intro w hw; simpa using List.mem_singleton.mp hw ▸ q)
  simpa only [List.map_cons,List.map_nil,cubicalAtomSum,List.sum_cons,List.sum_nil,add_zero] using h

theorem relabelFaceWord_lift (hL : 5 ≤ L) (f : Equiv.Perm Axis) (w : FaceWord L) :
    recode faceKey (faceWordChain (w.map (relabelFaceSlot f))) =
      recode (axisWordEquiv f) (recode faceKey (faceWordChain w)) := by
  induction w with
  | nil => simp [faceWordChain]
  | cons a w ih =>
    cases a with
    | none => exact ih
    | some p =>
      let u := axisWordEquiv f (faceKey p.val)
      have atomValid : ∀ a ∈ (atom p.val : FC L).support, legalFace a := by
        intro a ha
        have eq := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
        exact eq ▸ p.property
      have gradeWord := recode_faces_grade hL (atom p.val) atomValid
      have two : degree (faceKey p.val) = 2 := gradeWord (by
        rw [recode_atom]
        simp [atom])
      have hu := decodeBatchFace_single_lift hL u ((axisWordEquiv_degree f _).trans two)
      change recode faceKey (faceWordChain ([decodeBatchFace u] ++ w.map (relabelFaceSlot f))) = _
      rw [faceWordChain_append,map_add,hu,ih]
      simp only [faceWordChain,map_add,recode_atom]
      rfl

omit [NeZero L] in
theorem recode_axis_inverse (f : Equiv.Perm Axis) (C : Chain (Grid.Word L 4)) :
    recode (axisWordEquiv f.symm) (recode (axisWordEquiv f) C) = C := by
  change (C.mapDomain (axisWordEquiv f)).mapDomain (axisWordEquiv f.symm) = _
  rw [← Finsupp.mapDomain_comp]
  have h : (axisWordEquiv f.symm : Grid.Word L 4 → Grid.Word L 4) ∘ axisWordEquiv f = id := by
    funext w
    rw [← axisWordEquiv_symm]
    exact (axisWordEquiv f).symm_apply_apply w
  rw [h,Finsupp.mapDomain_id]

theorem framedRelabeledPrefix (hL : 5 ≤ L) (f : Equiv.Perm Axis) (w : FaceWord L) (t : ℕ) :
    framedMaskChain f (faceWordMask ((w.map (relabelFaceSlot f)).take t)) =
      d 4 (recode faceKey (faceWordChain (w.take t))) := by
  rw [← List.map_take,framedFaceWordMask_chain,relabelFaceWord_lift hL f,recode_axis_inverse]

def framedCylinderFaceWord (f : Equiv.Perm Axis) (origin : Vertex L) (o₀ o p : Fin L)
    (j k : ℕ) (E : Finset (Bond L)) (S : Fin L → Chain (Grid.Word L 3)) : FaceWord L :=
  (cylinderFaceWord (origin ∘ f) o₀ o p j k (framedMaskChain f E) S).map (relabelFaceSlot f)

theorem framedCylinderFaceWord_spec (hL : 5 ≤ L) (f : Equiv.Perm Axis) (origin : Vertex L) (o₀ o p : Fin L)
    (j k : ℕ) (hj : j < L) (hk : k < L) (tail : Fin 1 → Arc L)
    (E : Finset (Bond L)) (S : Fin L → Chain (Grid.Word L 3)) (H : ℕ)
    (input : CylinderSweepInput o p j k hj hk tail (framedMaskChain f E) S H)
    (fit : (j+k+1)*(5*H) ≤ L) (kind : PauliKind) :
    let w := framedCylinderFaceWord f origin o₀ o p j k E S
    (nativeFaceWord hL kind w).length = L^2 ∧ faceWordMask w = E ∧
      ∀ t, ((faceWordMask (w.take t)) \ E).card ≤ 20 * H := by
  intro w
  let base := cylinderFaceWord (origin ∘ f) o₀ o p j k (framedMaskChain f E) S
  have lengthEq : (nativeFaceWord hL kind w).length = (nativeFaceWord hL kind base).length := by
    change (base.map (relabelFaceSlot f) |>.map (Option.map (labelInSector hL kind))).length =
      (base.map (Option.map (labelInSector hL kind))).length
    simp
  refine ⟨lengthEq.trans (input.native_length _ o₀ fit hL kind),?_,?_⟩
  · apply framedMaskChain_injective hL f
    change framedMaskChain f (faceWordMask (base.map (relabelFaceSlot f))) = _
    rw [framedFaceWordMask_chain,relabelFaceWord_lift hL f,recode_axis_inverse]
    exact input.native_period_boundary hL _ o₀
  · intro t
    rw [← framedMaskChain_outside_count hL f]
    change ((framedMaskChain f (faceWordMask ((base.map (relabelFaceSlot f)).take t))).support \
      (framedMaskChain f E).support).card ≤ _
    rw [framedRelabeledPrefix hL f]
    exact input.native_prefix_outside hL _ o₀ t

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayFramedNativeSweep

-- P1 SOURCE PaperA.RelayLaneSweepScale block
/-
module

public import PaperA.RelayLaneNativeScan
public import PaperA.RelayCylinderSweepScale

/-! The logarithmic tube widths and the balanced station spacings of U
fit the discrete layer budget uniformly over the actual lane. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK.Torus PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def nativeScanBudget (L : ℕ) : ℕ := 60 * stationCount L

structure LaneSweepFits (lane : Lane L) (τ budget : ℕ) : Prop where
  wide : τ + 3 ≤ lane.b
  room : ∀ i : Fin (lane.M + 2), stageCylinderGap lane i + 2 * (lane.rho + (τ + 3)) + 1 < L
  fit : ∀ i : Fin (lane.M + 2), let B := stageSweepBox lane i τ (room i)
    ((B 0).width + (B 1).width + 1) * (5 * stageSweepCap lane i τ) ≤ L
  cap : ∀ i : Fin (lane.M + 2), 20 * stageSweepCap lane i τ ≤ budget

theorem stageCylinderGap_twice_le (lane : Lane L) (i : Fin (lane.M+2)) :
    2 * stageCylinderGap lane i ≤ L := by
  unfold stageCylinderGap
  split
  · exact lane.park_room
  · have step := lane.step_room
    split <;> omega

theorem stageSweepBox_room (lane : Lane L) (i : Fin (lane.M+2)) {τ : ℕ}
    (wide : τ + 3 ≤ lane.b) : stageCylinderGap lane i + 2 * (lane.rho + (τ+3)) + 1 < L := by
  have hg := stageCylinderGap_twice_le lane i
  have hs := lane.spectator_room
  omega

theorem stageSweepBox_width_le (lane : Lane L) (i : Fin (lane.M+2)) {τ : ℕ}
    (wide : τ + 3 ≤ lane.b) (room : stageCylinderGap lane i + 2 * (lane.rho + (τ+3)) + 1 < L) :
    let B := stageSweepBox lane i τ room
    (B 0).width + (B 1).width + 1 ≤ 10 * (lane.rho + lane.b + 1) := by
  have ⟨park,spectator,_⟩ := stageCylinderFrame_transverse lane.f
  let r := lane.rho + (τ+3)
  change ((if stageCylinderFrame lane.f 1 = stageCylinderDirection lane i then stageCylinderGap lane i else 0)+2*r) +
    ((if stageCylinderFrame lane.f 2 = stageCylinderDirection lane i then stageCylinderGap lane i else 0)+2*r) + 1 ≤ _
  rw [park,spectator]
  unfold stageCylinderDirection
  split
  · rename_i h
    rw [ite_eq_left rfl,ite_eq_right lane.f.spectator_ne_park]
    simp only [stageCylinderGap,h,ite_true]
    dsimp [r]
    omega
  · rw [ite_eq_right lane.f.park_ne_travel,ite_eq_right lane.f.spectator_ne_travel]
    dsimp [r]
    omega

omit [NeZero L] in
theorem nativeScanBudget_eventually :
    ∀ᶠ L : ℕ in atTop, (nativeScanBudget L : ℝ) ≤ 120 * Real.sqrt L := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  have one : 1 ≤ Real.sqrt (L : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by
    norm_num
    exact_mod_cast hL)
  have ceil := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (L : ℝ))).le
  unfold nativeScanBudget stationCount
  push_cast
  linarith only [one,ceil]

omit [NeZero L] in
theorem eventually_lane_sweep_fits (m : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (f : Directions) (a : Vertex L)
      (sizes : LaneSizes L (m+logRadius A L) (boxEdgeBound (logRadius A L)) (stationCount L) (logRadius A L)),
      LaneSweepFits (laneOfSizes f a sizes) (logRadius A L-1) (nativeScanBudget L) := by
  filter_upwards [eventually_cylinder_sweep_budget m hA,lane_dimension_estimate m hA] with L budget dimension
  intro _ f a sizes
  let h := logRadius A L
  let lane := laneOfSizes f a sizes
  let r := lane.rho + (h-1+3)
  have wide : h-1+3 ≤ lane.b := by
    have lower := four_radius_add_two_le_boxEdgeBound h
    have hp : 0 < h := sizes.radius_pos
    change h-1+3 ≤ boxEdgeBound h
    omega
  let room (i : Fin (lane.M+2)) := stageSweepBox_room lane i wide
  have radius : r ≤ m + h + boxEdgeBound h + 1 := by
    change (m+h) + (h-1+3) ≤ m+h+boxEdgeBound h+1
    have wide' : h-1+3 ≤ boxEdgeBound h := wide
    omega
  have fits (i : Fin (lane.M+2)) := by
    let B := stageSweepBox lane i (h-1) (room i)
    let g := stageCylinderGap lane i
    have gg : (g : ℝ) ≤ Real.sqrt L + 1 := by
      unfold g stageCylinderGap
      split
      · have d : 2 * ((m : ℝ) + h) + 3 * (boxEdgeBound h : ℝ) + 2 ≤ Real.sqrt (L : ℝ) / 4 := dimension
        change ((2 * (m+h) + 3 * boxEdgeBound h + 1 : ℕ) : ℝ) ≤ Real.sqrt L + 1
        push_cast
        linarith only [d,Real.sqrt_nonneg (L : ℝ)]
      · have step := station_step_le_sqrt_add_one L (i.val-1)
        rw [stationOffset_step,Nat.add_sub_cancel_left] at step
        exact step
    have width := stageSweepBox_width_le lane i wide (room i)
    have scaled := budget r g (B 0).width (B 1).width radius gg width
    change ((stageSweepCap lane i (h-1) : ℝ) ≤ 3 * Real.sqrt L) ∧
      ((B 0).width + (B 1).width + 1) * (5 * stageSweepCap lane i (h-1)) ≤ L at scaled
    exact scaled
  refine ⟨wide,room,fun i => (fits i).2,?_⟩
  intro i
  have cap := (fits i).1.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.sqrt (L : ℝ))) (by norm_num : (0 : ℝ) ≤ 3))
  have cap' : stageSweepCap lane i (h-1) ≤ 3 * stationCount L := by
    exact_mod_cast cap
  change 20 * stageSweepCap lane i (h-1) ≤ 60 * stationCount L
  omega

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLaneSweepScale

-- P1 SOURCE PaperA.RelayNativeScanPrefix block
/-
module

public import PaperA.RelayScanSlotTransport
public import PaperA.RelayScanPhase

/-! A legal face word induces an admissible scan-prefix mask in the
selected sector. The native X labels use the shifted dual face map. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical
open PaperA.Cubical.Grid
open PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

abbrev FaceWord (L : ℕ) [NeZero L] := List (Option {f : Face (Fin L) // legalFace f})

def faceWordChain : FaceWord L → FC L
  | [] => 0
  | none :: rest => faceWordChain rest
  | some f :: rest => atom f.val + faceWordChain rest

def faceWordMask (word : FaceWord L) : Finset (Bond L) :=
  edgeSupport fun e => boundary₂ (faceWordChain word) e.val

theorem faceWordChain_legal (word : FaceWord L) : ∀ p ∈ (faceWordChain word).support, legalFace p := by
  induction word with
  | nil => simp [faceWordChain]
  | cons step rest ih =>
    cases step with
    | none => exact ih
    | some f =>
      intro p hp
      obtain here | old := Finset.mem_union.mp (Finsupp.support_add hp)
      · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset here)
        exact f.property
      · exact ih p old

theorem faceWordMask_encoding (word : FaceWord L) :
    edgeEncoding (edgeBits (faceWordMask word)) = boundary₂ (faceWordChain word) := by
  rw [faceWordMask,edgeBits_edgeSupport]
  exact all_legal_chains _ (boundary₂_valid_of_faces (faceWordChain_legal word))

theorem faceWordMask_physical (word : FaceWord L) : physical (edgeBits (faceWordMask word)) := by
  exact ⟨faceWordChain word,faceWordChain_legal word,(faceWordMask_encoding word).symm⟩

theorem faceWordMask_end_eq (word : FaceWord L) (E : Finset (Bond L))
    (ends : boundary₂ (faceWordChain word) = edgeEncoding (edgeBits E)) : faceWordMask word = E := by
  unfold faceWordMask
  rw [ends,show (fun e : Bond L => edgeEncoding (edgeBits E) e.val) = edgeBits E from
    funext (edgeEncoding_read (edgeBits E)),edgeSupport_edgeBits]

def labelInSector (hL : 5 ≤ L) (kind : PauliKind) (f : {p : Face (Fin L) // legalFace p}) :
    SingleFaceLabel L :=
  match kind with
  | .z => ⟨.z,f.val,f.property⟩
  | .x => ⟨.x,(dualToPhysicalFace hL f).val,(dualToPhysicalFace hL f).property⟩

def nativeFaceWord (hL : 5 ≤ L) (kind : PauliKind) (word : FaceWord L) : Word L :=
  word.map (Option.map (labelInSector hL kind))

theorem labelInSector_delta (hL : 5 ≤ L) (kind : PauliKind) (f : {p : Face (Fin L) // legalFace p}) :
    singleFaceSyndromeDelta hL (labelInSector hL kind f) =
      match kind with
      | .z => (boundaryFace f.val,0)
      | .x => (0,boundaryFace f.val) := by
  cases kind <;> simp [labelInSector,singleFaceSyndromeDelta]

theorem nativeFaceWord_endState (hL : 5 ≤ L) (kind : PauliKind) (s : Syndrome (L := L)) (word : FaceWord L) :
    (endState hL s (nativeFaceWord hL kind word)).val =
      s.val + (match kind with
      | .z => (boundary₂ (faceWordChain word),0)
      | .x => (0,boundary₂ (faceWordChain word))) := by
  induction word generalizing s with
  | nil => cases kind <;> simp [nativeFaceWord,endState,faceWordChain]
  | cons step rest ih =>
    cases step with
    | none => exact ih s
    | some f =>
      change (endState hL (updateSyndrome hL (labelInSector hL kind f) s)
        (nativeFaceWord hL kind rest)).val = _
      rw [ih]
      change s.val + singleFaceSyndromeDelta hL (labelInSector hL kind f) + _ = _
      rw [labelInSector_delta]
      have atomBoundary : boundary₂ (atom f.val) = boundaryFace f.val := by simp [boundary₂,atom]
      cases kind <;> simp [faceWordChain,map_add,atomBoundary,add_assoc]

theorem faceWordMask_inside (word : FaceWord L) (U : Set (Vertex L))
    (contained : ∀ f, some f ∈ word → ∀ v, corner f.val.shape v → v ∈ U) :
    ∀ e ∈ faceWordMask word, Inside (graph L) U e := by
  have support : ∀ e ∈ (boundary₂ (faceWordChain word)).support, ∀ v, corner e.shape v → v ∈ U := by
    induction word with
    | nil => simp [faceWordChain]
    | cons step rest ih =>
      have smaller : ∀ f, some f ∈ rest → ∀ v, corner f.val.shape v → v ∈ U :=
        fun f hf => contained f (List.mem_cons_of_mem _ hf)
      cases step with
      | none => exact ih smaller
      | some f =>
        intro e he v hv
        have atomBoundary : boundary₂ (atom f.val) = boundaryFace f.val := by simp [boundary₂,atom]
        simp only [faceWordChain,map_add,atomBoundary] at he
        obtain here | old := Finset.mem_union.mp (Finsupp.support_add he)
        · exact contained f List.mem_cons_self v (boundary_corners _ here v hv)
        · exact ih smaller e old v hv
  intro e he
  have himage : e.val ∈ (boundary₂ (faceWordChain word)).support :=
    Finsupp.mem_support_iff.mpr ((mem_edgeSupport
      (s := fun b : Bond L => boundary₂ (faceWordChain word) b.val)).mp he)
  exact ⟨support e.val himage _ (fun _ => Or.inl rfl),support e.val himage _ (fun _ => Or.inr rfl)⟩

theorem scanPrefix_of_faceWord (lane : Lane L) (τ : ℕ) (i : Fin (lane.M + 2))
    (budget : ℕ) (word : Finset (Bond L) → FaceWord L)
    (excess : ∀ t, lane.densityDomain τ t →
      let s := lane.run i.val t
      let D := faceWordMask (word (scanDifference s.1 (s.2 i)))
      (unexchanged D (selected (graph L) (s.1,s.2 i) (lane.activeTubes i.val))).card ≤ budget)
    (band : ∀ t, lane.densityDomain τ t → i.val ≠ 0 → i.val ≠ lane.M + 1 →
      let s := lane.run i.val t
      ∀ f, some f ∈ word (scanDifference s.1 (s.2 i)) →
        ∀ v, corner f.val.shape v → v ∈ lane.scanBand) :
    ScanPrefix lane τ i budget (faceWordMask ∘ word) := by
  refine ⟨fun _ _ => faceWordMask_physical _,excess,?_⟩
  intro t d relayBefore relayAfter
  exact faceWordMask_inside _ _ (band t d relayBefore relayAfter)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayNativeScanPrefix

-- P1 SOURCE PaperA.RelayPairDeletion block
/-
module

public import PaperA.RelayActiveFailure

/-! The finite deletion rectangle in the separated winding-pair estimate.
The same four edge-deletion activities are used in both ensembles. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

section Deletion
variable {V E : Type*} [Fintype V] [Fintype E]

def deletionRectangle (z z₁ z₂ z₁₂ : ℝ) : ℝ := z₁₂ * z / (z₁ * z₂)

def nullDeletionRectangle (G : Graph V E) (x : E → ℝ)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (P : Finset E × Finset E) : ℝ :=
  deletionRectangle (nullPartition G x W)
    (nullPartition G (cavityActivity (cavity G P.1) x) W)
    (nullPartition G (cavityActivity (cavity G P.2) x) W)
    (nullPartition G (cavityActivity (cavity G (unionEdges P)) x) W)

def evenDeletionRectangle (G : Graph V E) (x : E → ℝ) (P : Finset E × Finset E) : ℝ :=
  deletionRectangle (sourceSum G x 0)
    (sourceSum G (cavityActivity (cavity G P.1) x) 0)
    (sourceSum G (cavityActivity (cavity G P.2) x) 0)
    (sourceSum G (cavityActivity (cavity G (unionEdges P)) x) 0)

def oneMarkSummand (G : Graph V E) (x : E → ℝ)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) (A : Finset E) : ℝ :=
  sourceWeight x A * nullPartition G (cavityActivity (cavity G A) x) W /
    nullPartition G x W

theorem nullPartition_le_sourceSum (G : Graph V E) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (W : Bits E →ₗ[Bit] Bits (Fin 4)) : nullPartition G x W ≤ sourceSum G x 0 := by
  rw [← sum_sourcePoint G x 0]
  unfold nullPartition
  apply Finset.sum_le_sum
  intro A _
  unfold nullPoint
  split
  · exact le_rfl
  · exact sourcePoint_nonneg G hx _ _

omit [Fintype V] in
theorem cavityActivity_unit (G : Graph V E) {x : E → ℝ}
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (A : Finset E) (e : E) :
    0 ≤ cavityActivity (cavity G A) x e ∧ cavityActivity (cavity G A) x e ≤ 1 := by
  unfold cavityActivity
  split
  · exact hx e
  · norm_num

theorem deletionRectangle_compare {z z₁ z₂ z₁₂ e e₁ e₂ e₁₂ : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hn₀ : e / 16 ≤ z ∧ z ≤ e) (hn₁ : e₁ / 16 ≤ z₁ ∧ z₁ ≤ e₁)
    (hn₂ : e₂ / 16 ≤ z₂ ∧ z₂ ≤ e₂) (hn₁₂ : e₁₂ / 16 ≤ z₁₂ ∧ z₁₂ ≤ e₁₂)
    (he : 0 ≤ e) (he₁₂ : 0 ≤ e₁₂) :
    deletionRectangle e e₁ e₂ e₁₂ / 256 ≤ deletionRectangle z z₁ z₂ z₁₂ ∧
      deletionRectangle z z₁ z₂ z₁₂ ≤ 256 * deletionRectangle e e₁ e₂ e₁₂ := by
  have zp : 0 ≤ z := (by positivity : 0 ≤ e / 16).trans hn₀.1
  have ern := mul_nonneg he₁₂ he
  have zn := mul_nonneg ((by positivity : 0 ≤ e₁₂ / 16).trans hn₁₂.1) zp
  have lowN : e₁₂ * e / 256 ≤ z₁₂ * z := by
    calc
      _ = (e₁₂ / 16) * (e / 16) := by ring
      _ ≤ _ := mul_le_mul hn₁₂.1 hn₀.1 (by positivity) ((by positivity : 0 ≤ e₁₂ / 16).trans hn₁₂.1)
  have highN : z₁₂ * z ≤ e₁₂ * e := mul_le_mul hn₁₂.2 hn₀.2 zp he₁₂
  have lowD : (e₁ * e₂) / 256 ≤ z₁ * z₂ := by
    calc
      _ = (e₁ / 16) * (e₂ / 16) := by ring
      _ ≤ _ := mul_le_mul hn₁.1 hn₂.1 (by positivity) hz₁.le
  have highD : z₁ * z₂ ≤ e₁ * e₂ := mul_le_mul hn₁.2 hn₂.2 hz₂.le he₁.le
  unfold deletionRectangle
  constructor
  · calc
      _ = (e₁₂ * e / 256) / (e₁ * e₂) := by ring
      _ ≤ (z₁₂ * z) / (e₁ * e₂) := div_le_div_of_nonneg_right lowN (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left zn (by positivity) highD
  · calc
      _ ≤ (e₁₂ * e) / (z₁ * z₂) := div_le_div_of_nonneg_right highN (by positivity)
      _ ≤ (e₁₂ * e) / ((e₁ * e₂) / 256) := div_le_div_of_nonneg_left ern (by positivity) lowD
      _ = _ := by ring

theorem null_even_deletion_rectangle (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (W : Bits E →ₗ[Bit] Bits (Fin 4))
    (P : Finset E × Finset E) :
    evenDeletionRectangle G x P / 256 ≤ nullDeletionRectangle G x W P ∧
      nullDeletionRectangle G x W P ≤ 256 * evenDeletionRectangle G x P := by
  have interval (y : E → ℝ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1) :
      sourceSum G y 0 / 16 ≤ nullPartition G y W ∧ nullPartition G y W ≤ sourceSum G y 0 :=
    ⟨nullPartition_lower G y hy W,nullPartition_le_sourceSum G (fun e => (hy e).1) W⟩
  have cp (A : Finset E) := cavityActivity_unit G hx A
  exact deletionRectangle_compare
    (nullPartition_pos G (fun e => (cp P.1 e).1) W)
    (nullPartition_pos G (fun e => (cp P.2 e).1) W)
    (sourceSum_zero_pos G _ (fun e => (cp P.1 e).1))
    (sourceSum_zero_pos G _ (fun e => (cp P.2 e).1))
    (interval x hx) (interval _ (cp P.1)) (interval _ (cp P.2)) (interval _ (cp (unionEdges P)))
    (sourceSum_zero_pos G _ (fun e => (hx e).1)).le
    (sourceSum_zero_pos G _ (fun e => (cp (unionEdges P) e).1)).le

omit [Fintype V] in
theorem pair_mark_probability_eq_rectangle (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (W : Bits E →ₗ[Bit] Bits (Fin 4))
    (P : Finset E × Finset E) (disj : Disjoint P.1 P.2)
    (n : NullSubgraph G W (markUnion (pairFamily P)))
    (whole : HasMarks G (pairFamily P) (markUnion (pairFamily P))) :
    eventMass (nullSubgraphLaw G x W) (HasMarks G (pairFamily P)) =
      oneMarkSummand G x W P.1 * oneMarkSummand G x W P.2 * nullDeletionRectangle G x W P := by
  have raw := marked_raw_mass_factor G W (pairFamily P) n whole x (fun _ => True)
  simp only [and_true, eventMass, ite_true] at raw
  have raw' : eventMass (nullPoint G x W) (HasMarks G (pairFamily P)) =
      sourceWeight x (markUnion (pairFamily P)) *
        nullPartition G (cavityActivity (cavity G (markUnion (pairFamily P))) x) W := raw
  have marks : markUnion (pairFamily P) = unionEdges P := markUnion_two P.1 P.2
  have weight : sourceWeight x (unionEdges P) = sourceWeight x P.1 * sourceWeight x P.2 := by
    unfold sourceWeight
    exact Finset.prod_union disj
  unfold nullSubgraphLaw oneMarkSummand nullDeletionRectangle deletionRectangle
  rw [eventMass_div,raw',marks,weight]
  have zne : nullPartition G x W ≠ 0 := (nullPartition_pos G hx W).ne'
  have zcne (A : Finset E) : nullPartition G (cavityActivity (cavity G A) x) W ≠ 0 :=
    (nullPartition_pos G (cavityActivity_nonneg _ hx) W).ne'
  field_simp [zne,zcne]

end Deletion

variable {L : ℕ} [NeZero L]

theorem pairType_mass_le_pairMarkSum (hL : 5 ≤ L) {x : ℝ} (hx : 0 ≤ x)
    {U W : Set (Vertex L)} {wind : Bits (Fin 4)} (apart : Disjoint U W) :
    eventMass (sectorLaw L x) (PairType U W wind) ≤ pairMarkSum x U W wind := by
  have restrict : eventMass (sectorLaw L x) (PairType U W wind) =
      eventMass (sectorLaw L x) (fun X => physical (edgeBits X) ∧ PairType U W wind X) := by
    unfold eventMass
    apply Finset.sum_congr rfl
    intro X _
    by_cases hphys : physical (edgeBits X)
    · simp [hphys]
    · simp [hphys,sectorLaw_zero_of_not_physical hL x X hphys]
  rw [restrict]
  exact eventMass_le_sum (sectorLaw_nonneg L hx) (pairCatalogue U W wind) _
    (fun P => HasMarks (graph L) (pairFamily P)) (fun X h => by
      obtain ⟨phys,⟨a,b⟩⟩ := h
      exact ⟨(a.edges,b.edges),tube_components_in_catalogue hL apart phys a b,
        has_pair_marks (P := (a.edges,b.edges)) a.whole b.whole⟩)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayPairDeletion
