module

public import PaperA.GibbsRegionalLifetime
public import PaperA.NativeOrderedPaper

/-!
# V.3 · Worst lifetime over the normalized finite-range bath class

Paper label: univ:cor:inf.

Checked Lean declarations:
- `PaperA.GibbsRegional.worst_class_log_lifetime_linear`
- `PaperA.Ising.Xi.native_paper_normalized_worst_lifetime`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKSurfaceHalfBoxCoordinates block
/-
module

public import PaperA.FKSurfaceHalfBox
public import PaperA.FKGraphRelabel

/-! The half-box in normalized coordinates and its exact geometric
identification with a translated or reflected half-box in the rectangle. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.FK.LocalArmDensity PaperA.NativeCellGap

/-- Side lengths before adding the final vertex. -/
def halfBoxWidth (k : ℕ) (j : Axis) : ℕ :=
  if j = Fin.last 3 then k else 2*k

abbrev HalfBoxVertex (k : ℕ) := (j : Axis) → Fin (halfBoxWidth k j+1)

abbrev HalfBoxBond (k : ℕ) :=
  {a : Axis × HalfBoxVertex k // (a.2 a.1).val < halfBoxWidth k a.1}

def halfBoxGraph (k : ℕ) : Graph (HalfBoxVertex k) (HalfBoxBond k) where
  src e := e.val.2
  dst e := Function.update e.val.2 e.val.1 ⟨(e.val.2 e.val.1).val+1,by
    have := e.property
    omega⟩

theorem halfBoxGraph_step {k : ℕ} (e : HalfBoxBond k) (j : Axis) :
    (((halfBoxGraph k).dst e) j).val =
      (((halfBoxGraph k).src e) j).val + if j = e.val.1 then 1 else 0 := by
  by_cases eq : j = e.val.1
  · subst j
    simp [halfBoxGraph]
  · simp [halfBoxGraph,eq,Function.update_of_ne]

variable {T L d : ℕ}

/-- The normalized patch fits tangentially in the rectangle and its back
lies strictly before the opposite end face. -/
structure SurfaceHalfBoxFits (u : SurfaceVertex T L d) (k : ℕ) : Prop where
  tangential_le : L ≤ T
  normal_le : d ≤ T
  depth_le : k ≤ d
  clearance : ∀ j : Fin 3,
    T-L+k ≤ (u.val j.castSucc).val ∧ (u.val j.castSucc).val+k ≤ T+L

def surfaceHalfBoxMin (u : SurfaceVertex T L d) (k : ℕ) (upper : Bool) (j : Axis) : ℕ :=
  if j = Fin.last 3 then (if upper then T+d-k else T-d) else (u.val j).val-k

theorem surfaceHalfBoxInterval (u : SurfaceVertex T L d) (k : ℕ)
    (fits : SurfaceHalfBoxFits u k) (upper : Bool) (j : Axis) :
    let a := surfaceHalfBoxMin u k upper j
    let b := a + halfBoxWidth k j
    (if j = Fin.last 3 then T-d else T-L) ≤ a ∧
      b ≤ (if j = Fin.last 3 then T+d else T+L) := by
  induction j using Fin.lastCases with
  | last =>
    have depth := fits.depth_le
    have size := fits.normal_le
    cases upper <;> simp only [surfaceHalfBoxMin,halfBoxWidth,ite_true,Bool.false_eq_true,ite_false] <;> omega
  | cast j =>
    have space := fits.clearance j
    simp only [surfaceHalfBoxMin,halfBoxWidth,Fin.castSucc_ne_last,ite_false]
    omega

theorem surfaceHalfBox_interval_iff {u : SurfaceVertex T L d} {k : ℕ}
    (fits : SurfaceHalfBoxFits u k) (upper : Bool) (v : SurfaceVertex T L d) :
    surfaceHalfBoxInside u k upper v ↔ ∀ j,
      surfaceHalfBoxMin u k upper j ≤ (v.val j).val ∧
      (v.val j).val ≤ surfaceHalfBoxMin u k upper j + halfBoxWidth k j := by
  have depth := fits.depth_le
  have size := fits.normal_le
  have tan (j : Fin 3) : nearPort k (u.val j.castSucc).val (v.val j.castSucc).val ↔
      surfaceHalfBoxMin u k upper j.castSucc ≤ (v.val j.castSucc).val ∧
      (v.val j.castSucc).val ≤ surfaceHalfBoxMin u k upper j.castSucc + halfBoxWidth k j.castSucc := by
    have space := fits.clearance j
    simp only [nearPort,surfaceHalfBoxMin,halfBoxWidth,Fin.castSucc_ne_last,ite_false]
    omega
  have norm : (if upper then T+d-k ≤ (v.val (Fin.last 3)).val
      else (v.val (Fin.last 3)).val ≤ T-d+k) ↔
      surfaceHalfBoxMin u k upper (Fin.last 3) ≤ (v.val (Fin.last 3)).val ∧
      (v.val (Fin.last 3)).val ≤ surfaceHalfBoxMin u k upper (Fin.last 3) + halfBoxWidth k (Fin.last 3) := by
    have h := v.property (Fin.last 3)
    change nearPort d T (v.val (Fin.last 3)).val at h
    unfold nearPort at h
    cases upper <;> simp only [surfaceHalfBoxMin,halfBoxWidth,ite_true,Bool.false_eq_true,ite_false] <;> omega
  constructor
  · intro inside j
    induction j using Fin.lastCases with
    | last => exact norm.mp inside.2
    | cast j => exact (tan j).mp (inside.1 j)
  · intro box
    exact ⟨fun j => (tan j).mpr (box j.castSucc),norm.mpr (box (Fin.last 3))⟩

def surfaceHalfBoxReflect (upper : Bool) (j : Axis) : Prop :=
  upper = true ∧ j = Fin.last 3

def halfBoxPosition (k : ℕ) (upper : Bool) (j : Axis) (x : ℕ) : ℕ :=
  if surfaceHalfBoxReflect upper j then halfBoxWidth k j-x else x

theorem halfBoxPosition_le {k : ℕ} (upper : Bool) {j : Axis} {x : ℕ}
    (hx : x ≤ halfBoxWidth k j) : halfBoxPosition k upper j x ≤ halfBoxWidth k j := by
  unfold halfBoxPosition
  split <;> omega

theorem halfBoxPosition_position {k : ℕ} (upper : Bool) {j : Axis} {x : ℕ}
    (hx : x ≤ halfBoxWidth k j) :
    halfBoxPosition k upper j (halfBoxPosition k upper j x) = x := by
  by_cases h : surfaceHalfBoxReflect upper j
  · simp only [halfBoxPosition,h,ite_true]
    omega
  · simp only [halfBoxPosition,h,ite_false]

/-- Shift tangential coordinates and reflect the normal coordinate at the
upper end, so inward distance always starts at zero. -/
def surfaceHalfBoxVertexEquiv {u : SurfaceVertex T L d} {k : ℕ}
    (fits : SurfaceHalfBoxFits u k) (upper : Bool) :
    HalfBoxVertex k ≃ SurfaceHalfBoxVertex u k upper := by
  let a := surfaceHalfBoxMin u k upper
  let pos := halfBoxPosition k upper
  have bound (j : Axis) (x : HalfBoxVertex k) : pos j (x j).val ≤ halfBoxWidth k j :=
    halfBoxPosition_le upper (Nat.le_of_lt_succ (x j).isLt)
  let lift (x : HalfBoxVertex k) : BoxVertex T := fun j =>
    ⟨a j + pos j (x j).val, by
      have lim := (surfaceHalfBoxInterval u k fits upper j).2
      have h := bound j x
      have hL := fits.tangential_le
      have hd := fits.normal_le
      change a j + halfBoxWidth k j ≤ (if j = Fin.last 3 then T+d else T+L) at lim
      split at lim <;> omega⟩
  let liftInside (x : HalfBoxVertex k) : SurfaceVertex T L d := ⟨lift x,by
    intro j
    have lo := (surfaceHalfBoxInterval u k fits upper j).1
    have hi := (surfaceHalfBoxInterval u k fits upper j).2
    have h := bound j x
    have hL := fits.tangential_le
    have hd := fits.normal_le
    change (if j = Fin.last 3 then T-d else T-L) ≤ a j at lo
    change a j + halfBoxWidth k j ≤ (if j = Fin.last 3 then T+d else T+L) at hi
    change nearPort (if j = Fin.last 3 then d else L) T (a j + pos j (x j).val)
    unfold nearPort
    by_cases hj : j = Fin.last 3 <;> simp only [hj,ite_true,ite_false] at lo hi h ⊢ <;> omega⟩
  let forward (x : HalfBoxVertex k) : SurfaceHalfBoxVertex u k upper := ⟨liftInside x,by
    apply (surfaceHalfBox_interval_iff fits upper _).2
    intro j
    change a j ≤ a j + pos j (x j).val ∧ a j + pos j (x j).val ≤ a j + halfBoxWidth k j
    exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (bound j x) _⟩⟩
  let backward (x : SurfaceHalfBoxVertex u k upper) : HalfBoxVertex k := fun j =>
    let h := (surfaceHalfBox_interval_iff fits upper x.val).mp x.property j
    ⟨pos j ((x.val.val j).val-a j),by
      have hi := h.2
      change (x.val.val j).val ≤ a j + halfBoxWidth k j at hi
      exact Nat.lt_succ_of_le (halfBoxPosition_le upper (by omega))⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro x
    funext j
    apply Fin.ext
    change pos j (a j + pos j (x j).val-a j) = (x j).val
    dsimp only [pos]
    rw [Nat.add_sub_cancel_left,halfBoxPosition_position upper (Nat.le_of_lt_succ (x j).isLt)]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    funext j
    apply Fin.ext
    have h := (surfaceHalfBox_interval_iff fits upper x.val).mp x.property j
    change a j ≤ (x.val.val j).val ∧ (x.val.val j).val ≤ a j + halfBoxWidth k j at h
    change a j + pos j (pos j ((x.val.val j).val-a j)) = _
    dsimp only [pos]
    rw [halfBoxPosition_position upper (by omega),Nat.add_sub_of_le h.1]

theorem surfaceHalfBoxVertexEquiv_coord {u : SurfaceVertex T L d} {k : ℕ}
    (fits : SurfaceHalfBoxFits u k) (upper : Bool) (x : HalfBoxVertex k) (j : Axis) :
    (((surfaceHalfBoxVertexEquiv fits upper x).val.val j).val) =
      surfaceHalfBoxMin u k upper j + halfBoxPosition k upper j (x j).val := rfl

theorem surfaceHalfBox_step_iff {u : SurfaceVertex T L d} {k : ℕ}
    (fits : SurfaceHalfBoxFits u k) (upper : Bool) (a : Axis) (x y : HalfBoxVertex k) :
    (∀ j, (y j).val = (x j).val + if j = a then 1 else 0) ↔
      ∀ j, (((surfaceHalfBoxVertexEquiv fits upper
          (if surfaceHalfBoxReflect upper a then x else y)).val.val j).val) =
        (((surfaceHalfBoxVertexEquiv fits upper
          (if surfaceHalfBoxReflect upper a then y else x)).val.val j).val) + if j = a then 1 else 0 := by
  have coord (j : Axis) :
      ((y j).val = (x j).val + if j = a then 1 else 0) ↔
      (((surfaceHalfBoxVertexEquiv fits upper
          (if surfaceHalfBoxReflect upper a then x else y)).val.val j).val) =
        (((surfaceHalfBoxVertexEquiv fits upper
          (if surfaceHalfBoxReflect upper a then y else x)).val.val j).val) + if j = a then 1 else 0 := by
    have bx : (x j).val ≤ halfBoxWidth k j := Nat.le_of_lt_succ (x j).isLt
    have byy : (y j).val ≤ halfBoxWidth k j := Nat.le_of_lt_succ (y j).isLt
    simp only [surfaceHalfBoxVertexEquiv_coord,halfBoxPosition]
    by_cases same : j = a
    · subst j
      by_cases refl : surfaceHalfBoxReflect upper a <;> simp only [refl,ite_true,ite_false] <;> omega
    · by_cases refl : surfaceHalfBoxReflect upper a <;> by_cases rj : surfaceHalfBoxReflect upper j <;>
        simp only [refl,rj,same,ite_true,ite_false] <;> omega
  exact forall_congr' coord

/-- Transport a normalized edge with the orientation recovered from its axis. -/
def surfaceHalfBoxPhysicalBond {u : SurfaceVertex T L d} {k : ℕ}
    (fits : SurfaceHalfBoxFits u k) (upper : Bool) (e : HalfBoxBond k) :
    {f : SurfaceHalfBoxBond u k upper //
      f.val.val.val.1 = e.val.1 ∧
        (surfaceHalfBoxGraph u k upper).src f = surfaceHalfBoxVertexEquiv fits upper
          (if surfaceHalfBoxReflect upper e.val.1 then (halfBoxGraph k).dst e else (halfBoxGraph k).src e) ∧
        (surfaceHalfBoxGraph u k upper).dst f = surfaceHalfBoxVertexEquiv fits upper
          (if surfaceHalfBoxReflect upper e.val.1 then (halfBoxGraph k).src e else (halfBoxGraph k).dst e)} := by
  let G := halfBoxGraph k
  let m := surfaceHalfBoxVertexEquiv fits upper
  let a := e.val.1
  let x := m (if surfaceHalfBoxReflect upper a then G.dst e else G.src e)
  let y := m (if surfaceHalfBoxReflect upper a then G.src e else G.dst e)
  have step (j : Axis) : (y.val.val j).val = (x.val.val j).val + if j = a then 1 else 0 :=
    (surfaceHalfBox_step_iff fits upper a (G.src e) (G.dst e)).mp (halfBoxGraph_step e) j
  let b : BoxBond T := ⟨(a,x.val.val),by
    have h := step a
    have bound := (y.val.val a).isLt
    rw [ite_eq_left rfl] at h
    change (x.val.val a).val < 2*T
    omega⟩
  have dst : (boxGraph T).dst b = y.val.val := by
    funext j
    apply Fin.ext
    rw [boxGraph_dst_val,step]
  let f : SurfaceBond T L d := ⟨b,x.val.property,dst ▸ y.val.property⟩
  have dst' : (surfaceRectangleGraph T L d).dst f = y.val := Subtype.ext dst
  let g : SurfaceHalfBoxBond u k upper := ⟨f,x.property,dst' ▸ y.property⟩
  exact ⟨g,rfl,rfl,Subtype.ext dst'⟩

theorem halfBoxBond_injective {k : ℕ} {e f : HalfBoxBond k} (axis : e.val.1 = f.val.1)
    (src : (halfBoxGraph k).src e = (halfBoxGraph k).src f) : e = f :=
  Subtype.ext (Prod.ext axis src)

theorem halfBoxBond_injective_of_dst {k : ℕ} {e f : HalfBoxBond k} (axis : e.val.1 = f.val.1)
    (dst : (halfBoxGraph k).dst e = (halfBoxGraph k).dst f) : e = f := by
  apply halfBoxBond_injective axis
  funext j
  apply Fin.ext
  have eq := congrArg (fun v : HalfBoxVertex k => (v j).val) dst
  simp only [halfBoxGraph_step,axis] at eq
  exact Nat.add_right_cancel eq

/-- Exact, orientation-independent correspondence between normalized and
physical labels. The reflection changes only the orientation of normal bonds. -/
def surfaceHalfBoxRelabel {u : SurfaceVertex T L d} {k : ℕ}
    (fits : SurfaceHalfBoxFits u k) (upper : Bool) :
    GraphRelabel (halfBoxGraph k) (surfaceHalfBoxGraph u k upper) := by
  let G := halfBoxGraph k
  let H := surfaceHalfBoxGraph u k upper
  let m := surfaceHalfBoxVertexEquiv fits upper
  let code (e : HalfBoxBond k) := (surfaceHalfBoxPhysicalBond fits upper e).val
  have axis (e : HalfBoxBond k) : (code e).val.val.val.1 = e.val.1 :=
    (surfaceHalfBoxPhysicalBond fits upper e).property.1
  have src (e : HalfBoxBond k) : H.src (code e) = m
      (if surfaceHalfBoxReflect upper e.val.1 then G.dst e else G.src e) :=
    (surfaceHalfBoxPhysicalBond fits upper e).property.2.1
  have dst (e : HalfBoxBond k) : H.dst (code e) = m
      (if surfaceHalfBoxReflect upper e.val.1 then G.src e else G.dst e) :=
    (surfaceHalfBoxPhysicalBond fits upper e).property.2.2
  have inj : Function.Injective code := by
    intro e f eq
    have same := (axis e).symm.trans ((congrArg (fun b : SurfaceHalfBoxBond u k upper =>
      b.val.val.val.1) eq).trans (axis f))
    have s := congrArg H.src eq
    rw [src,src,same] at s
    by_cases h : surfaceHalfBoxReflect upper f.val.1
    · exact halfBoxBond_injective_of_dst same (m.injective (by simpa only [h,ite_true] using s))
    · exact halfBoxBond_injective same (m.injective (by simpa only [h,ite_false] using s))
  have surj : Function.Surjective code := by
    intro f
    let a := f.val.val.val.1
    let p := m.symm (H.src f)
    let q := m.symm (H.dst f)
    let x := if surfaceHalfBoxReflect upper a then q else p
    let y := if surfaceHalfBoxReflect upper a then p else q
    have hs : m (if surfaceHalfBoxReflect upper a then y else x) = H.src f := by
      by_cases h : surfaceHalfBoxReflect upper a <;> simp only [h,ite_true,ite_false,x,y,p,m.apply_symm_apply]
    have ht : m (if surfaceHalfBoxReflect upper a then x else y) = H.dst f := by
      by_cases h : surfaceHalfBoxReflect upper a <;> simp only [h,ite_true,ite_false,x,y,q,m.apply_symm_apply]
    have step : ∀ j, (y j).val = (x j).val + if j = a then 1 else 0 := by
      apply (surfaceHalfBox_step_iff fits upper a x y).mpr
      intro j
      change ((m (if surfaceHalfBoxReflect upper a then x else y)).val.val j).val =
        ((m (if surfaceHalfBoxReflect upper a then y else x)).val.val j).val + if j = a then 1 else 0
      rw [hs,ht]
      exact boxGraph_dst_val T f.val.val j
    let e : HalfBoxBond k := ⟨(a,x),by
      have h := step a
      have limit := (y a).isLt
      rw [ite_eq_left rfl] at h
      change (x a).val < halfBoxWidth k a
      omega⟩
    have new_dst : G.dst e = y := by
      funext j
      apply Fin.ext
      rw [halfBoxGraph_step,step]
      rfl
    have new_src : H.src (code e) = H.src f := by
      rw [src,new_dst]
      exact hs
    refine ⟨e, Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (axis e) ?_)))⟩
    exact congrArg (fun v : SurfaceHalfBoxVertex u k upper => v.val.val) new_src
  let edge := Equiv.ofBijective code ⟨inj,surj⟩
  refine ⟨m,edge,fun e => ?_⟩
  change (H.src (code e) = m (G.src e) ∧ H.dst (code e) = m (G.dst e)) ∨
    (H.src (code e) = m (G.dst e) ∧ H.dst (code e) = m (G.src e))
  by_cases h : surfaceHalfBoxReflect upper e.val.1
  · exact Or.inr ⟨by simpa only [h,ite_true] using src e,by simpa only [h,ite_true] using dst e⟩
  · exact Or.inl ⟨by simpa only [h,ite_false] using src e,by simpa only [h,ite_false] using dst e⟩

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKSurfaceHalfBoxCoordinates

-- P1 SOURCE PaperA.FKSurfaceWiredRectangle block
/-
module

public import PaperA.FKBoundaryCollapse
public import PaperA.FKSurfaceFaceBonds
public import PaperA.FKSurfaceTransfer

/-! Mixed and fully wired laws on the actual surface-tension rectangle. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.FK.LocalArmDensity PaperA.NativeCellGap
open MeasureTheory Set

theorem surfaceInRectangle_mono {T L a b : ℕ} (h : a ≤ b) {v : BoxVertex T}
    (inside : surfaceInRectangle T L a v) : surfaceInRectangle T L b v := by
  intro j
  have fits := inside j
  by_cases normal : j = Fin.last 3
  · simp only [normal,ite_true] at fits ⊢
    unfold nearPort at fits ⊢
    exact ⟨by omega,by omega⟩
  · simpa only [normal,ite_false] using fits

/-- Nested rectangles retain the actual edge and vertex labels. -/
def surfaceNestedEmbedding (T L : ℕ) {a b : ℕ} (h : a ≤ b) :
    (surfaceRectangleGraph T L a).Embedding (surfaceRectangleGraph T L b) where
  vertex := ⟨fun v => ⟨v.val,surfaceInRectangle_mono h v.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun v : SurfaceVertex T L b => v.val) he)⟩
  edge := ⟨fun e => ⟨e.val,surfaceInRectangle_mono h e.property.1,
      surfaceInRectangle_mono h e.property.2⟩,
    fun _ _ he => Subtype.ext (congrArg (fun e : SurfaceBond T L b => e.val) he)⟩
  src_eq _ := rfl
  dst_eq _ := rfl

def surfaceNormalBoundary (T L d : ℕ) (v : SurfaceVertex T L d) : Prop :=
  surfaceNormalFace T d false v.val ∨ surfaceNormalFace T d true v.val

def surfaceFaceRoot (T L d : ℕ) (hd : d ≤ T) (upper : Bool) : SurfaceVertex T L d :=
  ⟨Function.update (center T) (Fin.last 3)
      ⟨if upper then T+d else T-d,by split <;> omega⟩,by
    intro j
    by_cases normal : j = Fin.last 3
    · subst j
      cases upper <;> simp [CubeCoord,nearPort] <;> omega
    · change nearPort (if j = Fin.last 3 then d else L) T
        ((Function.update (center T) (Fin.last 3)
          ⟨if upper then T+d else T-d,by split <;> omega⟩ j).val)
      rw [ite_eq_right normal,Function.update_of_ne normal]
      exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩⟩

theorem surfaceFaceRoot_onFace (T L d : ℕ) (hd : d ≤ T) (upper : Bool) :
    surfaceNormalFace T d upper (surfaceFaceRoot T L d hd upper).val := by
  simp [surfaceNormalFace,surfaceFaceRoot]

abbrev SurfaceMixedVertex (T L d : ℕ) := BoundaryVertex (surfaceNormalBoundary T L d)

/-- The two normal faces meet at the wired vertex, while the other vertices
retain their original labels. All physical bonds remain labelled. -/
def surfaceMixedGraph (T L d : ℕ) : Graph (SurfaceMixedVertex T L d) (SurfaceBond T L d) :=
  (surfaceRectangleGraph T L d).collapseBoundary (surfaceNormalBoundary T L d)

set_option maxHeartbeats 1300000 in
theorem surfaceMixed_eq_forced (T L d : ℕ) (hd : d ≤ T) (p : SurfaceBond T L d → ℝ)
    (A : Finset (SurfaceBond T L d) → Prop) :
    graphEvent ((surfaceRectangleGraph T L d).addWires
        (boundaryStar (surfaceNormalBoundary T L d) (surfaceFaceRoot T L d hd false)))
      (Sum.elim p (fun _ => 1)) (fun ω => A ω.toLeft) =
    graphEvent (surfaceMixedGraph T L d) p A :=
  graphEvent_boundaryStar_eq (surfaceRectangleGraph T L d) (surfaceNormalBoundary T L d)
    (surfaceFaceRoot T L d hd false) (Or.inl (surfaceFaceRoot_onFace T L d hd false)) p A

abbrev SurfaceLateralWire (T L d : ℕ) :=
  {v : SurfaceVertex T L d // ¬ surfaceNormalBoundary T L d v ∧
    ∃ k, surfaceLateralStrip T L d 0 k v.val}

def surfaceLateralWires (T L d : ℕ) (w : SurfaceLateralWire T L d) :
    SurfaceMixedVertex T L d × SurfaceMixedVertex T L d :=
  (.inl (),.inr ⟨w.val,w.property.1⟩)

def surfaceWiredGraph (T L d : ℕ) :
    Graph (SurfaceMixedVertex T L d) (SurfaceBond T L d ⊕ SurfaceLateralWire T L d) :=
  (surfaceMixedGraph T L d).addWires (surfaceLateralWires T L d)

private theorem surfaceLateralWire_le_rim (T L d : ℕ) :
    Fintype.card (SurfaceLateralWire T L d) ≤
      Fintype.card {v : BoxVertex T // ∃ k, surfaceLateralStrip T L d 0 k v} := by
  let R := {v : BoxVertex T // ∃ k, surfaceLateralStrip T L d 0 k v}
  let forget (w : SurfaceLateralWire T L d) : R := ⟨w.val.val,w.property.2⟩
  have hinj : Function.Injective forget := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun v : R => v.val) h))
  exact Fintype.card_le_of_injective forget hinj

theorem surfaceLateralWire_card_le {T L d : ℕ} (hL : L ≤ T) (hd : d ≤ T) :
    Fintype.card (SurfaceLateralWire T L d) ≤ 6*(2*L+1)^2*(2*d+1) :=
  (surfaceLateralWire_le_rim T L d).trans (by simpa using surfaceLateralRim_card_le hL hd 0)

theorem surfaceLateralWire_card_le_surfaceOrder {T L d : ℕ} (hL : L ≤ T) (hd : d ≤ T)
    {δ : ℝ} (hL₁ : 1 ≤ L) (scale : 1 ≤ δ*(L : ℝ)) (aspect : (d : ℝ) ≤ δ*(L : ℝ)) :
    (Fintype.card (SurfaceLateralWire T L d) : ℝ) ≤ 162*δ*(L : ℝ)^3 := by
  have count : (Fintype.card (SurfaceLateralWire T L d) : ℝ) ≤
      (Fintype.card {v : BoxVertex T // ∃ k, surfaceLateralStrip T L d 0 k v} : ℝ) := by
    exact_mod_cast surfaceLateralWire_le_rim T L d
  exact count.trans (surfaceLateralRim_card_le_surfaceOrder hL hd hL₁ scale aspect)

private theorem mem_faceBonds_iff {T L d : ℕ} (e : SurfaceBond T L d) :
    e ∈ surfaceFaceBonds T L d ↔
      surfaceNormalBoundary T L d ((surfaceRectangleGraph T L d).src e) ∨
      surfaceNormalBoundary T L d ((surfaceRectangleGraph T L d).dst e) := by
  simp only [surfaceFaceBonds,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨upper,src | dst⟩
    · cases upper
      · exact Or.inl (Or.inl src)
      · exact Or.inl (Or.inr src)
    · cases upper
      · exact Or.inr (Or.inl dst)
      · exact Or.inr (Or.inr dst)
  · rintro ((src | src) | (dst | dst))
    · exact ⟨false,Or.inl src⟩
    · exact ⟨true,Or.inl src⟩
    · exact ⟨false,Or.inr dst⟩
    · exact ⟨true,Or.inr dst⟩

private theorem inside_shrunk_iff {T L d : ℕ} (hd : d ≤ T) (pos : 0 < d)
    (v : SurfaceVertex T L d) :
    surfaceInRectangle T L (d-1) v.val ↔ ¬ surfaceNormalBoundary T L d v := by
  have bounds := v.property (Fin.last 3)
  have normal_bounds : (v.val (Fin.last 3)).val ≤ T+d ∧ T ≤ (v.val (Fin.last 3)).val+d := bounds
  let z := (v.val (Fin.last 3)).val
  change surfaceInRectangle T L (d-1) v.val ↔ ¬ (z = T-d ∨ z = T+d)
  constructor
  · intro inside boundary
    have small := inside (Fin.last 3)
    change (z ≤ T+(d-1)) ∧ (T ≤ z+(d-1)) at small
    change z ≤ T+d ∧ T ≤ z+d at normal_bounds
    omega
  · intro away j
    by_cases last : j = Fin.last 3
    · subst j
      have normal_small : z ≤ T+(d-1) ∧ T ≤ z+(d-1) := by
        change z ≤ T+d ∧ T ≤ z+d at normal_bounds
        omega
      change nearPort (d-1) T z
      exact normal_small
    · simpa only [last,ite_false] using v.property j

/-- The thinner rectangle is an ordinary free subgraph of the mixed
law. Its vertices avoid the wired face class. -/
def surfaceMixedInnerEmbedding (T L d : ℕ) (hd : d ≤ T) (pos : 0 < d) :
    (surfaceRectangleGraph T L (d-1)).Embedding (surfaceMixedGraph T L d) where
  vertex := ⟨fun v => Sum.inr ⟨(surfaceNestedEmbedding T L (Nat.sub_le d 1)).vertex v,by
      apply (inside_shrunk_iff hd pos _).1
      exact v.property⟩,
    fun _ _ h => (surfaceNestedEmbedding T L (Nat.sub_le d 1)).vertex.injective
      (congrArg Subtype.val (Sum.inr.inj h))⟩
  edge := (surfaceNestedEmbedding T L (Nat.sub_le d 1)).edge
  src_eq e := by
    change boundaryVertex (surfaceNormalBoundary T L d)
      ((surfaceNestedEmbedding T L (Nat.sub_le d 1)).vertex ((surfaceRectangleGraph T L (d-1)).src e)) = _
    exact boundaryVertex_eq_free ((inside_shrunk_iff hd pos _).1 e.property.1)
  dst_eq e := by
    change boundaryVertex (surfaceNormalBoundary T L d)
      ((surfaceNestedEmbedding T L (Nat.sub_le d 1)).vertex ((surfaceRectangleGraph T L (d-1)).dst e)) = _
    exact boundaryVertex_eq_free ((inside_shrunk_iff hd pos _).1 e.property.2)

private theorem range_inner_edges {T L d : ℕ} (hd : d ≤ T) (pos : 0 < d)
    (e : SurfaceBond T L d) :
    e ∈ Set.range (surfaceMixedInnerEmbedding T L d hd pos).edge ↔
      e ∉ surfaceFaceBonds T L d := by
  constructor
  · rintro ⟨f,rfl⟩ hf
    rcases (mem_faceBonds_iff _).1 hf with on | on
    · exact (inside_shrunk_iff hd pos _).1 f.property.1 on
    · exact (inside_shrunk_iff hd pos _).1 f.property.2 on
  · intro avoid
    have hsrc : ¬ surfaceNormalBoundary T L d ((surfaceRectangleGraph T L d).src e) :=
      fun on => avoid ((mem_faceBonds_iff e).2 (Or.inl on))
    have hdst : ¬ surfaceNormalBoundary T L d ((surfaceRectangleGraph T L d).dst e) :=
      fun on => avoid ((mem_faceBonds_iff e).2 (Or.inr on))
    exact ⟨⟨e.val,(inside_shrunk_iff hd pos _).2 hsrc,(inside_shrunk_iff hd pos _).2 hdst⟩, Subtype.ext rfl⟩

/-- Once every face-incident physical bond is closed, the remaining law
on the inner rectangle is exactly free FK. -/
theorem surfaceMixed_closedFaces_eq {T L d : ℕ} (hd : d ≤ T) (pos : 0 < d) (p : ℝ)
    (A : Finset (SurfaceBond T L (d-1)) → Prop) :
    graphEvent (surfaceMixedGraph T L d) (markedParameter (surfaceFaceBonds T L d) (fun _ => p) 0)
      (fun ω => A ((surfaceMixedInnerEmbedding T L d hd pos).restrict ω)) =
    graphEvent (surfaceRectangleGraph T L (d-1)) (fun _ => p) A := by
  let i := surfaceMixedInnerEmbedding T L d hd pos
  have eq : markedParameter (surfaceFaceBonds T L d) (fun _ => p) 0 =
      i.closedParameter (fun _ => p) := by
    funext e
    simp only [markedParameter,Graph.Embedding.closedParameter, i, range_inner_edges hd pos]
    split <;> simp_all
  rw [eq]
  exact graphEvent_closed_restrict i (fun _ => p) A

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKSurfaceWiredRectangle

-- P1 SOURCE PaperA.GibbsRegionalCores block
/-
module

public import PaperA.RegionSafety

/-! Products of admissible regional Pauli cores stay in the same pair
of vertex boxes, and stabilizer coefficients stay in the same algebra. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section
open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativePauliProducts PaperA.NativeChecks PaperA.NativeCheckAlgebra
open PaperA.NativeDavies PaperA.NativeCSSChains PaperA.PauliQuotient PaperA.PauliBlockChannel
open PaperA.RegionUpdate

variable {L : ℕ} [NeZero L]

private theorem zProduct_mul_xProduct (A B : Finset (PhysicalFace (L := L))) :
    zProduct B * xProduct A = pauliCommutationSign A B • (xProduct A * zProduct B) := by
  have h : pauliCommutationSign A B * pauliCommutationSign A B = 1 := by
    simp only [pauliCommutationSign, ← mul_pow, neg_mul_neg, mul_one, one_pow]
  rw [xProduct_mul_zProduct, smul_smul, h, one_smul]

theorem wordPauli_adjoint_phase (hL : 5 ≤ L) (z x : TwoChain L) :
    ∃ c : ℂ, (wordPauli hL z x)ᴴ = c • wordPauli hL z x := by
  unfold wordPauli xWord zWord
  rw [Matrix.conjTranspose_mul, xProduct_selfAdjoint, zProduct_selfAdjoint]
  exact ⟨_, zProduct_mul_xProduct _ _⟩

private theorem check_mul_wordPauli_phase (hL : 5 ≤ L) (z x : TwoChain L) (c : Check (L := L)) :
    ∃ p : ℂ, nativeStabilizerCheck hL c * wordPauli hL z x =
      wordPauli hL z x * (p • nativeStabilizerCheck hL c) := by
  let zS := binarySupport (fun p : PhysicalFace (L := L) => z.val (faceKey p.val))
  let xS := binarySupport (fun p : PhysicalFace (L := L) => x.val (dualFaceWord hL p))
  cases c with
  | inl e =>
    by_cases he : legalEdge e
    · let A := primalEdgeXSupport e
      let p := pauliCommutationSign A zS
      have hA : nativeStabilizerCheck hL (Sum.inl e) = xProduct A := by
        simp only [nativeStabilizerCheck, ite_eq_left he, primalEdgeXCheck, xProduct, A]
      refine ⟨p, ?_⟩
      rw [hA]
      change xProduct A * (xProduct xS * zProduct zS) =
        (xProduct xS * zProduct zS) * (p • xProduct A)
      rw [← Matrix.mul_assoc, xProduct_commute_xProduct A xS, Matrix.mul_assoc,
        xProduct_mul_zProduct A zS, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    · exact ⟨1, by simp [nativeStabilizerCheck, he]⟩
  | inr e =>
    by_cases he : legalEdge e
    · let B := dualEdgeZSupport e
      let p := pauliCommutationSign xS B
      have hB : nativeStabilizerCheck hL (Sum.inr e) = zProduct B := by
        simp only [nativeStabilizerCheck, ite_eq_left he, dualEdgeZCheck, zProduct, B]
      refine ⟨p, ?_⟩
      rw [hB]
      change zProduct B * (xProduct xS * zProduct zS) =
        (xProduct xS * zProduct zS) * (p • zProduct B)
      rw [← Matrix.mul_assoc, zProduct_mul_xProduct xS B, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc, Matrix.mul_assoc, zProduct_commute_zProduct B zS]
    · exact ⟨1, by simp [nativeStabilizerCheck, he]⟩

theorem stabilizer_adjoint_mem (hL : 5 ≤ L) (g : NativeOperator L)
    (hg : g ∈ nativeStabilizerAlgebra hL) : gᴴ ∈ nativeStabilizerAlgebra hL := by
  change g ∈ Algebra.adjoin ℂ (Set.range (nativeStabilizerCheck hL)) at hg
  induction hg using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨e, rfl⟩ := hA
    rw [nativeStabilizerCheck_selfAdjoint]
    exact Algebra.subset_adjoin ⟨e, rfl⟩
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    exact (nativeStabilizerAlgebra hL).smul_mem (nativeStabilizerAlgebra hL).one_mem _
  | add A B _ _ ha hb =>
    rw [Matrix.conjTranspose_add]
    exact (nativeStabilizerAlgebra hL).add_mem ha hb
  | mul A B _ _ ha hb =>
    rw [Matrix.conjTranspose_mul]
    exact (nativeStabilizerAlgebra hL).mul_mem hb ha

theorem stabilizer_mul_wordPauli (hL : 5 ≤ L) (z x : TwoChain L) (g : NativeOperator L)
    (hg : g ∈ nativeStabilizerAlgebra hL) :
    ∃ g' ∈ nativeStabilizerAlgebra hL, g * wordPauli hL z x = wordPauli hL z x * g' := by
  let E := wordPauli hL z x
  change g ∈ Algebra.adjoin ℂ (Set.range (nativeStabilizerCheck hL)) at hg
  induction hg using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨e, rfl⟩ := hA
    obtain ⟨p, hp⟩ := check_mul_wordPauli_phase hL z x e
    exact ⟨_, (nativeStabilizerAlgebra hL).smul_mem (Algebra.subset_adjoin ⟨e, rfl⟩) p, hp⟩
  | algebraMap c =>
    refine ⟨algebraMap ℂ (NativeOperator L) c, (nativeStabilizerAlgebra hL).algebraMap_mem c, ?_⟩
    exact Algebra.commutes c E
  | add A B _ _ ha hb =>
    obtain ⟨a, ha, hea⟩ := ha
    obtain ⟨b, hb, heb⟩ := hb
    exact ⟨a + b, (nativeStabilizerAlgebra hL).add_mem ha hb, by rw [Matrix.add_mul, Matrix.mul_add, hea, heb]⟩
  | mul A B _ _ ha hb =>
    obtain ⟨a, ha, hea⟩ := ha
    obtain ⟨b, hb, heb⟩ := hb
    exact ⟨a * b, (nativeStabilizerAlgebra hL).mul_mem ha hb,
      by rw [Matrix.mul_assoc, heb, ← Matrix.mul_assoc A, hea, Matrix.mul_assoc]⟩

private theorem operator_eq_wordPauli {r : ℕ} (hL : 5 ≤ L) (E : RegionPauli L r) :
    E.operator hL =
      wordPauli hL (faceTwoChain hL E.primal E.primalLegal) (faceTwoChain hL E.dual E.dualLegal) :=
  (wordPauli_eq_nativeFaceChains hL E.primal E.dual E.primalLegal E.dualLegal).symm

def boxCore (hL : 5 ≤ L) (r : ℕ) (U V : ShortBox L) : Set (NativeOperator L) :=
  {M | ∃ E : RegionPauli L r, E.primal ∈ faceSpace U ∧ E.dual ∈ faceSpace V ∧
    ∃ g ∈ nativeStabilizerAlgebra hL, M = E.operator hL * g}

theorem boxCore_adjoint (hL : 5 ≤ L) {r : ℕ} {U V : ShortBox L}
    {M : NativeOperator L} (hM : M ∈ boxCore hL r U V) : Mᴴ ∈ boxCore hL r U V := by
  obtain ⟨E, hU, hV, g, hg, rfl⟩ := hM
  let z := faceTwoChain hL E.primal E.primalLegal
  let x := faceTwoChain hL E.dual E.dualLegal
  obtain ⟨p, hp⟩ := wordPauli_adjoint_phase hL z x
  obtain ⟨g', hg', hMove⟩ := stabilizer_mul_wordPauli hL z x gᴴ (stabilizer_adjoint_mem hL g hg)
  refine ⟨E, hU, hV, p • g', (nativeStabilizerAlgebra hL).smul_mem hg' p, ?_⟩
  rw [operator_eq_wordPauli, Matrix.conjTranspose_mul]
  change gᴴ * (wordPauli hL z x)ᴴ = wordPauli hL z x * (p • g')
  rw [hp, Matrix.mul_smul, Matrix.mul_smul, hMove]

theorem boxCore_mul (hL : 5 ≤ L) {r : ℕ} {U V : ShortBox L}
    (hU : ∀ i, U.width i ≤ r) (hV : ∀ i, V.width i ≤ r)
    {M N : NativeOperator L} (hM : M ∈ boxCore hL r U V) (hN : N ∈ boxCore hL r U V) :
    M * N ∈ boxCore hL r U V := by
  obtain ⟨E, heZ, heX, g, hg, rfl⟩ := hM
  obtain ⟨Q, hqZ, hqX, w, hw, rfl⟩ := hN
  have legal_add (c d : FC L) (hc : ∀ p ∈ c.support, legalFace p)
      (hd : ∀ p ∈ d.support, legalFace p) : ∀ p ∈ (c + d).support, legalFace p := by
    intro p hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
    · exact hc _ h
    · exact hd _ h
  let A : RegionPauli L r :=
    ⟨E.primal + Q.primal, E.dual + Q.dual, legal_add _ _ E.primalLegal Q.primalLegal,
      legal_add _ _ E.dualLegal Q.dualLegal, U, V, (faceSpace U).add_mem heZ hqZ,
      (faceSpace V).add_mem heX hqX, hU, hV⟩
  have hword :
      ∃ p : ℂ, E.operator hL * Q.operator hL = p • A.operator hL := by
    simp only [operator_eq_wordPauli]
    have hZ : faceTwoChain hL A.primal A.primalLegal =
        faceTwoChain hL E.primal E.primalLegal + faceTwoChain hL Q.primal Q.primalLegal := by
      apply Subtype.ext
      exact map_add (recode faceKey) _ _
    have hX : faceTwoChain hL A.dual A.dualLegal =
        faceTwoChain hL E.dual E.dualLegal + faceTwoChain hL Q.dual Q.dualLegal := by
      apply Subtype.ext
      exact map_add (recode faceKey) _ _
    obtain ⟨p, _, hp⟩ := wordPauli_comp hL (faceTwoChain hL E.primal E.primalLegal)
      (faceTwoChain hL E.dual E.dualLegal) (faceTwoChain hL Q.primal Q.primalLegal)
      (faceTwoChain hL Q.dual Q.dualLegal)
    rw [hZ, hX]
    exact ⟨p, hp⟩
  have hMove : ∃ g' ∈ nativeStabilizerAlgebra hL, g * Q.operator hL = Q.operator hL * g' := by
    rw [operator_eq_wordPauli]
    exact stabilizer_mul_wordPauli hL _ _ g hg
  obtain ⟨g', hg', hMove⟩ := hMove
  obtain ⟨p, hp⟩ := hword
  refine ⟨A, A.primalInside, A.dualInside, p • (g' * w),
    (nativeStabilizerAlgebra hL).smul_mem ((nativeStabilizerAlgebra hL).mul_mem hg' hw) p, ?_⟩
  calc
    _ = E.operator hL * (g * Q.operator hL) * w := by simp only [Matrix.mul_assoc]
    _ = (E.operator hL * Q.operator hL) * (g' * w) := by rw [hMove]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hp, Matrix.smul_mul, Matrix.mul_smul]

def boxCoreSpan (hL : 5 ≤ L) (r : ℕ) (U V : ShortBox L) : Submodule ℂ (NativeOperator L) :=
  Submodule.span ℂ (boxCore hL r U V)

theorem boxCoreSpan_adjoint (hL : 5 ≤ L) {r : ℕ} {U V : ShortBox L}
    {M : NativeOperator L} (hM : M ∈ boxCoreSpan hL r U V) : Mᴴ ∈ boxCoreSpan hL r U V := by
  induction hM using Submodule.span_induction with
  | mem M hM => exact Submodule.subset_span (boxCore_adjoint hL hM)
  | zero => simp
  | add X Y _ _ hX hY => rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hX

theorem boxCoreSpan_mul (hL : 5 ≤ L) {r : ℕ} {U V : ShortBox L}
    (hU : ∀ i, U.width i ≤ r) (hV : ∀ i, V.width i ≤ r)
    {M N : NativeOperator L} (hM : M ∈ boxCoreSpan hL r U V) (hN : N ∈ boxCoreSpan hL r U V) :
    M * N ∈ boxCoreSpan hL r U V := by
  have hsingle (X : NativeOperator L) (hX : X ∈ boxCore hL r U V) :
      X * N ∈ boxCoreSpan hL r U V := by
    induction hN using Submodule.span_induction with
    | mem Y hY => exact Submodule.subset_span (boxCore_mul hL hU hV hX hY)
    | zero => simp
    | add Y Z _ _ hY hZ => rw [Matrix.mul_add]; exact Submodule.add_mem _ hY hZ
    | smul c Y _ hY => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hY
  induction hM using Submodule.span_induction with
  | mem M hM => exact hsingle M hM
  | zero => simp
  | add X Y _ _ hX hY => rw [Matrix.add_mul]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hX

theorem boxCoreSpan_adjoint_mul_self (hL : 5 ≤ L) {r : ℕ} {U V : ShortBox L}
    (hU : ∀ i, U.width i ≤ r) (hV : ∀ i, V.width i ≤ r)
    {M : NativeOperator L} (hM : M ∈ boxCoreSpan hL r U V) : Mᴴ * M ∈ boxCoreSpan hL r U V :=
  boxCoreSpan_mul hL hU hV (boxCoreSpan_adjoint hL hM) hM

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalCores

-- P1 SOURCE PaperA.GibbsRegionalLifetime block
/-
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic
public import PaperA.Targets

/-! Conditional scope of `univ:cor:inf`. The inputs are a uniform
lower certificate for every class member and an actual native member
with a finite exponential upper rate. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section
open Filter
open scoped ENNReal Topology

/-- A fixed polynomial factor in the denominator does not change the rate. -/
theorem log_poly_exp_rate (a c : ℝ) (ha : 0 < a) (m : ℕ) :
    Tendsto (fun L : ℕ => Real.log (a * Real.exp (c * (L : ℝ)) / (L : ℝ) ^ m) / (L : ℝ))
      atTop (𝓝 c) := by
  have hcast : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun L : ℕ => Real.log a / (L : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hcast).const_mul (Real.log a)
  have hlog_real : Tendsto (fun v : ℝ => Real.log v / v) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hlog : Tendsto (fun L : ℕ => (m : ℝ) * (Real.log (L : ℝ) / (L : ℝ))) atTop (𝓝 0) := by
    simpa using (hlog_real.comp hcast).const_mul (m : ℝ)
  have hb : Tendsto (fun L : ℕ => Real.log a / (L : ℝ) + c -
        (m : ℝ) * (Real.log (L : ℝ) / (L : ℝ))) atTop (𝓝 c) := by
    simpa using (hconst.add tendsto_const_nhds).sub hlog
  apply hb.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [Real.log_div (mul_pos ha (Real.exp_pos _)).ne' (pow_pos hLp m).ne',
    Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
  field_simp

theorem lifetime_lower_of_interval_bound (error : ℝ → ℝ) (ε T : ℝ) (hT : 0 ≤ T)
    (herror : ∀ t ∈ Set.Icc 0 T, error t ≤ ε) :
    ENNReal.ofReal T ≤ PaperA.Targets.lifetime error ε := by
  unfold PaperA.Targets.lifetime
  exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le herror le_rfl))

/-- The conditional comparison in `univ:cor:inf`. Infinite-lived members
remain in the infimum. The physical error envelope and the finite
native witness rate are explicit inputs, for either readout. -/
theorem worst_class_log_lifetime_linear
    (Bath : ℕ → Type*) (error : (L : ℕ) → Bath L → ℝ → ℝ) (native : ∀ L, Bath L)
    {ε J C c nativeRate : ℝ} (hε : 0 < ε) (hJ : 0 < J) (hC : 0 < C) (hc : 0 < c)
    (hUniform : ∀ᶠ (L : ℕ) in atTop, ∀ a : Bath L, ∀ t ≥ 0,
      error L a t ≤ C * J * t * (L : ℝ) ^ 8 * Real.exp (-(c * L)))
    (hFinite : ∀ᶠ (L : ℕ) in atTop, PaperA.Targets.lifetime (error L (native L)) ε ≠ ⊤)
    (hNative : Tendsto (fun L : ℕ =>
      Real.log (J * (PaperA.Targets.lifetime (error L (native L)) ε).toReal) / (L : ℝ))
      atTop (𝓝 nativeRate)) :
    let infimum (L : ℕ) := sInf (Set.range fun a : Bath L => PaperA.Targets.lifetime (error L a) ε)
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ (L : ℕ) in atTop,
      0 < infimum L ∧ infimum L < ⊤ ∧
      c₁ * (L : ℝ) ≤ Real.log (J * (infimum L).toReal) ∧
      Real.log (J * (infimum L).toReal) ≤ c₂ * (L : ℝ) := by
  let a := ε / C
  let lower (L : ℕ) := a * Real.exp (c * (L : ℝ)) / (L : ℝ) ^ 8
  let nativeTime (L : ℕ) := PaperA.Targets.lifetime (error L (native L)) ε
  let infimum (L : ℕ) := sInf (Set.range fun b : Bath L => PaperA.Targets.lifetime (error L b) ε)
  have ha : 0 < a := div_pos hε hC
  have hLrate : Tendsto (fun L : ℕ => Real.log (lower L) / (L : ℝ)) atTop (𝓝 c) :=
    log_poly_exp_rate a c ha 8
  have hlow : ∀ᶠ (L : ℕ) in atTop, c / 2 < Real.log (lower L) / (L : ℝ) :=
    (tendsto_order.mp hLrate).1 _ (by linarith)
  have hceiling : nativeRate < |nativeRate| + 1 := by linarith [le_abs_self nativeRate]
  have hupp : ∀ᶠ (L : ℕ) in atTop, Real.log (J * (nativeTime L).toReal) / (L : ℝ) < |nativeRate| + 1 :=
    (tendsto_order.mp hNative).2 _ hceiling
  refine ⟨c / 2, by positivity, |nativeRate| + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hUniform, hFinite, hlow, hupp] with L hL hErr hFin hlow hupp
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hpos : 0 < lower L := div_pos (mul_pos ha (Real.exp_pos _)) (pow_pos hLp _)
  have hT : 0 < lower L / J := div_pos hpos hJ
  have hdown : ENNReal.ofReal (lower L / J) ≤ infimum L := by
    apply le_sInf
    rintro _ ⟨b, rfl⟩
    apply lifetime_lower_of_interval_bound _ _ _ hT.le
    intro t ht
    calc
      _ ≤ C * J * t * (L : ℝ) ^ 8 * Real.exp (-(c * L)) := hErr b t ht.1
      _ ≤ C * J * (lower L / J) * (L : ℝ) ^ 8 * Real.exp (-(c * L)) := by gcongr; exact ht.2
      _ = ε := by
        unfold lower a
        rw [Real.exp_neg]
        field_simp
  have hUpInf : infimum L ≤ nativeTime L := sInf_le ⟨native L, rfl⟩
  have hInfFin : infimum L < ⊤ := lt_of_le_of_lt hUpInf (lt_top_iff_ne_top.mpr hFin)
  have hLnorm : lower L ≤ J * (infimum L).toReal := by
    have h := ENNReal.toReal_mono hInfFin.ne hdown
    rw [ENNReal.toReal_ofReal hT.le] at h
    simpa only [mul_comm] using (div_le_iff₀ hJ).mp h
  have hUnorm : J * (infimum L).toReal ≤ J * (nativeTime L).toReal :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hFin hUpInf) hJ.le
  have hlogL : Real.log (lower L) ≤ Real.log (J * (infimum L).toReal) :=
    Real.log_le_log hpos hLnorm
  have hlogU : Real.log (J * (infimum L).toReal) ≤ Real.log (J * (nativeTime L).toReal) :=
    Real.log_le_log (hpos.trans_le hLnorm) hUnorm
  exact ⟨(ENNReal.ofReal_pos.mpr hT).trans_le hdown, hInfFin, ((lt_div_iff₀ hLp).mp hlow).le.trans hlogL,
    hlogU.trans ((div_lt_iff₀ hLp).mp hupp).le⟩

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalLifetime

-- P1 SOURCE PaperA.GibbsRegionalNativeLocalMemory block
/-
module

public import PaperA.GibbsRegionalNativeAmplified
public import PaperA.GibbsRegionalProtection
public import PaperA.IsingRegionalMass
public import PaperA.IsingXiNativeMemory

/-! The two exact physical readouts of the normalized regional memory
estimate, with constants taken from the first crossing of a free cube. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical Matrix
open Matrix PaperA.TraceNorm PaperA.DiamondNorm
open PaperA.Cubical PaperA.FK.Torus PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.CompletePauliLift
open PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

theorem native_local_gibbs_memory_of_finite_certificate (hL : 5 ≤ L)
    {r R : ℕ} (hSize : 2*r+4 ≤ L)
    {w α : ℝ} (hw : 0 ≤ w) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (cert : PaperA.Ising.Torus.FiniteCertificate L w R α)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    {wX wZ : Edge (Fin L) → ℝ}
    (hX : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wX e)
    (hZ : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wZ e)
    {ι : Type*} [Fintype ι] (B : NativeRegionalBath hL r wX wZ ι)
    (T : AmplifiedEvolution (PhysicalConfig (L := L))) (hGenerator : T.generator = B.generator)
    {J t : ℝ} (hJ : 0 ≤ J) (ht : 0 ≤ t) (hStrength : B.strength ≤ J * (L : ℝ)^4) :
    let F := canonicalRegionalFrame hL V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let exactBound := 4096 * t * B.strength * regionalBadWeight wX wZ (regionalCutoff L r)
    let lam := isingDecay α R
    let envelope := 4096 * regionalTailConstant α lam r * J * t * (L : ℝ)^8 *
      Real.exp (-(lam * L / 8))
    diamondNorm ((T.atTime t).comp E - E) ≤ min 2 exactBound ∧
    diamondNorm ((T.atTime t).comp E - E) ≤ min 2 envelope ∧
    diamondNorm (D.comp ((T.atTime t).comp E) - LinearMap.id) ≤ min 2 envelope := by
  let F := canonicalRegionalFrame hL V hV hCode
  let q := syndromeGibbsLaw wX wZ
  let E := thermalEncoderKrausMap F q
  let D := thermalDecoderMap F
  let τ := regionalCutoff L r
  let pB := regionalBadWeight wX wZ τ
  have hstatic := PaperA.Ising.Torus.regional_bad_mass_of_finite_certificate hL hSize
    hw hα hα1 hR cert wX wZ hX hZ
  have hcut : 2*(2*τ+r) < L := (regionalCutoff_bounds L r hSize).1
  refine normalized_gibbs_memory_of_static_and_drift T E D
    (thermalDecoderMap_comp_thermalEncoderKrausMap F q)
    (fun d Y => traceNorm_amplify_thermalEncoderKrausMap F q Y)
    (fun d Y => traceNorm_amplify_thermalDecoderMap F Y)
    hSize hα hα1 hR (regionalBadWeight_nonneg _ _ _) hJ ht hStrength hstatic ?_
  intro d Y hY
  rw [hGenerator]
  exact native_regional_reference_drift hL τ hcut V hV hCode B d Y hY

def nativeRegionalCertificateRadius {w : ℝ} (hw : 0 < w)
    (decay : FreeLimitSubcriticalDecay (Real.exp (-w))) : ℕ :=
  (nativeFirstCrossing hw (Real.exp_pos (-w)) le_rfl decay).radius

/-- The uniform explicit constants in the original normalized local-bath
statement. The remaining analytic input is the infinite-volume decay
and the precise contractive evolution for the displayed generator. -/
theorem native_local_gibbs_memory_of_free_decay (hL₅ : 5 ≤ L)
    {r : ℕ} {w : ℝ} (hw : 0 < w) (decay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hL : max (startingSize (nativeRegionalCertificateRadius hw decay)) (2*r+4) ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL₅ zeroSyndrome)
    {wX wZ : Edge (Fin L) → ℝ}
    (hX : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wX e)
    (hZ : ∀ e : Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wZ e)
    {ι : Type*} [Fintype ι] (B : NativeRegionalBath hL₅ r wX wZ ι)
    (T : AmplifiedEvolution (PhysicalConfig (L := L))) (hGenerator : T.generator = B.generator)
    {J t : ℝ} (hJ : 0 ≤ J) (ht : 0 ≤ t) (hStrength : B.strength ≤ J * (L : ℝ)^4) :
    let F := canonicalRegionalFrame hL₅ V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let exactBound := 4096 * t * B.strength * regionalBadWeight wX wZ (regionalCutoff L r)
    let α := cubeCoefficient (Real.exp (-w)) (nativeRegionalCertificateRadius hw decay)
    let lam := isingDecay α (radiusParameter (nativeRegionalCertificateRadius hw decay))
    let envelope := 4096 * regionalTailConstant α lam r * J * t * (L : ℝ)^8 *
      Real.exp (-(lam * L / 8))
    diamondNorm ((T.atTime t).comp E - E) ≤ min 2 exactBound ∧
    diamondNorm ((T.atTime t).comp E - E) ≤ min 2 envelope ∧
    diamondNorm (D.comp ((T.atTime t).comp E) - LinearMap.id) ≤ min 2 envelope := by
  let C := nativeFirstCrossing hw (Real.exp_pos (-w)) le_rfl decay
  let R := radiusParameter C.radius
  let α := cubeCoefficient (Real.exp (-w)) C.radius
  have hα : 0 < α := (by positivity : 0 < Real.exp (-w) / 2).trans_le C.alpha_low
  have hα1 : α < 1 := C.alpha_high.trans_lt (by norm_num)
  have hR : 0 < R := by dsimp [R,radiusParameter]; omega
  have hCert : startingSize C.radius ≤ L := (le_max_left _ _).trans hL
  have hSize : 2*r+4 ≤ L := (le_max_right _ _).trans hL
  exact native_local_gibbs_memory_of_finite_certificate hL₅ hSize hw.le hα hα1 hR
    (cubeTorusCertificate C hCert) V hV hCode hX hZ B T hGenerator hJ ht hStrength

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalNativeLocalMemory

-- P1 SOURCE PaperA.GibbsRegionalWorstNativeReadout block
/-
module

public import PaperA.GibbsRegionalNativeLocalExponential
public import PaperA.NativeLowTemperatureHeatBath

/-! The normalized regional bath class with a common physical R1-B
frame. Both terminal readouts use the same initial-interval lifetime. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped ENNReal Matrix
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeDavies PaperA.CompletePauliLift PaperA.ThermalFrameBridge
open PaperA.DiamondNorm PaperA.AllDecoderConverse PaperA.Targets PaperA.Relay PaperA.LowTemperature
open PaperA.NativeCheckAlgebra

variable {L : ℕ} [NeZero L]

/-- A finite family of regional terms at the stated total-strength cap. -/
structure NormalizedRegionalBath (hL : 5 ≤ L) (r : ℕ) (w J : ℝ) where
  terms : ℕ
  bath : NativeRegionalBath hL r (fun _ => w) (fun _ => w) (Fin terms)
  strength_bound : bath.strength ≤ J * (L : ℝ)^4

structure RegionalLifetimeFrame (hL : 5 ≤ L) where
  basis : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ
  isometry : basisᴴ * basis = 1
  code : basis * basisᴴ = nativeSyndromeProjector hL zeroSyndrome

abbrev RegionalLifetimeFamily :=
  ∀ (L : ℕ) [NeZero L] (hL : 5 ≤ L), RegionalLifetimeFrame hL

theorem RegionalLifetimeFrame.fixed {hL : 5 ≤ L} (F : RegionalLifetimeFrame hL) :
    nativeSyndromeProjector hL zeroSyndrome * F.basis = F.basis := by
  rw [← F.code,Matrix.mul_assoc,F.isometry,Matrix.mul_one]

def normalizedRegionalEncoded (hL : 5 ≤ L) (F : RegionalLifetimeFrame hL)
    {r : ℕ} {w J : ℝ} (B : NormalizedRegionalBath hL r w J) (t : ℝ) :
    Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] NativeOperator L :=
  (linearExponential B.bath.generator t).comp
    (thermalEncoder hL (canonicalR1BFullData hL) (fun _ => w) (fun _ => w) F.basis)

def normalizedRegionalRecovery (hL : 5 ≤ L) (F : RegionalLifetimeFrame hL) :
    Decoder (PhysicalConfig (L := L)) 64 :=
  nativePrescribedRecovery hL (canonicalR1BFullData hL) F.basis F.isometry F.fixed

def normalizedRegionalError (hL : 5 ≤ L) (F : RegionalLifetimeFrame hL)
    {r : ℕ} {w J : ℝ} (B : NormalizedRegionalBath hL r w J) (X : Readout) (t : ℝ) : ℝ :=
  match X with
  | .prescribed => diamondNorm ((normalizedRegionalRecovery hL F).val.comp
        (normalizedRegionalEncoded hL F B t) - LinearMap.id)
  | .optimal => optimalDecoderError 64 (normalizedRegionalEncoded hL F B t)

theorem normalizedRegionalError_le_prescribed (hL : 5 ≤ L) (F : RegionalLifetimeFrame hL)
    {r : ℕ} {w J : ℝ} (B : NormalizedRegionalBath hL r w J) (X : Readout) (t : ℝ) :
    normalizedRegionalError hL F B X t ≤ normalizedRegionalError hL F B .prescribed t := by
  cases X
  · exact le_rfl
  · unfold normalizedRegionalError optimalDecoderError
    apply ciInf_le _ (normalizedRegionalRecovery hL F)
    refine ⟨0,?_⟩
    rintro _ ⟨D,rfl⟩
    exact protectionDiamond_nonneg _

theorem regional_recovery_eq_canonical (hL : 5 ≤ L) (F : RegionalLifetimeFrame hL) :
    (normalizedRegionalRecovery hL F).val =
      thermalDecoderMap (canonicalRegionalFrame hL F.basis F.isometry F.code) := rfl

def normalizedRegionalWorstLife (H : RegionalLifetimeFamily)
    (r : ℕ) (w J ε : ℝ) (X : Readout) (L : ℕ) : ℝ≥0∞ :=
  if hL : 5 ≤ L then
    letI : NeZero L := ⟨by omega⟩
    sInf (Set.range fun B : NormalizedRegionalBath hL r w J =>
      lifetime (normalizedRegionalError hL (H L hL) B X) ε)
  else 0

def regionalHeatBathData (hL : 5 ≤ L) (F : RegionalLifetimeFrame hL)
    {r : ℕ} {w J : ℝ} (B : NormalizedRegionalBath hL r w J) (γ : ℝ) (hγ : 0 < γ) :
    NativeLowTemperatureData hL :=
  ⟨referenceRelayRates γ hγ,B.bath.stabilizer,B.bath.stabilizer_mem,B.bath.stabilizer_hermitian,
    F.basis,F.isometry,F.fixed⟩

/-- The membership assumption identifies a regional class member's
generator with the complete native heat bath on the same physical space. -/
def IsCompleteRegionalHeatBath (hL : 5 ≤ L) {r : ℕ} {w J : ℝ}
    (B : NormalizedRegionalBath hL r w J) (γ : ℝ) (hγ : 0 < γ) : Prop :=
  B.bath.generator =
    nativeDaviesLinear hL (fun _ => w) (fun _ => w) B.bath.stabilizer (referenceRelayRates γ hγ).rate

set_option maxRecDepth 4096 in
theorem regional_heat_bath_readout_eq (hL : 5 ≤ L) (F : RegionalLifetimeFrame hL)
    {r : ℕ} {w J : ℝ} (B : NormalizedRegionalBath hL r w J) {γ : ℝ} (hγ : 0 < γ)
    (member : IsCompleteRegionalHeatBath hL B γ hγ) (X : Readout) (t : ℝ) :
    normalizedRegionalError hL F B X t =
      nativeLowTemperatureError hL (regionalHeatBathData hL F B γ hγ) w X t := by
  let N := regionalHeatBathData hL F B γ hγ
  have gen : B.bath.generator =
      nativeDaviesLinear hL (fun _ => w) (fun _ => w) B.bath.stabilizer (referenceRelayRates γ hγ).rate :=
    member
  have encoded : normalizedRegionalEncoded hL F B t = nativeLowTemperatureEncoded hL N w t := by
    unfold normalizedRegionalEncoded
    rw [gen]
    rfl
  change normalizedRegionalError hL F B X t = nativeLowTemperatureError hL N w X t
  cases X
  · change diamondNorm ((normalizedRegionalRecovery hL F).val.comp
        (normalizedRegionalEncoded hL F B t) - LinearMap.id) =
      diamondNorm ((nativeLowTemperatureRecovery hL N).val.comp
        (nativeLowTemperatureEncoded hL N w t) - LinearMap.id)
    rw [encoded]
    rfl
  · exact congrArg (optimalDecoderError 64) encoded

theorem regional_heat_bath_lifetime_upper (hL : 5 ≤ L) (F : RegionalLifetimeFrame hL)
    {r : ℕ} {w J : ℝ} (B : NormalizedRegionalBath hL r w J) {γ ε : ℝ}
    (hw : 0 ≤ w) (hγ : 0 < γ) (hε : admissible ε)
    (member : IsCompleteRegionalHeatBath hL B γ hγ) (X : Readout) :
    lifetime (normalizedRegionalError hL F B X) ε ≤
      ENNReal.ofReal ((L : ℝ)^2 * Real.exp (2*w*((L : ℝ)+1)) / (2*heatBathRateFloor w γ) *
        Real.log (Real.sqrt 4095 / (replacementThreshold - ε))) := by
  have eq := funext (regional_heat_bath_readout_eq hL F B hγ member X)
  rw [eq]
  exact native_heat_bath_lifetime_upper hL (regionalHeatBathData hL F B γ hγ)
    hw hγ hε rfl X

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalWorstNativeReadout

-- P1 SOURCE PaperA.IsingTwoFaceGinibre block
/-
module

public import PaperA.IsingTwoFaceResponse

/-! Ginibre's two-copy comparison for two fixed Ising boundary spins. -/

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
private theorem isingWeight_eq_highTemp (G : Graph V E) (K : E → ℝ) (s : Bits V) :
    isingWeight G K s = (∏ e, Real.cosh (K e)) *
      highTempSpinWeight G (fun e => Real.tanh (K e)) s := by
  rw [isingWeight, Real.exp_sum, highTempSpinWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  rw [Real.tanh_eq_sinh_div_cosh]
  have cancel : Real.cosh (K e) * (Real.sinh (K e) / Real.cosh (K e)) = Real.sinh (K e) := by
    field_simp [(Real.cosh_pos (K e)).ne']
  rcases StaticWinding.bit_eq_zero_or_one (s (G.src e) + s (G.dst e)) with h | h
  · simp only [h, spinSign_zero, mul_one, mul_add, cancel, Real.cosh_add_sinh]
  · rw [h, spinSign_one, mul_neg_one, mul_neg_one, ← sub_eq_add_neg, mul_sub, mul_one,
      cancel, Real.cosh_sub_sinh]

private theorem sum_isingCharacter_nonneg (G : Graph V E) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (ξ : Bits V) :
    0 ≤ ∑ s : Bits V, spinSign (dotProduct ξ s) * isingWeight G K s := by
  simp_rw [isingWeight_eq_highTemp, ← mul_left_comm (∏ e, Real.cosh (K e)), ← Finset.mul_sum]
  rw [highTemp_spin_expansion]
  have activity (e : E) : 0 ≤ Real.tanh (K e) := by
    rw [Real.tanh_eq]
    exact div_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hK e])))
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  refine mul_nonneg (Finset.prod_nonneg (fun _ _ => (Real.cosh_pos _).le))
    (mul_nonneg (by positivity) ?_)
  unfold sourceSum
  refine Finset.sum_nonneg fun A _ => ?_
  split
  · exact Finset.prod_nonneg fun e _ => activity e
  · exact le_rfl

private theorem sum_fixedPlusCharacter_nonneg (G : Graph V E) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (u v : V) (ξ : Bits V) :
    0 ≤ ∑ s : Bits V, if s u = 0 ∧ s v = 0 then
      spinSign (dotProduct ξ s) * isingWeight G K s else 0 := by
  let C (η s : Bits V) := spinSign (dotProduct η s) * isingWeight G K s
  let eu : Bits V := Pi.single u 1
  let ev : Bits V := Pi.single v 1
  have point (s : Bits V) :
      (if s u = 0 ∧ s v = 0 then C ξ s else 0) =
        (C ξ s + C (ξ+eu) s + C (ξ+ev) s + C (ξ+eu+ev) s)/4 := by
    simp only [C, eu, ev, add_dotProduct, single_dotProduct, one_mul, spinSign_add]
    rcases StaticWinding.bit_eq_zero_or_one (s u) with hu | hu <;>
      rcases StaticWinding.bit_eq_zero_or_one (s v) with hv | hv <;>
      simp [hu, hv]; ring
  change 0 ≤ ∑ s : Bits V, if s u = 0 ∧ s v = 0 then C ξ s else 0
  simp_rw [point]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg
    (sum_isingCharacter_nonneg G K hK ξ) (sum_isingCharacter_nonneg G K hK (ξ+eu)))
    (sum_isingCharacter_nonneg G K hK (ξ+ev))) (sum_isingCharacter_nonneg G K hK (ξ+eu+ev)))
    (by norm_num)

private theorem sum_fixedPlusPair_nonneg (G : Graph V E) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (u v x y : V) :
    0 ≤ ∑ s : Bits V, if s u = 0 ∧ s v = 0 then
      spinSign (s x + s y) * isingWeight G K s else 0 := by
  simpa only [twoSource, add_dotProduct, single_dotProduct, one_mul] using
    sum_fixedPlusCharacter_nonneg G K hK u v (twoSource x y)

private def doubledOnAgreement (G : Graph V E) (K : E → ℝ) (d : Bits V) (e : E) : ℝ :=
  if d (G.src e) = d (G.dst e) then 2*K e else 0

omit [Fintype V] in
private theorem isingWeight_mul_shift (G : Graph V E) (K : E → ℝ) (s d : Bits V) :
    isingWeight G K s * isingWeight G K (s+d) =
      isingWeight G (doubledOnAgreement G K d) s := by
  simp only [isingWeight, ← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  let a := G.src e
  let b := G.dst e
  change K e * spinSign (s a + s b) + K e * spinSign ((s a + d a) + (s b + d b)) =
    (if d a = d b then 2*K e else 0) * spinSign (s a + s b)
  have sign : spinSign (d a + d b) = if d a = d b then 1 else -1 := by
    rcases StaticWinding.bit_eq_zero_or_one (d a) with ha | ha <;>
      rcases StaticWinding.bit_eq_zero_or_one (d b) with hb | hb <;>
      simp [ha, hb, ZModModule.add_self]
  rw [show (s a+d a)+(s b+d b) = (s a+s b)+(d a+d b) by abel,
    spinSign_add (s a+s b) (d a+d b), sign]
  split <;> ring

private def fixedWeight (G : Graph V E) (K : E → ℝ) (u v : V) (b : Bit) (s : Bits V) : ℝ :=
  if s u = 0 ∧ s v = b then isingWeight G K s else 0

private def mixedSpinTerm (x y : V) (s t : Bits V) : ℝ :=
  (spinSign (s x) + spinSign (t x)) * (spinSign (s y) - spinSign (t y))

omit [Fintype V] in
private theorem fixedWeight_mixedSpin_shift (G : Graph V E) (K : E → ℝ)
    (u v x y : V) (s d : Bits V) :
    fixedWeight G K u v 0 s * fixedWeight G K u v 1 (s+d) * mixedSpinTerm x y s (s+d) =
      if d u = 0 ∧ d v = 1 ∧ d x = 0 ∧ d y = 1 then
        4 * (if s u = 0 ∧ s v = 0 then
          spinSign (s x+s y) * isingWeight G (doubledOnAgreement G K d) s else 0) else 0 := by
  by_cases hs : s u = 0 ∧ s v = 0
  · have opposite : ((s+d) u = 0 ∧ (s+d) v = 1) ↔ d u = 0 ∧ d v = 1 := by
      simp [Pi.add_apply, hs.1, hs.2]
    by_cases hd : d u = 0 ∧ d v = 1
    · rw [fixedWeight, fixedWeight, ite_eq_left hs, ite_eq_left (opposite.mpr hd),
        isingWeight_mul_shift]
      simp only [mixedSpinTerm, hs, hd.1, hd.2, true_and, ite_true, Pi.add_apply, spinSign_add]
      rcases StaticWinding.bit_eq_zero_or_one (d x) with hx | hx <;>
        rcases StaticWinding.bit_eq_zero_or_one (d y) with hy | hy <;>
        simp [hx, hy]; ring
    · have off : ¬ (d u = 0 ∧ d v = 1 ∧ d x = 0 ∧ d y = 1) :=
        fun h => hd ⟨h.1,h.2.1⟩
      rw [fixedWeight, fixedWeight, ite_eq_left hs, ite_eq_right (fun h => hd (opposite.mp h)),
        ite_eq_right off]
      simp
  · simp [fixedWeight, hs]

private theorem sum_mixedSpin_nonneg (G : Graph V E) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e)
    (u v x y : V) :
    0 ≤ ∑ s : Bits V, ∑ t : Bits V,
      fixedWeight G K u v 0 s * fixedWeight G K u v 1 t * mixedSpinTerm x y s t := by
  have shift (s : Bits V) :
      (∑ t : Bits V, fixedWeight G K u v 0 s * fixedWeight G K u v 1 t *
        mixedSpinTerm x y s t) =
      ∑ d : Bits V, fixedWeight G K u v 0 s * fixedWeight G K u v 1 (s+d) *
        mixedSpinTerm x y s (s+d) :=
    (Equiv.sum_comp (Equiv.addLeft s) (fun t => fixedWeight G K u v 0 s *
      fixedWeight G K u v 1 t * mixedSpinTerm x y s t)).symm
  simp_rw [shift]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro d _
  simp_rw [fixedWeight_mixedSpin_shift]
  by_cases h : d u = 0 ∧ d v = 1 ∧ d x = 0 ∧ d y = 1
  · rw [show (∑ s : Bits V, if d u = 0 ∧ d v = 1 ∧ d x = 0 ∧ d y = 1 then
          4 * (if s u = 0 ∧ s v = 0 then
            spinSign (s x+s y) * isingWeight G (doubledOnAgreement G K d) s else 0) else 0) =
        4 * ∑ s : Bits V, if s u = 0 ∧ s v = 0 then
          spinSign (s x+s y) * isingWeight G (doubledOnAgreement G K d) s else 0 by
      simp only [ite_eq_left h, Finset.mul_sum]]
    have nonneg (e : E) : 0 ≤ doubledOnAgreement G K d e := by
      unfold doubledOnAgreement
      split
      · exact mul_nonneg (by norm_num) (hK e)
      · exact le_rfl
    exact mul_nonneg (by norm_num) (sum_fixedPlusPair_nonneg G _ nonneg u v x y)
  · simp [h]

/-- A one-point expectation with the first face fixed plus. -/
def isingTwoFaceSiteExpectation (G : Graph V E) (K : E → ℝ)
    (u v : V) (b : Bit) (x : V) : ℝ :=
  (∑ s : Bits V, if s u = 0 ∧ s v = b then spinSign (s x)*isingWeight G K s else 0) /
    isingTwoFacePartition G K u v 0 b

/-- A two-point expectation with the first face fixed plus. -/
def isingTwoFacePairExpectation (G : Graph V E) (K : E → ℝ)
    (u v : V) (b : Bit) (x y : V) : ℝ :=
  (∑ s : Bits V, if s u = 0 ∧ s v = b then spinSign (s x+s y)*isingWeight G K s else 0) /
    isingTwoFacePartition G K u v 0 b

private theorem sum_separated (f g : Bits V → ℝ) :
    (∑ s : Bits V, ∑ t : Bits V, f s*g t) = (∑ s, f s)*(∑ t, g t) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private theorem isingTwoFace_orientation (G : Graph V E) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) {u v : V} (hne : u ≠ v) (x y : V) :
    isingTwoFaceSiteExpectation G K u v 0 x * isingTwoFaceSiteExpectation G K u v 1 y -
        isingTwoFaceSiteExpectation G K u v 1 x * isingTwoFaceSiteExpectation G K u v 0 y ≤
      isingTwoFacePairExpectation G K u v 0 x y - isingTwoFacePairExpectation G K u v 1 x y := by
  let P := fixedWeight G K u v 0
  let Q := fixedWeight G K u v 1
  let sx (s : Bits V) := spinSign (s x)
  let sy (s : Bits V) := spinSign (s y)
  let Z₀ := isingTwoFacePartition G K u v 0 0
  let Z₁ := isingTwoFacePartition G K u v 0 1
  have pos₀ : 0 < Z₀ := isingTwoFacePartition_pos G K hne 0 0
  have pos₁ : 0 < Z₁ := isingTwoFacePartition_pos G K hne 0 1
  have sums₀ : (∑ s, P s) = Z₀ := rfl
  have sums₁ : (∑ s, Q s) = Z₁ := rfl
  have pair (b : Bit) :
      isingTwoFacePairExpectation G K u v b x y =
        (∑ s, fixedWeight G K u v b s * (sx s*sy s)) / isingTwoFacePartition G K u v 0 b := by
    unfold isingTwoFacePairExpectation
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s u = 0 ∧ s v = b <;> simp [fixedWeight, h, spinSign_add, sx, sy, mul_comm]
  have site (b : Bit) (z : V) :
      isingTwoFaceSiteExpectation G K u v b z =
        (∑ s, fixedWeight G K u v b s * spinSign (s z)) / isingTwoFacePartition G K u v 0 b := by
    unfold isingTwoFaceSiteExpectation
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s u = 0 ∧ s v = b <;> simp [fixedWeight, h, mul_comm]
  have expand (s t : Bits V) :
      P s * Q t * mixedSpinTerm x y s t =
        (P s*(sx s*sy s))*Q t - (P s*sx s)*(Q t*sy t) +
          (P s*sy s)*(Q t*sx t) - P s*(Q t*(sx t*sy t)) := by
    unfold mixedSpinTerm sx sy
    ring
  have raw := sum_mixedSpin_nonneg G K hK u v x y
  change 0 ≤ ∑ s : Bits V, ∑ t : Bits V, P s*Q t*mixedSpinTerm x y s t at raw
  simp_rw [expand] at raw
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_separated, sums₀, sums₁] at raw
  have normalized := div_nonneg raw (mul_nonneg pos₀.le pos₁.le)
  rw [← sub_nonneg]
  convert normalized using 1
  simp only [site, pair]
  change ((∑ s, P s * (sx s*sy s)) / Z₀ - (∑ s, Q s * (sx s*sy s)) / Z₁) -
      ((∑ s, P s * sx s) / Z₀ * ((∑ s, Q s * sy s) / Z₁) -
        (∑ s, Q s * sx s) / Z₁ * ((∑ s, P s * sy s) / Z₀)) = _
  field_simp [pos₀.ne', pos₁.ne']
  ring

/-- Ginibre's comparison between the aligned and opposite face ensembles. -/
theorem isingTwoFace_ginibre (G : Graph V E) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e)
    {u v : V} (hne : u ≠ v) (x y : V) :
    |isingTwoFaceSiteExpectation G K u v 0 x * isingTwoFaceSiteExpectation G K u v 1 y -
      isingTwoFaceSiteExpectation G K u v 1 x * isingTwoFaceSiteExpectation G K u v 0 y| ≤
      isingTwoFacePairExpectation G K u v 0 x y - isingTwoFacePairExpectation G K u v 1 x y := by
  have swap (b : Bit) : isingTwoFacePairExpectation G K u v b y x =
      isingTwoFacePairExpectation G K u v b x y := by
    unfold isingTwoFacePairExpectation
    simp only [show ∀ s : Bits V, s y+s x = s x+s y from fun s => add_comm (s y) (s x)]
  have forward := isingTwoFace_orientation G K hK hne x y
  have backward := isingTwoFace_orientation G K hK hne y x
  rw [swap 0, swap 1, mul_comm (isingTwoFaceSiteExpectation G K u v 0 y),
    mul_comm (isingTwoFaceSiteExpectation G K u v 1 y)] at backward
  exact abs_le.mpr ⟨by linarith only [backward], forward⟩

/-- Aligned face spins increase each edge correlation over opposite face spins. -/
theorem isingTwoFaceEdgeExpectation_opposite_le_aligned (G : Graph V E) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) {u v : V} (hne : u ≠ v) (e : E) :
    isingTwoFaceEdgeExpectation G K u v 0 1 e ≤ isingTwoFaceEdgeExpectation G K u v 0 0 e := by
  apply sub_nonneg.mp
  exact (abs_nonneg _).trans (isingTwoFace_ginibre G K hK hne (G.src e) (G.dst e))

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingTwoFaceGinibre

-- P1 SOURCE PaperA.NativeLowTemperatureHeatBath block
/-
module

public import PaperA.NativeLowTemperaturePaperCoefficient
public import PaperA.RelayNativeSystem

/-! The fixed-clock homogeneous heat bath satisfies the realized rate
floor and supplies a finite upper lifetime for both physical readouts. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped ENNReal Matrix
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.Targets
open PaperA.NativeDavies PaperA.Relay

variable {L : ℕ} [NeZero L]

def heatBathRateFloor (w γ : ℝ) : ℝ := γ/(1+Real.exp (4*w))

theorem heat_bath_rate_floor_pos (w : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 < heatBathRateFloor w γ := by unfold heatBathRateFloor; positivity

theorem native_heat_bath_floor (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    {w γ : ℝ} (hw : 0 ≤ w) (hγ : 0 < γ) (rates : F.rates = referenceRelayRates γ hγ) :
    NativeHomogeneousBathFloor hL F w (heatBathRateFloor w γ) := by
  apply native_homogeneous_bath_floor_of_five_frequencies
  intro a j
  rw [rates]
  change γ/(1+Real.exp (4*w)) ≤ γ/(1+Real.exp (-(w*(2*(j.val : ℝ)-4))))
  have exp_le : Real.exp (-(w*(2*(j.val : ℝ)-4))) ≤ Real.exp (4*w) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hw (Nat.cast_nonneg (α := ℝ) j.val)]
  exact div_le_div_of_nonneg_left hγ.le (by positivity) (by linarith only [exp_le])

theorem native_heat_bath_lifetime_upper (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    {w γ ε : ℝ} (hw : 0 ≤ w) (hγ : 0 < γ) (hε : admissible ε)
    (rates : F.rates = referenceRelayRates γ hγ) (X : Readout) :
    lifetime (nativeLowTemperatureError hL F w X) ε ≤
      ENNReal.ofReal ((L : ℝ)^2 * Real.exp (2*w*((L : ℝ)+1)) / (2*heatBathRateFloor w γ) *
        Real.log (Real.sqrt 4095 / (replacementThreshold - ε))) :=
  native_low_temperature_lifetime_upper_of_gap hL F (heat_bath_rate_floor_pos w hγ) hε
    (native_homogeneous_membrane_gap hL F hw (heat_bath_rate_floor_pos w hγ)
      (native_heat_bath_floor hL F hw hγ rates)) X

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureHeatBath

-- P1 SOURCE PaperA.OrderedCriticalSmallCoupling block
/-
module

public import PaperA.FKSurfaceBulkPlusLimit
public import PaperA.IsingTorusPaths
public import PaperA.IsingStaticCollisionBoxSteps

/-! A uniform high-temperature bound for the actual plus-boundary cubes.
The edge count is applied before reaching the wired vertex. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section

open scoped BigOperators Classical NNReal Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.FreeLatticeBox
open PaperA.Ising.StaticWinding PaperA.CompletePauliLift PaperA.FK.LocalArmDensity

section Graph

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem singleton_crossings_card (G : Graph V E) (u : V) :
    (Finset.univ.filter (fun j : E × V × V => Crosses G {u} j.1 j.2.1 j.2.2)).card ≤
      (incidentEdges G u).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro j hj
    have hc := (Finset.mem_filter.mp (show j ∈ Finset.univ.filter
      (fun j : E × V × V => Crosses G {u} j.1 j.2.1 j.2.2) from hj)).2
    have ha := Finset.mem_singleton.mp hc.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.2.elim
      (fun h => Or.inl (h.1.trans ha)) (fun h => Or.inr (h.2.trans ha))⟩
  · rintro ⟨e,a,b⟩ hj ⟨f,c,d⟩ hk same
    have he : e = f := same
    subst f
    have h₁ := (Finset.mem_filter.mp (show (e,a,b) ∈ Finset.univ.filter
      (fun j : E × V × V => Crosses G {u} j.1 j.2.1 j.2.2) from hj)).2
    have h₂ := (Finset.mem_filter.mp (show (e,c,d) ∈ Finset.univ.filter
      (fun j : E × V × V => Crosses G {u} j.1 j.2.1 j.2.2) from hk)).2
    have ha : a = u := Finset.mem_singleton.mp h₁.1
    have hc : c = u := Finset.mem_singleton.mp h₂.1
    subst a
    subst c
    change Crosses G {u} e u b at h₁
    change Crosses G {u} e u d at h₂
    rcases h₁.2.2 with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases h₂.2.2 with ⟨hc,hd⟩ | ⟨hc,hd⟩
    · rw [← hb, ← hd]
    · exfalso
      exact h₂.2.1 (Finset.mem_singleton.mpr (hc.symm.trans ha))
    · exfalso
      exact h₁.2.1 (Finset.mem_singleton.mpr (ha.symm.trans hc))
    · rw [← ha, ← hc]

set_option maxHeartbeats 1300000 in
/-- For sources whose depth is at least n, no vertex with larger degree
is used among the first n applications of the singleton exit inequality. -/
theorem sourceCorrelation_le_pow_of_bounded_depth (G : Graph V E) (g : V)
    (depth : V → ℕ) (hg : depth g = 0)
    (hdeg : ∀ u, 0 < depth u → (incidentEdges G u).card ≤ 8)
    (hstep : ∀ u v, Step G Finset.univ u v → depth u ≤ depth v + 1)
    {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    ∀ u, n ≤ depth u → sourceCorrelation G (fun _ => x) u g ≤ (8 * x)^n := by
  induction n with
  | zero =>
    intro u _
    simpa using sourceCorrelation_le_one G (fun _ => x) (fun _ => ⟨hx,hx₁⟩) u g
  | succ n ih =>
    intro u hu
    have hu₀ : 0 < depth u := by omega
    have hgout : g ∉ ({u} : Finset V) := by
      intro h
      rw [(Finset.mem_singleton.mp h).symm, hg] at hu₀
      omega
    let C : Finset (E × V × V) := Finset.univ.filter
      (fun j => Crosses G {u} j.1 j.2.1 j.2.2)
    let weight (j : E × V × V) :=
      x * sourceCorrelationOn G (fun _ => x) (internalEdges G {u}) u j.2.1 *
        sourceCorrelation G (fun _ => x) j.2.2 g
    have step := sourceCorrelation_le_first_exit G (fun _ => x) (fun _ => hx)
      ({u} : Finset V) (Finset.mem_singleton_self u) hgout
    have hC : C.card ≤ 8 := (singleton_crossings_card G u).trans (hdeg u hu₀)
    calc
      _ ≤ ∑ j ∈ C, weight j := step.trans_eq (Finset.sum_filter _ _).symm
      _ ≤ ∑ _j ∈ C, x * (8 * x)^n := by
        apply Finset.sum_le_sum
        intro j hj
        have hcross := (Finset.mem_filter.mp hj).2
        have ha : j.2.1 = u := Finset.mem_singleton.mp hcross.1
        have adj : Step G Finset.univ u j.2.2 := ⟨j.1, Finset.mem_univ _, ha ▸ hcross.2.2⟩
        have hn := hstep u j.2.2 adj
        have upper := ih j.2.2 (by omega)
        have local_le : sourceCorrelationOn G (fun _ => x) (internalEdges G {u}) u j.2.1 ≤ 1 := by
          simp only [sourceCorrelationOn, sourceSumOn_eq_zero_extension]
          exact sourceCorrelation_le_one G _ (fun e => by split <;> simp [hx,hx₁]) _ _
        exact mul_le_mul ((mul_le_mul_of_nonneg_left local_le hx).trans_eq (mul_one x))
          upper (sourceCorrelation_nonneg G _ (fun _ => hx) _ _) hx
      _ = (C.card : ℝ) * (x * (8 * x)^n) := by simp
      _ ≤ 8 * (x * (8 * x)^n) := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)
      _ = (8 * x)^(n+1) := by rw [pow_succ]; ring

end Graph

private theorem box_incident_card_le_eight (R : ℕ) (v : BoxVertex R) :
    (incidentEdges (boxGraph R) v).card ≤ 8 := by
  let L := 2*R+5
  let _ : NeZero L := ⟨by dsimp [L]; omega⟩
  have large : 5 ≤ L := by dsimp [L]; omega
  have fits : 2*R+1 ≤ L := by dsimp [L]; omega
  let i := boxEmbedding large fits
  apply le_trans _ (Torus.torus_degree_le_eight large (i.vertex v))
  apply Finset.card_le_card_of_injOn i.edge _ i.edge.injective.injOn
  intro e he
  change e ∈ incidentEdges (boxGraph R) v at he
  change i.edge e ∈ incidentEdges (graph L) (i.vertex v)
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.elim
    (fun h => Or.inl ((i.src_eq e).trans (congrArg i.vertex h)))
    (fun h => Or.inr ((i.dst_eq e).trans (congrArg i.vertex h)))

private def plusCubeDepth (R : ℕ) : BoundaryVertex (wiredCubeBoundary R) → ℕ
  | .inl _ => 0
  | .inr v => R - radialDistance R v.val

private theorem plusCubeDepth_original (R : ℕ) (v : BoxVertex R) :
    plusCubeDepth R (boundaryVertex (wiredCubeBoundary R) v) = R - radialDistance R v := by
  by_cases hv : wiredCubeBoundary R v
  · have far : R ≤ radialDistance R v := by
      by_contra! h
      exact (not_mem_boxOuterBoundary_iff v).mpr (radialDistance_lt_interior v h) hv
    rw [boundaryVertex_eq_wired hv, plusCubeDepth, Nat.sub_eq_zero_of_le far]
  · rw [boundaryVertex_eq_free hv, plusCubeDepth]

private theorem original_vertex_of_wired_free {R : ℕ} {u : {v : BoxVertex R // ¬ wiredCubeBoundary R v}}
    {v : BoxVertex R} (h : boundaryVertex (wiredCubeBoundary R) v = Sum.inr u) : v = u.val := by
  by_cases hv : wiredCubeBoundary R v
  · rw [boundaryVertex_eq_wired hv] at h
    cases h
  · rw [boundaryVertex_eq_free hv] at h
    exact congrArg Subtype.val (Sum.inr.inj h)

private theorem wired_degree_le_eight (R : ℕ) (u : BoundaryVertex (wiredCubeBoundary R))
    (depth : 0 < plusCubeDepth R u) :
    (incidentEdges ((boxGraph R).collapseBoundary (wiredCubeBoundary R)) u).card ≤ 8 := by
  cases u with
  | inl t => simp [plusCubeDepth] at depth
  | inr v =>
    refine (Finset.card_le_card ?_).trans (box_incident_card_le_eight R v.val)
    intro e he
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.elim
      (fun h => Or.inl (original_vertex_of_wired_free h))
      (fun h => Or.inr (original_vertex_of_wired_free h))

private theorem wired_depth_step {R : ℕ} {u v : BoundaryVertex (wiredCubeBoundary R)}
    (h : Step ((boxGraph R).collapseBoundary (wiredCubeBoundary R)) Finset.univ u v) :
    plusCubeDepth R u ≤ plusCubeDepth R v + 1 := by
  obtain ⟨e, _, ends⟩ := h
  change (boundaryVertex (wiredCubeBoundary R) ((boxGraph R).src e) = u ∧
      boundaryVertex (wiredCubeBoundary R) ((boxGraph R).dst e) = v) ∨
    (boundaryVertex (wiredCubeBoundary R) ((boxGraph R).src e) = v ∧
      boundaryVertex (wiredCubeBoundary R) ((boxGraph R).dst e) = u) at ends
  have near := boxBond_radialDifference e
  rcases ends with ⟨hu,hv⟩ | ⟨hv,hu⟩
  · rw [← hu, ← hv, plusCubeDepth_original, plusCubeDepth_original]
    omega
  · rw [← hu, ← hv, plusCubeDepth_original, plusCubeDepth_original]
    omega

private theorem nnreal_tanh_nonneg (K : ℝ≥0) : 0 ≤ Real.tanh (K : ℝ) := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [K.property]))) (by positivity)

/-- A finite plus-boundary magnetization estimate in the original cubes. -/
theorem lattice_plus_le_eight_activity_power (K : ℝ≥0) (r : ℕ) :
    latticeBoxPlus K r ≤ (8 * Real.tanh (K : ℝ))^(r+1) := by
  let R := r+1
  let Q := wiredCubeBoundary R
  let J := (boxGraph R).collapseBoundary Q
  let x := Real.tanh (K : ℝ)
  let u := boundaryVertex Q (center R)
  have x0 : 0 ≤ x := nnreal_tanh_nonneg K
  have x1 : x ≤ 1 := (Real.tanh_lt_one _).le
  have p : (fun _ : BoxBond R => isingBondIntens (K : ℝ)) = bondFromActivity (fun _ => x) :=
    (funext (fk_parameter_tanh (fun _ : BoxBond R => (K : ℝ)))).symm
  have bound := sourceCorrelation_le_pow_of_bounded_depth J (Sum.inl ()) (plusCubeDepth R)
    rfl (wired_degree_le_eight R) (fun _ _ => wired_depth_step) x0 x1 R u
    (by rw [show u = boundaryVertex (wiredCubeBoundary R) (center R) from rfl,
      plusCubeDepth_original, radialDistance_center, Nat.sub_zero])
  rw [← wiredCubeConnection_eq_latticeBoxPlus K r]
  change graphEvent J (fun _ => isingBondIntens (K : ℝ)) (fun ω => Reach J ω (.inl ()) u) ≤ _
  rw [p, ← sourceCorrelation_eq_fk_connected J (fun _ => x) (fun _ => ⟨x0,x1⟩),
    sourceCorrelation_symm]
  exact bound

theorem lattice_plus_inf_eq_zero_of_small_activity (K : ℝ≥0)
    (small : 8 * Real.tanh (K : ℝ) < 1) :
    (⨅ r : ℕ, latticeBoxPlus K r) = 0 := by
  let q := 8 * Real.tanh (K : ℝ)
  have pq : 0 ≤ q := mul_nonneg (by norm_num) (nnreal_tanh_nonneg K)
  have power : Tendsto (fun r : ℕ => q^(r+1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one pq small).mul_const q
    simpa only [zero_mul, pow_succ] using h
  apply le_antisymm (le_of_tendsto_of_tendsto (latticeBoxPlus_tendsto_inf K) power
    (Filter.Eventually.of_forall (lattice_plus_le_eight_activity_power K)))
  apply le_ciInf
  intro r
  rw [← wiredCubeConnection_eq_latticeBoxPlus K r]
  unfold wiredCubeConnection graphEvent
  apply Finset.sum_nonneg
  intro ω _
  split
  · exact graphLaw_nonneg _ (fun _ => by
      unfold isingBondIntens
      exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [K.property])),
        by linarith [Real.exp_pos (-2*(K:ℝ))]⟩) ω
  · exact le_rfl

/-- A positive lower bound on the critical coupling, conditional only
on the existence of a coupling with positive plus magnetization. -/
theorem plusCriticalCoupling_pos_of_nonempty (ordered : positivePlusCouplings.Nonempty) :
    0 < plusCriticalCoupling := by
  have b : (1 / 16 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have z : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have bpos : 0 < Real.artanh (1 / 16 : ℝ) := by
    simpa only [Real.artanh_zero] using
      (Real.artanh_lt_artanh_iff z b).mpr (by norm_num : (0 : ℝ) < 1/16)
  apply bpos.trans_le
  apply le_csInf ordered
  rintro K ⟨nonneg, positive⟩
  by_contra! hK
  let J : ℝ≥0 := ⟨K,nonneg⟩
  have x0 : 0 ≤ Real.tanh K := nnreal_tanh_nonneg J
  have t : Real.tanh K ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith, Real.tanh_lt_one _⟩
  have bound : Real.tanh K < (1 / 16 : ℝ) :=
    (Real.artanh_lt_artanh_iff t b).mp (by simpa only [Real.artanh_tanh] using hK)
  have small : 8 * Real.tanh (J : ℝ) < 1 := by
    change 8 * Real.tanh K < 1
    linarith
  exact (ne_of_gt positive) (lattice_plus_inf_eq_zero_of_small_activity J small)

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.OrderedCriticalSmallCoupling

-- P1 SOURCE PaperA.RectangleCutContour block
/-
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic

/-! A cut separating the left and right sides of a rectangular grid has a
connected contour from the bottom to the top. Only cancellation modulo two
along rows, columns, and the four sides of a square is used. -/

@[expose] public section
namespace PaperA.FiniteBadEvents.RectangleContour

noncomputable section
open scoped BigOperators Classical

/-- A horizontal or vertical edge indexed by its lower endpoint. -/
abbrev Edge := Bool × ℕ × ℕ

abbrev Color := ℕ → ℕ → ZMod 2

def horizontal (x y : ℕ) : Edge := (false, x, y)

def vertical (x y : ℕ) : Edge := (true, x, y)

/-- The higher endpoint of a positively oriented edge. -/
def upper (e : Edge) : ℕ × ℕ :=
  if e.1 then (e.2.1, e.2.2 + 1) else (e.2.1 + 1, e.2.2)

/-- The four edges on the unit square with lower-left vertex `(x,y)`. -/
def onSquare (x y : ℕ) (e : Edge) : Prop :=
  e = horizontal x y ∨ e = horizontal x (y + 1) ∨ e = vertical x y ∨ e = vertical (x + 1) y

/-- The nonzero jumps are exactly the edges that cross the cut. -/
def jump (c : Color) (e : Edge) : ZMod 2 :=
  let x := e.2.1
  let y := e.2.2
  c x y + if e.1 then c x (y + 1) else c (x + 1) y

/-- Two cut edges can be consecutive along a contour if they lie on the
same unit square inside the rectangle. -/
def cutStep (c : Color) (W H : ℕ) (e f : Edge) : Prop :=
  jump c e ≠ 0 ∧ jump c f ≠ 0 ∧
    ∃ x < W, ∃ y < H, onSquare x y e ∧ onSquare x y f

theorem bit_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem sum_range_adjacent (f : ℕ → ZMod 2) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i + f (i + 1))) = f 0 + f n := by
  induction n with
  | zero =>
    simp [bit_add_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : f n + f n = 0 := bit_add_self (f n)
    rw [add_assoc, ← add_assoc (f n), h, zero_add]

private theorem raw_square_sum (c : Color) (x y : ℕ) :
    (jump c (horizontal x y) + jump c (horizontal x (y + 1))) +
      (jump c (vertical x y) + jump c (vertical (x + 1) y)) = 0 := by
  simp only [jump, horizontal, vertical, Bool.false_eq_true, ite_false, ite_true]
  calc
    _ = (c x y + c x y) + (c (x + 1) y + c (x + 1) y) +
          ((c x (y + 1) + c x (y + 1)) + (c (x + 1) (y + 1) + c (x + 1) (y + 1))) := by
      ac_rfl
    _ = _ := by simp only [bit_add_self, add_zero]

private theorem boundary_sum_of_squares (J : Edge → ZMod 2) (W H : ℕ)
    (hs : ∀ x < W, ∀ y < H,
      (J (horizontal x y) + J (horizontal x (y + 1))) +
        (J (vertical x y) + J (vertical (x + 1) y)) = 0)
    (hv : ∀ y < H, J (vertical 0 y) = 0 ∧ J (vertical W y) = 0) :
    (∑ x ∈ Finset.range W, J (horizontal x 0)) +
      (∑ x ∈ Finset.range W, J (horizontal x H)) = 0 := by
  have hh :
      (∑ x ∈ Finset.range W, ∑ y ∈ Finset.range H, (J (horizontal x y) + J (horizontal x (y + 1)))) =
        (∑ x ∈ Finset.range W, J (horizontal x 0)) +
          (∑ x ∈ Finset.range W, J (horizontal x H)) := by
    simp_rw [sum_range_adjacent]
    rw [Finset.sum_add_distrib]
  have hv' :
      (∑ x ∈ Finset.range W, ∑ y ∈ Finset.range H, (J (vertical x y) + J (vertical (x + 1) y))) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [sum_range_adjacent]
    exact Finset.sum_eq_zero fun y hy => by rw [(hv y (Finset.mem_range.mp hy)).1, (hv y (Finset.mem_range.mp hy)).2, zero_add]
  have hs' :
      (∑ x ∈ Finset.range W, ∑ y ∈ Finset.range H,
        ((J (horizontal x y) + J (horizontal x (y + 1))) +
          (J (vertical x y) + J (vertical (x + 1) y)))) = 0 :=
    Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
      hs x (Finset.mem_range.mp hx) y (Finset.mem_range.mp hy)
  have hadd :
      (∑ x ∈ Finset.range W, ∑ y ∈ Finset.range H, (J (horizontal x y) + J (horizontal x (y + 1)))) +
        (∑ x ∈ Finset.range W, ∑ y ∈ Finset.range H, (J (vertical x y) + J (vertical (x + 1) y))) =
      ∑ x ∈ Finset.range W, ∑ y ∈ Finset.range H,
        ((J (horizontal x y) + J (horizontal x (y + 1))) +
          (J (vertical x y) + J (vertical (x + 1) y))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib.symm
  rw [hh, hv', add_zero] at hadd
  exact hadd.trans hs'

private def seen (c : Color) (W H : ℕ) (e : Edge) : Prop :=
  ∃ x < W, jump c (horizontal x 0) ≠ 0 ∧ Relation.ReflTransGen (cutStep c W H) (horizontal x 0) e

private def retainedJump (c : Color) (W H : ℕ) (e : Edge) : ZMod 2 :=
  if seen c W H e then jump c e else 0

private theorem retained_square_sum (c : Color) (W H : ℕ) (x y : ℕ) (hx : x < W) (hy : y < H) :
    (retainedJump c W H (horizontal x y) + retainedJump c W H (horizontal x (y + 1))) +
      (retainedJump c W H (vertical x y) + retainedJump c W H (vertical (x + 1) y)) = 0 := by
  by_cases hs : ∃ e, onSquare x y e ∧ jump c e ≠ 0 ∧ seen c W H e
  · obtain ⟨e, he, hj, z, hz, hjz, hr⟩ := hs
    have hr' (f : Edge) (hf : onSquare x y f) : retainedJump c W H f = jump c f := by
      by_cases hj' : jump c f = 0
      · simp [retainedJump, hj']
      · have hseen : seen c W H f :=
          ⟨z, hz, hjz, hr.tail ⟨hj, hj', x, hx, y, hy, he, hf⟩⟩
        simp [retainedJump, hseen]
    rw [hr' _ (Or.inl rfl), hr' _ (Or.inr (Or.inl rfl)), hr' _ (Or.inr (Or.inr (Or.inl rfl))),
      hr' _ (Or.inr (Or.inr (Or.inr rfl)))]
    exact raw_square_sum c x y
  · have hr' (f : Edge) (hf : onSquare x y f) : retainedJump c W H f = 0 := by
      by_cases hj' : jump c f = 0
      · simp [retainedJump, hj']
      · have hseen : ¬seen c W H f := fun hf' => hs ⟨f, hf, hj', hf'⟩
        simp [retainedJump, hseen]
    rw [hr' _ (Or.inl rfl), hr' _ (Or.inr (Or.inl rfl)), hr' _ (Or.inr (Or.inr (Or.inl rfl))),
      hr' _ (Or.inr (Or.inr (Or.inr rfl)))]
    simp

/-- If the left boundary has color one and the right boundary has color
zero, some bottom cut edge can reach a top cut edge. Width counts square
columns and height counts square rows, so height zero is allowed. -/
theorem exists_cut_contour (c : Color) (W H : ℕ)
    (hl : ∀ y ≤ H, c 0 y = 1) (hr : ∀ y ≤ H, c W y = 0) :
    ∃ a < W, ∃ b < W,
      jump c (horizontal a 0) ≠ 0 ∧ jump c (horizontal b H) ≠ 0 ∧
        Relation.ReflTransGen (cutStep c W H) (horizontal a 0) (horizontal b H) := by
  have hbot : (∑ x ∈ Finset.range W, retainedJump c W H (horizontal x 0)) = 1 := by
    have hpoint (x : ℕ) (hx : x ∈ Finset.range W) :
        retainedJump c W H (horizontal x 0) = c x 0 + c (x + 1) 0 := by
      change retainedJump c W H (horizontal x 0) = jump c (horizontal x 0)
      by_cases hj : jump c (horizontal x 0) = 0
      · simp [retainedJump, hj]
      · have hs : seen c W H (horizontal x 0) := ⟨x, Finset.mem_range.mp hx, hj, .refl⟩
        simp [retainedJump, hs]
    rw [Finset.sum_congr rfl hpoint, sum_range_adjacent (fun x => c x 0), hl 0 (Nat.zero_le _),
      hr 0 (Nat.zero_le _), add_zero]
  have hzero (y : ℕ) (hy : y < H) :
      retainedJump c W H (vertical 0 y) = 0 ∧ retainedJump c W H (vertical W y) = 0 := by
    have hv₀ : jump c (vertical 0 y) = 0 := by
      change c 0 y + c 0 (y + 1) = 0
      rw [hl _ hy.le, hl _ (Nat.succ_le_of_lt hy)]
      exact bit_add_self _
    have hv₁ : jump c (vertical W y) = 0 := by
      change c W y + c W (y + 1) = 0
      rw [hr _ hy.le, hr _ (Nat.succ_le_of_lt hy), add_zero]
    simp [retainedJump, hv₀, hv₁]
  have hp := boundary_sum_of_squares (retainedJump c W H) W H
    (fun x hx y hy => retained_square_sum c W H x y hx hy) hzero
  rw [hbot] at hp
  have htop : ∃ b < W, retainedJump c W H (horizontal b H) ≠ 0 := by
    by_contra! hn
    rw [Finset.sum_eq_zero (fun b hb => hn b (Finset.mem_range.mp hb)), add_zero] at hp
    exact one_ne_zero hp
  obtain ⟨b, hb, hj⟩ := htop
  have hs : seen c W H (horizontal b H) := by
    by_contra h
    exact hj (by simp [retainedJump, h])
  have hjb : jump c (horizontal b H) ≠ 0 := by simpa [retainedJump, hs] using hj
  obtain ⟨a, ha, hja, hw⟩ := hs
  exact ⟨a, ha, b, hb, hja, hjb, hw⟩

end
end PaperA.FiniteBadEvents.RectangleContour
-/
-- P1 END PaperA.RectangleCutContour

-- P1 SOURCE PaperA.RelayDeletionAssociation block
/-
module

public import PaperA.RelayPairDeletion
public import PaperA.FKDecreasingTilt

/-! The even-ensemble deletion rectangle is at least one for disjoint
deleted edge sets. This follows from FK association on closed edges. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.FiniteBadEvents PaperA.Relay.Current
open PaperA.Relay.Marked PaperA.Relay.Exchange

variable {V E : Type*} [Fintype V] [Fintype E]

def closedOutsideFactor (p : E → ℝ) (H : Finset E) : ℝ :=
  ∏ e, if e ∈ H then 1 else 1 - p e

def retainedIntersection (H₁ H₂ : Finset E) : Finset E := H₁ ∩ H₂

theorem fk_partition_activity (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) :
    partition G (bondFromActivity x) =
      (2 ^ Fintype.card V * ∏ e, (1 - bondFromActivity x e / 2)) * sourceSum G x 0 := by
  have normalized := joint_activity_event G x hx (fun _ => True)
  have uniformTrue (η : Finset E) : uniform (fun _ : cycles G η => True) = 1 := by
    let e : {σ : cycles G η // True} ≃ cycles G η :=
      ⟨Subtype.val,fun σ => ⟨σ,trivial⟩,fun _ => rfl,fun _ => rfl⟩
    rw [uniform,Nat.card_congr e,div_self (Nat.cast_pos.mpr Nat.card_pos).ne']
  simp only [uniformTrue,mul_one,graphLaw_sum G (bondFromActivity_mem x hx),eventMass,ite_true,
    sum_sourcePoint] at normalized
  have eq := congrArg (fun z : ℝ => z * partition G (bondFromActivity x)) normalized
  have ne := (partition_pos G (bondFromActivity_mem x hx)).ne'
  simp only [one_mul,prefactor] at eq
  convert eq using 1
  field_simp [ne]

omit [Fintype V] in
theorem closed_fk_weight (G : Graph V E) (p : E → ℝ) (H A : Finset E) :
    (if A ⊆ H then weight G p A else 0) =
      closedOutsideFactor p H * weight G (cavityActivity H p) A := by
  by_cases sub : A ⊆ H
  · rw [ite_eq_left sub]
    unfold closedOutsideFactor weight
    rw [mul_left_comm,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro e _
    by_cases inH : e ∈ H
    · simp [cavityActivity,bondFactor,inH]
    · have out : e ∉ A := fun he => inH (sub he)
      simp [cavityActivity,bondFactor,inH,out]
  · obtain ⟨e,he,hn⟩ := Finset.not_subset.mp sub
    have zero : bondFactor (cavityActivity H p) A e = 0 := by
      simp [bondFactor,cavityActivity,he,hn]
    rw [ite_eq_right sub,weight,Finset.prod_eq_zero (Finset.mem_univ e) zero,mul_zero,mul_zero]

omit [Fintype V] in
theorem fk_closed_graphEvent (G : Graph V E) (p : E → ℝ) (H : Finset E) :
    graphEvent G p (fun A => A ⊆ H) =
      closedOutsideFactor p H * partition G (cavityActivity H p) / partition G p := by
  unfold graphEvent graphLaw partition
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  by_cases sub : A ⊆ H
  · rw [ite_eq_left sub]
    exact congrArg (fun z : ℝ => z / ∑ A : Finset E, weight G p A)
      (by simpa only [ite_eq_left sub] using closed_fk_weight G p H A)
  · rw [ite_eq_right sub]
    exact (by simpa only [ite_eq_right sub,zero_div] using
      (congrArg (fun z : ℝ => z / ∑ A : Finset E, weight G p A) (closed_fk_weight G p H A)))

omit [Fintype V] in
theorem closed_prefactor_adjustment (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (H : Finset E) :
    closedOutsideFactor (bondFromActivity x) H * (∏ e : E, (1 - bondFromActivity (cavityActivity H x) e / 2)) =
      closedOutsideFactor x H * (∏ e : E, (1 - bondFromActivity x e / 2)) := by
  unfold closedOutsideFactor
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e ∈ H
  · simp [he,bondFromActivity,cavityActivity]
  · have ne : 1 + x e ≠ 0 := by linarith [hx e]
    simp only [he,ite_false,bondFromActivity,cavityActivity]
    field_simp
    ring

theorem fk_closed_graphEvent_activity (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (H : Finset E) :
    graphEvent G (bondFromActivity x) (fun A => A ⊆ H) =
      closedOutsideFactor x H * (sourceSum G (cavityActivity H x) 0 / sourceSum G x 0) := by
  let y := cavityActivity H x
  let p := bondFromActivity x
  let q := bondFromActivity y
  have hy (e : E) : 0 ≤ y e ∧ y e ≤ 1 := by
    unfold y cavityActivity
    split
    · exact hx e
    · norm_num
  have hpq : cavityActivity H p = q := by
    funext e
    by_cases h : e ∈ H <;> simp [p,q,y,cavityActivity,h,bondFromActivity]
  rw [fk_closed_graphEvent,hpq,fk_partition_activity G y hy,fk_partition_activity G x hx]
  change closedOutsideFactor p H *
    ((2 ^ Fintype.card V * ∏ e, (1 - q e / 2)) * sourceSum G y 0) /
      ((2 ^ Fintype.card V * ∏ e, (1 - p e / 2)) * sourceSum G x 0) = _
  have adjust := closed_prefactor_adjustment x (fun e => (hx e).1) H
  change closedOutsideFactor p H * (∏ e : E, (1 - q e / 2)) =
    closedOutsideFactor x H * (∏ e : E, (1 - p e / 2)) at adjust
  have pPos : 0 < (∏ e : E, (1 - p e / 2)) :=
    Finset.prod_pos fun e _ => by linarith [(bondFromActivity_mem x hx e).2]
  calc
    _ = (closedOutsideFactor p H * (∏ e : E, (1 - q e / 2))) * (2 ^ Fintype.card V * sourceSum G y 0) /
        ((2 ^ Fintype.card V * ∏ e, (1 - p e / 2)) * sourceSum G x 0) := by ring
    _ = ((2 ^ Fintype.card V * ∏ e : E, (1 - p e / 2)) *
          (closedOutsideFactor x H * sourceSum G y 0)) /
        ((2 ^ Fintype.card V * ∏ e : E, (1 - p e / 2)) * sourceSum G x 0) := by
      rw [adjust]
      ring
    _ = _ := by
      rw [mul_div_mul_left _ _ (mul_pos (by positivity) pPos).ne',mul_div_assoc]

theorem closed_fk_association (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (H₁ H₂ : Finset E) :
    graphEvent G p (fun A => A ⊆ H₁) * graphEvent G p (fun A => A ⊆ H₂) ≤
      graphEvent G p (fun A => A ⊆ H₁ ∩ H₂) := by
  let A (P : Finset E) := P ⊆ H₁
  let B (P : Finset E) := P ⊆ H₂
  have opp := graphEvent_inter_le_mul G hp (fun P => ¬ A P) B
    (fun P Q sub hp' hq => hp' (sub.trans hq)) (fun P Q sub hb => sub.trans hb)
  rw [graphEvent_compl G hp A] at opp
  have split : graphEvent G p (fun P => P ⊆ H₁ ∩ H₂) +
      graphEvent G p (fun P => ¬ A P ∧ B P) = graphEvent G p B := by
    unfold graphEvent
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro P _
    by_cases ha : P ⊆ H₁ <;> by_cases hb : P ⊆ H₂ <;>
      simp [A,B,ha,hb,Finset.subset_inter_iff]
  linarith only [opp,split]

theorem even_rectangle_ge_one_of_disjoint_cuts (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e < 1) (H₁ H₂ : Finset E) (cover : ∀ e, e ∈ H₁ ∨ e ∈ H₂) :
    1 ≤ deletionRectangle (sourceSum G x 0)
      (sourceSum G (cavityActivity H₁ x) 0) (sourceSum G (cavityActivity H₂ x) 0)
      (sourceSum G (cavityActivity (retainedIntersection H₁ H₂) x) 0) := by
  let z := sourceSum G x 0
  let z₁ := sourceSum G (cavityActivity H₁ x) 0
  let z₂ := sourceSum G (cavityActivity H₂ x) 0
  let z₁₂ := sourceSum G (cavityActivity (retainedIntersection H₁ H₂) x) 0
  let f := closedOutsideFactor x
  have hunit (e : E) : 0 ≤ x e ∧ x e ≤ 1 := ⟨(hx e).1,(hx e).2.le⟩
  have assoc := closed_fk_association G (bondFromActivity_mem x hunit) H₁ H₂
  simp only [fk_closed_graphEvent_activity G x hunit] at assoc
  change (f H₁ * (z₁ / z)) * (f H₂ * (z₂ / z)) ≤ f (H₁ ∩ H₂) * (z₁₂ / z) at assoc
  have same : f (H₁ ∩ H₂) = f H₁ * f H₂ := by
    unfold f closedOutsideFactor
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    have c := cover e
    by_cases h₁ : e ∈ H₁ <;> by_cases h₂ : e ∈ H₂ <;>
      simp [h₁,h₂] at c ⊢
  have fp (H : Finset E) : 0 < f H :=
    Finset.prod_pos fun e _ => by split <;> first | exact zero_lt_one | exact sub_pos.mpr (hx e).2
  have zp : 0 < z := sourceSum_zero_pos G x (fun e => (hx e).1)
  have zp' (H : Finset E) : 0 < sourceSum G (cavityActivity H x) 0 :=
    sourceSum_zero_pos G _ (cavityActivity_nonneg H (fun e => (hx e).1))
  rw [same] at assoc
  have lhs : (f H₁ * (z₁ / z)) * (f H₂ * (z₂ / z)) =
      (f H₁ * f H₂) * (z₁ / z * (z₂ / z)) := by ring
  rw [lhs] at assoc
  have rat := le_of_mul_le_mul_left assoc (mul_pos (fp H₁) (fp H₂))
  have num : z₁ / z * (z₂ / z) * z = (z₁ * z₂) / z := by field_simp [zp.ne']
  have le := (le_div_iff₀ zp).mp rat
  rw [num] at le
  have key := (div_le_iff₀ zp).mp le
  exact (le_div_iff₀ (mul_pos (zp' H₁) (zp' H₂))).mpr (by simpa only [one_mul] using key)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayDeletionAssociation

-- P1 SOURCE PaperA.RelayFourPointCovariance block
/-
module

public import PaperA.RelayFourSourceTransport
public import PaperA.RelayDeletionLocalBound

/-! The finite four-point inequality follows by switching along a path in
the symmetric difference of two high-temperature supports. -/

@[expose] public section
namespace PaperA.Relay.Exchange
noncomputable section
open scoped Classical symmDiff
open PaperA.FK PaperA.Ising PaperA.FiniteBadEvents PaperA.Relay.Tube

variable {V E : Type*} [Fintype V] [Fintype E]

theorem sourceSum_four_point_le (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (a b c d : V) :
    sourceSum G x (twoSource a b + twoSource c d) * sourceSum G x 0 ≤
      sourceSum G x (twoSource a b) * sourceSum G x (twoSource c d) +
        (sourceSum G x (twoSource a c) * sourceSum G x (twoSource b d) +
          sourceSum G x (twoSource a d) * sourceSum G x (twoSource b c)) := by
  let ξ := twoSource a b + twoSource c d
  let A := sourcePair G ξ 0
  let B (v : V) (P : Finset E × Finset E) := A P ∧ Reach G (P.1 ∆ P.2) a v
  let μ := sourcePairWeight x
  have nonneg := sourcePairWeight_nonneg x hx
  have cover (P : Finset E × Finset E) (hP : A P) : B b P ∨ B c P ∨ B d P := by
    have total : (incident G).mulVecLin (edgeBits (P.1 ∆ P.2)) = ξ := by
      rw [edgeBits_xor,map_add,hP.1,hP.2,add_zero]
    rcases first_source_reach_of_four_boundary total with hb | hc | hd
    · exact .inl ⟨hP,hb⟩
    · exact .inr (.inl ⟨hP,hc⟩)
    · exact .inr (.inr ⟨hP,hd⟩)
  have bound (v : V) (η : Bits V) (paired : ξ + twoSource a v = η) :
      eventMass μ (B v) ≤ sourceSum G x (twoSource a v) * sourceSum G x η := by
    have switched := connected_source_pair_mass_le G x hx ξ 0 a v
    change eventMass μ (B v) ≤ eventMass μ (sourcePair G (ξ + twoSource a v) (0 + twoSource a v)) at switched
    rw [paired,zero_add,sourcePair_mass,mul_comm (sourceSum G x η)] at switched
    exact switched
  have bPair : ξ + twoSource a b = twoSource c d := by
    change (twoSource a b + twoSource c d) + twoSource a b = _
    rw [add_right_comm,ZModModule.add_self,zero_add]
  have cPair : ξ + twoSource a c = twoSource b d := by
    change (twoSource a b + twoSource c d) + twoSource a c = _
    unfold twoSource
    calc
      _ = (Pi.single a 1 + Pi.single a 1) + (Pi.single c 1 + Pi.single c 1) +
          (Pi.single b 1 + Pi.single d 1) := by abel
      _ = _ := by rw [ZModModule.add_self,ZModModule.add_self,zero_add,zero_add]
  have dPair : ξ + twoSource a d = twoSource b c := by
    change (twoSource a b + twoSource c d) + twoSource a d = _
    unfold twoSource
    calc
      _ = (Pi.single a 1 + Pi.single a 1) + (Pi.single d 1 + Pi.single d 1) +
          (Pi.single b 1 + Pi.single c 1) := by abel
      _ = _ := by rw [ZModModule.add_self,ZModModule.add_self,zero_add,zero_add]
  calc
    _ = eventMass μ A := (sourcePair_mass G x ξ 0).symm
    _ ≤ eventMass μ (fun P => B b P ∨ B c P ∨ B d P) := eventMass_mono nonneg cover
    _ ≤ eventMass μ (B b) + (eventMass μ (B c) + eventMass μ (B d)) :=
      (PaperA.Relay.Current.eventMass_or_le μ nonneg (B b) (fun P => B c P ∨ B d P)).trans
        (add_le_add le_rfl (PaperA.Relay.Current.eventMass_or_le μ nonneg (B c) (B d)))
    _ ≤ _ := add_le_add (bound b _ bPair) (add_le_add (bound c _ cPair) (bound d _ dPair))

theorem source_four_point_covariance_le (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (a b c d : V) :
    sourceSum G x (twoSource a b + twoSource c d) / sourceSum G x 0 -
        sourceCorrelation G x a b * sourceCorrelation G x c d ≤
      sourceCorrelation G x a c * sourceCorrelation G x b d +
        sourceCorrelation G x a d * sourceCorrelation G x b c := by
  have hp := sourceSum_zero_pos G x hx
  have sums := sourceSum_four_point_le G x hx a b c d
  have difference := sub_le_iff_le_add.mpr (sums.trans_eq
    (add_comm (sourceSum G x (twoSource a b) * sourceSum G x (twoSource c d)) _))
  unfold sourceCorrelation
  simp only [div_mul_div_comm,← add_div]
  rw [← mul_div_mul_right (sourceSum G x (twoSource a b + twoSource c d))
    (sourceSum G x 0) hp.ne',← sub_div]
  exact div_le_div_of_nonneg_right difference (mul_nonneg hp.le hp.le)

theorem sourceMomentOn_four_point_covariance_le (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (H : Finset E) (a b c d : V) :
    sourceMomentOn G x H (twoSource a b + twoSource c d) -
        sourceMomentOn G x H (twoSource a b) * sourceMomentOn G x H (twoSource c d) ≤
      sourceCorrelationOn G x H a c * sourceCorrelationOn G x H b d +
        sourceCorrelationOn G x H a d * sourceCorrelationOn G x H b c := by
  let y (e : E) := if e ∈ H then x e else 0
  have hy (e : E) : 0 ≤ y e := by
    dsimp only [y]
    split
    · exact hx e
    · rfl
  have compare (q : Bits V) : sourceSumOn G x H q = sourceSum G y q :=
    sourceSumOn_eq_zero_extension G x H q
  simp only [sourceMomentOn,sourceCorrelationOn,compare]
  exact source_four_point_covariance_le G y hy a b c d

end
end PaperA.Relay.Exchange
-/
-- P1 END PaperA.RelayFourPointCovariance

-- P1 SOURCE PaperA.RelayLaneScanChain block
/-
module

public import PaperA.RelayLaneScanSchedule
public import PaperA.RelayWordMembranePhase

/-! The sum of the actual stage face chains has boundary equal to the
change of the first physical coordinate over the entire relay. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient
open PaperA.Relay.Tube PaperA.Relay.Exchange PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

def laneFaceWord (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ} (fits : LaneSweepFits lane τ B)
    (u : LaneTuple lane) : FaceWord L :=
  (List.finRange (lane.M + 2)).flatMap (stageWordOnTuple lane hL fits u)

theorem nativeFaceWord_lane (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ} (fits : LaneSweepFits lane τ B)
    (u : LaneTuple lane) (kind : PauliKind) :
    nativeFaceWord hL kind (laneFaceWord lane hL fits u) = laneNativeWord lane hL fits u kind := by
  simp only [laneFaceWord,nativeFaceWord,laneNativeWord,List.map_flatMap]

theorem faceWordTwoChain_append (hL : 5 ≤ L) (a b : FaceWord L) :
    faceWordTwoChain hL (a ++ b) = faceWordTwoChain hL a + faceWordTwoChain hL b := by
  apply Subtype.ext
  change recode faceKey (faceWordChain (a ++ b)) = recode faceKey (faceWordChain a) + recode faceKey (faceWordChain b)
  rw [faceWordChain_append,map_add]

theorem faceWordTwoChain_flatMap {I : Type*} (hL : 5 ≤ L) (stages : List I) (w : I → FaceWord L) :
    faceWordTwoChain hL (stages.flatMap w) = (stages.map (fun i => faceWordTwoChain hL (w i))).sum := by
  induction stages with
  | nil => exact faceWordTwoChain_nil hL
  | cons i rest ih => simp only [List.flatMap_cons, faceWordTwoChain_append, ih, List.map_cons, List.sum_cons]

theorem laneFaceWord_twoChain (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ} (fits : LaneSweepFits lane τ B)
    (u : LaneTuple lane) :
    faceWordTwoChain hL (laneFaceWord lane hL fits u) = ∑ i, faceWordTwoChain hL (stageWordOnTuple lane hL fits u i) := by
  rw [laneFaceWord,faceWordTwoChain_flatMap]
  change (List.map _ (List.ofFn id)).sum = _
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

def laneStageExchangeMask (lane : Lane L) (u : LaneTuple lane) (i : Fin (lane.M+2)) : Finset (Bond L) :=
  let t := lane.run i.val u
  selected (graph L) (t.1,t.2 i) (lane.activeTubes i.val)

theorem lane_run_stage_first (lane : Lane L) (u : LaneTuple lane) (i : Fin (lane.M+2)) :
    (lane.run (i.val+1) u).1 = scanDifference (lane.run i.val u).1 (laneStageExchangeMask lane u i) := by
  let t := lane.run i.val u
  let U := lane.activeTubes i.val
  change (tubeSlot (lane.partner i.val) U t).1 = _
  rw [lane.partner_at i]
  exact congrArg Prod.fst (tubeSlot_active i U t)

theorem bondMaskChain_scanDifference (A B : Finset (Bond L)) :
    bondMaskChain (scanDifference A B) = bondMaskChain A + bondMaskChain B := by
  simp only [bondMaskChain,edgeBits_scanDifference,map_add]

theorem stageWordOnTuple_cubical_boundary (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u) (i : Fin (lane.M+2)) :
    d 4 (faceWordTwoChain hL (stageWordOnTuple lane hL fits u i)).val =
      bondMaskChain (lane.run (i.val+1) u).1 + bondMaskChain (lane.run i.val u).1 := by
  let w := stageWordOnTuple lane hL fits u i
  have maskEnd : faceWordMask w = laneStageExchangeMask lane u i :=
    (stageWordOnTuple_spec lane hL cut gap fits dom i .z).2.1
  change d 4 (recode faceKey (faceWordChain w)) = _
  rw [← faceWordMask_chain,maskEnd,lane_run_stage_first,bondMaskChain_scanDifference,
    add_right_comm,ZModModule.add_self,zero_add]

omit [NeZero L] in
theorem chain_sum_stage_changes (F : ℕ → Chain (Grid.Word L 4)) (n : ℕ) :
    (∑ i ∈ Finset.range n, (F (i+1) + F i)) = F n + F 0 := by
  induction n with
  | zero => rw [Finset.range_zero,Finset.sum_empty,ZModModule.add_self]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    calc
      _ = (F n+F n)+(F (n+1)+F 0) := by ac_rfl
      _ = _ := by rw [ZModModule.add_self,zero_add]

theorem laneFaceWord_cubical_boundary (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u) :
    d 4 (faceWordTwoChain hL (laneFaceWord lane hL fits u)).val =
      bondMaskChain (lane.run (lane.M+2) u).1 + bondMaskChain u.1 := by
  let F : ℕ → Chain (Grid.Word L 4) := fun j => bondMaskChain (lane.run j u).1
  rw [laneFaceWord_twoChain]
  change d 4 ((grade (L := L) (n := 4) 2).subtype (∑ i,
    faceWordTwoChain hL (stageWordOnTuple lane hL fits u i))) = F (lane.M+2) + F 0
  rw [map_sum,map_sum]
  calc
    _ = ∑ i : Fin (lane.M+2), (F (i.val+1)+F i.val) :=
      Finset.sum_congr rfl fun i _ => stageWordOnTuple_cubical_boundary lane hL cut gap fits dom i
    _ = _ := by rw [Fin.sum_univ_eq_sum_range (fun j => F (j+1)+F j),chain_sum_stage_changes]

theorem laneFaceWord_mask_eq_endpointXor (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u) :
    faceWordMask (laneFaceWord lane hL fits u) = scanDifference u.1 (lane.run (lane.M+2) u).1 := by
  apply framedMaskChain_injective hL (Equiv.refl Axis)
  unfold framedMaskChain
  congr 1
  rw [faceWordMask_chain,bondMaskChain_scanDifference]
  exact (laneFaceWord_cubical_boundary lane hL cut gap fits dom).trans (add_comm _ _)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLaneScanChain

-- P1 SOURCE PaperA.RelayLaneScanSchedule block
/-
module

public import PaperA.RelayLaneSweepScale
public import PaperA.RelayNativeFixedSlot

/-! Assemble the stage sweeps on the good tuple and identify each
completed native stage with the next tuple in the exchange itinerary. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.Relay.Tube PaperA.Relay.Exchange
open PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

def stageWordOnTuple (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ} (fits : LaneSweepFits lane τ B)
    (u : LaneTuple lane) (i : Fin (lane.M + 2)) : FaceWord L :=
  let s := lane.run i.val u
  stageFaceWord lane hL i τ (fits.room i) (scanDifference s.1 (s.2 i))

set_option maxHeartbeats 850000 in
theorem stageWordOnTuple_spec (lane : Lane L) (hL : 5 ≤ L) {τ budget : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) (fits : LaneSweepFits lane τ budget)
    {u : LaneTuple lane} (d : lane.densityDomain τ u) (i : Fin (lane.M + 2)) (kind : PauliKind) :
    let w := stageWordOnTuple lane hL fits u i
    let s := lane.run i.val u
    let E := selected (graph L) (s.1,s.2 i) (lane.activeTubes i.val)
    (nativeFaceWord hL kind w).length = L^2 ∧
      faceWordMask w = E ∧
      lane.scanAt i (faceWordMask ∘ stageFaceWord lane hL i τ (fits.room i)) u = lane.run (i.val + 1) u ∧
      ∀ n, ((faceWordMask (w.take n)) \ E).card ≤ budget := by
  intro w s E
  have ran := lane_run_has_types lane hL cut gap u ⟨d.1,d.2.1⟩ i.val (by omega) (fun j _ => d.2.2.1 j)
  obtain ⟨len,ends,prefixBound⟩ := stageFaceWord_spec lane hL i cut gap (fits.room i) (fits.fit i)
    (P := (s.1,s.2 i)) ran.1.1 (ran.1.2 i) (d.2.2.1 i) kind
  have boundary : boundary₂ (faceWordChain w) = edgeEncoding (edgeBits E) := by
    rw [← faceWordMask_encoding,show faceWordMask w = E from ends]
  exact ⟨len,ends,scanAt_complete_eq_exchange lane i _ u boundary,
    fun n => (prefixBound n).1.trans (fits.cap i)⟩

theorem stageWordOnTuple_native_endState (lane : Lane L) (hL : 5 ≤ L) {τ budget : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) (fits : LaneSweepFits lane τ budget)
    {u : LaneTuple lane} (d : lane.densityDomain τ u) (i : Fin (lane.M + 2))
    (kind : PauliKind) (syndrome : Syndrome (L := L)) :
    let s := lane.run i.val u
    let E := selected (graph L) (s.1,s.2 i) (lane.activeTubes i.val)
    let w := stageWordOnTuple lane hL fits u i
    (endState hL syndrome (nativeFaceWord hL kind w)).val = syndrome.val +
      (match kind with
      | .z => (edgeEncoding (edgeBits E),0)
      | .x => (0,edgeEncoding (edgeBits E))) := by
  intro s E w
  have ends : faceWordMask w = E := (stageWordOnTuple_spec lane hL cut gap fits d i kind).2.1
  rw [nativeFaceWord_endState,← faceWordMask_encoding,ends]
  cases kind <;> rfl

def laneNativeWord (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ} (fits : LaneSweepFits lane τ B)
    (u : LaneTuple lane) (kind : PauliKind) : Word L :=
  (List.finRange (lane.M + 2)).flatMap fun i => nativeFaceWord hL kind (stageWordOnTuple lane hL fits u i)

theorem laneNativeWord_length (lane : Lane L) (hL : 5 ≤ L) {τ budget : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) (fits : LaneSweepFits lane τ budget)
    {u : LaneTuple lane} (d : lane.densityDomain τ u) (kind : PauliKind) :
    (laneNativeWord lane hL fits u kind).length = (lane.M+2)*L^2 := by
  have aux (stages : List (Fin (lane.M+2))) :
      (stages.flatMap fun i => nativeFaceWord hL kind (stageWordOnTuple lane hL fits u i)).length =
        stages.length * L^2 := by
    induction stages with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons,List.length_append,(stageWordOnTuple_spec lane hL cut gap fits d i kind).1,
        ih,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm]
  rw [laneNativeWord,aux,List.length_finRange]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLaneScanSchedule

-- P1 SOURCE PaperA.RelayParallelTubeNativeScan block
/-
module

public import PaperA.RelayParallelCylinder
public import PaperA.RelayCylinderMaskLocality

/-! Physical native scan for one actual parallel-tube exchange.
The finite arithmetic budget is sufficient for padding each layer. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.ThermalDynamics PaperA.Relay.Tube PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def parallelTubeNativeFaceWord (hL : 5 ≤ L) (f : Directions) (a : Vertex L)
    (dir : Axis) (frame : Equiv.Perm Axis) (o₀ : Fin L)
    (ρ g τ : ℕ) (room : g + 2 * (ρ + (τ + 3)) + 1 < L)
    (xorMask : Finset (Bond L)) : FaceWord L :=
  let r := ρ + (τ+3)
  let B := tubeScanBox a r g dir frame (by omega)
  let S := fun x => transverseSection (framedMaskChain frame
    (parallelTubeConnector hL f a r xorMask x)) x
  framedCylinderFaceWord frame a o₀ (B 0).start (B 1).start (B 0).width (B 1).width xorMask S

theorem parallelTubeNativeFaceWord_spec (hL : 5 ≤ L) (f : Directions) (a : Vertex L)
    {dir : Axis} (transverse : dir ≠ f.long) (frame : Equiv.Perm Axis) (frameLong : frame 0 = f.long)
    {P : Finset (Bond L) × Finset (Bond L)} {otherU otherW : Set (Vertex L)}
    {ρ g τ : ℕ} (room : g + 2 * (ρ + (τ + 3)) + 1 < L)
    (exchange : TubeExchange P (tube f.long ρ a) (tube f.long ρ (shift dir g a)) otherU otherW τ
      (Pi.single f.long 1))
    (phys₁ : physical (edgeBits P.1)) (phys₂ : physical (edgeBits P.2))
    (fit : let r := ρ + (τ+3)
      let B := tubeScanBox a r g dir frame (by omega)
      let H := max (g + 8*r + 2*((2*r+1)^3*(8*r))) (8*(2*r+1)^3)
      ((B 0).width + (B 1).width + 1) * (5*H) ≤ L)
    (o₀ : Fin L) (kind : PauliKind) :
    let r := ρ + (τ+3)
    let B := tubeScanBox a r g dir frame (by omega)
    let H := max (g + 8*r + 2*((2*r+1)^3*(8*r))) (8*(2*r+1)^3)
    let E := selected (graph L) P (tube f.long ρ a ∪ tube f.long ρ (shift dir g a))
    let w := parallelTubeNativeFaceWord hL f a dir frame o₀ ρ g τ room E
    (nativeFaceWord hL kind w).length = L^2 ∧ faceWordMask w = E ∧
      ∀ t, ((faceWordMask (w.take t)) \ E).card ≤ 20 * H ∧
        ∀ e ∈ faceWordMask (w.take t), Inside (graph L) (cylinderVertexRegion frame B) e := by
  intro r B H E w
  let S := fun x => transverseSection (framedMaskChain frame (parallelTubeConnector hL f a r E x)) x
  have input := parallelTube_sweep_input hL f a transverse frame frameLong room exchange phys₁ phys₂
  obtain ⟨len,ends,prefixBound⟩ := framedCylinderFaceWord_spec hL frame a o₀ (B 0).start (B 1).start
    (B 0).width (B 1).width (B 0).width_lt (B 1).width_lt (fun _ => B 2) E S H input fit kind
  refine ⟨len,ends,fun t => ⟨prefixBound t,?_⟩⟩
  have loc := framedCylinderFaceWord_inside hL frame a o₀ E input t
  rw [← tubeScanBox_decompose B] at loc
  exact loc

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayParallelTubeNativeScan

-- P1 SOURCE PaperA.RelayPlusMagnetizationLimit block
/-
module

public import PaperA.RelayLatticeSharpnessBoxes
public import PaperA.RelayCriticalPlusCenters

/-! The infimum of the finite plus-boundary center magnetizations is
their decreasing thermodynamic limit on the actual lattice cubes. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Enlarging the variable set of the finite Ising model can only lower
its center magnetization when exterior spins are fixed to plus. -/
theorem conditionalCenterMean_plus_le_of_subset (G : Graph V E) (A B : Finset V)
    (sub : A ⊆ B) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (u : ↥A) :
    conditionalCenterMean G B K ⟨u.val,sub u.property⟩ 0 ≤ conditionalCenterMean G A K u 0 := by
  let v : ↥B := ⟨u.val,sub u.property⟩
  let condition (σ : Bits V) : Prop := ∀ z ∉ B, σ z = 0
  let f (σ : Bits V) : ℝ := if condition σ then 1 else 0
  let μ := isingSpinMass G K
  let Z := ∑ σ : Bits V, f σ * μ σ
  have invariant (C : Finset V) (incl : C ⊆ B) (ξ : ExteriorSpins C) (s : Bits (↥C)) :
      f (exteriorInteriorSpinEquiv C (ξ,s)) = f (extendExteriorSpins C ξ) := by
    have read (z : V) (hz : z ∉ B) :
        exteriorInteriorSpinEquiv C (ξ,s) z = extendExteriorSpins C ξ z := by
      have out : z ∉ C := fun h => hz (incl h)
      simp [exteriorInteriorSpinEquiv,fillInteriorSpins,out]
    have eq : condition (exteriorInteriorSpinEquiv C (ξ,s)) ↔ condition (extendExteriorSpins C ξ) :=
      ⟨fun h z hz => (read z hz).symm.trans (h z hz),fun h z hz => (read z hz).trans (h z hz)⟩
    by_cases h : condition (exteriorInteriorSpinEquiv C (ξ,s))
    · simp only [f,h,eq.mp h,ite_true]
    · have h' : ¬condition (extendExteriorSpins C ξ) := fun h' => h (eq.mpr h')
      simp only [f,h,h',ite_false]
  have exteriorZero (σ : Bits V) (h : condition σ) :
      conditionalCenterMean G B K v σ = conditionalCenterMean G B K v 0 := by
    have same (s : Bits (↥B)) : fillInteriorSpins B σ s = fillInteriorSpins B 0 s := by
      funext z
      by_cases hz : z ∈ B
      · simp [fillInteriorSpins,hz]
      · simpa [fillInteriorSpins,hz] using h z hz
    unfold conditionalCenterMean exteriorConditionalSpinMass
    simp_rw [same]
  have μpos (σ : Bits V) : 0 < μ σ := by
    have wz (s : Bits V) : 0 < isingWeight G K s := Real.exp_pos _
    unfold μ isingSpinMass
    exact div_pos (wz σ) (Finset.sum_pos' (fun s _ => (wz s).le) ⟨0,Finset.mem_univ _,wz 0⟩)
  have fneg (σ : Bits V) : 0 ≤ f σ := by unfold f; split <;> norm_num
  have Zpos : 0 < Z := by
    apply Finset.sum_pos' (fun σ _ => mul_nonneg (fneg σ) (μpos σ).le)
    refine ⟨0,Finset.mem_univ _,?_⟩
    have h : condition (0 : Bits V) := fun _ _ => rfl
    simpa only [f,h,ite_true,one_mul] using μpos 0
  have joint : (∑ σ : Bits V, (spinSign (σ u.val)*f σ)*μ σ) =
      conditionalCenterMean G B K v 0 * Z := by
    change (∑ σ : Bits V, (spinSign (σ v.val)*f σ)*isingSpinMass G K σ) = _
    rw [replace_spin_by_conditional_center G B K v f (invariant B le_rfl)]
    unfold Z
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : condition σ
    · rw [exteriorZero σ h]
      ring
    · simp [f,h]
  have estimate :
      (∑ σ : Bits V, (spinSign (σ u.val)*f σ)*μ σ) ≤ conditionalCenterMean G A K u 0 * Z := by
    rw [show (∑ σ : Bits V, (spinSign (σ u.val)*f σ)*μ σ) =
      ∑ σ : Bits V, (conditionalCenterMean G A K u σ*f σ)*μ σ from
        replace_spin_by_conditional_center G A K u f (invariant A sub)]
    unfold Z
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_conditionalCenterMean_le_plus G A K hK u σ))
      (mul_nonneg (fneg σ) (μpos σ).le)
  rw [joint] at estimate
  exact le_of_mul_le_mul_right estimate Zpos

end
end PaperA.Ising.StaticWinding

namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators Topology NNReal
open Filter PaperA.Cubical PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.CompletePauliLift

theorem centeredCube_center_mem {r R : ℕ} (h : r ≤ R) :
    center R ∈ centeredCube h :=
  Finset.mem_map.mpr ⟨center r,Finset.mem_univ _,centerVertices_center h⟩

private theorem smallInterior_eq_centeredCube (r : ℕ) :
    variableInterior (boxOuterBoundary (r+1)) = centeredCube (Nat.le_succ r) := by
  ext u
  rw [mem_variableInterior,not_mem_boxOuterBoundary_iff,mem_centeredCube]
  constructor <;> intro h j <;> have := h j <;> omega

theorem centeredCube_plus_eq_latticeBoxPlus (K : ℝ≥0) (r T : ℕ) (fit : r+1 ≤ T) :
    let h : r ≤ T := by omega
    conditionalCenterMean (boxGraph T) (centeredCube h) (fun _ => (K : ℝ))
      ⟨center T,centeredCube_center_mem h⟩ 0 = latticeBoxPlus K r := by
  intro h
  let S := variableInterior (boxOuterBoundary (r+1))
  let i := centerEmbedding fit
  have eq : S.map i.vertex = centeredCube h := by
    change S.map (centerVertices fit) = _
    rw [show S = centeredCube (Nat.le_succ r) from smallInterior_eq_centeredCube r,centeredCube_nested]
  have covers (f : BoxBond T) :
      (boxGraph T).src f ∈ S.map i.vertex ∨ (boxGraph T).dst f ∈ S.map i.vertex → f ∈ Set.range i.edge :=
    centerEmbedding_covers_interior fit S
      (fun v hv => (not_mem_boxOuterBoundary_iff v).mp ((mem_variableInterior _ v).mp hv)) f
  have mean := conditionalCenterMean_allPlus_of_incident_embedding (boxGraph (r+1)) (boxGraph T)
    S i.vertex i.edge (fun _ => (K : ℝ)) (fun _ => (K : ℝ)) (fun _ => rfl)
    (fun e => Or.inl ⟨i.src_eq e,i.dst_eq e⟩) covers (boxArmCenter r)
  have transport (A : Finset (BoxVertex T)) (hA : S.map i.vertex = A) (v : ↥A) (hv : v.val = center T) :
      conditionalCenterMean (boxGraph T) A (fun _ => (K : ℝ)) v 0 = latticeBoxPlus K r := by
    subst A
    have center_map : i.vertex (boxArmCenter r).val = center T := centerVertices_center fit
    rw [show v = mapInteriorVerts i.vertex S (boxArmCenter r) from Subtype.ext (hv.trans center_map.symm)]
    exact mean.trans (latticeBoxPlus_eq_small_box K r).symm
  exact transport _ eq _ rfl

theorem latticeBoxPlus_antitone_radius (K : ℝ≥0) : Antitone (latticeBoxPlus K) := by
  intro r R h
  let T := R+1
  have fit : r+1 ≤ T := Nat.succ_le_succ h
  let hr : r ≤ T := by omega
  let hR : R ≤ T := by omega
  have incl : centeredCube hr ⊆ centeredCube hR := by
    intro u hu
    apply (mem_centeredCube hR u).mpr
    intro j
    have b := (mem_centeredCube hr u).mp hu j
    omega
  have m := conditionalCenterMean_plus_le_of_subset (boxGraph T) _ _ incl (fun _ => (K : ℝ))
    (fun _ => K.property) ⟨center T,centeredCube_center_mem hr⟩
  exact (centeredCube_plus_eq_latticeBoxPlus K R T le_rfl).symm.le.trans
    ((m.trans_eq (centeredCube_plus_eq_latticeBoxPlus K r T fit)))

theorem latticeBoxPlus_tendsto_inf (K : ℝ≥0) :
    Tendsto (latticeBoxPlus K) atTop (𝓝 (⨅ r : ℕ, latticeBoxPlus K r)) := by
  have below : BddBelow (Set.range (latticeBoxPlus K)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨r,rfl⟩
    unfold latticeBoxPlus
    exact (abs_nonneg _).trans (abs_conditionalCenterMean_le_plus _ _ _ (fun _ => K.property) _ 0)
  exact tendsto_atTop_ciInf (latticeBoxPlus_antitone_radius K) below

end
end PaperA.Ising.Xi


-/
-- P1 END PaperA.RelayPlusMagnetizationLimit

-- P1 SOURCE PaperA.RelayTubeChannelProbability block
/-
module

public import PaperA.IsingStaticFreeAxisBoxes

/-! Stitch the fixed free boxes in the narrow rectangle that fits in the
inner tube. Both axial margins and the remainder use straight segments. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.FK PaperA.Ising PaperA.Cubical
open PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox

def tubeChannelTop (L m : ℕ) (i j : Axis) : ℕ :=
  if j = i then L - 1 else 2 * m

def tubeChannelLane (L m : ℕ) (i : Axis) (k : ℕ) (hk : k ≤ L - 1) :
    RectVertex (tubeChannelTop L m i) :=
  fun j => ⟨if j = i then k else m, by by_cases hj : j = i <;> simp [tubeChannelTop,hj] <;> omega⟩

private theorem tubeChannelLane_update (L m : ℕ) (i : Axis) {a b : ℕ}
    (ha : a ≤ L - 1) (hb : b ≤ L - 1) :
    axisLane i (tubeChannelLane L m i a ha) ⟨b,by simp [tubeChannelTop]; omega⟩ =
      tubeChannelLane L m i b hb := by
  funext j
  apply Fin.ext
  by_cases hj : j = i
  · subst j
    simp [axisLane,tubeChannelLane]
  · simp [axisLane,tubeChannelLane,hj]

private theorem tubeChannelLane_congr (L m : ℕ) (i : Axis) {a b : ℕ} (h : a = b)
    (ha : a ≤ L - 1) (hb : b ≤ L - 1) :
    tubeChannelLane L m i a ha = tubeChannelLane L m i b hb := by subst b; rfl

theorem tube_channel_segment_lower {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (L m : ℕ)
    (i : Axis) (a k : ℕ) (room : a + k ≤ L - 1) :
    x ^ k ≤ rectCorrelation (tubeChannelTop L m i) x
      (tubeChannelLane L m i a (by omega)) (tubeChannelLane L m i (a + k) room) := by
  let u := tubeChannelLane L m i a (by omega)
  let a₀ : Fin (tubeChannelTop L m i i + 1) := ⟨a,by simp [tubeChannelTop]; omega⟩
  have room' : a₀.val + k ≤ tubeChannelTop L m i i := by simpa [a₀,tubeChannelTop] using room
  have h := rectCorrelation_axisLane_lower hx hx₁ i u a₀ k room'
  rwa [tubeChannelLane_update L m i (a := a) (b := a) (by omega) (by omega),
    tubeChannelLane_update L m i (a := a) (b := a + k) (by omega) room] at h

theorem tube_channel_box_lower {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (L m : ℕ)
    (i : Axis) {a n : ℕ} (room : a + n + 2 * m ≤ L - 1) :
    axisBoxConnection x i n m ≤ rectCorrelation (tubeChannelTop L m i) x
      (tubeChannelLane L m i (a + m) (by omega)) (tubeChannelLane L m i (a + m + n) (by omega)) := by
  let off (j : Axis) := if j = i then a else 0
  have fit (j : Axis) : off j + axisBoxTop i n m j ≤ tubeChannelTop L m i j := by
    by_cases hj : j = i <;> simp [off,axisBoxTop,tubeChannelTop,hj]
    all_goals omega
  have start : rectShiftVertex off fit (axisBoxStart i n m) = tubeChannelLane L m i (a + m) (by omega) := by
    funext j
    apply Fin.ext
    by_cases hj : j = i <;> simp [axisBoxStart,off,tubeChannelLane,hj]
    all_goals omega
  have finish : rectShiftVertex off fit (axisBoxFinish i n m) =
      tubeChannelLane L m i (a + m + n) (by omega) := by
    funext j
    apply Fin.ext
    by_cases hj : j = i <;> simp [axisBoxFinish,off,tubeChannelLane,hj]
    all_goals omega
  have h := rectCorrelation_le_shift hx hx₁ off fit (axisBoxStart i n m) (axisBoxFinish i n m)
  rwa [start,finish] at h

theorem tube_channel_connection_stitch {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (L m : ℕ) (i : Axis) (n : ℕ) (fit : 2 * m + n + 1 ≤ L) :
    x ^ (2 * m + (L - 1 - 2 * m) % n) * (axisBoxConnection x i n m) ^ ((L - 1 - 2 * m) / n) ≤
      rectCorrelation (tubeChannelTop L m i) x
        (tubeChannelLane L m i 0 (Nat.zero_le _)) (tubeChannelLane L m i (L - 1) le_rfl) := by
  let top := tubeChannelTop L m i
  let t := axisBoxConnection x i n m
  have ht : 0 ≤ t := sourceCorrelation_nonneg _ _ (fun _ => hx) _ _
  let k := (L - 1 - 2 * m) / n
  let r := (L - 1 - 2 * m) % n
  have whole : k * n + r = L - 1 - 2 * m := by
    simpa [k,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div (L - 1 - 2 * m) n
  have room (j : ℕ) (hj : j ≤ k) : 2 * m + j * n ≤ L - 1 := by
    have h := Nat.mul_le_mul_right n hj
    omega
  let start := tubeChannelLane L m i 0 (Nat.zero_le _)
  let mid (j : ℕ) (hj : j ≤ k) := tubeChannelLane L m i (m + j * n) (by have := room j hj; omega)
  let finish := tubeChannelLane L m i (L - 1) le_rfl
  have hpre : x ^ m ≤ rectCorrelation top x start (mid 0 (Nat.zero_le _)) := by
    have h := tube_channel_segment_lower hx hx₁ L m i 0 m (by omega)
    have eq : tubeChannelLane L m i (0 + m) (by omega) = mid 0 (Nat.zero_le _) :=
      tubeChannelLane_congr L m i (by simp) _ _
    rwa [eq] at h
  have right : m + k * n + (m + r) = L - 1 := by omega
  have hpost : x ^ (m + r) ≤ rectCorrelation top x (mid k le_rfl) finish := by
    have h := tube_channel_segment_lower hx hx₁ L m i (m + k * n) (m + r) right.le
    have eq : tubeChannelLane L m i (m + k * n + (m + r)) right.le = finish :=
      tubeChannelLane_congr L m i right _ _
    rwa [eq] at h
  have hmid (j : ℕ) (hj : j ≤ k) : t ^ j ≤ rectCorrelation top x (mid 0 (Nat.zero_le _)) (mid j hj) := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact (sourceCorrelation_self (rectGraph top) (fun _ => x) (fun _ => hx) (mid 0 hj)).ge
    | succ j ih =>
      have pred : j ≤ k := by omega
      have wf : j * n + n + 2 * m ≤ L - 1 := by
        have h := room (j + 1) hj
        have index : (j + 1) * n = j * n + n := Nat.succ_mul j n
        rw [index] at h
        omega
      have chunk : t ≤ rectCorrelation top x (mid j pred) (mid (j + 1) hj) := by
        have h := tube_channel_box_lower hx hx₁ L m i wf
        have left : tubeChannelLane L m i (j * n + m) (by omega) = mid j pred :=
          tubeChannelLane_congr L m i (Nat.add_comm _ _) _ _
        have right' : tubeChannelLane L m i (j * n + m + n) (by omega) = mid (j + 1) hj :=
          tubeChannelLane_congr L m i (by ring) _ _
        rwa [left,right'] at h
      rw [pow_succ]
      exact (mul_le_mul (ih pred) chunk ht (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _)).trans
        (sourceCorrelation_ge_mul _ _ (fun _ => ⟨hx,hx₁⟩) _ _ _)
  have begin : x ^ m * t ^ k ≤ rectCorrelation top x start (mid k le_rfl) :=
    (mul_le_mul hpre (hmid k le_rfl) (pow_nonneg ht _) (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _)).trans
      (sourceCorrelation_ge_mul _ _ (fun _ => ⟨hx,hx₁⟩) _ _ _)
  have both : x ^ m * t ^ k * x ^ (m + r) ≤ rectCorrelation top x start finish :=
    (mul_le_mul begin hpost (pow_nonneg hx _) (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _)).trans
      (sourceCorrelation_ge_mul _ _ (fun _ => ⟨hx,hx₁⟩) _ _ _)
  change x ^ (2 * m + r) * t ^ k ≤ _
  calc
    _ = x ^ m * t ^ k * x ^ (m + r) := by rw [show 2 * m + r = m + (m + r) by omega,pow_add]; ring
    _ ≤ _ := both

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayTubeChannelProbability
