module

public import PaperA.RelayFillingCompatibility
public import PaperA.RelayPaperFillingCompatibility

/-!
# I.1 · Local compatibility of the filling class

Paper label: le:lem:compatibility.

Checked Lean declarations:
- `PaperA.Relay.sectionIncrement_eq_zero_of_localFillingLift`
- `PaperA.CompletePauliLift.paperFilling_local_compatibility_on_bonds`
- `PaperA.CompletePauliLift.paperFilling_activity_indicator_on_bonds`
- `PaperA.CompletePauliLift.paperFilling_nativeFillingCompatibility`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.IsingStaticBondWalks block
/-
module

public import PaperA.IsingStaticExplorationCore

/-! A labelled walk records the edges with multiplicities. Its mod-two
incidence has the two endpoint charges, including for repeated edges. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.FK

variable {V W E D : Type*}

inductive BondWalk (G : Graph V E) : V → V → List E → Prop
  | nil (u : V) : BondWalk G u u []
  | cons {u v w : V} {e : E} {edges : List E} :
      OrientedEnds G e u v → BondWalk G v w edges → BondWalk G u w (e :: edges)

theorem BondWalk.append {G : Graph V E} {u v w : V} {a b : List E}
    (p : BondWalk G u v a) (q : BondWalk G v w b) : BondWalk G u w (a ++ b) := by
  induction p with
  | nil v => exact q
  | cons he _ ih => exact .cons he (ih q)

theorem BondWalk.reverse {G : Graph V E} {u v : V} {a : List E}
    (p : BondWalk G u v a) : BondWalk G v u a.reverse := by
  induction p with
  | nil u => exact .nil u
  | cons he _ ih =>
    rw [List.reverse_cons]
    exact ih.append (.cons he.symm (.nil _))

theorem reach_exists_bondWalk {G : Graph V E} {A : Finset E} {u v : V}
    (p : Reach G A u v) : ∃ edges, BondWalk G u v edges ∧ ∀ e ∈ edges, e ∈ A := by
  induction p with
  | refl => exact ⟨[],.nil u,by simp⟩
  | @tail x y _ hs ih =>
    obtain ⟨l,hWalk,hIn⟩ := ih
    obtain ⟨e,he,hEnds⟩ := hs
    refine ⟨l ++ [e],hWalk.append (.cons hEnds (.nil y)),?_⟩
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact hIn f h
    · exact (List.mem_singleton.mp h).symm ▸ he

theorem BondWalk.reach_of_mem {G : Graph V E} {A : Finset E} {u v : V} {l : List E}
    (p : BondWalk G u v l) (hIn : ∀ e ∈ l, e ∈ A) : Reach G A u v := by
  induction p with
  | nil => exact .refl
  | cons he _ ih =>
    exact (Relation.ReflTransGen.single ⟨_,hIn _ (by simp),he⟩).trans
      (ih fun e he => hIn e (List.mem_cons_of_mem _ he))

theorem BondWalk.map {G : Graph V E} {J : Graph W D} (f : V → W) (g : E → D)
    (hEnds : ∀ e u v, OrientedEnds G e u v → OrientedEnds J (g e) (f u) (f v))
    {u v : V} {l : List E} (p : BondWalk G u v l) :
    BondWalk J (f u) (f v) (l.map g) := by
  induction p with
  | nil u => exact .nil (f u)
  | cons he _ ih => exact .cons (hEnds _ _ _ he) ih

def walkBits (l : List E) : Bits E :=
  (l.map fun e => edgeBits {e}).sum

theorem walkBits_cons (e : E) (l : List E) :
    walkBits (e :: l) = edgeBits {e} + walkBits l := rfl

theorem walkBits_append (a b : List E) :
    walkBits (a ++ b) = walkBits a + walkBits b := by
  simp [walkBits,List.sum_append]

theorem walkBits_eq_zero_of_notMem {l : List E} {e : E} (he : e ∉ l) :
    walkBits l e = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hne : e ≠ a := fun h => he (List.mem_cons.mpr (Or.inl h))
    have hnot : e ∉ l := fun h => he (List.mem_cons_of_mem _ h)
    rw [walkBits_cons, Pi.add_apply,ih hnot]
    simp [edgeBits,hne]

theorem BondWalk.boundary [Fintype E] {G : Graph V E} {u v : V} {l : List E}
    (p : BondWalk G u v l) : (incident G).mulVecLin (walkBits l) = twoSource u v := by
  induction p with
  | nil u =>
    change (incident G).mulVecLin 0 = twoSource u u
    rw [map_zero]
    simp [twoSource,ZModModule.add_self]
  | @cons u x v e l he p ih =>
    have h : twoSource (G.src e) (G.dst e) = twoSource u x := by
      rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [h₁,h₂]
      · simp only [h₁,h₂,twoSource,add_comm]
    rw [walkBits_cons,map_add,boundary_singleton,h,ih]
    simp only [twoSource]
    rw [add_assoc, ← add_assoc (Pi.single x 1),ZModModule.add_self,zero_add]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticBondWalks

-- P1 SOURCE PaperA.IsingStaticTorusWalkDistance block
/-
module

public import PaperA.IsingStaticBondWalks
public import PaperA.IsingTorusIsometries
public import PaperA.IsingTorusShell

/-! The seam-inclusive torus distance is realized by a labelled walk of
exactly that length. Coordinates can be corrected one at a time. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

theorem anchoredBond_ends (hL : 5 ≤ L) (d : Axis) (u : Vertex L) :
    OrientedEnds (graph L) (bondOfAnchor hL d u) u (forwardVertex d u) :=
  ordered_or_swapped_of_pair_eq (graph_endpoints_bondOfAnchor hL d u)

theorem forward_torus_walk (hL : 5 ≤ L) (d : Axis) (u : Vertex L) (n : ℕ) :
    ∃ l : List (Bond L),
      BondWalk (graph L) u (Function.update u d (u d + (n : Fin L))) l ∧ l.length = n := by
  induction n with
  | zero =>
    exact ⟨[],by simpa only [Nat.cast_zero,add_zero,Function.update_eq_self] using BondWalk.nil u,rfl⟩
  | succ n ih =>
    obtain ⟨l,hWalk,hLength⟩ := ih
    let a := Function.update u d (u d + (n : Fin L))
    have ha : forwardVertex d a = Function.update u d (u d + ((n+1 : ℕ) : Fin L)) := by
      funext j
      by_cases hj : j = d
      · subst j
        simp [forwardVertex,a,Nat.cast_succ,add_assoc]
      · simp [forwardVertex,a,hj]
    refine ⟨l ++ [bondOfAnchor hL d a], ?_, by simp [hLength]⟩
    rw [← ha]
    exact hWalk.append (.cons (anchoredBond_ends hL d a) (.nil _))

private theorem fin_cast_val (v : Fin L) : ((v.val : ℕ) : Fin L) = v := by
  apply Fin.ext
  rw [Fin.val_natCast, Nat.mod_eq_of_lt v.isLt]

theorem torus_coordinate_shortest_walk (hL : 5 ≤ L) (d : Axis) (u : Vertex L) (b : Fin L) :
    ∃ l : List (Bond L), BondWalk (graph L) u (Function.update u d b) l ∧
      l.length = coordDistance (u d) b := by
  let a := u d
  let n := (b-a).val
  let m := (a-b).val
  have hd : coordDistance a b = min n m := by simp [coordDistance,cycleNorm,n,m,neg_sub]
  by_cases h : n ≤ m
  · obtain ⟨l,hWalk,hLength⟩ := forward_torus_walk hL d u n
    have hc : u d + (n : Fin L) = b := by
      unfold n a
      rw [fin_cast_val]
      abel
    exact ⟨l,hc ▸ hWalk,hLength.trans ((min_eq_left h).symm.trans hd.symm)⟩
  · let v := Function.update u d b
    obtain ⟨l,hWalk,hLength⟩ := forward_torus_walk hL d v m
    have hc : Function.update v d (v d + (m : Fin L)) = u := by
      have hh : b + (m : Fin L) = a := by
        unfold m
        rw [fin_cast_val]
        abel
      funext j
      by_cases hj : j = d
      · subst j
        simp [v,hh,a]
      · simp [v,hj]
    rw [hc] at hWalk
    exact ⟨l.reverse,hWalk.reverse,by rw [List.length_reverse,hLength,hd,min_eq_right (by omega)]⟩

theorem torus_shortest_walk (hL : 5 ≤ L) (u v : Vertex L) :
    ∃ l : List (Bond L), BondWalk (graph L) u v l ∧ l.length = distance u v := by
  let X (s : Finset Axis) : Vertex L := fun i => if i ∈ s then v i else u i
  have h (s : Finset Axis) :
      ∃ l : List (Bond L), BondWalk (graph L) u (X s) l ∧
        l.length = ∑ i ∈ s, coordDistance (u i) (v i) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : X ∅ = u := by funext i; simp [X]
      exact ⟨[],he.symm ▸ .nil u,by simp⟩
    | @insert d s hd ih =>
      obtain ⟨l,hL₁,hn₁⟩ := ih
      obtain ⟨k,hL₂,hn₂⟩ := torus_coordinate_shortest_walk hL d (X s) (v d)
      have he : Function.update (X s) d (v d) = X (insert d s) := by
        funext i
        by_cases hi : i = d
        · subst i; simp [X]
        · simp [X,hi]
      rw [he] at hL₂
      refine ⟨l ++ k,hL₁.append hL₂,?_⟩
      rw [List.length_append,hn₁,hn₂,Finset.sum_insert hd]
      simp [X,hd,Nat.add_comm]
  have he : X Finset.univ = v := by funext i; simp [X]
  simpa only [he,distance] using h Finset.univ

theorem BondWalk.distance_le_length (hL : 5 ≤ L) {u v : Vertex L} {l : List (Bond L)}
    (p : BondWalk (graph L) u v l) : distance u v ≤ l.length := by
  induction p with
  | nil u => simp [distance]
  | @cons u x v e l he p ih =>
    have hstep : Step (graph L) Finset.univ u x := ⟨e,Finset.mem_univ _,he⟩
    calc
      _ ≤ distance u x + distance x v := distance_triangle _ _ _
      _ ≤ 1 + l.length := Nat.add_le_add (step_distance_le_one hL hstep) ih
      _ = _ := by simp [Nat.add_comm]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticTorusWalkDistance

-- P1 SOURCE PaperA.NativeProtectionIntegerFaceChart block
/-
module

public import PaperA.NativeProtectionIntegerIncrement
public import PaperA.NativeProtectionIntegerCommonChart
public import PaperA.RelayIntegerLiftFaceStep

/-! Construct a local filling certificate when the occupied old and new
supports and the two positive steps of the flipped face lift together. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.NativePauli PaperA.PauliQuotient PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.ThermalFrameBridge PaperA.Relay PaperA.Relay.Scan PaperA.LogicalFiber

variable {L P : ℕ} [NeZero L]

def positiveFaceStepBonds (hL : 5 ≤ L) (f : PhysicalFace (L := L)) : Finset (Bond L) :=
  (dirs (faceKey f.val)).image (fun i => bondOfAnchor hL i (baseOf (faceKey f.val)))

def selectedFaceLiftSupport (hL : 5 ≤ L) (s : Syndrome (L := L))
    (a : SingleFaceLabel L) : Finset (Bond L) :=
  (readBondSupport (selectedRawSyndrome a.kind s).support ∪
    readBondSupport (selectedRawSyndrome a.kind (updateSyndrome hL a s)).support) ∪
      positiveFaceStepBonds hL (selectedPhysicalFace hL a)

private theorem selectedRaw_fillable (kind : PauliKind) (s : Syndrome (L := L)) :
    FillableSector (selectedRawSyndrome kind s) := by
  cases kind
  · exact s.property.2
  · exact s.property.1

private def unselectedFilling (hL : 5 ≤ L) (kind : PauliKind) (s : Syndrome (L := L)) :
    PauliClass L :=
  match kind with
  | .z => (0,∑ C ∈ liftableRawComponents s.val.2, r1bIntegerComponentClass hL C)
  | .x => (∑ C ∈ liftableRawComponents s.val.1, r1bIntegerComponentClass hL C,0)

private theorem unselectedFilling_update (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    unselectedFilling hL a.kind (updateSyndrome hL a s) = unselectedFilling hL a.kind s := by
  cases hk : a.kind <;> simp [unselectedFilling,updateSyndrome,singleFaceSyndromeDelta,hk]

variable [NeZero P]

private theorem nativeIntegerFilling_class_of_chart (hL : 5 ≤ L) (hP : 5 ≤ P) (period : L ∣ P)
    (kind : PauliKind) (s : Syndrome (L := L)) {sheets : Vertex L → Axis → ℤ}
    (chart : IntegerLiftChart sheets P)
    (valid : ConsistentBondLift (readBondSupport (selectedRawSyndrome kind s).support) sheets) :
    let F := integerLiftFilling hL hP chart valid (readBondSupport_even _ (selectedRaw_fillable kind s))
    (nativeIntegerFilling hL s).val =
      ((correctionRepresentative hL (canonicalR1BFullData hL) (nativeIntegerResidualSyndrome hL s)).val +
          unselectedFilling hL kind s) +
        relaySector kind (sectorClass (reduceTwoChain (L := L) F)) := by
  rw [nativeIntegerFilling_residual_plus_components]
  have hSum := sum_r1bIntegerComponentClass_eq_common_chart hL hP period _
    (selectedRaw_fillable kind s) chart valid
  cases kind with
  | z =>
    have hZ : (∑ C ∈ liftableRawComponents s.val.1, r1bIntegerComponentClass hL C) = _ := hSum
    simp only [unselectedFilling,relaySector,LinearMap.inl_apply,add_assoc,Prod.mk_add_mk,
      add_zero,zero_add]
    rw [hZ]
  | x =>
    have hX : (∑ C ∈ liftableRawComponents s.val.2, r1bIntegerComponentClass hL C) = _ := hSum
    simp only [unselectedFilling,relaySector,LinearMap.inr_apply,add_assoc,Prod.mk_add_mk,
      add_zero,zero_add]
    rw [hX]

omit [NeZero P] in
theorem nativeIntegerFilling_has_localLift_of_common_support (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (liftable : ∃ sheets, ConsistentBondLift (selectedFaceLiftSupport hL s a) sheets) :
    Nonempty (LocalFillingLift hL (nativeIntegerFilling hL) s a) := by
  obtain ⟨sheets,valid⟩ := liftable
  obtain ⟨P,hP,period,⟨chart⟩⟩ := integerLiftChart_exists hL sheets
  let : NeZero P := ⟨by omega⟩
  let t := updateSyndrome hL a s
  let f := selectedPhysicalFace hL a
  let u := selectedRawSyndrome a.kind s
  let v := selectedRawSyndrome a.kind t
  let A := readBondSupport u.support
  let B := readBondSupport v.support
  let w := faceKey f.val
  have liftA : ConsistentBondLift A sheets :=
    fun e he => valid e (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl he))))
  have liftB : ConsistentBondLift B sheets :=
    fun e he => valid e (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr he))))
  have faceStep (i : Axis) (hi : i ∈ dirs w) :
      integerLiftVertex chart (forwardVertex i (baseOf w)) =
        forwardVertex i (integerLiftVertex chart (baseOf w)) := by
    let e := bondOfAnchor hL i (baseOf w)
    have he : e ∈ selectedFaceLiftSupport hL s a :=
      Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hi))
    have step := integerLiftVertex_forward chart valid e he
    simpa only [e,bondAnchor_bondOfAnchor] using step
  let old := integerLiftFilling hL hP chart liftA (readBondSupport_even u (selectedRaw_fillable a.kind s))
  let new := integerLiftFilling hL hP chart liftB (readBondSupport_even v (selectedRaw_fillable a.kind t))
  have lo : old.val ∈ localChains (integerLiftBox hP) 2 :=
    (integerLiftFilling_spec hL hP chart liftA _).1
  have ln : new.val ∈ localChains (integerLiftBox hP) 2 :=
    (integerLiftFilling_spec hL hP chart liftB _).1
  have hdO : d 4 old.val = integerLiftedChain chart A :=
    (integerLiftFilling_spec hL hP chart liftA _).2
  have hdN : d 4 new.val = integerLiftedChain chart B :=
    (integerLiftFilling_spec hL hP chart liftB _).2
  have hdeg : degree (integerChartWord chart w) = 2 := by
    rw [integerChartWord,degree_dirs,dirs_native,← degree_dirs]
    exact (faceChain hL f).property (by simp [faceChain,atom,w])
  have atomLocal := atom_mem (integerChartWord_inside hP chart w)
  rw [hdeg] at atomLocal
  let face : TwoChain P := ⟨atom (integerChartWord chart w),fun z hz => (atomLocal hz).2⟩
  have hdF : d 4 face.val = recode (integerChartWord chart) (recode edgeKey (boundaryFace f.val)) := by
    change d 4 (atom (integerChartWord chart w)) = _
    rw [d_integerChartWord_atom chart w faceStep]
    exact congrArg (recode (integerChartWord chart)) (d_faceKey f.property)
  have projectF : reduceTwoChain (L := L) face = faceChain hL f := by
    apply Subtype.ext
    change recode reduceWord (atom (integerChartWord chart w)) = atom w
    rw [recode_atom,integerChartWord_reduce]
  have oldEnc : bondMaskChain A = recode edgeKey u := by
    unfold A bondMaskChain
    rw [readBondSupport_eq_encoding _ (fillable_sector_geometry (selectedRaw_fillable a.kind s)).1,support_edgeChain]
  have newEnc : bondMaskChain B = recode edgeKey v := by
    unfold B bondMaskChain
    rw [readBondSupport_eq_encoding _ (fillable_sector_geometry (selectedRaw_fillable a.kind t)).1,support_edgeChain]
  have closed : d 4 (old.val+face.val+new.val) = 0 := by
    rw [map_add,map_add,hdO,hdF,hdN,integerLiftedChain_eq_recode hL,integerLiftedChain_eq_recode hL,
      oldEnc,newEnc,← map_add,← map_add,← map_add,← map_add]
    change recode (integerChartWord chart) (recode edgeKey (u+boundaryFace f.val+v)) = 0
    rw [show v = u + boundaryFace f.val from selectedRawSyndrome_update hL s a,
      ZModModule.add_self,map_zero,map_zero]
  have enc (q : Syndrome (L := L)) :
      nativeSectorSupport a.kind q = readBondSupport (selectedRawSyndrome a.kind q).support := by
    obtain ⟨hz,hx⟩ := nativeSectorSupport_readBondSupport q
    cases a.kind with
    | z => exact hz
    | x => exact hx
  have before : NativeIncidentLiftable hL a s := by
    apply nativeIncidentLiftable_of_selected_liftable
    intro h
    exact h ⟨sheets,(enc s).symm ▸ liftA⟩
  have after : NativeIncidentLiftable hL a t := by
    apply nativeIncidentLiftable_of_selected_liftable
    intro h
    exact h ⟨sheets,(enc t).symm ▸ liftB⟩
  let residual := (correctionRepresentative hL (canonicalR1BFullData hL)
      (nativeIntegerResidualSyndrome hL s)).val + unselectedFilling hL a.kind s
  refine ⟨⟨P,by omega,period,integerLiftBox hP,old,face,new,residual,lo,atomLocal,ln,closed,?_,?_,?_⟩⟩
  · exact nativeIntegerFilling_class_of_chart hL hP period a.kind s chart liftA
  · rw [projectF]
    exact selectedPhysicalFace_labelClass hL a
  · have hN := nativeIntegerFilling_class_of_chart hL hP period a.kind t chart liftB
    rw [show nativeIntegerResidualSyndrome hL t = nativeIntegerResidualSyndrome hL s from
      nativeIntegerResidualSyndrome_eq_of_incident_liftable hL s a before after,
      show unselectedFilling hL a.kind t = unselectedFilling hL a.kind s from
        unselectedFilling_update hL a s] at hN
    exact hN

theorem nativeIntegerFilling_increment_zero_of_common_support (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (liftable : ∃ sheets, ConsistentBondLift (selectedFaceLiftSupport hL s a) sheets) :
    sectionIncrement hL (nativeIntegerFilling hL) s a = 0 :=
  sectionIncrement_eq_zero_of_localFillingLift hL _ s a
    (nativeIntegerFilling_has_localLift_of_common_support hL s a liftable).some

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIntegerFaceChart

-- P1 SOURCE PaperA.RelayEvenMaskFaceFlip block
/-
module

public import PaperA.RelayEvenRestrictionFilling
public import PaperA.RelayIncidentCommonFilling
public import PaperA.NativeProtectionIntegerWholeFace

/-! Any even configuration supported in one integer chart with the
flipped face has the expected change of filling class. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.NativePauli PaperA.PauliQuotient
open PaperA.Relay PaperA.Relay.Scan PaperA.Relay.Exchange PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

theorem selected_face_boundary_fillable (f : PhysicalFace (L := L)) :
    FillableSector (boundaryFace f.val) := by
  refine ⟨atom f.val,?_,?_⟩
  · intro p hp
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    exact f.property
  · simp [boundary₂,atom]

set_option maxHeartbeats 1500000 in
theorem liftableBondFillingClass_face_flip (hL : 5 ≤ L) (f : PhysicalFace (L := L))
    (A : Finset (Bond L)) (evA : even (graph L) (edgeBits A)) {sheets : Vertex L → Axis → ℤ}
    (valid : ConsistentBondLift (A ∪ readBondSupport (boundaryFace f.val).support) sheets) :
    liftableBondFillingClass hL A +
      liftableBondFillingClass hL (A ∆ readBondSupport (boundaryFace f.val).support) +
      sectorClass (faceChain hL f) = 0 := by
  obtain ⟨P,hP,period,⟨chart⟩⟩ := integerLiftChart_exists hL sheets
  let : NeZero P := ⟨by omega⟩
  let D := readBondSupport (boundaryFace f.val).support
  let B := A ∆ D
  have bits : edgeBits B = edgeBits A + edgeBits D := edgeBits_xor _ _
  have evD : even (graph L) (edgeBits D) :=
    readBondSupport_even _ (selected_face_boundary_fillable f)
  have evB : even (graph L) (edgeBits B) := by
    change (incident (graph L)).mulVecLin (edgeBits B) = 0
    rw [bits,map_add]
    exact (congrArg₂ (· + ·) evA evD).trans (zero_add _)
  have liftA : ConsistentBondLift A sheets := fun e he => valid e (Finset.mem_union.mpr (.inl he))
  have liftB : ConsistentBondLift B sheets := fun e he => valid e (Finset.symmDiff_subset_union he)
  let F := integerLiftFilling hL hP chart liftA evA
  let G := integerLiftFilling hL hP chart liftB evB
  have hF := integerLiftFilling_spec hL hP chart liftA evA
  have hG := integerLiftFilling_spec hL hP chart liftB evB
  let w := faceKey f.val
  have localFace := atom_mem (integerChartWord_inside hP chart w)
  have deg : degree (integerChartWord chart w) = 2 := by
    rw [integerChartWord,degree_dirs,dirs_native,← degree_dirs]
    exact (faceChain hL f).property (by simp [faceChain,atom,w])
  rw [deg] at localFace
  let face : TwoChain P := ⟨atom (integerChartWord chart w),fun z hz => (localFace hz).2⟩
  have steps (i : Axis) (hi : i ∈ dirs w) :
      integerLiftVertex chart (forwardVertex i (baseOf w)) =
        forwardVertex i (integerLiftVertex chart (baseOf w)) := by
    let e := bondOfAnchor hL i (baseOf w)
    have mem : e ∈ positiveFaceStepBonds hL f := Finset.mem_image_of_mem _ hi
    have memD : e ∈ D := (mem_readBondSupport _ _).mpr (positiveFaceStepBonds_mem_boundary hL f e mem)
    have step := integerLiftVertex_forward chart valid e (Finset.mem_union.mpr (.inr memD))
    simpa only [e,bondAnchor_bondOfAnchor] using step
  have bdPhysical : d 4 (atom w) = bondMaskChain D := by
    rw [show w = faceKey f.val from rfl,d_faceKey f.property,bondMaskChain]
    rw [readBondSupport_eq_encoding _ (boundary_legal f.property),support_edgeChain]
  have bdFace : d 4 face.val = liftBondBits chart (edgeBits D) := by
    change d 4 (atom (integerChartWord chart w)) = _
    rw [d_integerChartWord_atom chart w steps,bdPhysical,liftBondBits_mask,
      integerLiftedChain_eq_recode hL]
  have projects : reduceTwoChain (L := L) face = faceChain hL f := by
    apply Subtype.ext
    change recode reduceWord (atom (integerChartWord chart w)) = atom w
    rw [recode_atom,integerChartWord_reduce]
  have closed : d 4 (F.val + face.val + G.val) = 0 := by
    rw [map_add,map_add,hF.2,hG.2,bdFace,← liftBondBits_mask chart A,
      ← liftBondBits_mask chart B, ← map_add, ← bits,ZModModule.add_self]
  have sum := reduced_common_box_face_sum (L := L) period (integerLiftBox hP)
    F face G hF.1 localFace hG.1 closed
  rw [projects,← liftableBondFillingClass_eq_chart hL hP period A evA chart liftA,
    ← liftableBondFillingClass_eq_chart hL hP period B evB chart liftB] at sum
  exact (add_right_comm _ _ _).trans sum

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayEvenMaskFaceFlip

-- P1 SOURCE PaperA.RelayEvenRestrictionFilling block
/-
module

public import PaperA.NativeProtectionIntegerCommonChart
public import PaperA.RelayNativeMaskLift
public import PaperA.RelayCavityFactorization

/-! Additivity of the paper's filling class under removal of an even
bond set. The removed class is intrinsic to that bond set, so it can
cancel between endpoints that use different integer charts. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.PauliQuotient PaperA.Relay PaperA.Relay.Scan PaperA.Relay.Marked
open PaperA.ThermalFrame

variable {L P : ℕ} [NeZero L]

def liftableBondFillingClass (hL : 5 ≤ L) (A : Finset (Bond L)) : SectorClass L :=
  ∑ C ∈ liftableRawComponents (edgeEncoding (edgeBits A)), r1bIntegerComponentClass hL C

theorem readBondSupport_edgeEncoding_mask (A : Finset (Bond L)) :
    readBondSupport (edgeEncoding (edgeBits A)).support = A := by
  ext e
  rw [mem_readBondSupport,Finsupp.mem_support_iff,edgeEncoding_read]
  by_cases he : e ∈ A <;> simp [edgeBits,he]

theorem fillable_mask_of_consistent_lift (hL : 5 ≤ L) {A : Finset (Bond L)}
    (ev : even (graph L) (edgeBits A)) {sheets : Vertex L → Axis → ℤ}
    (valid : ConsistentBondLift A sheets) : FillableSector (edgeEncoding (edgeBits A)) := by
  apply (physical_iff hL _).mpr
  refine ⟨ev,supported_winding_eq_zero_of_consistent_lift hL A sheets valid ⟨edgeBits A,ev,?_⟩⟩
  intro e he
  simp [edgeBits,he]

variable [NeZero P]

theorem liftableBondFillingClass_eq_chart (hL : 5 ≤ L) (hP : 5 ≤ P) (period : L ∣ P)
    (A : Finset (Bond L)) (ev : even (graph L) (edgeBits A))
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (valid : ConsistentBondLift A sheets) :
    liftableBondFillingClass hL A =
      sectorClass (reduceTwoChain (L := L) (integerLiftFilling hL hP chart valid ev)) := by
  let s := edgeEncoding (edgeBits A)
  have read : readBondSupport s.support = A := readBondSupport_edgeEncoding_mask A
  have fill : FillableSector s := fillable_mask_of_consistent_lift hL ev valid
  have validRead : ConsistentBondLift (readBondSupport s.support) sheets := read.symm ▸ valid
  have eq := sum_r1bIntegerComponentClass_eq_common_chart hL hP period s fill chart validRead
  have aligned (B : Finset (Bond L)) (eqB : B = A)
      (validB : ConsistentBondLift B sheets) (evB : even (graph L) (edgeBits B)) :
      sectorClass (reduceTwoChain (L := L) (integerLiftFilling hL hP chart validB evB)) =
        sectorClass (reduceTwoChain (L := L) (integerLiftFilling hL hP chart valid ev)) := by
    subst B
    rfl
  exact eq.trans (aligned _ read validRead (readBondSupport_even s fill))

omit [NeZero P] in
theorem edgeBits_sdiff_eq_add_of_subset {A R : Finset (Bond L)} (sub : R ⊆ A) :
    edgeBits (A \ R) = edgeBits A + edgeBits R := by
  funext e
  by_cases he : e ∈ R
  · simp [edgeBits,he,sub he,show (1 : Bit) + 1 = 0 by decide]
  · simp [edgeBits,he]

omit [NeZero P] in
theorem even_sdiff_of_even_masks {A R : Finset (Bond L)} (sub : R ⊆ A)
    (evA : even (graph L) (edgeBits A)) (evR : even (graph L) (edgeBits R)) :
    even (graph L) (edgeBits (A \ R)) := by
  change (incident (graph L)).mulVecLin (edgeBits (A \ R)) = 0
  rw [edgeBits_sdiff_eq_add_of_subset sub,map_add]
  exact (congrArg₂ (· + ·) evA evR).trans (zero_add _)

omit [NeZero P] in
theorem liftableBondFillingClass_remove_even (hL : 5 ≤ L) {A R : Finset (Bond L)}
    (sub : R ⊆ A) (evA : even (graph L) (edgeBits A)) (evR : even (graph L) (edgeBits R))
    {sheets : Vertex L → Axis → ℤ} (valid : ConsistentBondLift A sheets) :
    liftableBondFillingClass hL A =
      liftableBondFillingClass hL (A \ R) + liftableBondFillingClass hL R := by
  obtain ⟨P,hP,period,⟨chart⟩⟩ := integerLiftChart_exists hL sheets
  let : NeZero P := ⟨by omega⟩
  let T := A \ R
  have validT : ConsistentBondLift T sheets := fun e he => valid e (Finset.sdiff_subset he)
  have validR : ConsistentBondLift R sheets := fun e he => valid e (sub he)
  have evT := even_sdiff_of_even_masks sub evA evR
  have union : T ∪ R = A := Finset.sdiff_union_of_subset sub
  have evU : even (graph L) (edgeBits (T ∪ R)) := union.symm ▸ evA
  have validU : ConsistentBondLift (T ∪ R) sheets := union.symm ▸ valid
  have disj : Disjoint T R := Finset.disjoint_left.mpr (fun _ he hr => (Finset.mem_sdiff.mp he).2 hr)
  calc
    _ = liftableBondFillingClass hL (T ∪ R) := congrArg (liftableBondFillingClass hL) union.symm
    _ = sectorClass (reduceTwoChain (L := L) (integerLiftFilling hL hP chart validU evU)) :=
      liftableBondFillingClass_eq_chart hL hP period _ evU chart validU
    _ = _ := by
      rw [integerLiftFilling_union_class hL hP period chart disj validT validR validU evT evR evU,
        ← liftableBondFillingClass_eq_chart hL hP period T evT chart validT,
        ← liftableBondFillingClass_eq_chart hL hP period R evR chart validR]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayEvenRestrictionFilling

-- P1 SOURCE PaperA.RelayFaceParity block
/-
module

public import PaperA.RelayFillingCompatibility

/-! The four-face cases of le:lem:compatibility. The edge mask is the
intersection with the face boundary, and vertex i is incident to i and i-1. -/

@[expose] public section
namespace PaperA.Relay

def squareOddVertices (A : Finset (Fin 4)) : Finset (Fin 4) :=
  Finset.univ.filter fun i => (i ∈ A) ≠ (i - 1 ∈ A)

theorem squareOdd_card_cases (A : Finset (Fin 4)) :
    (squareOddVertices A).card = 0 ∨ (squareOddVertices A).card = 2 ∨
      (squareOddVertices A).card = 4 := by
  revert A
  decide

theorem squareNoOdd_edges (A : Finset (Fin 4)) (h : (squareOddVertices A).card = 0) :
    A = ∅ ∨ A = Finset.univ := by
  revert A
  decide

theorem squareFourOdd_edges (A : Finset (Fin 4)) (h : (squareOddVertices A).card = 4) :
    A = {0, 2} ∨ A = {1, 3} := by
  revert A
  decide

/-- In the diagonal pairing the old closing loop uses the second trail
backwards, and the new closing loop uses it forwards. Vanishing of both
integer displacements fixes the lift of both trails. -/
theorem diagonalTrails_face_displacement (L v₀ v₁ v₂ v₃ d₀₂ d₁₃ r t : ℤ) (hL : L ≠ 0)
    (h02 : d₀₂ = v₂ - v₀ + L * r) (h13 : d₁₃ = v₃ - v₁ + L * t)
    (old : d₀₂ + (v₃ - v₂) - d₁₃ + (v₀ - v₁) = 0)
    (new : d₀₂ + (v₁ - v₂) + d₁₃ + (v₀ - v₃) = 0) :
    d₀₂ = v₂ - v₀ ∧ d₁₃ = v₃ - v₁ := by
  have hrsub : L * (r - t) = 0 := by linear_combination old - h02 + h13
  have hradd : L * (r + t) = 0 := by linear_combination new - h02 - h13
  have h₁ := (mul_eq_zero.mp hrsub).resolve_left hL
  have h₂ := (mul_eq_zero.mp hradd).resolve_left hL
  have hr : r = 0 := by omega
  have ht : t = 0 := by omega
  exact ⟨by simpa [hr] using h02, by simpa [ht] using h13⟩

end PaperA.Relay
-/
-- P1 END PaperA.RelayFaceParity

-- P1 SOURCE PaperA.RelayFillingCompatibility block
/-
module

public import PaperA.RelayNativeSystem
public import PaperA.CubicalAxisChange

/-! Appendix L's local filling comparison once the incident chains have a
common finite lift. A box in a sufficiently large multiple-period torus
allows reuse of the cubical box contraction. -/

@[expose] public section
namespace PaperA.Relay

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.PauliQuotient
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LogicalFiber

variable {L P : ℕ} [NeZero L] [NeZero P]

def reduceCoordinate (x : Fin P) : Fin L := (x.val : Fin L)

theorem reduceCoordinate_succ (period : L ∣ P) (x : Fin P) :
    reduceCoordinate (x + 1) = (reduceCoordinate x : Fin L) + 1 := by
  apply Fin.ext
  simp only [reduceCoordinate, Fin.val_add, Fin.val_natCast]
  rw [Nat.mod_mod_of_dvd _ period]
  change (x.val + 1 % P) % L = (x.val % L + 1 % L) % L
  rw [Nat.add_mod x.val (1 % P) L, Nat.mod_mod_of_dvd _ period]

def reduceTile : Tile P → Tile L
  | vertex x => vertex (reduceCoordinate x)
  | edge x => edge (reduceCoordinate x)

def reduceWord (w : Word P 4) : Word L 4 := four (fun i => reduceTile (tiles w i))

omit [NeZero P] in
theorem reduceWord_degree (w : Word P 4) : degree (reduceWord (L := L) w) = degree w := by
  have h : dirs (reduceWord (L := L) w) = dirs w := by
    ext i
    simp only [dirs, reduceWord, tiles_four, Finset.mem_filter, Finset.mem_univ, true_and]
    cases tiles w i <;> rfl
  rw [degree_dirs, h, ← degree_dirs]

private theorem reduce_endTerms (period : L ∣ P) (t : Axis → Tile P) (i : Axis) :
    recode (reduceWord (L := L)) (endTerms t i) = endTerms (fun j => reduceTile (t j)) i := by
  have hupdate (a : Tile P) :
      reduceWord (L := L) (four (Function.update t i a)) =
        four (Function.update (fun j => reduceTile (t j)) i (reduceTile a)) := by
    unfold reduceWord
    rw [tiles_four]
    apply congrArg four
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  cases h : t i with
  | vertex x => simp only [endTerms, h, reduceTile, map_zero]
  | edge x =>
    simp only [endTerms, h, reduceTile, map_add, recode_atom, hupdate]
    rw [reduceCoordinate_succ period x]

/-- Coordinate reduction from a multiple period commutes with the four-dimensional boundary. -/
theorem reduce_d (period : L ∣ P) (c : Chain (Word P 4)) :
    recode (reduceWord (L := L)) (d 4 c) = d 4 (recode reduceWord c) := by
  let R : Map (Word P 4) (Word L 4) := recode reduceWord
  suffices h : R.comp (d 4) = (d 4).comp R from LinearMap.congr_fun h c
  apply Finsupp.lhom_ext
  intro w x
  have hx : Finsupp.single w x = x • atom w := by simp [atom]
  rw [hx]
  simp only [LinearMap.comp_apply, map_smul]
  apply congrArg (x • ·)
  obtain ⟨t, rfl⟩ : ∃ t, four t = w := ⟨tiles w, four_tiles w⟩
  rw [d_four, map_sum, recode_atom]
  change (∑ i, R (endTerms t i)) = d 4 (atom (reduceWord (four t)))
  simp only [reduceWord, tiles_four]
  rw [d_four (L := L) (fun j => reduceTile (t j))]
  exact Finset.sum_congr rfl fun i _ => reduce_endTerms period t i

omit [NeZero P] in
theorem reduce_grade {q : ℕ} {c : Chain (Word P 4)} (hc : c ∈ grade q) :
    recode (reduceWord (L := L)) c ∈ grade q := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  exact (reduceWord_degree v).trans (hc hv)

def reduceTwoChain : TwoChain P →ₗ[ZMod 2] TwoChain L :=
  ((recode reduceWord).comp (grade 2).subtype).codRestrict (grade 2)
    (fun c => reduce_grade c.property)

theorem reduced_local_cycle_class_zero (period : L ∣ P) (B : Fin 4 → Arc P) (c : TwoChain P)
    (hc : c.val ∈ localChains B 2) (closed : d 4 c.val = 0) :
    sectorClass (reduceTwoChain (L := L) c) = 0 := by
  obtain ⟨hcone, hfill⟩ := box_exact B (by decide : 0 < 2) c.val hc closed
  have hgrade : cone B c.val ∈ grade 3 := fun _ h => (hcone h).2
  let lift : ↥(grade (L := L) (n := 4) 3) :=
    ⟨recode reduceWord (cone B c.val), reduce_grade hgrade⟩
  have he : (⟨d 4 lift.val, d_grade lift.property⟩ : TwoChain L) = reduceTwoChain c := by
    apply Subtype.ext
    change d 4 (recode reduceWord (cone B c.val)) = recode reduceWord c.val
    rw [← reduce_d period, hfill]
  rw [← he]
  exact sectorClass_cube_boundary lift

theorem reduced_common_box_face_sum (period : L ∣ P) (B : Fin 4 → Arc P)
    (old face new : TwoChain P) (hold : old.val ∈ localChains B 2)
    (hface : face.val ∈ localChains B 2) (hnew : new.val ∈ localChains B 2)
    (closed : d 4 (old.val + face.val + new.val) = 0) :
    sectorClass (reduceTwoChain (L := L) old) + sectorClass (reduceTwoChain face) +
      sectorClass (reduceTwoChain new) = 0 := by
  have hlocal : ((old + face + new : TwoChain P).val) ∈ localChains B 2 :=
    Submodule.add_mem _ (Submodule.add_mem _ hold hface) hnew
  have h := reduced_local_cycle_class_zero period B (old + face + new) hlocal closed
  simpa only [sectorClass, map_add] using h

omit [NeZero L] [NeZero P] in
/-- The diagonal pairing uses integer windings and both closing cycles. -/
theorem diagonal_windings_zero (r t : Fin 4 → ℤ)
    (old : r - t = 0) (new : r + t = 0) : r = 0 ∧ t = 0 := by
  constructor <;> funext i
  all_goals
    have h₁ : r i - t i = 0 := congrFun old i
    have h₂ : r i + t i = 0 := congrFun new i
    change _ = (0 : ℤ)
    omega

omit [NeZero P] in
def relaySector (kind : PauliKind) : SectorClass L →ₗ[ZMod 2] PauliClass L :=
  match kind with
  | .z => LinearMap.inl _ _ _
  | .x => LinearMap.inr _ _ _

omit [NeZero P] in
/-- A common-box representation of the old incident sum, the physical face,
and the new incident sum, after removal of the shared unaffected residual. -/
structure LocalFillingLift (hL : 5 ≤ L) (K : SyndromeSection hL)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L) where
  period : ℕ
  period_pos : 0 < period
  multiple : L ∣ period
  box : Fin 4 → Arc period
  old : letI : NeZero period := ⟨period_pos.ne'⟩; TwoChain period
  face : letI : NeZero period := ⟨period_pos.ne'⟩; TwoChain period
  new : letI : NeZero period := ⟨period_pos.ne'⟩; TwoChain period
  residual : PauliClass L
  old_local : old.val ∈ localChains box 2
  face_local : face.val ∈ localChains box 2
  new_local : new.val ∈ localChains box 2
  closed : letI : NeZero period := ⟨period_pos.ne'⟩; d 4 (old.val + face.val + new.val) = 0
  old_projects : letI : NeZero period := ⟨period_pos.ne'⟩;
    (K s).val = residual + relaySector a.kind (sectorClass (reduceTwoChain old))
  face_projects : letI : NeZero period := ⟨period_pos.ne'⟩;
    labelClass hL a = relaySector a.kind (sectorClass (reduceTwoChain face))
  new_projects : letI : NeZero period := ⟨period_pos.ne'⟩;
    (K (updateSyndrome hL a s)).val = residual + relaySector a.kind (sectorClass (reduceTwoChain new))

omit [NeZero P] in
/-- Le:lem:compatibility once the incident lift and shared residual have
been constructed. The signed increment is zero for the original label. -/
theorem sectionIncrement_eq_zero_of_localFillingLift (hL : 5 ≤ L) (K : SyndromeSection hL)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L) (lift : LocalFillingLift hL K s a) :
    sectionIncrement hL K s a = 0 := by
  let : NeZero lift.period := ⟨lift.period_pos.ne'⟩
  let pr (c : TwoChain lift.period) : PauliClass L := relaySector a.kind (sectorClass (reduceTwoChain c))
  have hsum : pr lift.old + pr lift.face + pr lift.new = 0 := by
    have h := congrArg (relaySector a.kind) (reduced_common_box_face_sum lift.multiple lift.box
      lift.old lift.face lift.new lift.old_local lift.face_local lift.new_local lift.closed)
    simpa only [map_add, map_zero, pr] using h
  apply Subtype.ext
  change (K s).val + labelClass hL a - (K (updateSyndrome hL a s)).val = 0
  rw [sub_eq_add_neg, ZModModule.neg_eq_self, lift.old_projects, lift.face_projects, lift.new_projects]
  calc
    _ = (lift.residual + lift.residual) + (pr lift.old + pr lift.face + pr lift.new) := by unfold pr; ac_rfl
    _ = _ := by rw [ZModModule.add_self, hsum, add_zero]

omit [NeZero P] in
/-- The activity indicator bound in le:eq:activity-support. Its geometric
premise supplies a common lift whenever both endpoint configurations are liftable. -/
theorem activity_support_of_localFillingLifts (hL : 5 ≤ L) (D : SyndromeSection hL)
    (b : Syndrome (L := L) → logicalKernel hL) (Nbad : Syndrome (L := L) → Prop)
    (lift : ∀ s a, ¬ Nbad s → ¬ Nbad (updateSyndrome hL a s) →
      Nonempty (LocalFillingLift hL (shiftSection hL D b) s a))
    (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    (if sectionIncrement hL D s a + b s + b (updateSyndrome hL a s) ≠ 0 then (1 : ℝ) else 0) ≤
      (if Nbad s then 1 else 0) + (if Nbad (updateSyndrome hL a s) then 1 else 0) := by
  by_cases hs : Nbad s <;> by_cases ht : Nbad (updateSyndrome hL a s)
  · simp only [hs, ht, ite_true]
    split <;> norm_num
  · simp only [hs, ht, ite_true, ite_false, add_zero]
    split <;> norm_num
  · simp only [hs, ht, ite_true, ite_false, zero_add]
    split <;> norm_num
  · obtain ⟨h⟩ := lift s a hs ht
    have hz := sectionIncrement_eq_zero_of_localFillingLift hL (shiftSection hL D b) s a h
    rw [sectionIncrement_shift] at hz
    simp [hs, ht, hz]

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayFillingCompatibility

-- P1 SOURCE PaperA.RelayFillingFieldLocalCancellation block
/-
module

public import PaperA.RelayPaperFillingField

/-! For a flip supported on a region, every whole component avoiding the
region is unchanged. For Appendix L's actual filling field, this cancels
both the nonliftable residual correction and the unaffected fillers. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical symmDiff BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.PauliQuotient PaperA.Components
open PaperA.ThermalFrame
open PaperA.Relay.Tube PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def partMeetsRegion (U : Set (Vertex L)) (C : Finset (Bond L)) : Prop :=
  ∃ e ∈ C, Hits (graph L) U e

theorem whole_unchanged_off_flip {S D C : Finset (Bond L)} {U : Set (Vertex L)}
    (outside : ¬partMeetsRegion U C) (support : ∀ e ∈ D, Inside (graph L) U e) :
    Whole (graph L) S C ↔ Whole (graph L) (scanDifference S D) C := by
  have localC : ∀ e ∈ C, Inside (graph L) Uᶜ e := by
    intro e he
    exact ⟨fun h => outside ⟨e,he,.inl h⟩,fun h => outside ⟨e,he,.inr h⟩⟩
  have apart : Disjoint U Uᶜ := Set.disjoint_left.mpr (fun _ hv hn => hn hv)
  have reverse : scanDifference (scanDifference S D) D = S := by
    ext e
    simp only [scanDifference,Finset.mem_symmDiff]
    tauto
  exact ⟨fun h => whole_after_scan_of_disjoint_band h apart localC support,
    fun h => reverse ▸ whole_after_scan_of_disjoint_band h apart localC support⟩

theorem nonliftableResidual_eq_under_incident_liftability {S D : Finset (Bond L)} {U : Set (Vertex L)}
    (support : ∀ e ∈ D, Inside (graph L) U e)
    (before : ∀ C, Whole (graph L) S C → partMeetsRegion U C → integerLiftableComponent C)
    (after : ∀ C, Whole (graph L) (scanDifference S D) C → partMeetsRegion U C → integerLiftableComponent C) :
    nonliftableResidual S = nonliftableResidual (scanDifference S D) := by
  have mem (A C : Finset (Bond L)) :
      C ∈ allParts (Adjacent (graph L)) A \ integerLiftableParts A ↔
        Whole (graph L) A C ∧ ¬integerLiftableComponent C := by
    simp only [integerLiftableParts,Finset.mem_sdiff,Finset.mem_filter,mem_allParts_iff_whole]
    tauto
  have same : allParts (Adjacent (graph L)) S \ integerLiftableParts S =
      allParts (Adjacent (graph L)) (scanDifference S D) \ integerLiftableParts (scanDifference S D) := by
    ext C
    rw [mem,mem]
    constructor
    · rintro ⟨whole,nonlift⟩
      have outside : ¬partMeetsRegion U C := fun hit => nonlift (before C whole hit)
      exact ⟨(whole_unchanged_off_flip outside support).mp whole,nonlift⟩
    · rintro ⟨whole,nonlift⟩
      have outside : ¬partMeetsRegion U C := fun hit => nonlift (after C whole hit)
      exact ⟨(whole_unchanged_off_flip outside support).mpr whole,nonlift⟩
  unfold nonliftableResidual
  rw [same]

theorem integerLiftablePartClass_ambient_eq (hL : 5 ≤ L) {A B C : Finset (Bond L)}
    (evA : even (graph L) (edgeBits A)) (evB : even (graph L) (edgeBits B))
    (hA : C ∈ integerLiftableParts A) (hB : C ∈ integerLiftableParts B) :
    integerLiftablePartClass hL A evA C = integerLiftablePartClass hL B evB C := by
  unfold integerLiftablePartClass
  rw [dite_eq_left hA,dite_eq_left hB]
  rfl

theorem integerLiftFillingSector_mask_formula (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L)))
    (S : Finset (Bond L)) (p : physical (edgeBits S)) :
    integerLiftFillingSector hL ord (⟨edgeBits S,p⟩ : PhysicalSector L) =
      orderedR1BSectorClass hL ord (edgeEncoding (nonliftableResidual S)) (nonliftableResidual_physical hL p) +
        ∑ C ∈ integerLiftableParts S, integerLiftablePartClass hL S ((physical_iff hL _).mp p).1 C := by
  unfold integerLiftFillingSector
  simp only [edgeSupport_edgeBits]

def incidentFillingSum (hL : 5 ≤ L) (S : Finset (Bond L)) (ev : even (graph L) (edgeBits S))
    (U : Set (Vertex L)) : SectorClass L :=
  ∑ C ∈ (integerLiftableParts S).filter (partMeetsRegion U), integerLiftablePartClass hL S ev C

theorem integerLiftFillingSector_add_eq_incident (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L)))
    (S D : Finset (Bond L)) (pS : physical (edgeBits S)) (pT : physical (edgeBits (scanDifference S D)))
    {U : Set (Vertex L)} (support : ∀ e ∈ D, Inside (graph L) U e)
    (before : ∀ C, Whole (graph L) S C → partMeetsRegion U C → integerLiftableComponent C)
    (after : ∀ C, Whole (graph L) (scanDifference S D) C → partMeetsRegion U C → integerLiftableComponent C) :
    let T := scanDifference S D
    integerLiftFillingSector hL ord (⟨edgeBits S,pS⟩ : PhysicalSector L) +
      integerLiftFillingSector hL ord (⟨edgeBits T,pT⟩ : PhysicalSector L) =
      incidentFillingSum hL S ((physical_iff hL _).mp pS).1 U +
      incidentFillingSum hL T ((physical_iff hL _).mp pT).1 U := by
  intro T
  have res : nonliftableResidual S = nonliftableResidual T := nonliftableResidual_eq_under_incident_liftability support before after
  have correction (x y : EC L) (hx : FillableSector x) (hy : FillableSector y) (eq : x = y) :
      orderedR1BSectorClass hL ord x hx = orderedR1BSectorClass hL ord y hy := by subst y; rfl
  have resEq := correction _ _ (nonliftableResidual_physical hL pS) (nonliftableResidual_physical hL pT) (congrArg edgeEncoding res)
  let eS := ((physical_iff hL _).mp pS).1
  let eT := ((physical_iff hL _).mp pT).1
  let FS := integerLiftablePartClass hL S eS
  let FT := integerLiftablePartClass hL T eT
  let good := partMeetsRegion U
  have same : (integerLiftableParts S).filter (fun C => ¬good C) =
      (integerLiftableParts T).filter (fun C => ¬good C) := by
    ext C
    simp only [integerLiftableParts,Finset.mem_filter,mem_allParts_iff_whole]
    constructor
    · rintro ⟨⟨whole,lift⟩,outside⟩
      exact ⟨⟨(whole_unchanged_off_flip outside support).mp whole,lift⟩,outside⟩
    · rintro ⟨⟨whole,lift⟩,outside⟩
      exact ⟨⟨(whole_unchanged_off_flip outside support).mpr whole,lift⟩,outside⟩
  have cancels : (∑ C ∈ (integerLiftableParts S).filter (fun C => ¬good C), FS C) =
      ∑ C ∈ (integerLiftableParts T).filter (fun C => ¬good C), FT C := by
    apply Finset.sum_congr same
    intro C hc
    have hs : C ∈ (integerLiftableParts S).filter (fun C => ¬good C) := same.symm ▸ hc
    exact integerLiftablePartClass_ambient_eq hL eS eT (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hc).1
  rw [integerLiftFillingSector_mask_formula hL ord S pS,integerLiftFillingSector_mask_formula hL ord T pT,resEq]
  change (_ + ∑ C ∈ integerLiftableParts S, FS C) + (_ + ∑ C ∈ integerLiftableParts T, FT C) =
    (∑ C ∈ (integerLiftableParts S).filter good, FS C) + ∑ C ∈ (integerLiftableParts T).filter good, FT C
  rw [← Finset.sum_filter_add_sum_filter_not (integerLiftableParts S) good FS,
    ← Finset.sum_filter_add_sum_filter_not (integerLiftableParts T) good FT,cancels]
  let R := orderedR1BSectorClass hL ord (edgeEncoding (nonliftableResidual T)) (nonliftableResidual_physical hL pT)
  let O := ∑ C ∈ (integerLiftableParts T).filter (fun C => ¬good C), FT C
  let X := ∑ C ∈ (integerLiftableParts S).filter good, FS C
  let Y := ∑ C ∈ (integerLiftableParts T).filter good, FT C
  change (R + (X + O)) + (R + (Y + O)) = X + Y
  rw [show (R + (X + O)) + (R + (Y + O)) = (R + R) + (O + O) + (X + Y) by ac_rfl,
    ZModModule.add_self R,ZModModule.add_self O,zero_add,zero_add]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayFillingFieldLocalCancellation

-- P1 SOURCE PaperA.RelayIncidentCommonFilling block
/-
module

public import PaperA.RelayPaperFieldLocalPhase
public import PaperA.RelayProjectedCommonChart
public import PaperA.RelayIntegerLiftFaceStep

/-! A common finite chart of the incident supports computes their
actual filling classes. Edgewise cancellation leaves exactly the
lifted single-face boundary. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.Components
open PaperA.PauliQuotient PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay.Density PaperA.Relay.Exchange PaperA.Relay.Tube PaperA.Relay.Marked

variable {L P : ℕ} [NeZero L] [NeZero P]

omit [NeZero P] in
theorem incident_edgeBits_flip {S D : Finset (Bond L)} {U : Set (Vertex L)}
    (support : ∀ e ∈ D, Inside (graph L) U e)
    (before : ∀ C, Whole (graph L) S C → partMeetsRegion U C → integerLiftableComponent C)
    (after : ∀ C, Whole (graph L) (scanDifference S D) C → partMeetsRegion U C → integerLiftableComponent C) :
    (∑ C ∈ (integerLiftableParts S).filter (partMeetsRegion U), edgeBits C) +
      (∑ C ∈ (integerLiftableParts (scanDifference S D)).filter (partMeetsRegion U), edgeBits C) =
      edgeBits D := by
  let T := scanDifference S D
  let hit := partMeetsRegion U
  let A (X : Finset (Bond L)) := allParts (Adjacent (graph L)) X
  have off : (A S).filter (fun C => ¬hit C) = (A T).filter (fun C => ¬hit C) := by
    ext C
    simp only [A,Finset.mem_filter,mem_allParts_iff_whole]
    exact and_congr_left (fun h => whole_unchanged_off_flip h support)
  have on (X : Finset (Bond L)) (hx : ∀ C, Whole (graph L) X C → hit C → integerLiftableComponent C) :
      (A X).filter hit = (integerLiftableParts X).filter hit := by
    ext C
    simp only [A,integerLiftableParts,Finset.mem_filter,mem_allParts_iff_whole]
    exact ⟨fun h => ⟨⟨h.1,hx C h.1 h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have split (X : Finset (Bond L)) :
      (∑ C ∈ (A X).filter hit, edgeBits C) + (∑ C ∈ (A X).filter (fun C => ¬hit C), edgeBits C) =
        edgeBits X := by
    rw [Finset.sum_filter_add_sum_filter_not,sum_edgeBits_allParts]
  let old := ∑ C ∈ (A S).filter hit, edgeBits C
  let new := ∑ C ∈ (A T).filter hit, edgeBits C
  let rest := ∑ C ∈ (A T).filter (fun C => ¬hit C), edgeBits C
  have source : old + rest = edgeBits S := by simpa only [off] using split S
  have target : new + rest = edgeBits T := split T
  have trans : (old + rest) + (new + rest) = edgeBits D := by
    rw [source,target,show edgeBits T = edgeBits S + edgeBits D from edgeBits_scanDifference S D,
      ← add_assoc,ZModModule.add_self,zero_add]
  rw [show (old + rest) + (new + rest) = old + new + (rest + rest) by ac_rfl,
    ZModModule.add_self,add_zero] at trans
  rw [← on S before,← on T after]
  exact trans

/-- Linear lift of a bond indicator, using one chart for every anchor. -/
def liftBondBits {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P) :
    Bits (Bond L) →ₗ[ZMod 2] Chain (Grid.Word P 4) :=
  Fintype.linearCombination _ (fun e => atom (native {(bondAnchor e).1} (integerLiftVertex chart (bondAnchor e).2)))

omit [NeZero P] in
theorem liftBondBits_mask {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (C : Finset (Bond L)) : liftBondBits chart (edgeBits C) = integerLiftedChain chart C := by
  simp only [liftBondBits,Fintype.linearCombination_apply,edgeBits,ite_smul,one_smul,zero_smul,
    ← Finset.sum_filter,integerLiftedChain]
  congr 1
  ext e
  simp

/-- Compute the projected incident filling via a sum of local primitives
in one chart. Each component may have its own canonical chart in K. -/
theorem incidentFillingSum_chart (hL : 5 ≤ L) (hP : 5 ≤ P) (period : L ∣ P)
    (S : Finset (Bond L)) (ev : even (graph L) (edgeBits S)) (U : Set (Vertex L))
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (valid : ∀ C ∈ (integerLiftableParts S).filter (partMeetsRegion U), ConsistentBondLift C sheets) :
    ∃ F : TwoChain P, F.val ∈ localChains (integerLiftBox hP) 2 ∧
      d 4 F.val = liftBondBits chart (∑ C ∈ (integerLiftableParts S).filter (partMeetsRegion U), edgeBits C) ∧
      sectorClass (reduceTwoChain (L := L) F) = incidentFillingSum hL S ev U := by
  let A := (integerLiftableParts S).filter (partMeetsRegion U)
  let whole (C : Finset (Bond L)) (hc : C ∈ A) :=
    (mem_allParts_iff_whole _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
  let evenC (C : Finset (Bond L)) (hc : C ∈ A) :=
    boundary_of_closed_subset (whole C hc).subset (whole C hc).closed ev
  let F (C : Finset (Bond L)) : TwoChain P := if hc : C ∈ A then
    integerLiftFilling hL hP chart (valid C hc) (evenC C hc)
    else 0
  refine ⟨∑ C ∈ A,F C,?_,?_,?_⟩
  · change (grade 2).subtype (∑ C ∈ A,F C) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro C hc
    simp only [F,dite_eq_left hc]
    exact (integerLiftFilling_spec hL hP chart (valid C hc) (evenC C hc)).1
  · change d 4 ((grade 2).subtype (∑ C ∈ A,F C)) = _
    rw [map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro C hc
    simp only [F,dite_eq_left hc]
    exact (integerLiftFilling_spec hL hP chart (valid C hc) (evenC C hc)).2.trans (liftBondBits_mask chart C).symm
  · unfold incidentFillingSum sectorClass
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro C hc
    have mem : C ∈ integerLiftableParts S := (Finset.mem_filter.mp hc).1
    simp only [F,dite_eq_left hc,integerLiftablePartClass,dite_eq_left mem]
    exact (projectedComponentClass_eq_commonChart hL hP period (whole C hc) (evenC C hc)
      (Finset.mem_filter.mp mem).2 chart (valid C hc)).symm

set_option maxHeartbeats 1500000 in
/-- The paper's native increment vanishes if one chart contains both
incident supports and the face, with the specified lifted face boundary. -/
theorem integerLiftFilling_increment_zero_of_incident_chart (hL : 5 ≤ L) (hP : 5 ≤ P) (period : L ∣ P)
    (kind : PauliKind) (f : {p : Face (Fin L) // legalFace p}) (S : Finset (Bond L))
    (pS : physical (edgeBits S)) (other : PhysicalSector L)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (face : TwoChain P) (faceLocal : face.val ∈ localChains (integerLiftBox hP) 2)
    (faceBoundary : d 4 face.val = liftBondBits chart (edgeBits (faceWordMask [some f])))
    (faceProjects : sectorClass (reduceTwoChain (L := L) face) = sectorClass (faceChain hL f))
    (before : ∀ C, Whole (graph L) S C → partMeetsRegion {v | corner f.val.shape v} C →
      ConsistentBondLift C sheets)
    (after : ∀ C, Whole (graph L) (scanDifference S (faceWordMask [some f])) C →
      partMeetsRegion {v | corner f.val.shape v} C → ConsistentBondLift C sheets) :
    sectionIncrement hL (integerLiftFillingSection hL)
      (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ other) (labelInSector hL kind f) = 0 := by
  let D := faceWordMask [some f]
  let T := scanDifference S D
  let U : Set (Vertex L) := {v | corner f.val.shape v}
  have before' (C) (hC : Whole (graph L) S C) (hit : partMeetsRegion U C) :
      integerLiftableComponent C := ⟨sheets,before C hC hit⟩
  have after' (C) (hC : Whole (graph L) T C) (hit : partMeetsRegion U C) :
      integerLiftableComponent C := ⟨sheets,after C hC hit⟩
  have supported := face_flip_mask_inside_corners f
  have masks := incident_edgeBits_flip supported before' after'
  let pT := xor_preserves_physical hL S D pS (faceWordMask_physical [some f])
  let eS := ((physical_iff hL _).mp pS).1
  let eT := ((physical_iff hL _).mp pT).1
  have all (X : Finset (Bond L)) (h : ∀ C, Whole (graph L) X C → partMeetsRegion U C →
      ConsistentBondLift C sheets) :
      ∀ C ∈ (integerLiftableParts X).filter (partMeetsRegion U), ConsistentBondLift C sheets := by
    intro C hc
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hc
    exact h C ((mem_allParts_iff_whole _).mp (Finset.mem_filter.mp mem).1) hit
  obtain ⟨old,oldLocal,oldBd,oldProj⟩ := incidentFillingSum_chart hL hP period S eS U chart (all S before)
  obtain ⟨new,newLocal,newBd,newProj⟩ := incidentFillingSum_chart hL hP period T eT U chart (all T after)
  have closed : d 4 (old.val + face.val + new.val) = 0 := by
    rw [map_add,map_add,oldBd,faceBoundary,newBd,add_right_comm,←map_add,masks,ZModModule.add_self]
  have zero := reduced_common_box_face_sum (L := L) period (integerLiftBox hP)
    old face new oldLocal faceLocal newLocal closed
  rw [oldProj,faceProjects,newProj,add_comm (incidentFillingSum hL S eS U),add_assoc] at zero
  apply Subtype.ext
  rw [integerLiftFilling_increment_eq_incident hL kind f S pS other before' after']
  change placeSector kind (sectorClass (faceChain hL f) +
    (incidentFillingSum hL S eS U + incidentFillingSum hL T eT U)) 0 = (0 : PauliClass L)
  rw [zero]
  cases kind <;> rfl

/-- A chart need only lift incident components and the two positive
steps at the face anchor. The lifted face and its primitive are automatic. -/
theorem integerLiftFilling_increment_zero_of_incident_face_steps
    (hL : 5 ≤ L) (hP : 5 ≤ P) (period : L ∣ P) (kind : PauliKind)
    (f : {p : Face (Fin L) // legalFace p}) (S : Finset (Bond L))
    (pS : physical (edgeBits S)) (other : PhysicalSector L)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (steps : ∀ i ∈ dirs (faceKey f.val),
      integerLiftVertex chart (forwardVertex i (baseOf (faceKey f.val))) =
        forwardVertex i (integerLiftVertex chart (baseOf (faceKey f.val))))
    (before : ∀ C, Whole (graph L) S C → partMeetsRegion {v | corner f.val.shape v} C →
      ConsistentBondLift C sheets)
    (after : ∀ C, Whole (graph L) (scanDifference S (faceWordMask [some f])) C →
      partMeetsRegion {v | corner f.val.shape v} C → ConsistentBondLift C sheets) :
    sectionIncrement hL (integerLiftFillingSection hL)
      (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ other) (labelInSector hL kind f) = 0 := by
  let w := faceKey f.val
  have degreeFace : degree (integerChartWord chart w) = 2 := by
    rw [integerChartWord,degree_dirs,dirs_native,← degree_dirs]
    exact (faceChain hL f).property (by simp [faceChain,atom,w])
  have localFace := atom_mem (integerChartWord_inside hP chart w)
  rw [degreeFace] at localFace
  let face : TwoChain P := ⟨atom (integerChartWord chart w),fun z hz => (localFace hz).2⟩
  have physicalBoundary : d 4 (atom w) = bondMaskChain (faceWordMask [some f]) := by
    rw [show w = faceKey f.val from rfl,d_faceKey f.property,bondMaskChain,faceWordMask_encoding]
    simp [faceWordChain,boundary₂,atom]
  have bd : d 4 face.val = liftBondBits chart (edgeBits (faceWordMask [some f])) := by
    change d 4 (atom (integerChartWord chart w)) = _
    rw [d_integerChartWord_atom chart w steps,physicalBoundary,liftBondBits_mask,
      integerLiftedChain_eq_recode hL]
  have projected : reduceTwoChain (L := L) face = faceChain hL f := by
    apply Subtype.ext
    change recode reduceWord (atom (integerChartWord chart w)) = atom w
    rw [recode_atom,integerChartWord_reduce]
  exact integerLiftFilling_increment_zero_of_incident_chart hL hP period kind f S pS other chart
    face localFace bd (congrArg sectorClass projected) before after

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayIncidentCommonFilling

-- P1 SOURCE PaperA.RelayIntegerClosedWalk block
/-
module

public import PaperA.IsingStaticLiftConsistency
public import PaperA.IsingStaticTorusWalkDistance

/-! The manuscript's closed-walk definition of integer liftability is
equivalent to a consistent assignment of integer sheets on the actual
torus bonds, with the correct sign at either orientation of a seam. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding

variable {L : ℕ} [NeZero L]

def positiveSheetJump (e : Bond L) (i : Axis) : ℤ :=
  if i = (bondAnchor e).1 ∧ ((bondAnchor e).2 i).val+1 = L then 1 else 0

def bondSheetJump (e : Bond L) (u : Vertex L) : Axis → ℤ :=
  if u = (bondAnchor e).2 then positiveSheetJump e else -positiveSheetJump e

/-- One lifted step is the physical residue difference plus the signed
sheet crossing multiplied by the period. -/
theorem positiveSheetJump_signed_step (hL : 5 ≤ L) (e : Bond L) (i : Axis) :
    let a := (bondAnchor e).2
    let j := (bondAnchor e).1
    let b := forwardVertex j a
    (((b i).val : ℕ) : ℤ) - (a i).val + (L : ℤ)*positiveSheetJump e i =
      if i = j then 1 else 0 := by
  let a := (bondAnchor e).2
  let j := (bondAnchor e).1
  change (((forwardVertex j a i).val : ℕ) : ℤ) - (a i).val +
    (L : ℤ)*positiveSheetJump e i = if i = j then 1 else 0
  by_cases same : i = j
  · subst i
    rw [show forwardVertex j a j = a j+1 by simp [forwardVertex]]
    by_cases wrap : (a j).val+1 = L
    · have hOne : a j = -1 := by
        apply Fin.ext
        rw [finNegOne_val j]
        omega
      have hZero : (a j+1).val = 0 := by simp [hOne]
      have hJump : positiveSheetJump e j = 1 := by simp [positiveSheetJump,j,a,wrap]
      rw [hZero,hJump,ite_eq_left rfl]
      push_cast
      omega
    · have room : (a j).val+1 < L := by have := (a j).isLt; omega
      have hJump : positiveSheetJump e j = 0 := by simp [positiveSheetJump,j,a,wrap]
      rw [Fin.val_add_one_of_lt' room,hJump,ite_eq_left rfl]
      push_cast
      ring
  · rw [show forwardVertex j a i = a i by simp [forwardVertex,same],ite_eq_right same]
    have hJump : positiveSheetJump e i = 0 := by
      have hj : i ≠ (bondAnchor e).1 := same
      simp [positiveSheetJump,hj]
    rw [hJump]
    ring

private theorem bond_anchor_endpoints (hL : 5 ≤ L) (e : Bond L) :
    OrientedEnds (graph L) e (bondAnchor e).2 (forwardVertex (bondAnchor e).1 (bondAnchor e).2) := by
  have h := anchoredBond_ends hL (bondAnchor e).1 (bondAnchor e).2
  rwa [show bondOfAnchor hL (bondAnchor e).1 (bondAnchor e).2 = e from bondOfAnchor_bondAnchor hL e] at h

private theorem anchor_ne_forward (hL : 5 ≤ L) (e : Bond L) :
    (bondAnchor e).2 ≠ forwardVertex (bondAnchor e).1 (bondAnchor e).2 := by
  intro heq
  let j := (bondAnchor e).1
  let a := (bondAnchor e).2
  have h : a j = a j + 1 := by
    have hs := congrFun heq j
    simpa [forwardVertex,j,a] using hs
  have hn : (0 : Fin L) = 1 := add_left_cancel (by simpa only [add_zero] using h)
  have hv := congrArg Fin.val hn
  change 0 = (1 : Fin L).val at hv
  have oneVal : (1 : Fin L).val = 1 := by
    change 1 % L = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [oneVal] at hv
  omega

private theorem oriented_anchor_cases (hL : 5 ≤ L) (e : Bond L) {u v : Vertex L}
    (ends : OrientedEnds (graph L) e u v) :
    let a := (bondAnchor e).2
    let b := forwardVertex (bondAnchor e).1 a
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  rcases bond_anchor_endpoints hL e with ⟨a,b⟩ | ⟨a,b⟩ <;>
    rcases ends with ⟨u,v⟩ | ⟨u,v⟩
  · exact .inl ⟨u.symm.trans a,v.symm.trans b⟩
  · exact .inr ⟨v.symm.trans b,u.symm.trans a⟩
  · exact .inr ⟨u.symm.trans a,v.symm.trans b⟩
  · exact .inl ⟨v.symm.trans b,u.symm.trans a⟩

theorem bondSheetJump_symm (hL : 5 ≤ L) {e : Bond L} {u v : Vertex L}
    (ends : OrientedEnds (graph L) e u v) :
    bondSheetJump e v = -bondSheetJump e u := by
  have hNe := anchor_ne_forward hL e
  rcases oriented_anchor_cases hL e ends with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · simp [bondSheetJump,hu,hv,hNe.symm]
  · simp [bondSheetJump,hu,hv,hNe.symm]

def orientedIntegerBondStep (e : Bond L) (u : Vertex L) (i : Axis) : ℤ :=
  if i = (bondAnchor e).1 then if u = (bondAnchor e).2 then 1 else -1 else 0

theorem bondSheetJump_signed_step (hL : 5 ≤ L) {e : Bond L} {u v : Vertex L}
    (ends : OrientedEnds (graph L) e u v) (i : Axis) :
    (((v i).val : ℕ) : ℤ) - (u i).val + (L : ℤ)*(bondSheetJump e u i) =
      orientedIntegerBondStep e u i := by
  have hPos := positiveSheetJump_signed_step hL e i
  have hNe := anchor_ne_forward hL e
  rcases oriented_anchor_cases hL e ends with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · simpa [hu,hv,bondSheetJump,orientedIntegerBondStep] using hPos
  · rw [hu,hv]
    simp only [bondSheetJump,orientedIntegerBondStep,ite_eq_right hNe.symm,Pi.neg_apply]
    by_cases hj : i = (bondAnchor e).1 <;> simp only [hj,ite_true,ite_false] at hPos ⊢ <;> linarith

theorem consistentLift_sheet_step (hL : 5 ≤ L) {A : Finset (Bond L)}
    {sheets : Vertex L → Axis → ℤ} (valid : ConsistentBondLift A sheets)
    {e : Bond L} (he : e ∈ A) {u v : Vertex L} (ends : OrientedEnds (graph L) e u v) :
    (fun i => sheets v i - sheets u i) = bondSheetJump e u := by
  have hp (i : Axis) :
      sheets (forwardVertex (bondAnchor e).1 (bondAnchor e).2) i - sheets (bondAnchor e).2 i =
        positiveSheetJump e i := by
    have h₁ := valid e he i
    have h₂ := positiveSheetJump_signed_step hL e i
    have hm : (L : ℤ) *
        (sheets (forwardVertex (bondAnchor e).1 (bondAnchor e).2) i - sheets (bondAnchor e).2 i -
          positiveSheetJump e i) = 0 := by
      simp only [liftCoordinate] at h₁
      simp only [mul_sub]
      linarith
    have hNe : (L : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hNe)
  funext i
  have hNe := anchor_ne_forward hL e
  rcases oriented_anchor_cases hL e ends with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · simpa only [hu,hv,bondSheetJump,ite_true] using hp i
  · simp only [hu,hv,bondSheetJump,ite_eq_right hNe.symm,Pi.neg_apply]
    linarith [hp i]

/-- A labelled occupied walk with accumulated sheet displacement. The
signed lattice displacement is the endpoint residue difference plus the
period times this displacement. -/
inductive SheetBondWalk (A : Finset (Bond L)) :
    Vertex L → Vertex L → List (Bond L) → (Axis → ℤ) → Prop
  | nil (u) : SheetBondWalk A u u [] 0
  | cons {u v w e edges δ} :
      e ∈ A → OrientedEnds (graph L) e u v → SheetBondWalk A v w edges δ →
        SheetBondWalk A u w (e :: edges) (bondSheetJump e u + δ)

theorem SheetBondWalk.of_bondWalk {A : Finset (Bond L)} {u v : Vertex L} {l : List (Bond L)}
    (walk : BondWalk (graph L) u v l) (support : ∀ e ∈ l, e ∈ A) :
    ∃ δ, SheetBondWalk A u v l δ := by
  induction walk with
  | nil u => exact ⟨0,.nil u⟩
  | cons ends _ ih =>
    obtain ⟨δ,p⟩ := ih (fun e he => support e (List.mem_cons_of_mem _ he))
    exact ⟨_,.cons (support _ List.mem_cons_self) ends p⟩

theorem SheetBondWalk.append {A : Finset (Bond L)} {u v w : Vertex L} {k l : List (Bond L)}
    {δ ε : Axis → ℤ} (p : SheetBondWalk A u v k δ) (q : SheetBondWalk A v w l ε) :
    SheetBondWalk A u w (k ++ l) (δ+ε) := by
  induction p with
  | nil => simpa only [List.nil_append,zero_add] using q
  | cons he ends _ ih =>
    simpa only [List.cons_append,add_assoc] using SheetBondWalk.cons he ends (ih q)

theorem SheetBondWalk.reverse (hL : 5 ≤ L) {A : Finset (Bond L)} {u v : Vertex L} {l : List (Bond L)}
    {δ : Axis → ℤ} (p : SheetBondWalk A u v l δ) :
    SheetBondWalk A v u l.reverse (-δ) := by
  induction p with
  | nil u => simpa only [List.reverse_nil,neg_zero] using SheetBondWalk.nil (A := A) u
  | cons he ends _ ih =>
    have h := ih.append (SheetBondWalk.cons he ends.symm (SheetBondWalk.nil _))
    simpa only [List.reverse_cons,add_zero,bondSheetJump_symm hL ends,neg_add_rev] using h

theorem SheetBondWalk.of_reach {A : Finset (Bond L)} {u v : Vertex L} (p : Reach (graph L) A u v) :
    ∃ δ, ∃ l, SheetBondWalk A u v l δ := by
  obtain ⟨l,walk,supp⟩ := reach_exists_bondWalk p
  obtain ⟨δ,count⟩ := SheetBondWalk.of_bondWalk walk supp
  exact ⟨δ,l,count⟩

theorem SheetBondWalk.from_consistent_lift (hL : 5 ≤ L) {A : Finset (Bond L)}
    {sheets : Vertex L → Axis → ℤ} (valid : ConsistentBondLift A sheets)
    {u v : Vertex L} {l : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v l δ) :
    δ = fun i => sheets v i - sheets u i := by
  induction walk with
  | nil u => funext i; simp
  | cons he ends _ ih =>
    rw [← consistentLift_sheet_step hL valid he ends,ih]
    funext i
    simp only [Pi.add_apply]
    ring

def ClosedIntegerWalksZero (A : Finset (Bond L)) : Prop :=
  ∀ (u : Vertex L) (l : List (Bond L)) (δ : Axis → ℤ),
    SheetBondWalk A u u l δ → (fun i => (L : ℤ)*δ i) = 0

theorem SheetBondWalk.same_displacement (h : ClosedIntegerWalksZero (L := L) A)
    (hL : 5 ≤ L) {u v : Vertex L} {k l : List (Bond L)} {δ ε : Axis → ℤ}
    (p : SheetBondWalk A u v k δ) (q : SheetBondWalk A u v l ε) : δ = ε := by
  have closed := h u _ _ (p.append (q.reverse hL))
  funext i
  have hZero : (L : ℤ)*(δ i - ε i) = 0 := by
    simpa only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply,sub_eq_add_neg] using congrFun closed i
  have hNe : (L : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left hNe)

/-- Zero signed displacement on all closed occupied walks is precisely
the sheet consistency used in the component and protection theorems. -/
theorem closedIntegerWalksZero_iff_consistentBondLift (hL : 5 ≤ L) (A : Finset (Bond L)) :
    ClosedIntegerWalksZero A ↔ ∃ sheets, ConsistentBondLift A sheets := by
  constructor
  · intro h
    let root (v : Vertex L) := Quot.out (componentOf (graph L) A v)
    have reachable (v : Vertex L) : Reach (graph L) A (root v) v :=
      (componentOf_eq_iff_reach _ _ _ _).mp (Quot.out_eq _)
    let choices (v : Vertex L) := SheetBondWalk.of_reach (reachable v)
    let sheets (v : Vertex L) := (choices v).choose
    refine ⟨sheets,?_⟩
    intro e he i
    let a := (bondAnchor e).2
    let b := forwardVertex (bondAnchor e).1 a
    have ends : OrientedEnds (graph L) e a b := bond_anchor_endpoints hL e
    have r : root a = root b := congrArg Quot.out
      ((componentOf_eq_iff_reach _ _ _ _).mpr (.single ⟨e,he,ends⟩))
    obtain ⟨k,p⟩ := (choices a).choose_spec
    obtain ⟨l,q⟩ := (choices b).choose_spec
    have p' : SheetBondWalk A (root a) a k (sheets a) := p
    have q' : SheetBondWalk A (root a) b l (sheets b) := r.symm ▸ q
    have step := SheetBondWalk.cons he ends (SheetBondWalk.nil (A := A) b)
    have hEq := SheetBondWalk.same_displacement h hL (p'.append step) q'
    have hAt := congrFun hEq i
    simp only [Pi.add_apply,add_zero,bondSheetJump,show a = (bondAnchor e).2 from rfl,
      ite_true] at hAt
    have hStep := positiveSheetJump_signed_step hL e i
    change liftCoordinate sheets b i - liftCoordinate sheets a i = if i = (bondAnchor e).1 then 1 else 0
    simp only [liftCoordinate,← hAt,mul_add]
    linarith
  · rintro ⟨sheets,valid⟩ u l δ walk
    rw [walk.from_consistent_lift hL valid]
    funext i
    simp

/-- A labelled walk accumulated directly from the signed unit steps, as in
the manuscript. Both directions of a seam use the same signed unit step
as any other bond with the same traversal direction. -/
inductive SignedBondWalk (A : Finset (Bond L)) :
    Vertex L → Vertex L → List (Bond L) → (Axis → ℤ) → Prop
  | nil (u) : SignedBondWalk A u u [] 0
  | cons {u v w e edges δ} :
      e ∈ A → OrientedEnds (graph L) e u v → SignedBondWalk A v w edges δ →
        SignedBondWalk A u w (e :: edges) (orientedIntegerBondStep e u + δ)

def signedDisplacementFromSheets (u v : Vertex L) (δ : Axis → ℤ) : Axis → ℤ :=
  fun i => ((v i).val : ℤ) - (u i).val + (L : ℤ)*δ i

private theorem signedDisplacement_cons (hL : 5 ≤ L) {e : Bond L} {u v w : Vertex L}
    (ends : OrientedEnds (graph L) e u v) (δ : Axis → ℤ) :
    signedDisplacementFromSheets u w (bondSheetJump e u + δ) =
      orientedIntegerBondStep e u + signedDisplacementFromSheets v w δ := by
  funext i
  simp only [signedDisplacementFromSheets,Pi.add_apply,mul_add]
  linarith [bondSheetJump_signed_step hL ends i]

theorem SheetBondWalk.to_signed (hL : 5 ≤ L) {A : Finset (Bond L)}
    {u v : Vertex L} {l : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v l δ) :
    SignedBondWalk A u v l (signedDisplacementFromSheets u v δ) := by
  induction walk with
  | nil u =>
    have zero : signedDisplacementFromSheets u u 0 = 0 := by ext i; simp [signedDisplacementFromSheets]
    rw [zero]
    exact .nil u
  | cons he ends _ ih =>
    rw [signedDisplacement_cons hL ends]
    exact .cons he ends ih

theorem SignedBondWalk.to_sheets (hL : 5 ≤ L) {A : Finset (Bond L)}
    {u v : Vertex L} {l : List (Bond L)} {d : Axis → ℤ} (walk : SignedBondWalk A u v l d) :
    ∃ δ, SheetBondWalk A u v l δ ∧ d = signedDisplacementFromSheets u v δ := by
  induction walk with
  | nil u =>
    refine ⟨0,.nil u,?_⟩
    ext i
    simp [signedDisplacementFromSheets]
  | cons he ends _ ih =>
    obtain ⟨δ,p,hδ⟩ := ih
    refine ⟨_, .cons he ends p,?_⟩
    rw [hδ,signedDisplacement_cons hL ends]

theorem closedSignedBondWalks_zero_iff_consistentBondLift (hL : 5 ≤ L) (A : Finset (Bond L)) :
    (∀ (u : Vertex L) (l : List (Bond L)) (d : Axis → ℤ), SignedBondWalk A u u l d → d = 0) ↔
      ∃ sheets, ConsistentBondLift A sheets := by
  rw [← closedIntegerWalksZero_iff_consistentBondLift hL A]
  have atRoot (u : Vertex L) (δ : Axis → ℤ) :
      signedDisplacementFromSheets u u δ = fun i => (L : ℤ)*δ i := by
    funext i
    simp [signedDisplacementFromSheets]
  constructor
  · intro h u l δ p
    have hz := h u l _ (p.to_signed hL)
    rwa [atRoot] at hz
  · intro h u l d p
    obtain ⟨δ,p',hd⟩ := p.to_sheets hL
    rw [hd,atRoot]
    exact h u l δ p'
end
end PaperA.Relay
-/
-- P1 END PaperA.RelayIntegerClosedWalk

-- P1 SOURCE PaperA.RelayIntegerLiftChart block
/-
module

public import PaperA.RelayFillingCompatibility
public import PaperA.IsingStaticLiftConsistency

/-! Place finitely many integer lifts of torus vertices inside a larger
multiple-period torus, without wraparound between their lifted coordinates. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus PaperA.Ising.StaticWinding

variable {L P : ℕ} [NeZero L]

/-- A common translation by periods places all selected coordinates inside
the larger torus with a spare layer at the upper end. -/
structure IntegerLiftChart (sheets : Vertex L → Axis → ℤ) (P : ℕ) where
  shift : ℤ
  nonneg : ∀ v j, 0 ≤ liftCoordinate sheets v j + (L : ℤ)*shift
  room : ∀ v j, liftCoordinate sheets v j + (L : ℤ)*shift + 2 < (P : ℤ)

def integerLiftVertex {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (v : Vertex L) : Vertex P := fun j =>
  ⟨(liftCoordinate sheets v j + (L : ℤ)*chart.shift).toNat, by
    have hu := chart.room v j
    have hn := Int.toNat_of_nonneg (chart.nonneg v j)
    omega⟩

omit [NeZero L] in
theorem integerLiftVertex_value {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (v : Vertex L) (j : Axis) :
    (((integerLiftVertex chart v j).val : ℕ) : ℤ) =
      liftCoordinate sheets v j + (L : ℤ)*chart.shift :=
  Int.toNat_of_nonneg (chart.nonneg v j)

omit [NeZero L] in
theorem integerLiftChart_exists (hL : 5 ≤ L) (sheets : Vertex L → Axis → ℤ) :
    ∃ P : ℕ, 5 ≤ P ∧ L ∣ P ∧ Nonempty (IntegerLiftChart sheets P) := by
  let M := (∑ v : Vertex L, ∑ j : Axis, (liftCoordinate sheets v j).natAbs) + 1
  let P := L*(2*M+2)
  have hM : 1 ≤ M := by unfold M; omega
  have hP : 5 ≤ P := by unfold P; nlinarith
  have hBound (v : Vertex L) (j : Axis) : (liftCoordinate sheets v j).natAbs ≤ M := by
    have h₁ := Finset.single_le_sum (f := fun i : Axis => (liftCoordinate sheets v i).natAbs)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (f := fun u : Vertex L => ∑ i : Axis, (liftCoordinate sheets u i).natAbs)
      (fun u _ => Nat.zero_le _) (Finset.mem_univ v)
    exact (h₁.trans h₂).trans (by unfold M; omega)
  have hLin : (1 : ℤ) ≤ L := by omega
  have hMin : (0 : ℤ) ≤ M := by positivity
  have hProd : (M : ℤ) ≤ (L : ℤ)*(M : ℤ) := by nlinarith
  refine ⟨P,hP,⟨2*M+2,rfl⟩,⟨⟨(M : ℤ),?_,?_⟩⟩⟩
  · intro v j
    have hb := hBound v j
    have hk : -liftCoordinate sheets v j ≤ ((-liftCoordinate sheets v j).natAbs : ℤ) :=
      Int.le_natAbs
    rw [Int.natAbs_neg] at hk
    omega
  · intro v j
    have hb := hBound v j
    have hl : liftCoordinate sheets v j ≤ ((liftCoordinate sheets v j).natAbs : ℤ) := Int.le_natAbs
    have hh : liftCoordinate sheets v j ≤ (M : ℤ) := by omega
    change liftCoordinate sheets v j + (L : ℤ)*(M : ℤ) + 2 < (P : ℤ)
    unfold P
    push_cast
    nlinarith

variable [NeZero P]

omit [NeZero P] in
theorem integerLiftVertex_reduces {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (v : Vertex L) (j : Axis) :
    reduceCoordinate (integerLiftVertex chart v j) = v j := by
  apply Fin.ext
  rw [reduceCoordinate,Fin.val_natCast]
  have hv := integerLiftVertex_value chart v j
  have hm := congrArg (fun z : ℤ => z % (L : ℤ)) hv
  have hEq : liftCoordinate sheets v j + (L : ℤ)*chart.shift =
      ((v j).val : ℤ) + (L : ℤ)*(sheets v j + chart.shift) := by unfold liftCoordinate; ring
  rw [hEq,Int.add_mul_emod_self_left,← Int.natCast_emod,← Int.natCast_emod,
    Nat.mod_eq_of_lt (v j).isLt] at hm
  exact_mod_cast hm

theorem integerLiftVertex_forward {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    {A : Finset (Bond L)} (hLift : ConsistentBondLift A sheets) (e : Bond L) (he : e ∈ A) :
    integerLiftVertex chart (forwardVertex (bondAnchor e).1 (bondAnchor e).2) =
      forwardVertex (bondAnchor e).1 (integerLiftVertex chart (bondAnchor e).2) := by
  let i := (bondAnchor e).1
  let v := (bondAnchor e).2
  funext j
  have hs := hLift e he j
  change liftCoordinate sheets (forwardVertex i v) j - liftCoordinate sheets v j =
    (if j=i then 1 else 0) at hs
  have h₁ := integerLiftVertex_value chart (forwardVertex i v) j
  have h₂ := integerLiftVertex_value chart v j
  by_cases hj : j = i
  · subst j
    simp only [ite_true] at hs
    change integerLiftVertex chart (forwardVertex i v) i =
      (Function.update (integerLiftVertex chart v) i (integerLiftVertex chart v i+1)) i
    rw [Function.update_self]
    apply Fin.ext
    rw [Fin.val_add_one_of_lt' (by have := chart.room v i; omega)]
    omega
  · rw [ite_eq_right hj] at hs
    change integerLiftVertex chart (forwardVertex i v) j =
      (Function.update (integerLiftVertex chart v) i (integerLiftVertex chart v i+1)) j
    rw [Function.update_of_ne hj]
    apply Fin.ext
    omega

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayIntegerLiftChart

-- P1 SOURCE PaperA.RelayNativeFaceCharges block
/-
module

public import PaperA.RelayNativeFaceCycle
public import PaperA.RelaySquareTrailPotentials

/-! Pull back the physical face-edge mask and the odd boundary charge
to the four cyclic indices used by the integer matching lemmas. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.NativePauli
open PaperA.Relay PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

def NativeFaceCycle.edgeMask {f : PhysicalFace (L := L)} (c : NativeFaceCycle f) (A : Finset (Bond L)) :
    Finset (Fin 4) :=
  Finset.univ.filter fun i => c.bond i ∈ A

theorem NativeFaceCycle.mem_edgeMask {f : PhysicalFace (L := L)} (c : NativeFaceCycle f)
    (A : Finset (Bond L)) (i : Fin 4) : i ∈ c.edgeMask A ↔ c.bond i ∈ A := by
  simp [NativeFaceCycle.edgeMask]

theorem NativeFaceCycle.bond_mem_boundary {f : PhysicalFace (L := L)} (c : NativeFaceCycle f) (i : Fin 4) :
    c.bond i ∈ readBondSupport (boundaryFace f.val).support := by
  rw [← c.boundary]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem NativeFaceCycle.anchor_ends_in_range (hL : 5 ≤ L) {f : PhysicalFace (L := L)} (c : NativeFaceCycle f)
    (e : Bond L) (he : e ∈ readBondSupport (boundaryFace f.val).support) :
    (bondAnchor e).2 ∈ Set.range c.vertex ∧
      forwardVertex (bondAnchor e).1 (bondAnchor e).2 ∈ Set.range c.vertex := by
  rw [← c.boundary] at he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  have ends := anchoredBond_ends hL (bondAnchor (c.bond i)).1 (bondAnchor (c.bond i)).2
  rw [show bondOfAnchor hL (bondAnchor (c.bond i)).1 (bondAnchor (c.bond i)).2 = c.bond i from
    bondOfAnchor_bondAnchor hL (c.bond i)] at ends
  have here : c.vertex i ∈ Set.range c.vertex := ⟨i,rfl⟩
  have next : c.vertex (i+1) ∈ Set.range c.vertex := ⟨i+1,rfl⟩
  have both : (graph L).src (c.bond i) ∈ Set.range c.vertex ∧
      (graph L).dst (c.bond i) ∈ Set.range c.vertex := by
    rcases c.ends i with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨a.symm ▸ here,b.symm ▸ next⟩
    · exact ⟨a.symm ▸ next,b.symm ▸ here⟩
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨a ▸ both.1,b ▸ both.2⟩
  · exact ⟨b ▸ both.2,a ▸ both.1⟩

private theorem edgeMask_image {f : PhysicalFace (L := L)} (c : NativeFaceCycle f)
    {A : Finset (Bond L)} (hA : A ⊆ readBondSupport (boundaryFace f.val).support) :
    (c.edgeMask A).image c.bond = A := by
  ext e
  constructor
  · intro hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    exact (c.mem_edgeMask A i).mp hi
  · intro he
    have mem := hA he
    rw [← c.boundary] at mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_image_of_mem _ ((c.mem_edgeMask A i).mpr he)

private theorem cycle_incident_entry {f : PhysicalFace (L := L)} (c : NativeFaceCycle f) (i j : Fin 4) :
    incident (graph L) (c.vertex i) (c.bond j) =
      (if j = i then 1 else 0) + (if j = i-1 then 1 else 0) := by
  have back : i = j+1 ↔ j = i-1 := by rw [eq_sub_iff_add_eq,eq_comm]
  rcases c.ends j with ⟨a,b⟩ | ⟨a,b⟩
  · simp only [incident,a,b,c.vertex_injective.eq_iff,back]
    by_cases h : j = i
    · simp [h]
    · simp [h,Ne.symm h]
  · simp only [incident,a,b,c.vertex_injective.eq_iff,back]
    by_cases h : j = i
    · simp [h,add_comm]
    · simp [h,Ne.symm h]

theorem NativeFaceCycle.faceMask_charge {f : PhysicalFace (L := L)} (c : NativeFaceCycle f)
    {A : Finset (Bond L)} (hA : A ⊆ readBondSupport (boundaryFace f.val).support) (i : Fin 4) :
    (incident (graph L)).mulVecLin (edgeBits A) (c.vertex i) =
      (if i ∈ c.edgeMask A then 1 else 0) + (if i-1 ∈ c.edgeMask A then 1 else 0) := by
  conv_lhs => rw [incident_edgeBits_apply_eq_sum,← edgeMask_image c hA,
    Finset.sum_image (c.bond_injective.injOn)]
  simp only [cycle_incident_entry,Finset.sum_add_distrib,Finset.sum_ite_eq']

private theorem faceMask_charge_off_cycle {f : PhysicalFace (L := L)} (c : NativeFaceCycle f)
    {A : Finset (Bond L)} (hA : A ⊆ readBondSupport (boundaryFace f.val).support)
    {v : Vertex L} (outside : v ∉ Set.range c.vertex) :
    (incident (graph L)).mulVecLin (edgeBits A) v = 0 := by
  rw [incident_edgeBits_apply_eq_sum]
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (c.boundary.symm ▸ hA he)
  have no (k : Fin 4) : v ≠ c.vertex k := fun eq => outside ⟨k,eq.symm⟩
  rcases c.ends i with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [incident,a,b,no]

theorem faceRemainderOddVertices_eq_cycleImage (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (old : NativeIncidentLiftable hL a s) (c : NativeFaceCycle (selectedPhysicalFace hL a)) :
    faceRemainderOddVertices hL a s =
      (squareOddVertices (c.edgeMask (occupiedIncidentFaceEdges hL a s))).image c.vertex := by
  let A := occupiedIncidentFaceEdges hL a s
  have sub : A ⊆ readBondSupport (boundaryFace (selectedPhysicalFace hL a).val).support :=
    Finset.inter_subset_right
  have tests (i : Fin 4) :
      c.vertex i ∈ faceRemainderOddVertices hL a s ↔ i ∈ squareOddVertices (c.edgeMask A) := by
    simp only [faceRemainderOddVertices,squareOddVertices,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [incidentFaceRemainder_boundary hL a s old,c.faceMask_charge sub]
    by_cases h : i ∈ c.edgeMask A <;> by_cases k : i-1 ∈ c.edgeMask A <;>
      simp [h,k,show (1 : Bit)+1 = 0 by decide]
  ext v
  constructor
  · intro hv
    have ran : v ∈ Set.range c.vertex := by
      by_contra outside
      have nz := (Finset.mem_filter.mp hv).2
      rw [incidentFaceRemainder_boundary hL a s old,faceMask_charge_off_cycle c sub outside] at nz
      exact nz rfl
    obtain ⟨i,rfl⟩ := ran
    exact Finset.mem_image_of_mem _ ((tests i).mp hv)
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact (tests i).mpr hi

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayNativeFaceCharges

-- P1 SOURCE PaperA.RelayNativeFourTrailMatching block
/-
module

public import PaperA.RelayNativeTrailMatching

/-! The four physical face vertices supply the fixed cyclic indexing of
the three trail pairings. Together with the one-trail and zero-odd cases
this proves the local comparison for the manuscript's filling field. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical symmDiff BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.NativeChecks PaperA.PauliQuotient PaperA.Relay PaperA.Relay.Scan PaperA.LogicalFiber
open PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

private theorem faceRemainderCharge_four_sources (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (c : NativeFaceCycle (selectedPhysicalFace hL a))
    (all : faceRemainderOddVertices hL a s = Finset.univ.image c.vertex) :
    (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s)) =
      twoSource (c.vertex 0) (c.vertex 1) + twoSource (c.vertex 2) (c.vertex 3) := by
  let q := (incident (graph L)).mulVecLin (edgeBits (incidentFaceRemainder hL a s))
  have mem (v : Vertex L) : v ∈ faceRemainderOddVertices hL a s ↔ q v ≠ 0 := by
    simp only [q,faceRemainderOddVertices,Finset.mem_filter,Finset.mem_univ,true_and]
  funext v
  by_cases range : v ∈ Set.range c.vertex
  · obtain ⟨i,rfl⟩ := range
    have nonzero : q (c.vertex i) ≠ 0 := (mem _).mp
      (all.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    change q (c.vertex i) = _
    rw [zmod_two_eq_one_of_ne_zero _ nonzero]
    have eq (j k : Fin 4) : c.vertex j = c.vertex k ↔ j = k := c.vertex_injective.eq_iff
    fin_cases i <;> simp [twoSource,Pi.single,Function.update,eq]
  · have zero : q v = 0 := by
      by_contra nz
      have hv := (mem _).mpr nz
      rw [all] at hv
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
      exact range ⟨i,hi⟩
    change q v = _
    rw [zero]
    have ne (i : Fin 4) : v ≠ c.vertex i := fun e => range ⟨i,e.symm⟩
    simp [twoSource,Pi.single,Function.update,ne]

set_option maxHeartbeats 1500000 in
theorem nativeIncidentClass_face_comparison_four_odd (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s))
    (card : (faceRemainderOddVertices hL a s).card = 4) :
    nativeIncidentClass hL a s + nativeIncidentClass hL a (updateSyndrome hL a s) +
      sectorClass (faceChain hL (selectedPhysicalFace hL a)) = 0 := by
  let c := nativeFaceCycle hL (selectedPhysicalFace hL a)
  let A := c.edgeMask (occupiedIncidentFaceEdges hL a s)
  let H := incidentFaceRemainder hL a s
  have enum := faceRemainderOddVertices_eq_cycleImage hL a s old c
  have count : (squareOddVertices A).card = 4 := by
    rw [enum,Finset.card_image_of_injective _ c.vertex_injective] at card
    exact card
  have allIndex : squareOddVertices A = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [count]
    decide
  have all := enum.trans (congrArg (fun E : Finset (Fin 4) => E.image c.vertex) allIndex)
  have parity := faceRemainderCharge_four_sources hL a s c all
  have trails := four_odd_vertices_two_trails_and_closed_residual (graph L) H
    (c.vertex 0) (c.vertex 1) (c.vertex 2) (c.vertex 3) parity
  have enough (i j k l : Fin 4)
      (witness : twoDisjointTrailsAndClosedResidual (graph L) H
        (c.vertex i) (c.vertex j) (c.vertex k) (c.vertex l))
      (order : ∀ (r : Fin 4 → Fin 4 → Prop), r i j → r k l → SquareTrailPairing r) :
      nativeIncidentClass hL a s + nativeIncidentClass hL a (updateSyndrome hL a s) +
        sectorClass (faceChain hL (selectedPhysicalFace hL a)) = 0 := by
    obtain ⟨P,Q,WP,WQ,subP,subQ,p,q,closed⟩ := witness
    have dec : (fun a b : Bond L => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Bond L)) := Subsingleton.elim _ _
    rw [dec] at subQ closed
    let T := P ∪ Q
    have sub : T ⊆ H := Finset.union_subset subP (subQ.trans Finset.sdiff_subset)
    have residual : H \ T = (H \ P) \ Q := by
      ext e
      simp only [T,Finset.mem_sdiff,Finset.mem_union,not_or]
      tauto
    have even : FK.even (graph L) (edgeBits (H \ T)) := residual.symm ▸ closed
    refine nativeIncidentClass_face_comparison_of_retained_lift hL s a old new T sub even ?_
    apply nativeFace_retained_lift_of_matching hL a s old new c T sub
    intro _ _ y z oldEq newEq diff u v reach
    let r := fun i j : Fin 4 => Reach (graph L) T (c.vertex i) (c.vertex j)
    have eqv : Equivalence r := by
      refine ⟨fun _ => .refl,?_,fun h g => h.trans g⟩
      intro i j h
      exact (componentOf_eq_iff_reach (graph L) T _ _).mp
        ((componentOf_eq_iff_reach (graph L) T _ _).mpr h).symm
    have pairing : SquareTrailPairing r := order r
      (reach_mono _ Finset.subset_union_left (simplePath_ends_reachable p))
      (reach_mono _ Finset.subset_union_right (simplePath_ends_reachable q))
    exact square_four_odd_matching count eqv y z oldEq newEq diff pairing reach
  rcases trails with p | p | p
  · exact enough 0 1 2 3 p (fun _ x y => .inl ⟨x,y⟩)
  · exact enough 0 2 1 3 p (fun _ x y => .inr (.inl ⟨x,y⟩))
  · exact enough 0 3 1 2 p (fun _ x y => .inr (.inr ⟨x,y⟩))

/-- The missing mixed-face comparison follows from the one- and two-trail
cases on a physical torus, with no external lifting hypothesis. -/
theorem nativeOddTrailComparison_proved (hL : 5 ≤ L) : NativeOddTrailComparison hL := by
  intro s a before after card
  rcases card with h | h
  · exact nativeIncidentClass_face_comparison_two_odd hL a s before after h
  · exact nativeIncidentClass_face_comparison_four_odd hL a s before after h

/-- Appendix L local compatibility for the same filling field used in
the verified relay scan. Only the incident components are required to lift. -/
theorem paperFilling_local_compatibility (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (before : NativeIncidentLiftable hL a s)
    (after : NativeIncidentLiftable hL a (updateSyndrome hL a s)) :
    sectionIncrement hL (integerLiftFillingSection hL) s a = 0 := by
  rw [← nativeIntegerFilling_eq_integerLiftFillingSection hL]
  exact nativeIntegerFilling_local_compatibility_of_oddTrails hL
    (nativeOddTrailComparison_proved hL) s a before after

/-- The original increment in the decoder gauge and the filling gauge
equals zero on the good incident supports. -/
theorem paperFilling_gauge_increment_zero (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (before : NativeIncidentLiftable hL a s)
    (after : NativeIncidentLiftable hL a (updateSyndrome hL a s)) :
    sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a +
      integerLiftFillingOffset hL s + integerLiftFillingOffset hL (updateSyndrome hL a s) = 0 := by
  rw [← integerLiftFilling_increment_gauge]
  exact paperFilling_local_compatibility hL s a before after

theorem paperFilling_activity_indicator (hL : 5 ≤ L) (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    (if sectionIncrement hL (integerLiftFillingSection hL) s a ≠ 0 then 1 else 0 : ℕ) ≤
      (if selectedNonliftable a s then 1 else 0) +
        (if selectedNonliftable a (updateSyndrome hL a s) then 1 else 0) := by
  rw [← nativeIntegerFilling_eq_integerLiftFillingSection hL]
  exact nativeIntegerFilling_activity_indicator_of_oddTrails hL (nativeOddTrailComparison_proved hL) s a

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayNativeFourTrailMatching

-- P1 SOURCE PaperA.RelayNativeTrailMatching block
/-
module

public import PaperA.RelayNativeFaceCharges

/-! Move the finite square matching result to the occupied bond graph.
For one retained trail, every face contact is in its path component. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical symmDiff
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.PauliQuotient PaperA.Relay PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

theorem simplePath_reaches_its_vertices {u v : Vertex L} {T : Finset (Bond L)}
    {W : Finset (Vertex L)} (p : SimplePath (graph L) u v T W) {x : Vertex L} (hx : x ∈ W) :
    Reach (graph L) T u x := by
  let : DecidableEq (Vertex L) := Classical.decEq _
  let : DecidableEq (Bond L) := Classical.decEq _
  induction p with
  | nil u =>
    obtain rfl := Finset.mem_singleton.mp hx
    exact .refl
  | @cons u z v e A S ends _ _ tail ih =>
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact .refl
    · have step : Reach (graph L) (insert e A) u z :=
        .single ⟨e,Finset.mem_insert_self _ _,ends⟩
      exact step.trans (reach_mono _ (Finset.subset_insert _ _) (ih hx))

theorem simplePath_ends_reachable {u v : Vertex L} {T : Finset (Bond L)}
    {W : Finset (Vertex L)} (p : SimplePath (graph L) u v T W) : Reach (graph L) T u v := by
  let : DecidableEq (Vertex L) := Classical.decEq _
  apply simplePath_reaches_its_vertices p
  induction p with
  | nil u => exact Finset.mem_singleton_self _
  | cons _ _ _ _ ih => exact Finset.mem_insert_of_mem ih

private theorem simplePath_contact_of_nontrivial_reach {u v x y : Vertex L}
    {T : Finset (Bond L)} {W : Finset (Vertex L)} (p : SimplePath (graph L) u v T W)
    (reach : Reach (graph L) T x y) (hne : x ≠ y) : x ∈ W ∧ y ∈ W := by
  have finish {a b : Vertex L} (q : Reach (graph L) T a b) (neq : a ≠ b) : b ∈ W := by
    cases q with
    | refl => exact (neq rfl).elim
    | @tail z b _ step =>
      obtain ⟨e,he,ends⟩ := step
      have hh := p.edgeEnds_mem he
      rcases ends with ⟨_,h⟩ | ⟨h,_⟩
      · exact h ▸ hh.2
      · exact h ▸ hh.1
  have reverse : Reach (graph L) T y x :=
    (componentOf_eq_iff_reach (graph L) T y x).mp
      ((componentOf_eq_iff_reach (graph L) T x y).mpr reach).symm
  exact ⟨finish reverse hne.symm,finish reach hne⟩

set_option maxHeartbeats 1500000 in
/-- The sheet comparison can be done solely on the four cyclic indices.
Any retained contacts that are connected give the relative-height equation. -/
theorem nativeFace_retained_lift_of_matching (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s))
    (c : NativeFaceCycle (selectedPhysicalFace hL a)) (T : Finset (Bond L))
    (sub : T ⊆ incidentFaceRemainder hL a s)
    (matching :
      let A := c.edgeMask (occupiedIncidentFaceEdges hL a s)
      let r := fun i j => Reach (graph L) T (c.vertex i) (c.vertex j)
      ∀ y z : Fin 4 → ℤ, (∀ i ∈ A, y i = y (i+1)) → (∀ i ∉ A, z i = z (i+1)) →
        (∀ i j, r i j → y i-z i = y j-z j) → ∀ i j, r i j → y i = y j) :
    ∃ sheets, ConsistentBondLift (T ∪ selectedFaceBoundaryBonds hL a) sheets := by
  let before := incidentSelectedBonds hL a s
  let after := incidentSelectedBonds hL a (updateSyndrome hL a s)
  let D := selectedFaceBoundaryBonds hL a
  let A := c.edgeMask (occupiedIncidentFaceEdges hL a s)
  have update : after = before ∆ D := incidentSelectedBonds_update hL a s
  obtain ⟨_,b,oldLift⟩ := incidentSelectedBonds_even_liftable hL a s old
  obtain ⟨_,n,newLift⟩ := incidentSelectedBonds_even_liftable hL a (updateSyndrome hL a s) new
  have liftBT : ConsistentBondLift T b := fun e he => oldLift e (Finset.mem_sdiff.mp (sub he)).1
  have liftNT : ConsistentBondLift T n := by
    intro e he
    have mem := Finset.mem_sdiff.mp (sub he)
    apply newLift e
    change e ∈ after
    rw [update]
    exact Finset.mem_symmDiff.mpr (.inl mem)
  have faceEdge (i : Fin 4) : c.bond i ∈ D := c.bond_mem_boundary i
  have edgeDiff {B : Finset (Bond L)} {u : Vertex L → Axis → ℤ}
      (lift : ConsistentBondLift B u) (i : Fin 4) (hi : c.bond i ∈ B) (k : Axis) :
      u (c.vertex i) k - c.sheets (c.vertex i) k =
        u (c.vertex (i+1)) k - c.sheets (c.vertex (i+1)) k := by
    let E := ({c.bond i} : Finset (Bond L))
    have reach : Reach (graph L) E (c.vertex i) (c.vertex (i+1)) :=
      .single ⟨c.bond i,Finset.mem_singleton_self _,c.ends i⟩
    exact sheet_difference_constant_along_reach hL
      (fun e he => lift e (Finset.mem_singleton.mp he ▸ hi))
      (fun e he => c.consistent e (Finset.mem_singleton.mp he ▸ faceEdge i)) reach k
  apply consistentBondLift_union_of_matching_contacts hL liftBT c.consistent (Set.range c.vertex)
    (c.anchor_ends_in_range hL)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ reach k
  let y (q : Fin 4) := b (c.vertex q) k - c.sheets (c.vertex q) k
  let z (q : Fin 4) := n (c.vertex q) k - c.sheets (c.vertex q) k
  have hb (q : Fin 4) (hq : q ∈ A) : y q = y (q+1) :=
    edgeDiff oldLift q (Finset.mem_inter.mp ((c.mem_edgeMask _ _).mp hq)).1 k
  have hn (q : Fin 4) (hq : q ∉ A) : z q = z (q+1) := by
    apply edgeDiff newLift q _ k
    change c.bond q ∈ after
    rw [update]
    apply Finset.mem_symmDiff.mpr
    exact .inr ⟨faceEdge q,fun h => hq ((c.mem_edgeMask _ _).mpr (Finset.mem_inter.mpr ⟨h,faceEdge q⟩))⟩
  have relative (q r : Fin 4) (pr : Reach (graph L) T (c.vertex q) (c.vertex r)) :
      y q - z q = y r - z r := by
    have eq := sheet_difference_constant_along_reach hL liftBT liftNT pr k
    dsimp only [y,z]
    omega
  exact matching y z hb hn relative i j reach

set_option maxHeartbeats 1500000 in
theorem nativeIncidentClass_face_comparison_two_odd (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s))
    (card : (faceRemainderOddVertices hL a s).card = 2) :
    nativeIncidentClass hL a s + nativeIncidentClass hL a (updateSyndrome hL a s) +
      sectorClass (faceChain hL (selectedPhysicalFace hL a)) = 0 := by
  let c := nativeFaceCycle hL (selectedPhysicalFace hL a)
  let A := c.edgeMask (occupiedIncidentFaceEdges hL a s)
  have eq := faceRemainderOddVertices_eq_cycleImage hL a s old c
  obtain ⟨u,v,T,W,distinct,odd,sub,path,closed⟩ := incidentFaceRemainder_split_if_two_odd hL a s card
  have hu : u ∈ (squareOddVertices A).image c.vertex := by rw [← eq,odd]; simp
  have hv : v ∈ (squareOddVertices A).image c.vertex := by rw [← eq,odd]; simp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  have distinct' : i ≠ j := fun h => distinct (congrArg c.vertex h)
  have index : squareOddVertices A = {i,j} := by
    apply Finset.image_injective c.vertex_injective
    rw [← eq,odd,Finset.image_insert,Finset.image_singleton]
  have dec : Classical.decEq (Bond L) = (inferInstance : DecidableEq (Bond L)) := Subsingleton.elim _ _
  rw [dec] at closed
  refine nativeIncidentClass_face_comparison_of_retained_lift hL s a old new T sub closed ?_
  apply nativeFace_retained_lift_of_matching hL a s old new c T sub
  intro _ _ y z oldEq newEq diff k l connected
  by_cases same : k = l
  · rw [same]
  · have ne : c.vertex k ≠ c.vertex l := fun e => same (c.vertex_injective e)
    obtain ⟨hk,hl⟩ := simplePath_contact_of_nontrivial_reach path connected ne
    have cK := diff i k (simplePath_reaches_its_vertices path hk)
    have cL := diff i l (simplePath_reaches_its_vertices path hl)
    exact (square_two_odd_matching distinct' index y z oldEq newEq k cK.symm).trans
      (square_two_odd_matching distinct' index y z oldEq newEq l cL.symm).symm

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayNativeTrailMatching

-- P1 SOURCE PaperA.RelayOddRemainderCancellation block
/-
module

public import PaperA.RelayEvenMaskFaceFlip
public import PaperA.NativeProtectionIntegerMixedFace
public import PaperA.NativeProtectionPaperSectionAgreement

/-! Cancel the common closed remainder of the incident configurations.
Only the retained trails and the four edges of the face need one chart. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.Components PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.NativePauli PaperA.PauliQuotient
open PaperA.Relay PaperA.Relay.Scan PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

theorem nativeIncidentClass_eq_bondFillingClass (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (valid : NativeIncidentLiftable hL a s) :
    nativeIncidentClass hL a s = liftableBondFillingClass hL (incidentSelectedBonds hL a s) := by
  let f := selectedPhysicalFace hL a
  let q := selectedRawSyndrome a.kind s
  let u := faceIncidentRawChain q f.val
  have fill : FillableSector u :=
    faceIncidentRawChain_fillable hL q (selectedRawSyndrome_fillable _ _) f.val valid
  have enc : edgeEncoding (edgeBits (incidentSelectedBonds hL a s)) = u := by
    change edgeEncoding (edgeBits (readBondSupport u.support)) = u
    rw [readBondSupport_eq_encoding _ (fillable_sector_geometry fill).1,support_edgeChain]
  have parts : liftableRawComponents u = faceIncidentRawComponents q f.val := by
    unfold liftableRawComponents
    rw [show allParts meet u.support = faceIncidentRawComponents q f.val from faceIncidentRawChain_parts q f.val]
    exact Finset.filter_eq_self.mpr fun C hC => valid C hC
  unfold liftableBondFillingClass nativeIncidentClass
  rw [enc,parts]

theorem incidentSelectedBonds_even_liftable (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (valid : NativeIncidentLiftable hL a s) :
    even (graph L) (edgeBits (incidentSelectedBonds hL a s)) ∧
      ∃ sheets, ConsistentBondLift (incidentSelectedBonds hL a s) sheets := by
  let f := selectedPhysicalFace hL a
  let q := selectedRawSyndrome a.kind s
  let u := faceIncidentRawChain q f.val
  have fill : FillableSector u :=
    faceIncidentRawChain_fillable hL q (selectedRawSyndrome_fillable _ _) f.val valid
  have parts (C : Finset (Edge (Fin L))) (hC : C ∈ allParts meet u.support) :
      RawComponentLiftable C := by
    rw [show allParts meet u.support = faceIncidentRawComponents q f.val from faceIncidentRawChain_parts q f.val] at hC
    exact valid C hC
  exact ⟨readBondSupport_even u fill,consistentBondLift_of_all_raw_parts hL u fill parts⟩

set_option maxHeartbeats 1500000 in
/-- Keep any subgraph of the common off-face support whose complement is even.
Its complement has the same projected class in both endpoint lifts. -/
theorem nativeIncidentClass_face_comparison_of_retained_lift (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s))
    (T : Finset (Bond L)) (sub : T ⊆ incidentFaceRemainder hL a s)
    (closed : even (graph L) (edgeBits (incidentFaceRemainder hL a s \ T)))
    (compatible : ∃ sheets, ConsistentBondLift (T ∪ selectedFaceBoundaryBonds hL a) sheets) :
    nativeIncidentClass hL a s + nativeIncidentClass hL a (updateSyndrome hL a s) +
      sectorClass (faceChain hL (selectedPhysicalFace hL a)) = 0 := by
  let A := incidentSelectedBonds hL a s
  let B := incidentSelectedBonds hL a (updateSyndrome hL a s)
  let D := selectedFaceBoundaryBonds hL a
  let H := incidentFaceRemainder hL a s
  let R := H \ T
  have hHd : H = A \ D := rfl
  have hB : B = A ∆ D := incidentSelectedBonds_update hL a s
  have subA : R ⊆ A := by
    intro e he
    exact (Finset.mem_sdiff.mp ((Finset.mem_sdiff.mp he).1)).1
  have hRoff : Disjoint R D := Finset.disjoint_left.mpr (fun _ he hd =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).2 hd)
  have subB : R ⊆ B := by
    intro e he
    rw [hB]
    exact Finset.mem_symmDiff.mpr (.inl ⟨subA he,fun hd => Finset.disjoint_left.mp hRoff he hd⟩)
  have cutFlip : B \ R = (A \ R) ∆ D := by
    rw [hB]
    ext e
    have off : e ∈ R → e ∉ D := fun he hd => Finset.disjoint_left.mp hRoff he hd
    simp only [Finset.mem_sdiff,Finset.mem_symmDiff]
    tauto
  have union : (A \ R) ∪ D = T ∪ D := by
    ext e
    have sub' : e ∈ T → e ∈ A ∧ e ∉ D := fun he => Finset.mem_sdiff.mp (sub he)
    simp only [R,hHd,Finset.mem_union,Finset.mem_sdiff]
    tauto
  obtain ⟨oldEven,oldSheets,oldLift⟩ := incidentSelectedBonds_even_liftable hL a s old
  obtain ⟨newEven,newSheets,newLift⟩ :=
    incidentSelectedBonds_even_liftable hL a (updateSyndrome hL a s) new
  obtain ⟨sheet,lift⟩ := compatible
  have liftReduced : ConsistentBondLift ((A \ R) ∪ D) sheet := union.symm ▸ lift
  have vanish := liftableBondFillingClass_face_flip hL (selectedPhysicalFace hL a) (A \ R)
    (even_sdiff_of_even_masks subA oldEven closed) liftReduced
  change liftableBondFillingClass hL (A \ R) + liftableBondFillingClass hL ((A \ R) ∆ D) +
    sectorClass (faceChain hL (selectedPhysicalFace hL a)) = 0 at vanish
  rw [nativeIncidentClass_eq_bondFillingClass hL a s old,
    nativeIncidentClass_eq_bondFillingClass hL a _ new]
  change liftableBondFillingClass hL A + liftableBondFillingClass hL B +
    sectorClass (faceChain hL (selectedPhysicalFace hL a)) = 0
  rw [liftableBondFillingClass_remove_even hL subA oldEven closed oldLift,
    liftableBondFillingClass_remove_even hL subB newEven closed newLift,cutFlip]
  calc
    _ = (liftableBondFillingClass hL R + liftableBondFillingClass hL R) +
        (liftableBondFillingClass hL (A \ R) + liftableBondFillingClass hL ((A \ R) ∆ D) +
          sectorClass (faceChain hL (selectedPhysicalFace hL a))) := by ac_rfl
    _ = 0 := by rw [ZModModule.add_self,vanish,zero_add]

theorem paperFilling_increment_zero_of_retained_lift (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s))
    (T : Finset (Bond L)) (sub : T ⊆ incidentFaceRemainder hL a s)
    (closed : even (graph L) (edgeBits (incidentFaceRemainder hL a s \ T)))
    (compatible : ∃ sheets, ConsistentBondLift (T ∪ selectedFaceBoundaryBonds hL a) sheets) :
    sectionIncrement hL (integerLiftFillingSection hL) s a = 0 := by
  rw [← nativeIntegerFilling_eq_integerLiftFillingSection hL]
  exact nativeIntegerFilling_increment_zero_of_incident_class_sum hL s a old new
    (nativeIncidentClass_face_comparison_of_retained_lift hL s a old new T sub closed compatible)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayOddRemainderCancellation

-- P1 SOURCE PaperA.RelayPaperFieldLocalPhase block
/-
module

public import PaperA.RelayBoxedEndpointGauge
public import PaperA.RelayFillingFieldLocalCancellation

/-! The decoder-to-filling gauge identity and the precise incident
comparison for each original single-face move. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.Relay.Tube PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

def integerLiftFillingOffset (hL : 5 ≤ L) (s : Syndrome (L := L)) : logicalKernel hL :=
  ⟨(integerLiftFillingSection hL s).val -
    (correctionRepresentative hL (canonicalR1BFullData hL) s).val,
    (syndrome_eq_iff_sub_mem hL _ _).mp
      ((integerLiftFillingSection hL s).property.trans
        (correctionRepresentative hL (canonicalR1BFullData hL) s).property.symm)⟩

theorem shiftSection_integerLiftFillingOffset (hL : 5 ≤ L) :
    shiftSection hL (correctionRepresentative hL (canonicalR1BFullData hL))
      (integerLiftFillingOffset hL) = integerLiftFillingSection hL := by
  funext s
  apply Subtype.ext
  change _ + ((integerLiftFillingSection hL s).val - _) = (integerLiftFillingSection hL s).val
  abel

theorem integerLiftFilling_increment_gauge (hL : 5 ≤ L) (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    sectionIncrement hL (integerLiftFillingSection hL) s a =
      sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a +
        integerLiftFillingOffset hL s + integerLiftFillingOffset hL (updateSyndrome hL a s) := by
  rw [← shiftSection_integerLiftFillingOffset hL,sectionIncrement_shift]

theorem integerLiftFillingSection_on_active (hL : 5 ≤ L) (kind : PauliKind) (A B : PhysicalSector L) :
    (integerLiftFillingSection hL (syndromeWithActiveMask kind A B)).val =
      placeSector kind
        (integerLiftFillingSector hL (match kind with
          | .z => physicalFaceOrder
          | .x => dualOrderWith physicalFaceOrder hL) A)
        (integerLiftFillingSector hL (match kind with
          | .z => dualOrderWith physicalFaceOrder hL
          | .x => physicalFaceOrder) B) := by
  cases kind <;> simp only [integerLiftFillingSection,syndromeWithActiveMask,Equiv.symm_apply_apply,placeSector]

theorem face_flip_update_active (hL : 5 ≤ L) (kind : PauliKind) (f : {p : Face (Fin L) // legalFace p})
    (S : Finset (Bond L)) (pS : physical (edgeBits S))
    (pT : physical (edgeBits (scanDifference S (faceWordMask [some f])))) (other : PhysicalSector L) :
    updateSyndrome hL (labelInSector hL kind f) (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ other) =
      syndromeWithActiveMask kind ⟨edgeBits (scanDifference S (faceWordMask [some f])),pT⟩ other := by
  apply Subtype.ext
  have mask : edgeEncoding (edgeBits (faceWordMask [some f])) = boundaryFace f.val := by
    rw [faceWordMask_encoding]
    simp [faceWordChain,boundary₂,atom]
  change (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ other).val + _ = _
  rw [labelInSector_delta]
  cases kind <;> simp only [syndromeWithActiveMask,physicalSectorsEquiv,Equiv.coe_fn_mk,
    Prod.mk_add_mk,edgeBits_scanDifference,map_add,mask,add_zero]

theorem face_flip_mask_inside_corners (f : {p : Face (Fin L) // legalFace p}) :
    ∀ e ∈ faceWordMask [some f], Inside (graph L) {v | corner f.val.shape v} e := by
  apply faceWordMask_inside
  intro g hg v hv
  obtain rfl : g = f := Option.some.inj (List.mem_singleton.mp hg)
  exact hv

theorem labelInSector_surjective (hL : 5 ≤ L) (a : SingleFaceLabel L) :
    ∃ f : {p : Face (Fin L) // legalFace p}, labelInSector hL a.kind f = a := by
  obtain ⟨k,p,hp⟩ := a
  cases k
  · exact ⟨(dualToPhysicalFace hL).symm ⟨p,hp⟩,by
      simp only [labelInSector,Equiv.apply_symm_apply]⟩
  · exact ⟨⟨p,hp⟩,rfl⟩

/-- After cancellation, the exact native increment contains only the two
incident fillings and the flipped face, placed in the selected CSS sector. -/
theorem integerLiftFilling_increment_eq_incident (hL : 5 ≤ L) (kind : PauliKind)
    (f : {p : Face (Fin L) // legalFace p}) (S : Finset (Bond L)) (pS : physical (edgeBits S))
    (other : PhysicalSector L)
    (before : ∀ C, Whole (graph L) S C → partMeetsRegion {v | corner f.val.shape v} C →
      integerLiftableComponent C)
    (after : ∀ C, Whole (graph L) (scanDifference S (faceWordMask [some f])) C →
      partMeetsRegion {v | corner f.val.shape v} C → integerLiftableComponent C) :
    let T := scanDifference S (faceWordMask [some f])
    let pT := xor_preserves_physical hL S _ pS (faceWordMask_physical [some f])
    let U : Set (Vertex L) := {v | corner f.val.shape v}
    (sectionIncrement hL (integerLiftFillingSection hL)
      (syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ other) (labelInSector hL kind f)).val =
      placeSector kind (sectorClass (faceChain hL f) +
        (incidentFillingSum hL S ((physical_iff hL _).mp pS).1 U +
         incidentFillingSum hL T ((physical_iff hL _).mp pT).1 U)) 0 := by
  intro T pT U
  let s := syndromeWithActiveMask kind ⟨edgeBits S,pS⟩ other
  change (integerLiftFillingSection hL s).val + labelClass hL (labelInSector hL kind f) -
    (integerLiftFillingSection hL (updateSyndrome hL (labelInSector hL kind f) s)).val = _
  have sub_eq_add (x y : PauliClass L) : x - y = x + y := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_assoc,ZModModule.add_self,add_zero]
  dsimp only [s]
  rw [face_flip_update_active hL kind f S pS pT other,sub_eq_add,
    integerLiftFillingSection_on_active,integerLiftFillingSection_on_active,labelInSector_class,
    placeSector_add,placeSector_add,add_zero,ZModModule.add_self]
  rw [show ∀ x y z : SectorClass L, x + y + z = y + (x + z) by intros; ac_rfl,
    integerLiftFillingSector_add_eq_incident hL _ S (faceWordMask [some f]) pS pT
      (face_flip_mask_inside_corners f) before after]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayPaperFieldLocalPhase

-- P1 SOURCE PaperA.RelayPaperFillingCompatibility block
/-
module

public import PaperA.RelayNativeFourTrailMatching

/-! State Appendix L on physical occupied components, including
components that meet the flipped face only at a vertex. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Components PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.NativePauli PaperA.PauliQuotient PaperA.Relay PaperA.Relay.Scan PaperA.Relay.Exchange
open PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

theorem selectedRawSyndrome_bondSupport (kind : PauliKind) (s : Syndrome (L := L)) :
    nativeSectorSupport kind s = readBondSupport (selectedRawSyndrome kind s).support := by
  obtain ⟨hz,hx⟩ := nativeSectorSupport_readBondSupport s
  cases kind
  · exact hx
  · exact hz

private theorem meetsFace_iff_bond_region (f : Face (Fin L)) (C : Finset (Edge (Fin L)))
    (legal : ∀ e ∈ C, legalEdge e) :
    meetsFace f C ↔ partMeetsRegion {v | corner f.shape v} (readBondSupport C) := by
  constructor
  · rintro ⟨e,he,v,hv,heCorner⟩
    let b : Bond L := ⟨e,legal e he⟩
    refine ⟨b,(mem_readBondSupport _ _).mpr he,?_⟩
    have hit := (bond_corner_iff b v).mp heCorner
    rcases hit with ht | ht
    · left
      exact (Set.mem_singleton_iff.mp ht).symm ▸ hv
    · right
      exact (Set.mem_singleton_iff.mp ht).symm ▸ hv
  · rintro ⟨e,he,h⟩
    refine ⟨e.val,(mem_readBondSupport _ _).mp he,?_⟩
    rcases h with hit | hit
    · exact ⟨(graph L).src e,hit,(bond_corner_iff _ _).mpr (.inl rfl)⟩
    · exact ⟨(graph L).dst e,hit,(bond_corner_iff _ _).mpr (.inr rfl)⟩

/-- The incident hypothesis enumerates all occupied whole components
with at least one endpoint at a corner of the native flipped face. -/
theorem nativeIncidentLiftable_iff_occupied_contacts (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    NativeIncidentLiftable hL a s ↔
      ∀ C, Whole (graph L) (nativeSectorSupport a.kind s) C →
        partMeetsRegion {v | corner (selectedPhysicalFace hL a).val.shape v} C →
        integerLiftableComponent C := by
  let u := selectedRawSyndrome a.kind s
  let f := (selectedPhysicalFace hL a).val
  have fill : FillableSector u := selectedRawSyndrome_fillable _ _
  rw [selectedRawSyndrome_bondSupport]
  change (∀ C ∈ faceIncidentRawComponents u f, RawComponentLiftable C) ↔ _
  have enum := readBondSupport_component_image u.support (fillable_sector_geometry fill).1
  constructor
  · intro before C whole hit
    have hC := (mem_allParts_iff_whole _).mpr whole
    rw [← enum] at hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    have incident := (meetsFace_iff_bond_region f D (rawComponent_legal fill hD)).mpr hit
    exact before D (Finset.mem_filter.mpr ⟨hD,incident⟩)
  · intro valid C hC
    obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hC
    have hC' : readBondSupport C ∈ allParts (Adjacent (graph L)) (readBondSupport u.support) := by
      rw [← enum]
      exact Finset.mem_image_of_mem _ mem
    exact valid _ ((mem_allParts_iff_whole _).mp hC')
      ((meetsFace_iff_bond_region f C (rawComponent_legal fill mem)).mp hit)

def selectedSectorHasNonliftableComponent (a : SingleFaceLabel L) (s : Syndrome (L := L)) : Prop :=
  ∃ C, Whole (graph L) (nativeSectorSupport a.kind s) C ∧ ¬integerLiftableComponent C

theorem selectedNonliftable_iff_occupied_component (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    selectedNonliftable a s ↔ selectedSectorHasNonliftableComponent a s := by
  let A := nativeSectorSupport a.kind s
  constructor
  · intro bad
    obtain ⟨r,h⟩ := exists_nonliftable_component hL A bad
    exact ⟨componentBondSet A r,componentBondSet_whole A r (nonliftable_component_nonempty h),h⟩
  · rintro ⟨C,whole,bad⟩
    exact NonliftableSupport.mono whole.subset bad

/-- The zero increment conclusion of le:lem:compatibility, expressed
using the actual occupied components of the selected CSS sector. -/
theorem paperFilling_local_compatibility_on_bonds (hL : 5 ≤ L) (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (before : ∀ C, Whole (graph L) (nativeSectorSupport a.kind s) C →
      partMeetsRegion {v | corner (selectedPhysicalFace hL a).val.shape v} C → integerLiftableComponent C)
    (after : ∀ C, Whole (graph L) (nativeSectorSupport a.kind (updateSyndrome hL a s)) C →
      partMeetsRegion {v | corner (selectedPhysicalFace hL a).val.shape v} C → integerLiftableComponent C) :
    sectionIncrement hL (integerLiftFillingSection hL) s a = 0 :=
  paperFilling_local_compatibility hL s a
    ((nativeIncidentLiftable_iff_occupied_contacts hL a s).mpr before)
    ((nativeIncidentLiftable_iff_occupied_contacts hL a (updateSyndrome hL a s)).mpr after)

/-- The activity indicator for the original physical label, with the
paper's event of a nonliftable occupied component at either endpoint. -/
theorem paperFilling_activity_indicator_on_bonds (hL : 5 ≤ L) (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    (if sectionIncrement hL (integerLiftFillingSection hL) s a ≠ 0 then 1 else 0 : ℕ) ≤
      (if selectedSectorHasNonliftableComponent a s then 1 else 0) +
        (if selectedSectorHasNonliftableComponent a (updateSyndrome hL a s) then 1 else 0) := by
  simpa only [selectedNonliftable_iff_occupied_component hL] using paperFilling_activity_indicator hL s a

/-- The native decoded-protection estimate can use the actual filling
field without a separate local geometrical input. -/
theorem paperFilling_nativeFillingCompatibility (hL : 5 ≤ L) :
    NativeFillingCompatibility hL (integerLiftFillingSection hL) := by
  rw [← nativeIntegerFilling_eq_integerLiftFillingSection hL]
  exact nativeIntegerFilling_compatibility_of_oddTrails hL (nativeOddTrailComparison_proved hL)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayPaperFillingCompatibility

-- P1 SOURCE PaperA.RelaySheetContactGluing block
/-
module

public import PaperA.RelayIntegerClosedWalk
public import PaperA.IsingSourcePaths

/-! Glue two integer lifts by translating each occupied component.
A translation is forced only for components meeting the specified vertex set. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding

variable {L : ℕ} [NeZero L]

theorem sheet_difference_constant_along_reach (hL : 5 ≤ L) {A : Finset (Bond L)}
    {s t : Vertex L → Axis → ℤ}
    (hs : ConsistentBondLift A s) (ht : ConsistentBondLift A t)
    {u v : Vertex L} (p : Reach (graph L) A u v) (i : Axis) :
    s u i - t u i = s v i - t v i := by
  obtain ⟨_,_,walk⟩ := SheetBondWalk.of_reach p
  have eq := congrFun ((walk.from_consistent_lift hL hs).symm.trans (walk.from_consistent_lift hL ht)) i
  omega

theorem reach_bond_positive_ends (hL : 5 ≤ L) {A : Finset (Bond L)} {e : Bond L} (he : e ∈ A) :
    Reach (graph L) A (bondAnchor e).2 (forwardVertex (bondAnchor e).1 (bondAnchor e).2) := by
  have ends := anchoredBond_ends hL (bondAnchor e).1 (bondAnchor e).2
  rw [show bondOfAnchor hL (bondAnchor e).1 (bondAnchor e).2 = e from bondOfAnchor_bondAnchor hL e] at ends
  exact .single ⟨e,he,ends⟩

/-- An occupied component can be translated to the prescribed face
coordinates whenever its relative sheet height is constant at all contacts. -/
theorem consistentBondLift_union_of_matching_contacts (hL : 5 ≤ L) {A D : Finset (Bond L)}
    {s t : Vertex L → Axis → ℤ} (hs : ConsistentBondLift A s) (ht : ConsistentBondLift D t)
    (U : Set (Vertex L))
    (endpoints : ∀ e ∈ D, (bondAnchor e).2 ∈ U ∧
      forwardVertex (bondAnchor e).1 (bondAnchor e).2 ∈ U)
    (agree : ∀ u ∈ U, ∀ v ∈ U, Reach (graph L) A u v → ∀ i, s u i-t u i = s v i-t v i) :
    ∃ p, ConsistentBondLift (A ∪ D) p := by
  let sees (v : Vertex L) := ∃ u ∈ U, Reach (graph L) A v u
  let offset (v : Vertex L) (i : Axis) := if h : sees v then t h.choose i - s h.choose i else 0
  let p (v : Vertex L) (i : Axis) := s v i+offset v i
  have reverse {u v : Vertex L} (reach : Reach (graph L) A u v) : Reach (graph L) A v u :=
    (componentOf_eq_iff_reach (graph L) A _ _).mp
      ((componentOf_eq_iff_reach (graph L) A _ _).mpr reach).symm
  have subtract {u v : Vertex L} (reach : Reach (graph L) A u v) (i : Axis) : offset u i = offset v i := by
    have coincide : sees u ↔ sees v := by
      exact ⟨fun h => ⟨h.choose,h.choose_spec.1,(reverse reach).trans h.choose_spec.2⟩,
        fun h => ⟨h.choose,h.choose_spec.1,reach.trans h.choose_spec.2⟩⟩
    by_cases h : sees u
    · have h' := coincide.mp h
      dsimp only [offset]
      rw [dite_eq_left h,dite_eq_left h']
      have connect := (reverse h.choose_spec.2).trans (reach.trans h'.choose_spec.2)
      have eq := agree h.choose h.choose_spec.1 h'.choose h'.choose_spec.1 connect i
      omega
    · dsimp only [offset]
      rw [dite_eq_right h,dite_eq_right ((not_congr coincide).mp h)]
  have patch {v : Vertex L} (hv : v ∈ U) (i : Axis) : p v i = t v i := by
    have h : sees v := ⟨v,hv,.refl⟩
    have same := agree v hv h.choose h.choose_spec.1 h.choose_spec.2 i
    dsimp only [p,offset]
    rw [dite_eq_left h]
    omega
  refine ⟨p,?_⟩
  intro e he i
  rcases Finset.mem_union.mp he with hA | hD
  · have eq := subtract (reach_bond_positive_ends hL hA) i
    have old := hs e hA i
    unfold liftCoordinate at old ⊢
    simp only [p,mul_add]
    rw [eq]
    linarith
  · obtain ⟨u,v⟩ := endpoints e hD
    simp only [liftCoordinate,patch u i,patch v i]
    exact ht e hD i

end
end PaperA.Relay
-/
-- P1 END PaperA.RelaySheetContactGluing

-- P1 SOURCE PaperA.RelaySquareTrailPotentials block
/-
module

public import PaperA.RelayFaceParity

/-! Integer sheet matching on the four corners of a face. The two
configurations provide potentials on complementary face arcs; the
retained paths identify their differences. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical

private def squareLink (A : Finset (Fin 4)) (u v : Fin 4) : Prop :=
  ∃ e : Fin 4, e ∈ A ∧ ((u = e ∧ v = e+1) ∨ (v = e ∧ u = e+1))

private noncomputable instance (A : Finset (Fin 4)) (u v : Fin 4) : Decidable (squareLink A u v) :=
  inferInstanceAs (Decidable (∃ e : Fin 4, e ∈ A ∧ ((u = e ∧ v = e+1) ∨ (v = e ∧ u = e+1))))

private def squareArc (A : Finset (Fin 4)) (u v : Fin 4) : Prop :=
  u = v ∨ squareLink A u v ∨
    (∃ p : Fin 4, squareLink A u p ∧ squareLink A p v) ∨
    ∃ p q : Fin 4, squareLink A u p ∧ squareLink A p q ∧ squareLink A q v

private noncomputable instance (A : Finset (Fin 4)) (u v : Fin 4) : Decidable (squareArc A u v) :=
  inferInstanceAs (Decidable (u = v ∨ squareLink A u v ∨
    (∃ p : Fin 4, squareLink A u p ∧ squareLink A p v) ∨
    ∃ p q : Fin 4, squareLink A u p ∧ squareLink A p q ∧ squareLink A q v))

private theorem squareLink_preserves {A : Finset (Fin 4)} {y : Fin 4 → ℤ}
    (h : ∀ i ∈ A, y i = y (i+1)) {u v : Fin 4} (p : squareLink A u v) : y u = y v := by
  obtain ⟨e,he,ends⟩ := p
  rcases ends with ⟨hu,hv⟩ | ⟨hv,hu⟩
  · rw [hu,hv]
    exact h e he
  · rw [hu,hv]
    exact (h e he).symm

private theorem squareArc_preserves {A : Finset (Fin 4)} {y : Fin 4 → ℤ}
    (h : ∀ i ∈ A, y i = y (i+1)) {u v : Fin 4} (p : squareArc A u v) : y u = y v := by
  rcases p with eq | p | ⟨_,p,q⟩ | ⟨_,_,p,q,r⟩
  · exact congrArg y eq
  · exact squareLink_preserves h p
  · exact (squareLink_preserves h p).trans (squareLink_preserves h q)
  · exact (squareLink_preserves h p).trans ((squareLink_preserves h q).trans (squareLink_preserves h r))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem square_two_odd_arcs (A : Finset (Fin 4)) (u v : Fin 4) :
    u ≠ v → squareOddVertices A = {u,v} →
    squareArc A u v ∧ squareArc (Finset.univ \ A) u v ∧
    ∀ i : Fin 4, squareArc A u i ∨ squareArc (Finset.univ \ A) u i := by
  revert A u v
  decide

/-- At every face contact of a retained path in the two-odd case the
old lift differs from the face lift by the same translation. -/
theorem square_two_odd_matching {A : Finset (Fin 4)} {u v : Fin 4}
    (distinct : u ≠ v) (odd : squareOddVertices A = {u,v}) (y z : Fin 4 → ℤ)
    (old : ∀ i ∈ A, y i = y (i+1)) (new : ∀ i ∉ A, z i = z (i+1))
    (i : Fin 4) (connected : y i - z i = y u - z u) : y i = y u := by
  have n : ∀ j ∈ Finset.univ \ A, z j = z (j+1) :=
    fun j hj => new j (Finset.mem_sdiff.mp hj).2
  rcases (square_two_odd_arcs A u v distinct odd).2.2 i with ho | hn
  · exact (squareArc_preserves old ho).symm
  · have eq := squareArc_preserves n hn
    omega

/-- The three possible pairings of four distinct terminals on a face. -/
def SquareTrailPairing (r : Fin 4 → Fin 4 → Prop) : Prop :=
  (r 0 1 ∧ r 2 3) ∨ (r 0 2 ∧ r 1 3) ∨ (r 0 3 ∧ r 1 2)

private theorem square_corner_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

private theorem paired_values_cover {r : Fin 4 → Fin 4 → Prop} (equiv : Equivalence r)
    {y : Fin 4 → ℤ} {b c d : Fin 4}
    (cover : ∀ i, i = 0 ∨ i = b ∨ i = c ∨ i = d)
    (first : r 0 b) (second : r c d) (yb : y 0 = y b) (yd : y c = y d) :
    ∀ i, (r i 0 ∧ y i = y 0) ∨ (r i c ∧ y i = y c) := by
  intro i
  rcases cover i with rfl | rfl | rfl | rfl
  · exact .inl ⟨equiv.refl _,rfl⟩
  · exact .inl ⟨equiv.symm first,yb.symm⟩
  · exact .inr ⟨equiv.refl _,rfl⟩
  · exact .inr ⟨equiv.symm second,yd.symm⟩

private theorem square_pairs_representatives {r : Fin 4 → Fin 4 → Prop} (equiv : Equivalence r)
    (y z : Fin 4 → ℤ) (diff : ∀ i j, r i j → y i-z i = y j-z j)
    (h01 : y 0 = y 1) (h23 : y 2 = y 3) (h12 : z 1 = z 2) (h30 : z 3 = z 0)
    (pairing : SquareTrailPairing r) :
    ∃ c, ∀ i, (r i 0 ∧ y i = y 0) ∨ (r i c ∧ y i = y c) := by
  rcases pairing with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨2,paired_values_cover equiv square_corner_cases h₁ h₂ h01 h23⟩
  · have d₁ := diff 0 2 h₁
    have d₂ := diff 1 3 h₂
    exact ⟨1,paired_values_cover equiv
      (by intro i; rcases square_corner_cases i with h | h | h | h
          · exact .inl h
          · exact .inr (.inr (.inl h))
          · exact .inr (.inl h)
          · exact .inr (.inr (.inr h))) h₁ h₂ (by omega) (by omega)⟩
  · have d₁ := diff 0 3 h₁
    have d₂ := diff 1 2 h₂
    exact ⟨1,paired_values_cover equiv
      (by intro i; rcases square_corner_cases i with h | h | h | h
          · exact .inl h
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
          · exact .inr (.inl h)) h₁ h₂ (by omega) (by omega)⟩

private theorem square_four_odd_even_pattern {r : Fin 4 → Fin 4 → Prop} (equiv : Equivalence r)
    (y z : Fin 4 → ℤ) (diff : ∀ i j, r i j → y i-z i = y j-z j)
    (h01 : y 0 = y 1) (h23 : y 2 = y 3) (h12 : z 1 = z 2) (h30 : z 3 = z 0)
    (pairing : SquareTrailPairing r) {i j : Fin 4} (connected : r i j) : y i = y j := by
  obtain ⟨c,cover⟩ := square_pairs_representatives equiv y z diff h01 h23 h12 h30 pairing
  have across (bridge : r 0 c) : y 0 = y c := by
    have all (v : Fin 4) : r 0 v :=
      (cover v).elim (fun h => equiv.symm h.1) (fun h => equiv.trans bridge (equiv.symm h.1))
    have d₁ := diff 0 3 (all 3)
    have d₂ := diff 0 1 (all 1)
    have d₃ := diff 0 2 (all 2)
    rcases square_corner_cases c with eq | eq | eq | eq <;> rw [eq] <;> omega
  rcases cover i with ⟨ri,yi⟩ | ⟨ri,yi⟩ <;> rcases cover j with ⟨rj,yj⟩ | ⟨rj,yj⟩
  · exact yi.trans yj.symm
  · exact yi.trans ((across (equiv.trans (equiv.symm ri) (equiv.trans connected rj))).trans yj.symm)
  · exact yi.trans ((across (equiv.trans (equiv.symm rj) (equiv.trans (equiv.symm connected) ri))).symm.trans yj.symm)
  · exact yi.trans yj.symm

/-- In the four-odd branch, a retained component has constant relative
sheet height at its face corners. This includes the diagonal pairing
and the case where the two paths meet. -/
theorem square_four_odd_matching {A : Finset (Fin 4)} (odd : (squareOddVertices A).card = 4)
    {r : Fin 4 → Fin 4 → Prop} (equiv : Equivalence r)
    (y z : Fin 4 → ℤ)
    (old : ∀ i ∈ A, y i = y (i+1)) (new : ∀ i ∉ A, z i = z (i+1))
    (diff : ∀ i j, r i j → y i-z i = y j-z j)
    (pairing : SquareTrailPairing r) {i j : Fin 4} (connected : r i j) : y i = y j := by
  rcases squareFourOdd_edges A odd with hA | hA
  · have h₀ : y 0 = y 1 := old 0 (hA.symm ▸ (by decide : (0 : Fin 4) ∈ ({0,2} : Finset _)))
    have h₁ : z 1 = z 2 := new 1 (hA.symm ▸ (by decide : (1 : Fin 4) ∉ ({0,2} : Finset _)))
    have h₂ : y 2 = y 3 := old 2 (hA.symm ▸ (by decide : (2 : Fin 4) ∈ ({0,2} : Finset _)))
    have h₃ : z 3 = z 0 := new 3 (hA.symm ▸ (by decide : (3 : Fin 4) ∉ ({0,2} : Finset _)))
    exact square_four_odd_even_pattern equiv y z diff h₀ h₂ h₁ h₃ pairing connected
  · have h₀ : z 0 = z 1 := new 0 (hA.symm ▸ (by decide : (0 : Fin 4) ∉ ({1,3} : Finset _)))
    have h₁ : y 1 = y 2 := old 1 (hA.symm ▸ (by decide : (1 : Fin 4) ∈ ({1,3} : Finset _)))
    have h₂ : z 2 = z 3 := new 2 (hA.symm ▸ (by decide : (2 : Fin 4) ∉ ({1,3} : Finset _)))
    have h₃ : y 3 = y 0 := old 3 (hA.symm ▸ (by decide : (3 : Fin 4) ∈ ({1,3} : Finset _)))
    have revDiff (i j : Fin 4) (h : r i j) : z i-y i = z j-y j := by
      have eq := diff i j h
      omega
    have eq := square_four_odd_even_pattern equiv z y revDiff h₀ h₂ h₁ h₃ pairing connected
    have d := diff i j connected
    omega

end
end PaperA.Relay
-/
-- P1 END PaperA.RelaySquareTrailPotentials
