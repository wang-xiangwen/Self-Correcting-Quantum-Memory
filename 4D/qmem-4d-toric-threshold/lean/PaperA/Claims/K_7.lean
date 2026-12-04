module

public import PaperA.RelayPaperFieldScanPhase
public import PaperA.RelayScanPhase

/-!
# K.7 · Native scan and logical phase

Paper label: relay:lem:scan.

Checked Lean declarations:
- `PaperA.Relay.Scan.native_slot_budget`
- `PaperA.Relay.Scan.eventually_relay_native_scan_integerLiftFillingSection`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.RelayCanonicalComponentLift block
/-
module

public import PaperA.RelayIntegerCoverCoordinates
public import PaperA.RelayEndpointIntegerBox

/-! Every even integer-liftable whole component has a finite box filling
in a multiple period. Fix the root and period from the component itself. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.PauliQuotient PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def componentLiftRadius (C : Finset (Bond L)) : ℕ := C.card+L

def componentCoverPeriod (C : Finset (Bond L)) : ℕ := L*(2*(componentLiftRadius C+1)+2)

instance componentCoverPeriod_neZero (C : Finset (Bond L)) : NeZero (componentCoverPeriod C) :=
  ⟨Nat.mul_ne_zero (NeZero.ne L) (by omega)⟩

theorem componentCoverPeriod_multiple (C : Finset (Bond L)) : L ∣ componentCoverPeriod C :=
  Nat.dvd_mul_right _ _

def componentCoverCenter (C : Finset (Bond L)) (j : Axis) : ℕ :=
  L*(componentLiftRadius C+1)+(endpointComponentCentre C j).val

theorem componentCover_room (C : Finset (Bond L)) (j : Axis) :
    componentLiftRadius C ≤ componentCoverCenter C j ∧
      componentCoverCenter C j + componentLiftRadius C < componentCoverPeriod C ∧
      2*componentLiftRadius C+1 < componentCoverPeriod C := by
  let R := componentLiftRadius C
  let base := L*(R+1)
  have pos := Nat.pos_of_ne_zero (NeZero.ne L)
  have lo : R+1 ≤ base := Nat.le_mul_of_pos_left _ pos
  have atV := (endpointComponentCentre C j).isLt
  have period : componentCoverPeriod C = 2*base+2*L := by unfold componentCoverPeriod base R; ring
  change R ≤ base+(endpointComponentCentre C j).val ∧
    base+(endpointComponentCentre C j).val+R < componentCoverPeriod C ∧ 2*R+1 < componentCoverPeriod C
  rw [period]
  omega

def canonicalComponentCoverBox (C : Finset (Bond L)) : Axis → Arc (componentCoverPeriod C) :=
  fun j => ⟨⟨componentCoverCenter C j-componentLiftRadius C,by have := (componentCover_room C j).2.1; omega⟩,
    2*componentLiftRadius C,(componentCover_room C j).2.2 |> Nat.lt_of_succ_lt⟩

theorem canonicalComponentCoverBox_nonwrapping (C : Finset (Bond L)) (j : Axis) :
    (canonicalComponentCoverBox C j).start.val + (canonicalComponentCoverBox C j).width < componentCoverPeriod C := by
  obtain ⟨floor,ceiling,_⟩ := componentCover_room C j
  change componentCoverCenter C j-componentLiftRadius C+2*componentLiftRadius C < componentCoverPeriod C
  omega

def canonicalComponentChart (C : Finset (Bond L)) (s : Vertex L → Axis → ℤ) :
    Vertex L → Vertex (componentCoverPeriod C) :=
  integerLiftChart _ (normalizedLiftSheets s (endpointComponentCentre C) (componentLiftRadius C+1))

theorem whole_root_reaches_bond_anchors (hL : 5 ≤ L) {S C : Finset (Bond L)} (whole : Whole (graph L) S C)
    (e : Bond L) (he : e ∈ C) :
    Reach (graph L) C (endpointComponentCentre C) (bondAnchor e).2 ∧
      Reach (graph L) C (endpointComponentCentre C) (forwardVertex (bondAnchor e).1 (bondAnchor e).2) := by
  have source := whole_component_centre_reaches whole e he
  have dest : Reach (graph L) C (endpointComponentCentre C) ((graph L).dst e) :=
    source.trans (.single ⟨e,he,.inl ⟨rfl,rfl⟩⟩)
  have ends : OrientedEnds (graph L) e (bondAnchor e).2 (forwardVertex (bondAnchor e).1 (bondAnchor e).2) := by
    let a := (bondAnchor e).2
    let d := (bondAnchor e).1
    exact Eq.mp (congrArg (fun b : Bond L => OrientedEnds (graph L) b a (forwardVertex d a))
      (bondOfAnchor_bondAnchor hL e)) (anchoredBond_ends hL d a)
  rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · exact ⟨hs ▸ source,hd ▸ dest⟩
  · exact ⟨hd ▸ dest,hs ▸ source⟩

theorem componentNormalizedLift_bounds (hL : 5 ≤ L) {C : Finset (Bond L)}
    (ev : even (graph L) (edgeBits C)) {s : Vertex L → Axis → ℤ} (valid : ConsistentBondLift C s)
    {v : Vertex L} (reached : Reach (graph L) C (endpointComponentCentre C) v) (j : Axis) :
    let c := liftCoordinate (normalizedLiftSheets s (endpointComponentCentre C) (componentLiftRadius C+1)) v j
    ((componentCoverCenter C j : ℤ) - componentLiftRadius C ≤ c) ∧
      c ≤ (componentCoverCenter C j : ℤ)+componentLiftRadius C := by
  intro c
  let root := endpointComponentCentre C
  let t := normalizedLiftSheets s root (componentLiftRadius C+1)
  have hs := normalizedLift_consistent valid root (componentLiftRadius C+1)
  have centre : liftCoordinate t root j = (componentCoverCenter C j : ℤ) := by
    rw [normalizedLift_root,componentCoverCenter]
    push_cast
    ring
  have rad : (C.card : ℤ) ≤ componentLiftRadius C := by exact_mod_cast (show C.card ≤ componentLiftRadius C from Nat.le_add_right _ _)
  by_cases order : liftCoordinate t root j ≤ liftCoordinate t v j
  · have h := lifted_coordinate_span_le_half_edges hL C ev t hs j reached order
    change (↑(componentCoverCenter C j) - ↑(componentLiftRadius C) ≤ liftCoordinate t v j) ∧ _
    rw [centre] at h order
    change _ ∧ liftCoordinate t v j ≤ _
    constructor <;> omega
  · have reverse : Reach (graph L) C v root := (componentOf_eq_iff_reach (graph L) C v root).mp
      ((componentOf_eq_iff_reach (graph L) C root v).mpr reached).symm
    have h := lifted_coordinate_span_le_half_edges hL C ev t hs j reverse (le_of_not_ge order)
    change _ ∧ liftCoordinate t v j ≤ _
    rw [centre] at h order
    change (↑(componentCoverCenter C j) - ↑(componentLiftRadius C) ≤ liftCoordinate t v j) ∧ _
    constructor <;> omega

theorem canonicalComponentChart_inside (hL : 5 ≤ L) {C : Finset (Bond L)}
    (ev : even (graph L) (edgeBits C)) {s : Vertex L → Axis → ℤ} (valid : ConsistentBondLift C s)
    {v : Vertex L} (reached : Reach (graph L) C (endpointComponentCentre C) v) (j : Axis) :
    (canonicalComponentCoverBox C j).contains (canonicalComponentChart C s v j) ∧
      ((canonicalComponentChart C s v j).val : ℤ) =
        liftCoordinate (normalizedLiftSheets s (endpointComponentCentre C) (componentLiftRadius C+1)) v j := by
  obtain ⟨low,high⟩ := componentNormalizedLift_bounds hL ev valid reached j
  obtain ⟨centre,period,_⟩ := componentCover_room C j
  let x := canonicalComponentChart C s v j
  let a := (canonicalComponentCoverBox C j).start
  have lift : (x.val : ℤ) = liftCoordinate (normalizedLiftSheets s (endpointComponentCentre C) (componentLiftRadius C+1)) v j :=
    bounded_intCast_fin_value (by omega) (by omega)
  refine ⟨?_,lift⟩
  change (x-a).val ≤ 2*componentLiftRadius C
  have ha : a.val = componentCoverCenter C j - componentLiftRadius C := rfl
  rw [Fin.sub_val_of_le (show a.val ≤ x.val by omega)]
  omega

theorem canonicalComponentCoverChain_spec (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) (ev : even (graph L) (edgeBits C)) {s : Vertex L → Axis → ℤ}
    (valid : ConsistentBondLift C s) :
    let E := componentChartChain (canonicalComponentChart C s) C
    E ∈ localChains (canonicalComponentCoverBox C) 1 ∧ d 4 E = 0 ∧
      recode (reduceWord (L := L)) E = bondMaskChain C := by
  intro E
  let t := normalizedLiftSheets s (endpointComponentCentre C) (componentLiftRadius C+1)
  let chart := canonicalComponentChart C s
  have near (e : Bond L) (he : e ∈ C) := whole_root_reaches_bond_anchors hL whole e he
  have values {v : Vertex L} (reached : Reach (graph L) C (endpointComponentCentre C) v) (i : Axis) :=
    canonicalComponentChart_inside hL ev valid reached i
  have step := integerLiftChart_step (P := componentCoverPeriod C) t C
    (normalizedLift_consistent valid _ _) (fun e he i => by
      have a := (values (near e he).1 i).2
      have b := (values (near e he).2 i).2
      have ap := (chart (bondAnchor e).2 i).isLt
      have bp := (chart (forwardVertex (bondAnchor e).1 (bondAnchor e).2) i).isLt
      change (↑(chart (bondAnchor e).2 i).val : ℤ) = liftCoordinate t (bondAnchor e).2 i at a
      change (↑(chart (forwardVertex (bondAnchor e).1 (bondAnchor e).2) i).val : ℤ) =
        liftCoordinate t (forwardVertex (bondAnchor e).1 (bondAnchor e).2) i at b
      omega)
  refine ⟨componentChartChain_local chart C _ (fun j => (componentCover_room C j).2.2) step
    (fun e he j => (values (near e he).1 j).1) (fun e he j => (values (near e he).2 j).1),?_,?_⟩
  · change d 4 (componentChartChain chart C) = 0
    rw [componentChartChain_boundary hL chart C step,bondMaskChain_closed _ ev,map_zero]
  · exact componentChartChain_projects hL chart C (fun e _ i => reduceCoordinate_intCast_lift (componentCoverPeriod_multiple C) t (bondAnchor e).2 i)

theorem canonicalComponentCoverFill_spec (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) (ev : even (graph L) (edgeBits C)) {s : Vertex L → Axis → ℤ}
    (valid : ConsistentBondLift C s) :
    let E := componentChartChain (canonicalComponentChart C s) C
    let F := cone (canonicalComponentCoverBox C) E
    F ∈ localChains (canonicalComponentCoverBox C) 2 ∧ d 4 F = E := by
  exact box_exact _ (by decide : 0 < 1) _ (canonicalComponentCoverChain_spec hL whole ev valid).1
    (canonicalComponentCoverChain_spec hL whole ev valid).2.1

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayCanonicalComponentLift

-- P1 SOURCE PaperA.RelayCoordinateBoxTransport block
/-
module

public import PaperA.RelayCanonicalComponentLift

/-! Coordinate maps preserve the cubical differential on a box when
they preserve each of its forward edges. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast Fin.IntCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {N P : ℕ} [NeZero N] [NeZero P]

def transportTile (f : Fin N → Fin P) : Tile N → Tile P
  | vertex x => vertex (f x)
  | edge x => edge (f x)

def transportBoxWord (f : Axis → Fin N → Fin P) (w : Grid.Word N 4) : Grid.Word P 4 :=
  four (fun i => transportTile (f i) (tiles w i))

omit [NeZero N] [NeZero P] in
private theorem transportBoxWord_update (f : Axis → Fin N → Fin P) (t : Axis → Tile N) (i : Axis) (a : Tile N) :
    transportBoxWord f (four (Function.update t i a)) =
      four (Function.update (fun j => transportTile (f j) (t j)) i (transportTile (f i) a)) := by
  simp only [transportBoxWord,tiles_four]
  apply congrArg four
  funext j
  by_cases h : j = i
  · subst j; simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

theorem transportBoxWord_d (f : Axis → Fin N → Fin P) (B : Axis → Arc N) (C : Chain (Grid.Word N 4))
    (inside : ∀ w ∈ C.support, insideWord B w)
    (step : ∀ i x, insideTile (B i) (edge x) → f i (x+1) = f i x + 1) :
    recode (transportBoxWord f) (d 4 C) = d 4 (recode (transportBoxWord f) C) := by
  apply on_support ((recode (transportBoxWord f)).comp (d 4)) ((d 4).comp (recode (transportBoxWord f))) C
  intro w hw
  have hw' := (insideWord_fin4_iff_tiles B w).mp (inside w hw)
  obtain ⟨t,rfl⟩ : ∃ t, four t = w := ⟨tiles w,four_tiles w⟩
  simp only [tiles_four] at hw'
  rw [LinearMap.comp_apply,LinearMap.comp_apply,d_four,map_sum,recode_atom]
  change (∑ i, recode (transportBoxWord f) (endTerms t i)) = d 4 (atom (four (fun j => transportTile (f j) (t j))))
  rw [d_four]
  apply Finset.sum_congr rfl
  intro i _
  cases h : t i with
  | vertex x => simp only [endTerms,h,transportTile,map_zero]
  | edge x =>
    have atEdge : insideTile (B i) (edge x) := h ▸ hw' i
    simp only [endTerms,h,transportTile,map_add,recode_atom,transportBoxWord_update,step i x atEdge]

theorem arc_contains_val_of_nonwrap (A : Arc N) (nonwrap : A.start.val+A.width < N) (x : Fin N)
    (hx : A.contains x) : A.start.val ≤ x.val ∧ x.val ≤ A.start.val+A.width := by
  have h := congrArg Fin.val (show A.start+(x-A.start) = x by abel)
  change (x-A.start).val ≤ A.width at hx
  rw [Fin.val_add_eq_of_add_lt (by omega)] at h
  omega

theorem inside_arc_edge_endpoints (A : Arc N) (x : Fin N) (h : insideTile A (edge x)) :
    A.contains x ∧ A.contains (x+1) := by
  change (x-A.start).val+1 ≤ A.width at h
  constructor
  · change (x-A.start).val ≤ A.width
    omega
  · change (x+1-A.start).val ≤ A.width
    rw [arc_offset_succ_of_inside_edge A x h]
    exact h

theorem transportBoxWord_local (f : Axis → Fin N → Fin P) (A : Axis → Arc N) (B : Axis → Arc P)
    (room : ∀ j, (B j).width+1 < P)
    (map : ∀ j x, (A j).contains x → (B j).contains (f j x))
    (step : ∀ j x, insideTile (A j) (edge x) → f j (x+1) = f j x+1)
    {q : ℕ} {C : Chain (Grid.Word N 4)} (localC : C ∈ localChains A q) :
    recode (transportBoxWord f) C ∈ localChains B q := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  have loc := localC hu
  refine ⟨(insideWord_fin4_iff_tiles _ _).mpr ?_,?_⟩
  · intro j
    rw [transportBoxWord,tiles_four]
    have h := (insideWord_fin4_iff_tiles A u).mp loc.1 j
    cases ht : tiles u j with
    | vertex x =>
      have hx : insideTile (A j) (vertex x) := ht ▸ h
      exact map j x hx
    | edge x =>
      have hx : insideTile (A j) (edge x) := ht ▸ h
      have ⟨left,right⟩ := inside_arc_edge_endpoints (A j) x hx
      exact inside_arc_edge_of_ends (B j) (room j) (f j x) (map j x left) (step j x hx ▸ map j (x+1) right)
  · have same : dirs (transportBoxWord f u) = dirs u := by
      ext i
      simp only [dirs,Finset.mem_filter,Finset.mem_univ,true_and,transportBoxWord,tiles_four]
      cases tiles u i <;> rfl
    rw [degree_dirs,same,← degree_dirs]
    exact loc.2

omit [NeZero N] [NeZero P] in
theorem transportBoxWord_native (f : Axis → Fin N → Fin P) (I : Finset Axis) (v : Vertex N) :
    transportBoxWord f (native I v) = native I (fun i => f i (v i)) := by
  unfold transportBoxWord native
  rw [tiles_four]
  apply congrArg four
  funext i
  by_cases h : i ∈ I
  · simp only [ite_eq_left h,transportTile]
  · simp only [ite_eq_right h,transportTile]

omit [NeZero N] [NeZero P] in
theorem transportBoxWord_reduce {L : ℕ} [NeZero L] (f : Axis → Fin N → Fin P)
    (same : ∀ j x, reduceCoordinate (L := L) (f j x) = reduceCoordinate x) (C : Chain (Grid.Word N 4)) :
    recode (reduceWord (L := L)) (recode (transportBoxWord f) C) = recode (reduceWord (L := L)) C := by
  change (C.mapDomain (transportBoxWord f)).mapDomain (reduceWord (L := L)) = C.mapDomain (reduceWord (L := L))
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext w
  simp only [Function.comp_apply,reduceWord,transportBoxWord,tiles_four]
  apply congrArg four
  funext i
  cases tiles w i <;> simp only [transportTile,reduceTile,same]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayCoordinateBoxTransport

-- P1 SOURCE PaperA.RelayCylinderLongitudinalCut block
/-
module

public import PaperA.RelayDoubleCutCoordinates
public import PaperA.RelayParallelTubeNativeScan

/-! A membrane involving the longitudinal axis sees just the prism
at the longitudinal closing layer of a full cylinder sweep. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile
open PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Relay.Tube PaperA.Relay.Exchange
open PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem doubleCutFaces_add_of_absent (I : MembraneDirection) (A B : Chain (Grid.Word L 4))
    (absent : doubleCutFaces I B = ∅) : doubleCutFaces I (A + B) = doubleCutFaces I A := by
  ext w
  by_cases cut : dirs w = I.val ∧ usesClosingEdges w
  · have zero : B w = 0 := by
      by_contra hn
      have hit : w ∈ doubleCutFaces I B := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hn,cut⟩
      rw [absent] at hit
      exact Finset.notMem_empty w hit
    simp only [doubleCutFaces,Finset.mem_filter,cut,and_true,Finsupp.mem_support_iff,Finsupp.add_apply,zero,add_zero]
  · simp only [doubleCutFaces,Finset.mem_filter,cut,and_false]

theorem transverseChain_doubleCut_absent (I : MembraneDirection) (long : (0 : Axis) ∈ I.val)
    (s : Vertex L) (x : Fin L) (C : Chain (Grid.Word L 3)) :
    doubleCutFaces I (recode (shiftWordEquiv s) (cons (vertex x) C)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hit
  obtain ⟨support,dir,_⟩ := Finset.mem_filter.mp hit
  obtain ⟨⟨a,u⟩,inside,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support support)
  obtain ⟨rfl,_⟩ := (cons_support_parts (n := 3) (vertex x) C (a,u)).mp inside
  have wrong : (0 : Axis) ∈ dirs (shiftWordEquiv s (vertex x,u)) := dir.symm ▸ long
  have active := (Finset.mem_filter.mp wrong).2
  rw [shiftWordEquiv_tiles] at active
  exact Bool.noConfusion (show false = true from active)

theorem prism_doubleCut_absent (I : MembraneDirection) (s : Vertex L) (x : Fin L)
    (notClosing : (x+s 0).val + 1 ≠ L) (C : Chain (Grid.Word L 3)) :
    doubleCutFaces I (recode (shiftWordEquiv s) (cons (edge x) C)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hit
  obtain ⟨support,_,closing⟩ := Finset.mem_filter.mp hit
  obtain ⟨⟨a,u⟩,inside,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support support)
  obtain ⟨rfl,_⟩ := (cons_support_parts (n := 3) (edge x) C (a,u)).mp inside
  have tile : tiles (shiftWordEquiv s (edge x,u)) 0 = edge (x+s 0) := by
    rw [shiftWordEquiv_tiles]
    rfl
  exact notClosing (edge_closes_of_usesClosingEdges closing tile)

theorem layerBatches_doubleCut_eq_prism (I : MembraneDirection) (long : (0 : Axis) ∈ I.val)
    (s : Vertex L) (x o p : Fin L) (j k : ℕ) (P next : Chain (Grid.Word L 3)) :
    doubleCutFaces I (recode (shiftWordEquiv s) (layerBatches x o p j k P next).sum) =
      doubleCutFaces I (recode (shiftWordEquiv s) (cons (edge x) P)) := by
  rw [layerBatches_sum,map_add]
  apply doubleCutFaces_add_of_absent
  exact transverseChain_doubleCut_absent I long s _ _

theorem completedCylinder_doubleCut_parity (I : MembraneDirection) (long : (0 : Axis) ∈ I.val)
    (s : Vertex L) (o₀ o p : Fin L) (j k : ℕ) (E : Chain (Grid.Word L 4)) (S : Fin L → Chain (Grid.Word L 3)) :
    let c := closingCoordinate (L := L) - s 0
    ((doubleCutFaces I (recode (shiftWordEquiv s) (completedCylinder o₀ o p j k E S L))).card : ZMod 2) =
      ((doubleCutFaces I (recode (shiftWordEquiv s) (cons (edge c) (transverseSection E c + S c)))).card : ZMod 2) := by
  intro c
  let r := (c - o₀).val
  have h₀ : o₀ + (r : Fin L) = c := by
    dsimp [r]
    rw [Fin.cast_val_eq_self,add_sub_cancel]
  have rc : r < L := (c - o₀).isLt
  have select (z : ℕ) (hz : z < L) (closing : (o₀+(z : Fin L)+s 0).val+1 = L) : z = r := by
    have eq : o₀+(z : Fin L)+s 0 = closingCoordinate (L := L) := Fin.ext (by change _ = L-1; omega)
    have eq' : o₀+(z : Fin L) = c := (eq_sub_iff_add_eq.mpr eq)
    have cast : (z : Fin L) = (r : Fin L) := add_left_cancel (eq'.trans h₀.symm)
    have values := congrArg Fin.val cast
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt rc] using values
  rw [← membrane_coefficient_eq_doubleCut,completedCylinder,map_sum,map_sum,Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single r]
  · rw [membrane_coefficient_eq_doubleCut,h₀]
    exact congrArg (fun F : Finset (Grid.Word L 4) => (F.card : ZMod 2))
      (layerBatches_doubleCut_eq_prism I long s _ _ _ _ _ _ _)
  · intro z hz ne
    rw [membrane_coefficient_eq_doubleCut]
    let x := o₀ + (z : Fin L)
    change ((doubleCutFaces I (recode (shiftWordEquiv s)
      (layerBatches x o p j k (transverseSection E x + S x) (S (x+1))).sum)).card : ZMod 2) = 0
    rw [layerBatches_doubleCut_eq_prism I long,prism_doubleCut_absent I s x
      (fun hc => ne (select z (Finset.mem_range.mp hz) hc))]
    simp
  · exact fun hr => (hr (Finset.mem_range.mpr rc)).elim

theorem framedCylinderFaceWord_doubleCut_parity (hL : 5 ≤ L) (frame : Equiv.Perm Axis)
    (I : MembraneDirection) (long : (0 : Axis) ∈ I.val) (s origin : Vertex L)
    (o₀ o p : Fin L) (j k : ℕ) (hj : j < L) (hk : k < L) (tail : Fin 1 → Arc L)
    (E : Finset (Bond L)) (S : Fin L → Chain (Grid.Word L 3)) (H : ℕ)
    (input : CylinderSweepInput o p j k hj hk tail (framedMaskChain frame E) S H) :
    let c := closingCoordinate (L := L) - s 0
    let w := framedCylinderFaceWord frame origin o₀ o p j k E S
    ((doubleCutFaces I (recode (shiftWordEquiv s)
      (recode (axisWordEquiv frame.symm) (faceWordTwoChain hL w).val))).card : ZMod 2) =
      ((doubleCutFaces I (recode (shiftWordEquiv s)
        (cons (edge c) (transverseSection (framedMaskChain frame E) c + S c)))).card : ZMod 2) := by
  intro c w
  let base := cylinderFaceWord (origin ∘ frame) o₀ o p j k (framedMaskChain frame E) S
  change ((doubleCutFaces I (recode (shiftWordEquiv s) (recode (axisWordEquiv frame.symm)
    (recode faceKey (faceWordChain (base.map (relabelFaceSlot frame))))))).card : ZMod 2) = _
  rw [relabelFaceWord_lift hL,recode_axis_inverse]
  have raised := input.layers_word_lift hL (origin ∘ frame) o₀ L
  change recode faceKey (faceWordChain base) = completedCylinder o₀ o p j k (framedMaskChain frame E) S L at raised
  rw [raised]
  exact completedCylinder_doubleCut_parity I long s o₀ o p j k _ S

theorem parallelTubeNativeFaceWord_longitudinal_doubleCut (hL : 5 ≤ L) (f : Directions)
    (a : Vertex L) {dir : Axis} (transverse : dir ≠ f.long) (frame : Equiv.Perm Axis)
    (frameLong : frame 0 = f.long)
    {P : Finset (Bond L) × Finset (Bond L)} {otherU otherW : Set (Vertex L)} {ρ g τ : ℕ}
    (room : g + 2 * (ρ + (τ + 3)) + 1 < L)
    (ex : TubeExchange P (tube f.long ρ a) (tube f.long ρ (shift dir g a)) otherU otherW τ
      (Pi.single f.long 1))
    (phys₁ : physical (edgeBits P.1)) (phys₂ : physical (edgeBits P.2))
    (I : MembraneDirection) (long : (0 : Axis) ∈ I.val) (s : Vertex L) (o₀ : Fin L) :
    let c := closingCoordinate (L := L) - s 0
    let r := ρ + (τ + 3)
    let E := selected (graph L) P (tube f.long ρ a ∪ tube f.long ρ (shift dir g a))
    let W := (faceWordTwoChain hL (parallelTubeNativeFaceWord hL f a dir frame o₀ ρ g τ room E)).val
    let T := transverseSection (framedMaskChain frame E) c +
      transverseSection (framedMaskChain frame (parallelTubeConnector hL f a r E c)) c
    ((doubleCutFaces I (recode (shiftWordEquiv s) (recode (axisWordEquiv frame.symm) W))).card : ZMod 2) =
      ((doubleCutFaces I (recode (shiftWordEquiv s) (cons (edge c) T))).card : ZMod 2) := by
  intro c r E W T
  let B := tubeScanBox a r g dir frame (by omega)
  let S := fun x => transverseSection (framedMaskChain frame (parallelTubeConnector hL f a r E x)) x
  exact framedCylinderFaceWord_doubleCut_parity hL frame I long s a o₀
    (B 0).start (B 1).start (B 0).width (B 1).width (B 0).width_lt (B 1).width_lt
    (fun _ => B 2) E S _ (parallelTube_sweep_input hL f a transverse frame frameLong room ex phys₁ phys₂)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayCylinderLongitudinalCut

-- P1 SOURCE PaperA.RelayEndpointFillingSum block
/-
module

public import PaperA.RelayEndpointFillingClass
public import PaperA.RelayWholeDecomposition

/-! Sum the fillings of the actual whole components. An endpoint change
can contribute only through a component incident to the support of the flip. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Components
open PaperA.Relay.Current PaperA.Relay.Tube PaperA.Relay.Exchange PaperA.Relay.Density PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

theorem mem_allParts_iff_whole {V E : Type*} (G : Graph V E) {S C : Finset E} :
    C ∈ allParts (Adjacent G) S ↔ Whole G S C := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    let C₀ := part (Adjacent G) S e
    have root : e ∈ C₀ := Finset.mem_filter.mpr ⟨he,.refl _⟩
    have closed : ∀ a ∈ C₀, ∀ b ∈ S, Adjacent G a b → b ∈ C₀ := by
      intro a ha b hb ab
      obtain ⟨haS,haPath⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hb,.trans _ _ _ haPath (.rel _ _ ⟨haS,hb,ab⟩)⟩
    refine ⟨⟨e,root⟩,fun a ha => (Finset.mem_filter.mp ha).1,?_,closed⟩
    intro a ha b hb
    have ea := (Finset.mem_filter.mp ha).2
    have eb := (Finset.mem_filter.mp hb).2
    exact (connected_in_closed_subset closed (.trans _ _ _ (.symm _ _ ea) eb)).2 ha
  · intro whole
    obtain ⟨e,he⟩ := whole.nonempty
    refine Finset.mem_image.mpr ⟨e,whole.subset he,?_⟩
    ext f
    constructor
    · intro hf
      exact (connected_in_closed_subset whole.closed (Finset.mem_filter.mp hf).2).1.mp he
    · intro hf
      refine Finset.mem_filter.mpr ⟨whole.subset hf,?_⟩
      have transport {a b : E} (path : Connected (Adjacent G) C a b) : Connected (Adjacent G) S a b := by
        induction path with
        | rel a b h => exact .rel _ _ ⟨whole.subset h.1,whole.subset h.2.1,h.2.2⟩
        | refl => exact .refl _
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
      exact transport (whole.connected e he f hf)

theorem sum_edgeBits_allParts {V E : Type*} (G : Graph V E) (S : Finset E) :
    (∑ A ∈ allParts (Adjacent G) S, edgeBits A) = edgeBits S := by
  have expand (A : Finset E) : edgeBits A = ∑ e ∈ A, (Pi.single e 1 : Bits E) := by
    funext a
    rw [Finset.sum_apply]
    simp only [Pi.single_apply,edgeBits]
    rw [Finset.sum_ite_eq]
  conv_lhs => arg 2; ext A; rw [expand A]
  rw [sum_parts,← expand]

def endpointFillingSum (S : Finset (Bond L)) (τ : ℕ) (short : 2*τ < L) :
    Chain (Grid.Word L 4) :=
  ∑ C ∈ allParts (Adjacent (graph L)) S, endpointComponentFilling C τ short

theorem endpointFillingSum_spec (hL : 5 ≤ L) (S : Finset (Bond L))
    (evenS : even (graph L) (edgeBits S)) {τ : ℕ} (room : 2*τ+1 < L)
    (small : ¬Large (graph L) supDistance (τ+1) S) :
    let F := endpointFillingSum S τ (by omega)
    F ∈ grade 2 ∧ d 4 F = bondMaskChain S := by
  unfold endpointFillingSum
  refine ⟨Submodule.sum_mem _ (fun C hC => ?_),?_⟩
  · have h := (endpointComponentFilling_spec hL ((mem_allParts_iff_whole _).mp hC) evenS room small).1
    exact fun w hw => (h hw).2
  · rw [map_sum]
    calc
      _ = ∑ C ∈ allParts (Adjacent (graph L)) S, bondMaskChain C := by
        apply Finset.sum_congr rfl
        intro C hC
        exact (endpointComponentFilling_spec hL ((mem_allParts_iff_whole _).mp hC) evenS room small).2
      _ = _ := by
        simp only [bondMaskChain,← map_sum,sum_edgeBits_allParts]

theorem sum_component_fillings_cancel_common (S T : Finset (Bond L)) (τ : ℕ) (short : 2*τ < L) :
    endpointFillingSum S τ short + endpointFillingSum T τ short =
      (∑ C ∈ allParts (Adjacent (graph L)) S \ allParts (Adjacent (graph L)) T,
        endpointComponentFilling C τ short) +
      (∑ C ∈ allParts (Adjacent (graph L)) T \ allParts (Adjacent (graph L)) S,
        endpointComponentFilling C τ short) := by
  let A := allParts (Adjacent (graph L)) S
  let B := allParts (Adjacent (graph L)) T
  let F := fun C => endpointComponentFilling C τ short
  have left : A \ (A ∩ B) = A \ B := by ext C; simp only [Finset.mem_sdiff,Finset.mem_inter]; tauto
  have right : B \ (A ∩ B) = B \ A := by ext C; simp only [Finset.mem_sdiff,Finset.mem_inter]; tauto
  have sumA := Finset.sum_sdiff (f := F) (show A ∩ B ⊆ A from Finset.inter_subset_left)
  have sumB := Finset.sum_sdiff (f := F) (show A ∩ B ⊆ B from Finset.inter_subset_right)
  rw [left] at sumA
  rw [right] at sumB
  change (∑ C ∈ A,F C) + (∑ C ∈ B,F C) = _
  rw [← sumA,← sumB,add_add_add_comm,ZModModule.add_self,add_zero]

theorem scanDifference_cancel (S T : Finset (Bond L)) : scanDifference S (scanDifference S T) = T := by
  ext e
  simp only [scanDifference,Finset.mem_symmDiff]
  tauto

theorem changedWhole_hits_band {S T C : Finset (Bond L)} {U : Set (Vertex L)}
    (whole : Whole (graph L) S C) (changed : ¬Whole (graph L) T C)
    (support : ∀ f ∈ scanDifference S T, Inside (graph L) U f) :
    ∃ e ∈ C, ∃ a ∈ U, Hits (graph L) {a} e := by
  by_contra absent
  have outside : ∀ e ∈ C, Inside (graph L) Uᶜ e := by
    intro e he
    exact ⟨fun h => absent ⟨e,he,(graph L).src e,h,.inl rfl⟩,
      fun h => absent ⟨e,he,(graph L).dst e,h,.inr rfl⟩⟩
  have disjoint : Disjoint U Uᶜ := Set.disjoint_left.mpr (fun _ h hn => hn h)
  have transferred := whole_after_scan_of_disjoint_band whole disjoint outside support
  rw [scanDifference_cancel] at transferred
  exact changed transferred

omit [NeZero L] in
theorem insideWord_contains_base (B : Axis → Arc L) (w : Grid.Word L 4)
    (h : insideWord B w) (i : Axis) : (B i).contains (baseOf w i) := by
  have atI := (insideWord_fin4_iff_tiles B w).mp h i
  change (B i).contains (coord (tiles w i))
  cases hTile : tiles w i with
  | vertex x => exact (show insideTile (B i) (vertex x) from hTile ▸ atI)
  | edge x =>
    have inside : insideTile (B i) (edge x) := hTile ▸ atI
    change (x-(B i).start).val+1 ≤ (B i).width at inside
    change (x-(B i).start).val ≤ (B i).width
    omega

theorem changedComponentFilling_anchor_near_band (hL : 5 ≤ L) {S T C : Finset (Bond L)}
    {U : Set (Vertex L)} (whole : Whole (graph L) S C) (changed : ¬Whole (graph L) T C)
    (evenS : even (graph L) (edgeBits S)) {τ : ℕ} (room : 2*τ+1 < L)
    (small : ¬Large (graph L) supDistance (τ+1) S)
    (support : ∀ e ∈ scanDifference S T, Inside (graph L) U e)
    (w : Grid.Word L 4) (hw : w ∈ (endpointComponentFilling C τ (by omega)).support) :
    baseOf w ∈ neighbourhood U (2*τ) := by
  obtain ⟨e,he,a,ha,root⟩ := changedWhole_hits_band whole changed support
  obtain ⟨f,hf,center⟩ := endpointComponentCentre_hits whole.nonempty
  let c := endpointComponentCentre C
  have within := whole_component_inside_ball whole he root small f hf
  have close : supDistance a c ≤ τ := by
    change supDistance a (endpointComponentCentre C) ≤ τ
    rcases center with hs | hd
    · exact (Set.mem_singleton_iff.mp hs) ▸ within.1
    · exact (Set.mem_singleton_iff.mp hd) ▸ within.2
  have boxed := ((endpointComponentFilling_spec hL whole evenS room small).1 hw).1
  have near : supDistance c (baseOf w) ≤ τ := by
    apply Finset.sup_le
    intro i _
    exact (endpointBox_contains c (baseOf w) (by omega) i).mp
      (insideWord_contains_base _ _ boxed i)
  exact ⟨a,ha,(supDistance_triangle a c (baseOf w)).trans (by omega)⟩

theorem endpointFillingSum_change_anchor_near_band (hL : 5 ≤ L) {S T : Finset (Bond L)}
    {U : Set (Vertex L)} {τ : ℕ} (room : 2*τ+1 < L)
    (evenS : even (graph L) (edgeBits S)) (evenT : even (graph L) (edgeBits T))
    (smallS : ¬Large (graph L) supDistance (τ+1) S) (smallT : ¬Large (graph L) supDistance (τ+1) T)
    (support : ∀ e ∈ scanDifference S T, Inside (graph L) U e)
    (w : Grid.Word L 4) (hw : w ∈ (endpointFillingSum S τ (by omega) + endpointFillingSum T τ (by omega)).support) :
    baseOf w ∈ neighbourhood U (2*τ) := by
  let F := fun C : Finset (Bond L) => endpointComponentFilling C τ (by omega)
  have hit (A : Finset (Finset (Bond L))) (h : w ∈ (∑ C ∈ A, F C).support) :
      ∃ C ∈ A, w ∈ (F C).support := by
    by_contra absent
    apply (Finsupp.mem_support_iff.mp h)
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun C hC => Finsupp.notMem_support_iff.mp
      (fun hw => absent ⟨C,hC,hw⟩)
  rw [sum_component_fillings_cancel_common] at hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with first | last
  · obtain ⟨C,hC,hwC⟩ := hit _ first
    obtain ⟨present,absent⟩ := Finset.mem_sdiff.mp hC
    exact changedComponentFilling_anchor_near_band hL ((mem_allParts_iff_whole _).mp present)
      (fun old => absent ((mem_allParts_iff_whole _).mpr old)) evenS room smallS support w hwC
  · obtain ⟨C,hC,hwC⟩ := hit _ last
    obtain ⟨present,absent⟩ := Finset.mem_sdiff.mp hC
    have reverse : scanDifference T S = scanDifference S T := by
      ext e
      simp only [scanDifference,Finset.mem_symmDiff]
      tauto
    exact changedComponentFilling_anchor_near_band hL ((mem_allParts_iff_whole _).mp present)
      (fun old => absent ((mem_allParts_iff_whole _).mpr old)) evenT room smallT (reverse ▸ support) w hwC

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayEndpointFillingSum

-- P1 SOURCE PaperA.RelayEndpointIntegerBox block
/-
module

public import PaperA.RelayEndpointFillingClass
public import PaperA.RelayFillingCompatibility

/-! Realize the actual endpoint fillings as projections of nonwrapping
integer boxes in a doubled period, with their full cubical boundary. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.PauliQuotient PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Current
open PaperA.Ising.StaticWinding

variable {L : ℕ} [NeZero L]

def liftedBoxCoordinate (A : Arc L) (x : Fin L) : Fin (2*L) :=
  ⟨A.start.val+(x-A.start).val,by have := A.start.isLt; have := (x-A.start).isLt; omega⟩

def liftedBoxArc (A : Arc L) : Arc (2*L) :=
  ⟨liftedBoxCoordinate A A.start,A.width,by have := A.width_lt; omega⟩

omit [NeZero L] in
theorem liftedBoxCoordinate_integer_value (B : Axis → Arc L) (v : Vertex L) (i : Axis) :
    ((liftedBoxCoordinate (B i) (v i)).val : ℤ) = liftCoordinate (boxLiftSheets B) v i := by
  rw [boxLift_coordinate]
  change (((B i).start.val+(v i-(B i).start).val : ℕ) : ℤ) = _
  push_cast
  rfl

theorem liftedBoxArc_nonwrapping (A : Arc L) : (liftedBoxArc A).start.val + (liftedBoxArc A).width < 2*L := by
  have start := A.start.isLt
  have width := A.width_lt
  change A.start.val+(A.start-A.start).val+A.width < 2*L
  rw [sub_self,Fin.val_zero]
  omega

theorem reduce_liftedBoxCoordinate (A : Arc L) (x : Fin L) :
    reduceCoordinate (L := L) (liftedBoxCoordinate A x) = x := by
  apply Fin.ext
  rw [reduceCoordinate,Fin.val_natCast]
  exact (Fin.val_add _ _).symm.trans (congrArg Fin.val (by abel : A.start+(x-A.start) = x))

theorem liftedBoxCoordinate_succ (A : Arc L) (x : Fin L) (hx : insideTile A (edge x)) :
    liftedBoxCoordinate A (x+1) = liftedBoxCoordinate A x + 1 := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt' (by
    have start := A.start.isLt
    have width := A.width_lt
    change (x-A.start).val+1 ≤ A.width at hx
    change A.start.val+(x-A.start).val+1 < 2*L
    omega)]
  change A.start.val+(x+1-A.start).val = A.start.val+(x-A.start).val+1
  rw [arc_offset_succ_of_inside_edge A x hx,Nat.add_assoc]

def liftedBoxTile (A : Arc L) : Tile L → Tile (2*L)
  | vertex x => vertex (liftedBoxCoordinate A x)
  | edge x => edge (liftedBoxCoordinate A x)

def liftedBoxWord (B : Axis → Arc L) (w : Grid.Word L 4) : Grid.Word (2*L) 4 :=
  four (fun i => liftedBoxTile (B i) (tiles w i))

theorem reduce_liftedBoxWord (B : Axis → Arc L) (w : Grid.Word L 4) :
    reduceWord (L := L) (liftedBoxWord B w) = w := by
  rw [← four_tiles w]
  unfold reduceWord liftedBoxWord
  simp only [tiles_four]
  apply congrArg four
  funext i
  cases tiles w i <;> simp only [liftedBoxTile,reduceTile,reduce_liftedBoxCoordinate]

theorem liftedBoxWord_inside (B : Axis → Arc L) (w : Grid.Word L 4) (hw : insideWord B w) :
    insideWord (fun i => liftedBoxArc (B i)) (liftedBoxWord B w) ∧ degree (liftedBoxWord B w) = degree w := by
  have tile (A : Arc L) (t : Tile L) (ht : insideTile A t) : insideTile (liftedBoxArc A) (liftedBoxTile A t) := by
    have offset (x : Fin L) : (liftedBoxCoordinate A x - (liftedBoxArc A).start).val = (x-A.start).val := by
      rw [Fin.sub_val_of_le (by
        change A.start.val+(A.start-A.start).val ≤ A.start.val+(x-A.start).val
        rw [sub_self,Fin.val_zero,Nat.add_zero]
        omega)]
      change A.start.val+(x-A.start).val - (A.start.val+(A.start-A.start).val) = (x-A.start).val
      rw [sub_self,Fin.val_zero,Nat.add_zero,Nat.add_sub_cancel_left]
    cases t with
    | vertex x =>
      change (liftedBoxCoordinate A x - (liftedBoxArc A).start).val ≤ A.width
      rw [offset]
      exact ht
    | edge x =>
      change (liftedBoxCoordinate A x - (liftedBoxArc A).start).val+1 ≤ A.width
      rw [offset]
      exact ht
  constructor
  · apply (insideWord_fin4_iff_tiles _ _).mpr
    intro i
    rw [liftedBoxWord,tiles_four]
    exact tile _ _ ((insideWord_fin4_iff_tiles B w).mp hw i)
  · have same : dirs (liftedBoxWord B w) = dirs w := by
      ext i
      simp only [dirs,Finset.mem_filter,Finset.mem_univ,true_and,liftedBoxWord,tiles_four]
      cases tiles w i <;> rfl
    rw [degree_dirs,same,← degree_dirs]

omit [NeZero L] in
private theorem liftedBoxWord_update (B : Axis → Arc L) (t : Axis → Tile L) (i : Axis) (a : Tile L) :
    liftedBoxWord B (four (Function.update t i a)) =
      four (Function.update (fun j => liftedBoxTile (B j) (t j)) i (liftedBoxTile (B i) a)) := by
  simp only [liftedBoxWord,tiles_four]
  apply congrArg four
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

theorem liftedBoxWord_d (B : Axis → Arc L) (C : Chain (Grid.Word L 4))
    (inside : ∀ w ∈ C.support, insideWord B w) :
    recode (liftedBoxWord B) (d 4 C) = d 4 (recode (liftedBoxWord B) C) := by
  apply on_support ((recode (liftedBoxWord B)).comp (d 4)) ((d 4).comp (recode (liftedBoxWord B))) C
  intro w hw
  have hw' := (insideWord_fin4_iff_tiles B w).mp (inside w hw)
  obtain ⟨t,rfl⟩ : ∃ t, four t = w := ⟨tiles w,four_tiles w⟩
  simp only [tiles_four] at hw'
  rw [LinearMap.comp_apply,LinearMap.comp_apply,d_four,map_sum,recode_atom]
  change (∑ i, recode (liftedBoxWord B) (endTerms t i)) = d 4 (atom (four (fun j => liftedBoxTile (B j) (t j))))
  rw [d_four]
  apply Finset.sum_congr rfl
  intro i _
  cases h : t i with
  | vertex x => simp only [endTerms,h,liftedBoxTile,map_zero]
  | edge x =>
    have atEdge : insideTile (B i) (edge x) := h ▸ hw' i
    simp only [endTerms,h,liftedBoxTile,map_add,recode_atom,liftedBoxWord_update,liftedBoxCoordinate_succ _ _ atEdge]

theorem endpointComponentFilling_projected_lift (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) (evenS : even (graph L) (edgeBits S)) {τ : ℕ}
    (room : 2*τ+1 < L) (small : ¬Large (graph L) supDistance (τ+1) S) :
    let B := endpointBox (endpointComponentCentre C) τ (by omega)
    let F := endpointComponentFilling C τ (by omega)
    let G := recode (liftedBoxWord B) F
    G ∈ localChains (fun i => liftedBoxArc (B i)) 2 ∧
      d 4 G = recode (liftedBoxWord B) (bondMaskChain C) ∧
      recode (reduceWord (L := L)) G = F := by
  intro B F G
  obtain ⟨hF,bd⟩ := endpointComponentFilling_spec hL whole evenS room small
  refine ⟨?_,?_,?_⟩
  · intro w hw
    have hr : w ∈ (recode (liftedBoxWord B) F).support := hw
    obtain ⟨w₀,h₀,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hr)
    have h : w₀ ∈ F.support := h₀
    have cert := liftedBoxWord_inside B w₀ (hF h).1
    exact ⟨cert.1,cert.2.trans (hF h).2⟩
  · have comm := liftedBoxWord_d B F (fun w hw => (hF hw).1)
    rw [show d 4 F = bondMaskChain C from bd] at comm
    exact comm.symm
  · change (F.mapDomain (liftedBoxWord B)).mapDomain (reduceWord (L := L)) = F
    rw [← Finsupp.mapDomain_comp]
    have cancel : reduceWord (L := L) ∘ liftedBoxWord B = id := funext (reduce_liftedBoxWord B)
    rw [cancel,Finsupp.mapDomain_id]

theorem projected_lifted_filling_class_unique {P : ℕ} [NeZero P] (period : L ∣ P) (B : Axis → Arc P)
    (F G : TwoChain P) (hF : F.val ∈ localChains B 2) (hG : G.val ∈ localChains B 2)
    (same : d 4 F.val = d 4 G.val) :
    sectorClass (reduceTwoChain (L := L) F) = sectorClass (reduceTwoChain (L := L) G) := by
  have localSum : (F+G : TwoChain P).val ∈ localChains B 2 := Submodule.add_mem _ hF hG
  have closed : d 4 (F+G : TwoChain P).val = 0 := by
    change d 4 (F.val+G.val) = 0
    rw [map_add,same,ZModModule.add_self]
  have zero := reduced_local_cycle_class_zero period B (F+G) localSum closed
  have add_zero : sectorClass (reduceTwoChain (L := L) F) + sectorClass (reduceTwoChain (L := L) G) = 0 := by
    simpa only [sectorClass,map_add] using zero
  exact (add_eq_zero_iff_eq_neg.mp add_zero).trans (ZModModule.neg_eq_self _)

theorem endpointComponentFilling_class_of_lifted_box (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) (evenS : even (graph L) (edgeBits S)) {τ : ℕ}
    (room : 2*τ+1 < L) (small : ¬Large (graph L) supDistance (τ+1) S) (G : TwoChain (2*L))
    (hG : let B := endpointBox (endpointComponentCentre C) τ (by omega)
      G.val ∈ localChains (fun i => liftedBoxArc (B i)) 2 ∧
        d 4 G.val = recode (liftedBoxWord B) (bondMaskChain C)) :
    let F : TwoChain L := ⟨endpointComponentFilling C τ (by omega),fun w hw =>
      ((endpointComponentFilling_spec hL whole evenS room small).1 hw).2⟩
    sectorClass F = sectorClass (reduceTwoChain (L := L) G) := by
  intro F
  let B := endpointBox (endpointComponentCentre C) τ (by omega)
  obtain ⟨hF,bound,projects⟩ := endpointComponentFilling_projected_lift hL whole evenS room small
  let H : TwoChain (2*L) := ⟨recode (liftedBoxWord B) F.val,fun _ h => (hF h).2⟩
  have eq : reduceTwoChain (L := L) H = F := Subtype.ext projects
  rw [← eq]
  exact projected_lifted_filling_class_unique (dvd_mul_left L 2) _ H G hF hG.1 (bound.trans hG.2.symm)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayEndpointIntegerBox

-- P1 SOURCE PaperA.RelayIntegerCoverCoordinates block
/-
module

public import PaperA.RelayLiftedComponentChain

/-! Embed integer coordinates into a sufficiently large periodic cover.
Within the represented integer interval the cover has no wrapping edges. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast Fin.IntCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.Torus PaperA.Ising.StaticWinding

variable {L P : ℕ} [NeZero L] [NeZero P]

omit [NeZero L] in
theorem bounded_intCast_fin_value {z : ℤ} (lower : 0 ≤ z) (upper : z < P) :
    (((z : Fin P).val : ℕ) : ℤ) = z := by
  rw [Fin.val_intCast,Int.emod_eq_of_lt lower upper,Int.toNat_of_nonneg lower]

theorem reduceCoordinate_intCast_value (multiple : L ∣ P) (z : ℤ) :
    (reduceCoordinate (L := L) (z : Fin P)).val = (z % (L : ℤ)).toNat := by
  have hP : (P : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne P
  have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [reduceCoordinate,Fin.val_natCast,Fin.val_intCast]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ hP),
    Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr multiple),Int.toNat_of_nonneg (Int.emod_nonneg _ hL)]

theorem reduceCoordinate_intCast_lift (multiple : L ∣ P) (s : Vertex L → Axis → ℤ) (v : Vertex L) (j : Axis) :
    reduceCoordinate (L := L) (liftCoordinate s v j : Fin P) = v j := by
  apply Fin.ext
  rw [reduceCoordinate_intCast_value multiple,liftCoordinate,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (v j).isLt),Int.toNat_natCast]

def integerLiftChart (P : ℕ) [NeZero P] (s : Vertex L → Axis → ℤ) : Vertex L → Vertex P :=
  fun v i => (liftCoordinate s v i : Fin P)

theorem integerLiftChart_step (s : Vertex L → Axis → ℤ) (C : Finset (Bond L))
    (consistent : ConsistentBondLift C s)
    (bounds : ∀ e ∈ C, ∀ i,
      (0 ≤ liftCoordinate s (bondAnchor e).2 i ∧ liftCoordinate s (bondAnchor e).2 i < P) ∧
      (0 ≤ liftCoordinate s (forwardVertex (bondAnchor e).1 (bondAnchor e).2) i ∧
        liftCoordinate s (forwardVertex (bondAnchor e).1 (bondAnchor e).2) i < P)) :
    ∀ e ∈ C, integerLiftChart P s (forwardVertex (bondAnchor e).1 (bondAnchor e).2) =
      forwardVertex (bondAnchor e).1 (integerLiftChart P s (bondAnchor e).2) := by
  intro e he
  funext i
  let a := (bondAnchor e).2
  let d := (bondAnchor e).1
  have before := bounded_intCast_fin_value (P := P) (bounds e he i).1.1 (bounds e he i).1.2
  have after := bounded_intCast_fin_value (P := P) (bounds e he i).2.1 (bounds e he i).2.2
  have delta := consistent e he i
  change (((integerLiftChart P s a i).val : ℕ) : ℤ) = liftCoordinate s a i at before
  change (((integerLiftChart P s (forwardVertex d a) i).val : ℕ) : ℤ) = liftCoordinate s (forwardVertex d a) i at after
  change liftCoordinate s (forwardVertex d a) i - liftCoordinate s a i = if i=d then 1 else 0 at delta
  apply Fin.ext
  change (integerLiftChart P s (forwardVertex d a) i).val =
    (Function.update (integerLiftChart P s a) d (integerLiftChart P s a d+1) i).val
  by_cases eq : i = d
  · rw [ite_eq_left eq] at delta
    subst i
    rw [Function.update_self]
    rw [Fin.val_add_one_of_lt' (by have := (integerLiftChart P s (forwardVertex d a) d).isLt; omega)]
    omega
  · rw [ite_eq_right eq] at delta
    rw [Function.update_of_ne eq]
    omega

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayIntegerCoverCoordinates

-- P1 SOURCE PaperA.RelayLaneCutGeometry block
/-
module

public import PaperA.RelayLaneSweepScale

/-! In the lifted travel coordinate, the first station interval has an
interior region missed by all other stage boxes. The two remaining axes
have common cuts on the opposite side of the torus. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Torus
open PaperA.Ising.Torus PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def firstRelayStage (lane : Lane L) : Fin (lane.M+2) := ⟨1,by omega⟩

def firstTravelGap (lane : Lane L) : ℕ := stationOffset L lane.M 1

def parkOffset (lane : Lane L) : ℕ := 2*lane.rho+3*lane.b+1

omit [NeZero L] in
theorem stationOffset_mono_index (L M : ℕ) {i j : ℕ} (h : i ≤ j) :
    stationOffset L M i ≤ stationOffset L M j := by
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (min_le_min_right _ h)

theorem firstTravelGap_eq_stage (lane : Lane L) :
    firstTravelGap lane = stageCylinderGap lane (firstRelayStage lane) := by
  have nz := lane.stages_pos
  have middle : ¬((firstRelayStage lane).val = 0 ∨ (firstRelayStage lane).val = lane.M+1) := by
    change ¬(1 = 0 ∨ (1 : ℕ) = lane.M+1)
    omega
  rw [firstTravelGap,stageCylinderGap,ite_eq_right middle]
  change stationOffset L lane.M (0+1) = L / lane.M + if 0 < L % lane.M then 1 else 0
  rw [stationOffset_step,stationOffset_at_start,zero_add]

theorem firstTravelGap_le_period (lane : Lane L) : firstTravelGap lane ≤ L := by
  exact (stationOffset_mono_index L lane.M lane.stages_pos).trans
    (stationOffset_at_end L lane.M lane.stages_pos).le

theorem stageSweepBox_travel (lane : Lane L) (i : Fin (lane.M+2)) {τ budget : ℕ}
    (fits : LaneSweepFits lane τ budget) :
    let r := lane.rho+(τ+3)
    let B := stageSweepBox lane i τ (fits.room i)
    (B 2).start = (lane.a lane.f.travel + ((if i.val = 0 ∨ i.val = lane.M+1 then 0 else
      stationOffset L lane.M (i.val-1) : ℕ) : Fin L)) - (r : Fin L) ∧
    (B 2).width = (if i.val = 0 ∨ i.val = lane.M+1 then 0 else stageCylinderGap lane i) + 2*r := by
  intro r B
  have frame := (stageCylinderFrame_transverse lane.f).2.2
  change (stageCylinderCentre lane i (stageCylinderFrame lane.f 3) - (r : Fin L)) = _ ∧
    (if stageCylinderFrame lane.f 3 = stageCylinderDirection lane i then stageCylinderGap lane i else 0)+2*r = _
  rw [frame]
  by_cases boundary : i.val = 0 ∨ i.val = lane.M+1
  · simp only [stageCylinderCentre,stageCylinderDirection,boundary,ite_true,
      ite_eq_right lane.f.park_ne_travel.symm,Nat.cast_zero,add_zero,zero_add,and_self]
  · simp only [stageCylinderCentre,stageCylinderDirection,boundary,ite_false,ite_true,
      station,shift_at,shift_off lane.f.park_ne_travel.symm,and_self]

theorem stageSweepBox_park (lane : Lane L) (i : Fin (lane.M+2)) {τ budget : ℕ}
    (fits : LaneSweepFits lane τ budget) :
    let r := lane.rho+(τ+3)
    let B := stageSweepBox lane i τ (fits.room i)
    (B 0).start = (lane.a lane.f.park + ((if i.val = 0 ∨ i.val = lane.M+1 then 0 else parkOffset lane : ℕ) : Fin L)) -
      (r : Fin L) ∧
    (B 0).width = (if i.val = 0 ∨ i.val = lane.M+1 then parkOffset lane else 0)+2*r := by
  intro r B
  have frame := (stageCylinderFrame_transverse lane.f).1
  change (stageCylinderCentre lane i (stageCylinderFrame lane.f 1) - (r : Fin L)) = _ ∧
    (if stageCylinderFrame lane.f 1 = stageCylinderDirection lane i then stageCylinderGap lane i else 0)+2*r = _
  rw [frame]
  by_cases boundary : i.val = 0 ∨ i.val = lane.M+1
  · simp only [stageCylinderCentre,stageCylinderDirection,stageCylinderGap,boundary,ite_true,
      parkOffset,Nat.cast_zero,add_zero,and_self]
  · simp only [stageCylinderCentre,stageCylinderDirection,boundary,ite_false,station,shift_at,
      shift_off lane.f.park_ne_travel,ite_eq_right lane.f.park_ne_travel,parkOffset,zero_add,and_self]

theorem stageSweepBox_spectator (lane : Lane L) (i : Fin (lane.M+2)) {τ budget : ℕ}
    (fits : LaneSweepFits lane τ budget) :
    let r := lane.rho+(τ+3)
    let B := stageSweepBox lane i τ (fits.room i)
    (B 1).start = lane.a lane.f.spectator - (r : Fin L) ∧ (B 1).width = 2*r := by
  intro r B
  change (stageCylinderCentre lane i (stageCylinderFrame lane.f 2) - (r : Fin L)) = _ ∧
    (if stageCylinderFrame lane.f 2 = stageCylinderDirection lane i then stageCylinderGap lane i else 0)+2*r = _
  rw [(stageCylinderFrame_transverse lane.f).2.1]
  by_cases boundary : i.val = 0 ∨ i.val = lane.M+1
  · simp only [stageCylinderCentre,stageCylinderDirection,boundary,ite_true,
      ite_eq_right lane.f.spectator_ne_park,zero_add,and_self]
  · simp only [stageCylinderCentre,stageCylinderDirection,boundary,ite_false,station,
      shift_off lane.f.spectator_ne_travel,shift_off lane.f.spectator_ne_park,
      ite_eq_right lane.f.spectator_ne_travel,zero_add,and_self]

theorem stageSweepBox_other_travel_cut (lane : Lane L) {τ budget : ℕ} (fits : LaneSweepFits lane τ budget)
    {q : ℕ} (after : lane.rho+(τ+3) < q) (before : q+(lane.rho+(τ+3)) < firstTravelGap lane)
    (i : Fin (lane.M+2)) (different : i ≠ firstRelayStage lane) :
    ¬(stageSweepBox lane i τ (fits.room i) 2).contains (lane.a lane.f.travel + (q : Fin L)) := by
  let r := lane.rho+(τ+3)
  let a := lane.a lane.f.travel
  change r < q at after
  change q+r < firstTravelGap lane at before
  have hx := firstTravelGap_le_period lane
  intro h
  change (a+(q : Fin L) - (stageSweepBox lane i τ (fits.room i) 2).start).val ≤
    (stageSweepBox lane i τ (fits.room i) 2).width at h
  rw [(stageSweepBox_travel lane i fits).1,(stageSweepBox_travel lane i fits).2] at h
  by_cases boundary : i.val = 0 ∨ i.val = lane.M+1
  · simp only [boundary,ite_true,Nat.cast_zero,add_zero,zero_add] at h
    have diff : a+(q : Fin L)-(a-(r : Fin L)) = ((q+r : ℕ) : Fin L) := by push_cast; abel
    rw [diff,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at h
    exact (by omega : False)
  · simp only [boundary,ite_false] at h
    let z := stationOffset L lane.M (i.val-1)
    have nonzero : i.val ≠ 0 := fun h => boundary (.inl h)
    have nonlast : i.val ≠ lane.M+1 := fun h => boundary (.inr h)
    have notOne : i.val ≠ 1 := fun h => different (Fin.ext h)
    have iz := i.isLt
    have zg : z+stageCylinderGap lane i ≤ L := by
      have step := stationOffset_step L lane.M (i.val-1)
      have upper := stationOffset_mono_index L lane.M (show i.val-1+1 ≤ lane.M by omega)
      rw [stationOffset_at_end L lane.M lane.stages_pos,step] at upper
      simpa only [z,stageCylinderGap,boundary,ite_false] using upper
    have zl : firstTravelGap lane ≤ z :=
      stationOffset_mono_index L lane.M (by omega : 1 ≤ i.val-1)
    have diff : a+(q : Fin L)-(a+(z : Fin L)-(r : Fin L)) = (q : Fin L) - ((z-r : ℕ) : Fin L) := by
      rw [Arc.cast_diff (by omega : r ≤ z)]
      abel
    have qLT : q < L := by omega
    have wLT : z-r < L := by
      have : 0 < r := by dsimp [r]; omega
      omega
    change (a+(q : Fin L)-(a+(z : Fin L)-(r : Fin L))).val ≤ stageCylinderGap lane i+2*r at h
    rw [diff,Fin.val_sub,Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt qLT,Nat.mod_eq_of_lt wLT,
      Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem stageSweepBox_park_cut (lane : Lane L) {τ budget : ℕ} (fits : LaneSweepFits lane τ budget)
    (room : parkOffset lane+(lane.rho+(τ+3)) < L/2) (i : Fin (lane.M+2)) :
    ¬(stageSweepBox lane i τ (fits.room i) 0).contains (lane.a lane.f.park + ((L/2 : ℕ) : Fin L)) := by
  let a := lane.a lane.f.park
  let r := lane.rho+(τ+3)
  let p := parkOffset lane
  change p+r < L/2 at room
  intro h
  change (a+((L/2 : ℕ) : Fin L)-(stageSweepBox lane i τ (fits.room i) 0).start).val ≤
    (stageSweepBox lane i τ (fits.room i) 0).width at h
  rw [(stageSweepBox_park lane i fits).1,(stageSweepBox_park lane i fits).2] at h
  by_cases boundary : i.val = 0 ∨ i.val = lane.M+1
  · simp only [boundary,ite_true,Nat.cast_zero,add_zero] at h
    have eq : a+((L/2 : ℕ) : Fin L)-(a-(r : Fin L)) = ((L/2+r : ℕ) : Fin L) := by push_cast; abel
    rw [eq,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at h
    exact (by omega : False)
  · simp only [boundary,ite_false,zero_add] at h
    have eq : a+((L/2 : ℕ) : Fin L)-(a+(p : Fin L)-(r : Fin L)) = ((L/2-p+r : ℕ) : Fin L) := by
      calc
        _ = ((L/2 : ℕ) : Fin L) - (p : Fin L) + (r : Fin L) := by abel
        _ = _ := by rw [← Arc.cast_diff (by omega : p ≤ L/2),← Nat.cast_add]
    change (a+((L/2 : ℕ) : Fin L)-(a+(p : Fin L)-(r : Fin L))).val ≤ 2*r at h
    rw [eq,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem stageSweepBox_spectator_cut (lane : Lane L) {τ budget : ℕ} (fits : LaneSweepFits lane τ budget)
    (room : lane.rho+(τ+3) < L/2) (i : Fin (lane.M+2)) :
    ¬(stageSweepBox lane i τ (fits.room i) 1).contains (lane.a lane.f.spectator + ((L/2 : ℕ) : Fin L)) := by
  let r := lane.rho+(τ+3)
  let a := lane.a lane.f.spectator
  change r < L/2 at room
  intro h
  change (a+((L/2 : ℕ) : Fin L)-(stageSweepBox lane i τ (fits.room i) 1).start).val ≤
    (stageSweepBox lane i τ (fits.room i) 1).width at h
  rw [(stageSweepBox_spectator lane i fits).1,(stageSweepBox_spectator lane i fits).2] at h
  have eq : a+((L/2 : ℕ) : Fin L)-(a-(r : Fin L)) = ((L/2+r : ℕ) : Fin L) := by push_cast; abel
  rw [eq,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at h
  omega

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLaneCutGeometry

-- P1 SOURCE PaperA.RelayLaneEndpointCaps block
/-
module

public import PaperA.RelayEndpointFillingSum
public import PaperA.RelayLaneScanChain

/-! Close the actual lane face chain with the two sums of endpoint
fillings. The combined endpoint contribution stays near the active tubes. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.PauliQuotient PaperA.Relay.Tube PaperA.Relay.Marked
open PaperA.Relay.Exchange PaperA.Relay.Density PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def laneExchangeNeighborhood (lane : Lane L) (τ : ℕ) : Set (Vertex L) :=
  {v | ∃ i : Fin (lane.M+2), v ∈ neighbourhood (lane.activeTubes i.val) (τ+3)}

theorem laneStageExchangeMask_inside (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) {u : LaneTuple lane}
    (dom : lane.densityDomain τ u) (i : Fin (lane.M+2)) :
    ∀ e ∈ laneStageExchangeMask lane u i, Inside (graph L) (laneExchangeNeighborhood lane τ) e := by
  let t := lane.run i.val u
  let P := (t.1,t.2 i)
  have ran := lane_run_has_types lane hL cut gap u ⟨dom.1,dom.2.1⟩ i.val (by omega) (fun j _ => dom.2.2.1 j)
  obtain ⟨active,A,B,ex⟩ := stageCylinder_transverse_pair lane hL cut gap i (P := P)
    ran.1.1 (ran.1.2 i) (dom.2.2.1 i)
  let U := tube lane.f.long lane.rho (stageCylinderCentre lane i)
  let W := tube lane.f.long lane.rho (shift (stageCylinderDirection lane i) (stageCylinderGap lane i)
    (stageCylinderCentre lane i))
  have act : lane.activeTubes i.val = U ∪ W := active
  have splitMask : laneStageExchangeMask lane u i = Exchange.selected (graph L) P U ∪ Exchange.selected (graph L) P W := by
    change Exchange.selected (graph L) P (lane.activeTubes i.val) = _
    rw [act]
    unfold Exchange.selected
    ext e
    rw [touching_union]
    simp only [Finset.mem_union]
  intro e he
  rcases Finset.mem_union.mp (splitMask ▸ he) with hU | hW
  · apply (ex.leftInside e hU).mono
    rintro v ⟨a,ha,hv⟩
    exact ⟨i,a,act.symm ▸ (Or.inl ha : a ∈ U ∪ W),hv⟩
  · apply (ex.rightInside e hW).mono
    rintro v ⟨a,ha,hv⟩
    exact ⟨i,a,act.symm ▸ (Or.inr ha : a ∈ U ∪ W),hv⟩

theorem laneEndpointXor_inside (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) {u : LaneTuple lane} (dom : lane.densityDomain τ u) :
    ∀ e ∈ scanDifference u.1 (lane.run (lane.M+2) u).1, Inside (graph L) (laneExchangeNeighborhood lane τ) e := by
  intro e he
  by_contra outside
  have absent (i : Fin (lane.M+2)) : e ∉ laneStageExchangeMask lane u i :=
    fun hm => outside (laneStageExchangeMask_inside lane hL cut gap dom i e hm)
  have agrees (n : ℕ) (bound : n ≤ lane.M+2) : e ∈ (lane.run n u).1 ↔ e ∈ u.1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin (lane.M+2) := ⟨n,by omega⟩
      have step := lane_run_stage_first lane u i
      change (lane.run (n+1) u).1 = scanDifference (lane.run n u).1 (laneStageExchangeMask lane u i) at step
      rw [step]
      simp only [scanDifference,Finset.mem_symmDiff,absent i,not_false_eq_true,and_true,false_and,or_false]
      exact ih (by omega)
  simp only [scanDifference,Finset.mem_symmDiff,agrees _ le_rfl] at he
  tauto

def endpointTwoChain (hL : 5 ≤ L) (S : Finset (Bond L)) (evenS : even (graph L) (edgeBits S))
    {τ : ℕ} (room : 2*τ+1 < L) (small : ¬Large (graph L) supDistance (τ+1) S) : TwoChain L :=
  ⟨endpointFillingSum S τ (by omega),(endpointFillingSum_spec hL S evenS room small).1⟩

def goodLanePhaseFillings (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) {u : LaneTuple lane} (dom : lane.densityDomain τ u) :
    TwoChain L × TwoChain L :=
  let states := good_endpoints_small_even lane hL cut gap dom
  (endpointTwoChain hL u.1 states.1.1 (by omega) states.1.2,
    endpointTwoChain hL (lane.run (lane.M+2) u).1 states.2.1 (by omega) states.2.2)

theorem goodLanePhaseFillings_closed (lane : Lane L) (hL : 5 ≤ L) {τ budget : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ budget)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u) :
    let F := goodLanePhaseFillings lane hL cut gap dom
    d 4 (F.1 + faceWordTwoChain hL (laneFaceWord lane hL fits u) + F.2 : TwoChain L).val = 0 := by
  intro F
  obtain ⟨⟨evenS,smallS⟩,⟨evenT,smallT⟩⟩ := good_endpoints_small_even lane hL cut gap dom
  let T := (lane.run (lane.M+2) u).1
  have start : d 4 F.1.val = bondMaskChain u.1 :=
    (endpointFillingSum_spec hL u.1 evenS (by omega : 2*τ+1 < L) smallS).2
  have finish : d 4 F.2.val = bondMaskChain T :=
    (endpointFillingSum_spec hL T evenT (by omega : 2*τ+1 < L) smallT).2
  change d 4 (F.1.val + (faceWordTwoChain hL (laneFaceWord lane hL fits u)).val + F.2.val) = 0
  rw [map_add,map_add,start,finish,laneFaceWord_cubical_boundary lane hL cut gap fits dom]
  change bondMaskChain u.1 + (bondMaskChain T + bondMaskChain u.1) + bondMaskChain T = 0
  calc
    _ = (bondMaskChain u.1 + bondMaskChain u.1) + (bondMaskChain T + bondMaskChain T) := by ac_rfl
    _ = _ := by rw [ZModModule.add_self,ZModModule.add_self,add_zero]

theorem goodLanePhaseFillings_anchors_near_tubes (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) {u : LaneTuple lane} (dom : lane.densityDomain τ u) :
    let F := goodLanePhaseFillings lane hL cut gap dom
    ∀ w ∈ (F.1 + F.2 : TwoChain L).val.support, baseOf w ∈ neighbourhood (laneExchangeNeighborhood lane τ) (2*τ) := by
  intro F w member
  obtain ⟨⟨evenS,smallS⟩,⟨evenT,smallT⟩⟩ := good_endpoints_small_even lane hL cut gap dom
  exact endpointFillingSum_change_anchor_near_band hL (by omega : 2*τ+1 < L) evenS evenT smallS smallT
    (laneEndpointXor_inside lane hL cut gap dom) w member

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLaneEndpointCaps

-- P1 SOURCE PaperA.RelayLaneLogicalPhase block
/-
module

public import PaperA.RelayConcretePhaseCuts

/-! The closed actual lane chain is the longitudinal/travel membrane
class. Endpoint identification with a filling field is the input needed
to evaluate its sign. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem recode_axis_grade (f : Equiv.Perm Axis) {q : ℕ} {C : Chain (Grid.Word L 4)} (hc : C ∈ grade q) :
    recode (axisWordEquiv f) C ∈ grade q := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  exact (axisWordEquiv_degree f v).trans (hc hv)

theorem recode_inverse_shift_grade (s : Vertex L) {q : ℕ} {C : Chain (Grid.Word L 4)} (hc : C ∈ grade q) :
    recode (shiftWordEquiv s).symm C ∈ grade q := by
  have inv : (shiftWordEquiv s).symm = shiftWordEquiv (-s) := by
    apply Equiv.ext
    intro w
    rfl
  rw [inv]
  exact shift_native_grade (-s) hc

theorem coordinateMembraneClass_grade_cycle (I : MembraneDirection) :
    coordinateMembraneClass (L := L) I ∈ grade 2 ∧ d 4 (coordinateMembraneClass (L := L) I) = 0 := by
  have degree2 : degree (membraneRepresentative (L := L) I.val) = 2 := by
    simpa [degree_dirs,membraneRepresentative] using I.property
  have atom2 := grade_atom (membraneRepresentative (L := L) I.val)
  rw [degree2] at atom2
  exact ⟨torusP_grade atom2,torusP_cycle _ _⟩

def physicalTravelMembrane (frame : Equiv.Perm Axis) (s : Vertex L) : TwoChain L :=
  let C := coordinateMembraneClass (L := L) longitudinalTravelAxes
  ⟨recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm C),
    recode_axis_grade frame (recode_inverse_shift_grade s (coordinateMembraneClass_grade_cycle _).1)⟩

theorem physicalTravelMembrane_closed (frame : Equiv.Perm Axis) (s : Vertex L) :
    d 4 (physicalTravelMembrane frame s).val = 0 := by
  change d 4 (recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm (coordinateMembraneClass _))) = 0
  rw [← axisWordEquiv_d,← shiftWordEquiv_inverse_d,(coordinateMembraneClass_grade_cycle longitudinalTravelAxes).2,
    map_zero,map_zero]

def laneLogicalMembrane (lane : Lane L) (τ : ℕ) (hL : 5 ≤ L) (kind : PauliKind) : logicalKernel hL := by
  let frame := stageCylinderFrame lane.f
  let s := lanePhaseTranslation lane τ
  let F := physicalTravelMembrane frame s
  have zero : sectorBoundary hL (sectorClass F) = 0 :=
    (boundaryOnTwoChains_zero_iff hL F).2 (physicalTravelMembrane_closed frame s)
  refine ⟨placeSector kind (sectorClass F) 0,?_⟩
  cases kind with
  | z => exact ⟨zero,map_zero _⟩
  | x => exact ⟨map_zero _,zero⟩

theorem sectorClass_eq_of_travel_coefficients (frame : Equiv.Perm Axis) (s : Vertex L) (C : TwoChain L)
    (closed : d 4 C.val = 0)
    (coeff : ∀ I, framedCutCoefficient frame s I C.val = if I = longitudinalTravelAxes then 1 else 0) :
    sectorClass C = sectorClass (physicalTravelMembrane frame s) := by
  let D := coordinateMembraneClass (L := L) longitudinalTravelAxes
  let W := recode (shiftWordEquiv s) (recode (axisWordEquiv frame.symm) C.val)
  let F := physicalTravelMembrane frame s
  have grd : W ∈ grade 2 := shift_native_grade s (recode_axis_grade frame.symm C.property)
  have dClosed : d 4 D = 0 := (coordinateMembraneClass_grade_cycle longitudinalTravelAxes).2
  have Dg : D ∈ grade 2 := (coordinateMembraneClass_grade_cycle longitudinalTravelAxes).1
  have wClosed : d 4 W = 0 := by
    dsimp only [W]
    rw [← shiftWordEquiv_d,← axisWordEquiv_d,closed,map_zero,map_zero]
  have idD : torusP 4 D = D := torusP_idempotent 4 _
  have same : torusP 4 W = torusP 4 D := by
    rw [torusP_twoChain_expansion W grd, torusP_twoChain_expansion D Dg]
    apply Finset.sum_congr rfl
    intro I _
    change (framedCutCoefficient frame s I C.val) • coordinateMembraneClass I = _
    rw [coeff,idD,coordinateMembraneClass_coefficient]
    by_cases h : I = longitudinalTravelAxes
    · subst I
      rfl
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  obtain ⟨g,g3,bd⟩ := (torusP_eq_iff_boundary_of_cycles grd Dg wClosed dClosed).mp same
  let gi := recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm g)
  have g3' : gi ∈ grade 3 := recode_axis_grade frame (recode_inverse_shift_grade s g3)
  have fill : d 4 gi = C.val+F.val := by
    dsimp only [gi]
    rw [← axisWordEquiv_d,← shiftWordEquiv_inverse_d,bd,map_add,map_add]
    change recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm
      (recode (shiftWordEquiv s) (recode (axisWordEquiv frame.symm) C.val))) + F.val = _
    have unframe := recode_axis_inverse frame.symm C.val
    simp only [Equiv.symm_symm] at unframe
    rw [recode_shift_inverse,unframe]
  let J : grade (L := L) (n := 4) 3 := ⟨gi,g3'⟩
  have eq : C+F = (⟨d 4 J.val,d_grade J.property⟩ : TwoChain L) := Subtype.ext fill.symm
  have cancel : sectorClass C + sectorClass F = 0 := by
    change (cubeBoundaries L).mkQ C + (cubeBoundaries L).mkQ F = 0
    rw [← map_add,eq]
    exact sectorClass_cube_boundary J
  exact (add_eq_zero_iff_eq_neg.mp cancel).trans (ZModModule.neg_eq_self _)

theorem closedLaneChain_eq_travel_membrane (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u)
    (travelRoom : 2*laneCutRadius lane τ+1 < firstTravelGap lane)
    (parkRoom : parkOffset lane + laneCutRadius lane τ < L/2) :
    let F := goodLanePhaseFillings lane hL cut gap dom
    sectorClass (F.1 + faceWordTwoChain hL (laneFaceWord lane hL fits u) + F.2) =
      sectorClass (physicalTravelMembrane (stageCylinderFrame lane.f) (lanePhaseTranslation lane τ)) :=
  sectorClass_eq_of_travel_coefficients _ _ _ (goodLanePhaseFillings_closed lane hL cut gap fits dom)
    (closedLaneChain_framed_coefficients lane hL cut gap fits dom (concreteLanePhaseCutData lane fits travelRoom parkRoom))

theorem laneNativeWord_sign_of_endpoint_classes (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u)
    (travelRoom : 2*laneCutRadius lane τ+1 < firstTravelGap lane)
    (parkRoom : parkOffset lane + laneCutRadius lane τ < L/2)
    (kind : PauliKind) (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2)
    (start : Syndrome (L := L)) (unchanged : SectorClass L)
    (detect : χ (laneLogicalMembrane lane τ hL kind) = 1)
    (first : (base start).val = placeSector kind (sectorClass (goodLanePhaseFillings lane hL cut gap dom).1) unchanged)
    (last : (base (endState hL start (laneNativeWord lane hL fits u kind))).val =
      placeSector kind (sectorClass (goodLanePhaseFillings lane hL cut gap dom).2) unchanged) :
    signProduct hL base χ start (laneNativeWord lane hL fits u kind) = -1 := by
  have membrane := closedLaneChain_eq_travel_membrane lane hL cut gap fits dom travelRoom parkRoom
  apply signProduct_eq_neg_one_of_closed_class hL base χ start _ _ detect
  rw [first,last,← nativeFaceWord_lane,nativeFaceWord_applied_class,placeSector_add,placeSector_add,add_zero,ZModModule.add_self]
  change placeSector kind (sectorClass (goodLanePhaseFillings lane hL cut gap dom).1 + _ + _) 0 =
    placeSector kind (sectorClass (physicalTravelMembrane (stageCylinderFrame lane.f) (lanePhaseTranslation lane τ))) 0
  congr 1

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLaneLogicalPhase

-- P1 SOURCE PaperA.RelayLanePhaseCoefficients block
/-
module

public import PaperA.RelayLanePhaseSupport
public import PaperA.RelayTravelStageOddCut

/-! Sum the six double-cut coefficients for the closed lane chain. Cut
placement is expressed as finite geometric conditions on the actual boxes. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.PauliQuotient PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def framedCutCoefficient (frame : Equiv.Perm Axis) (s : Vertex L) (I : MembraneDirection) :
    Chain (Grid.Word L 4) →ₗ[ZMod 2] ZMod 2 :=
  (Finsupp.lapply (membraneRepresentative I.val)).comp
    ((torusP 4).comp ((recode (shiftWordEquiv s)).comp (recode (axisWordEquiv frame.symm))))

theorem framedCutCoefficient_eq_card (frame : Equiv.Perm Axis) (s : Vertex L) (I : MembraneDirection)
    (C : Chain (Grid.Word L 4)) : framedCutCoefficient frame s I C =
      ((doubleCutFaces I (recode (shiftWordEquiv s) (recode (axisWordEquiv frame.symm) C))).card : ZMod 2) :=
  membrane_coefficient_eq_doubleCut _ _

structure LanePhaseCutData (lane : Lane L) (τ budget : ℕ) (fits : LaneSweepFits lane τ budget)
    (relay : Fin (lane.M+2)) (m : ℕ) (s : Vertex L) : Prop where
  interior_start : relay.val ≠ 0
  interior_end : relay.val ≠ lane.M+1
  after_first_tube : 2*(lane.rho+(τ+3)) ≤ m
  before_second_tube : m < stageCylinderGap lane relay
  travel_shift : s 3 = closingCoordinate - ((stageSweepBox lane relay τ (fits.room relay) 2).start + (m : Fin L))
  other_stages_miss_travel : ∀ i : Fin (lane.M+2), i ≠ relay →
    ¬(stageSweepBox lane i τ (fits.room i) 2).contains (closingCoordinate - s 3)
  all_stages_miss_park : ∀ i : Fin (lane.M+2),
    ¬(stageSweepBox lane i τ (fits.room i) 0).contains (closingCoordinate - s 1)
  all_stages_miss_spectator : ∀ i : Fin (lane.M+2),
    ¬(stageSweepBox lane i τ (fits.room i) 1).contains (closingCoordinate - s 2)
  endpoint_anchors_miss : ∀ (j : Fin 3) (v : Vertex L), v ∈ neighbourhood (laneExchangeNeighborhood lane τ) (2*τ) →
    v (stageCylinderFrame lane.f j.succ) ≠ closingCoordinate - s j.succ

theorem membrane_other_axis (I : MembraneDirection) (hne : I ≠ longitudinalTravelAxes) :
    (1 : Axis) ∈ I.val ∨ (2 : Axis) ∈ I.val := by
  by_contra absent
  have one : (1 : Axis) ∉ I.val := fun hm => absent (.inl hm)
  have two : (2 : Axis) ∉ I.val := fun hm => absent (.inr hm)
  have sub : I.val ⊆ longitudinalTravelAxes.val := by
    intro i hi
    fin_cases i
    · decide
    · exact (one hi).elim
    · exact (two hi).elim
    · decide
  exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le sub (by rw [I.property,longitudinalTravelAxes.property])))

theorem laneStage_framedCutCoefficient_zero (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u) (i : Fin (lane.M+2))
    (I : MembraneDirection) (s : Vertex L) (j : Fin 3) (axis : j.succ ∈ I.val)
    (avoid : ¬(stageSweepBox lane i τ (fits.room i) j).contains (closingCoordinate - s j.succ)) :
    framedCutCoefficient (stageCylinderFrame lane.f) s I
      (faceWordTwoChain hL (stageWordOnTuple lane hL fits u i)).val = 0 := by
  rw [framedCutCoefficient_eq_card, cylinder_shiftedDoubleCut_absent _
    (laneStage_chain_in_product lane hL cut gap fits dom i) I s j axis avoid]
  simp

theorem goodLanePhaseFillings_coefficient_zero (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) {u : LaneTuple lane} (dom : lane.densityDomain τ u)
    (I : MembraneDirection) (s : Vertex L) (j : Fin 3) (axis : j.succ ∈ I.val)
    (avoid : ∀ v ∈ neighbourhood (laneExchangeNeighborhood lane τ) (2*τ),
      v (stageCylinderFrame lane.f j.succ) ≠ closingCoordinate-s j.succ) :
    let F := goodLanePhaseFillings lane hL cut gap dom
    framedCutCoefficient (stageCylinderFrame lane.f) s I (F.1 + F.2 : TwoChain L).val = 0 := by
  intro F
  let frame := stageCylinderFrame lane.f
  let Q := (F.1+F.2 : TwoChain L).val
  have none : doubleCutFaces I (recode (shiftWordEquiv s) (recode (axisWordEquiv frame.symm) Q)) = ∅ := by
    apply shiftedDoubleCut_absent_of_anchor _ _ _ axis
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    rw [framed_baseOf]
    exact avoid _ (goodLanePhaseFillings_anchors_near_tubes lane hL cut gap dom v hv)
  rw [framedCutCoefficient_eq_card,none]
  simp

set_option maxHeartbeats 850000 in
theorem closedLaneChain_framed_coefficients (lane : Lane L) (hL : 5 ≤ L) {τ budget : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ budget)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u) {relay : Fin (lane.M+2)} {m : ℕ} {s : Vertex L}
    (geometry : LanePhaseCutData lane τ budget fits relay m s) (I : MembraneDirection) :
    let F := goodLanePhaseFillings lane hL cut gap dom
    framedCutCoefficient (stageCylinderFrame lane.f) s I
      (F.1 + faceWordTwoChain hL (laneFaceWord lane hL fits u) + F.2 : TwoChain L).val =
      if I = longitudinalTravelAxes then 1 else 0 := by
  intro F
  let frame := stageCylinderFrame lane.f
  let C := framedCutCoefficient frame s I
  let W := faceWordTwoChain hL (laneFaceWord lane hL fits u)
  have reordering : F.1+W+F.2 = W+(F.1+F.2) := by abel
  change C (F.1+W+F.2 : TwoChain L).val = _
  rw [reordering]
  change C (W.val + (F.1+F.2 : TwoChain L).val) = _
  rw [map_add]
  have capZero (j : Fin 3) (member : j.succ ∈ I.val) : C (F.1+F.2 : TwoChain L).val = 0 :=
    goodLanePhaseFillings_coefficient_zero lane hL cut gap dom I s j member (geometry.endpoint_anchors_miss j)
  have stageZero (i : Fin (lane.M+2)) (j : Fin 3) (member : j.succ ∈ I.val)
      (avoid : ¬(stageSweepBox lane i τ (fits.room i) j).contains (closingCoordinate - s j.succ)) :
      C (faceWordTwoChain hL (stageWordOnTuple lane hL fits u i)).val = 0 :=
    laneStage_framedCutCoefficient_zero lane hL cut gap fits dom i I s j member avoid
  have stages : C W.val = ∑ i, C (faceWordTwoChain hL (stageWordOnTuple lane hL fits u i)).val := by
    unfold W
    rw [laneFaceWord_twoChain]
    change C ((grade (L := L) (n := 4) 2).subtype (∑ i, faceWordTwoChain hL (stageWordOnTuple lane hL fits u i))) = _
    rw [map_sum,map_sum]
    rfl
  rw [stages]
  by_cases same : I = longitudinalTravelAxes
  · have j : (2 : Fin 3).succ ∈ I.val := same.symm ▸ (by decide : (2 : Fin 3).succ ∈ longitudinalTravelAxes.val)
    rw [capZero 2 j,add_zero,ite_eq_left same,Finset.sum_eq_single relay]
    · change framedCutCoefficient frame s I (faceWordTwoChain hL (stageWordOnTuple lane hL fits u relay)).val = 1
      rw [same,framedCutCoefficient_eq_card]
      exact relayStage_travel_doubleCut_odd lane hL cut gap fits dom relay geometry.interior_start geometry.interior_end
        m geometry.after_first_tube geometry.before_second_tube s geometry.travel_shift
    · intro i _ ne
      exact stageZero i 2 j (geometry.other_stages_miss_travel i ne)
    · exact fun impossible => (impossible (Finset.mem_univ _)).elim
  · rw [ite_eq_right same]
    obtain j | j := membrane_other_axis I same
    · rw [capZero 0 j,add_zero]
      exact Finset.sum_eq_zero (fun i _ => stageZero i 0 j (geometry.all_stages_miss_park i))
    · rw [capZero 1 j,add_zero]
      exact Finset.sum_eq_zero (fun i _ => stageZero i 1 j (geometry.all_stages_miss_spectator i))

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLanePhaseCoefficients

-- P1 SOURCE PaperA.RelayLanePhaseSupport block
/-
module

public import PaperA.RelayLaneEndpointCaps
public import PaperA.RelayCylinderLongitudinalCut

/-! Every face of the actual stage chain is confined to its cylinder.
A translated cut outside such a cylinder contributes no faces. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.PauliQuotient PaperA.PauliSlabFilling
open PaperA.Relay.Tube PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

theorem framedCylinderFaceWord_chain_in_product (hL : 5 ≤ L) (frame : Equiv.Perm Axis)
    (origin : Vertex L) (o₀ o p : Fin L) (j k : ℕ) (hj : j < L) (hk : k < L) (tail : Fin 1 → Arc L)
    (E : Finset (Bond L)) (S : Fin L → Chain (Grid.Word L 3)) (H : ℕ)
    (input : CylinderSweepInput o p j k hj hk tail (framedMaskChain frame E) S H) :
    let w := framedCylinderFaceWord frame origin o₀ o p j k E S
    recode (axisWordEquiv frame.symm) (faceWordTwoChain hL w).val ∈
      productChains (cylinderProduct (leadingArc o j hj (leadingArc p k hk tail))) 2 := by
  intro w
  let base := cylinderFaceWord (origin ∘ frame) o₀ o p j k (framedMaskChain frame E) S
  change recode (axisWordEquiv frame.symm) (recode faceKey (faceWordChain (base.map (relabelFaceSlot frame)))) ∈ _
  rw [relabelFaceWord_lift hL,recode_axis_inverse]
  have lifted := input.layers_word_lift hL (origin ∘ frame) o₀ L
  change recode faceKey (faceWordChain base) = completedCylinder o₀ o p j k (framedMaskChain frame E) S L at lifted
  rw [lifted]
  exact input.completed_in_product _ _

theorem parallelTubeNativeFaceWord_chain_in_product (hL : 5 ≤ L) (f : Directions) (a : Vertex L)
    {dir : Axis} (transverse : dir ≠ f.long) (frame : Equiv.Perm Axis) (frameLong : frame 0 = f.long)
    {P : Finset (Bond L) × Finset (Bond L)} {A B : Set (Vertex L)} {ρ g τ : ℕ}
    (room : g+2*(ρ+(τ+3))+1 < L)
    (ex : TubeExchange P (tube f.long ρ a) (tube f.long ρ (shift dir g a)) A B τ (Pi.single f.long 1))
    (phys₁ : physical (edgeBits P.1)) (phys₂ : physical (edgeBits P.2)) (o₀ : Fin L) :
    let box := tubeScanBox a (ρ+(τ+3)) g dir frame (by omega)
    let E := Exchange.selected (graph L) P (tube f.long ρ a ∪ tube f.long ρ (shift dir g a))
    let w := parallelTubeNativeFaceWord hL f a dir frame o₀ ρ g τ room E
    recode (axisWordEquiv frame.symm) (faceWordTwoChain hL w).val ∈ productChains (cylinderProduct box) 2 := by
  intro box E w
  let S := fun x => transverseSection (framedMaskChain frame (parallelTubeConnector hL f a (ρ+(τ+3)) E x)) x
  have input := parallelTube_sweep_input hL f a transverse frame frameLong room ex phys₁ phys₂
  have result := framedCylinderFaceWord_chain_in_product hL frame a o₀
    (box 0).start (box 1).start (box 0).width (box 1).width (box 0).width_lt (box 1).width_lt
    (fun _ => box 2) E S _ input
  rw [← tubeScanBox_decompose box] at result
  exact result

set_option maxHeartbeats 850000 in
theorem laneStage_chain_in_product (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u) (i : Fin (lane.M+2)) :
    let frame := stageCylinderFrame lane.f
    let P := stageSweepBox lane i τ (fits.room i)
    let w := stageWordOnTuple lane hL fits u i
    recode (axisWordEquiv frame.symm) (faceWordTwoChain hL w).val ∈ productChains (cylinderProduct P) 2 := by
  intro frame P w
  let t := lane.run i.val u
  let a := stageCylinderCentre lane i
  have ran := lane_run_has_types lane hL cut gap u ⟨dom.1,dom.2.1⟩ i.val (by omega) (fun j _ => dom.2.2.1 j)
  obtain ⟨active,U,V,ex⟩ := stageCylinder_transverse_pair lane hL cut gap i (P := (t.1,t.2 i))
    ran.1.1 (ran.1.2 i) (dom.2.2.1 i)
  have result := parallelTubeNativeFaceWord_chain_in_product hL lane.f a (stageCylinderDirection_ne_long lane i) frame
    (stageCylinderFrame_long lane.f) (fits.room i) ex ran.1.1 (ran.1.2 i) (lane.a lane.f.long)
  change recode (axisWordEquiv frame.symm) (faceWordTwoChain hL
    (stageFaceWord lane hL i τ (fits.room i) (scanDifference t.1 (t.2 i)))).val ∈ productChains (cylinderProduct P) 2
  simpa only [P,stageSweepBox,a,frame,stageFaceWord,Exchange.selected,scanDifference,active] using result

theorem shiftedDoubleCut_base_eq {s : Vertex L} {I : MembraneDirection} {i : Axis}
    (hi : i ∈ I.val) {u : Grid.Word L 4} (orientation : dirs (shiftWordEquiv s u) = I.val)
    (closes : usesClosingEdges (shiftWordEquiv s u)) : baseOf u i = closingCoordinate - s i := by
  have member : i ∈ dirs (shiftWordEquiv s u) := orientation.symm ▸ hi
  have active := (Finset.mem_filter.mp member).2
  rw [shiftWordEquiv_tiles] at active
  cases h : tiles u i with
  | vertex x =>
    have none : activeTile (shiftTile (s i) (vertex x)) = true := by simpa only [h] using active
    exact Bool.noConfusion (show false = true from none)
  | edge x =>
    have tile : tiles (shiftWordEquiv s u) i = edge (x+s i) := by rw [shiftWordEquiv_tiles,h,shiftTile]
    have atCut := edge_closes_of_usesClosingEdges closes tile
    have eq : x+s i = closingCoordinate := Fin.ext (by
      have pos := Nat.pos_of_ne_zero (NeZero.ne L)
      change (x+s i).val = L-1
      omega)
    rw [baseOf,h,coord]
    exact eq_sub_iff_add_eq.mpr eq

theorem shiftedDoubleCut_absent_of_anchor (I : MembraneDirection) (s : Vertex L) (C : Chain (Grid.Word L 4))
    {i : Axis} (hi : i ∈ I.val) (avoid : ∀ u ∈ C.support, baseOf u i ≠ closingCoordinate - s i) :
    doubleCutFaces I (recode (shiftWordEquiv s) C) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hit
  obtain ⟨present,orientation,closes⟩ := Finset.mem_filter.mp hit
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support present)
  exact avoid u hu (shiftedDoubleCut_base_eq hi orientation closes)

omit [NeZero L] in
theorem insideTile_contains_coord (A : Arc L) (t : Tile L) (h : insideTile A t) : A.contains (coord t) := by
  cases t with
  | vertex x => exact h
  | edge x =>
    change (x-A.start).val+1 ≤ A.width at h
    change (x-A.start).val ≤ A.width
    omega

omit [NeZero L] in
theorem productChain_cylinder_anchor (B : Fin 3 → Arc L) {C : Chain (Grid.Word L 4)}
    (inside : C ∈ productChains (cylinderProduct B) 2) (u : Grid.Word L 4) (hu : u ∈ C.support)
    (j : Fin 3) : (B j).contains (baseOf u j.succ) := by
  have h := (inside hu).1
  rw [← four_tiles u,insideProduct_four_iff] at h
  exact insideTile_contains_coord (B j) (tiles u j.succ) (h j.succ)

theorem cylinder_shiftedDoubleCut_absent (B : Fin 3 → Arc L) {C : Chain (Grid.Word L 4)}
    (inside : C ∈ productChains (cylinderProduct B) 2) (I : MembraneDirection) (s : Vertex L)
    (j : Fin 3) (axis : j.succ ∈ I.val) (avoid : ¬(B j).contains (closingCoordinate - s j.succ)) :
    doubleCutFaces I (recode (shiftWordEquiv s) C) = ∅ := by
  apply shiftedDoubleCut_absent_of_anchor _ _ _ axis
  intro u hu eq
  exact avoid (eq ▸ productChain_cylinder_anchor B inside u hu j)

omit [NeZero L] in
theorem framed_baseOf (frame : Equiv.Perm Axis) (u : Grid.Word L 4) (i : Axis) :
    baseOf (axisWordEquiv frame.symm u) i = baseOf u (frame i) := by
  unfold baseOf
  rw [← frame.symm_apply_apply i]
  rw [axisWordEquiv_tiles]
  simp

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLanePhaseSupport

-- P1 SOURCE PaperA.RelayLayerBatches block
/-
module

public import PaperA.RelayTransverseCleanup
public import PaperA.RelayStageSweep

/-! A longitudinal layer consists of one transport prism followed by its
ordered transverse cleanup. This file checks both types of partial batch. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L : ℕ} [NeZero L]

theorem chainSupport_card_add_le {E : Type*} (P Q : Chain E) :
    (P + Q).support.card ≤ P.support.card + Q.support.card :=
  (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

theorem chainSupport_card_outside {E : Type*} [DecidableEq E] (P Q : Chain E) (E₀ : Finset E)
    (sub : P.support ⊆ E₀) :
    ((P+Q).support \ E₀).card ≤ Q.support.card := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨hit,notin⟩ := Finset.mem_sdiff.mp he
  exact (Finset.mem_union.mp (Finsupp.support_add hit)).resolve_left (fun hp => notin (sub hp))

omit [NeZero L] in
theorem cons_support_parts {n : ℕ} (a : Tile L) (C : Chain (Grid.Word L n))
    (w : Grid.Word L (n+1)) :
    w ∈ (cons a C).support ↔ w.1 = a ∧ w.2 ∈ C.support := by
  obtain ⟨b,u⟩ := w
  rw [Finsupp.mem_support_iff,cons_coefficient (n := n)]
  by_cases same : a = b
  · subst b
    rw [ite_eq_left rfl]
    simp [Finsupp.mem_support_iff]
  · have ne : b ≠ a := Ne.symm same
    rw [ite_eq_right same]
    simp [ne]

def layerBatches (x o p : Fin L) (j k : ℕ) (P next : Chain (Grid.Word L 3)) :
    List (Chain (Grid.Word L 4)) :=
  cons (edge x) P :: (transverseCleanup o p j k (P + next)).map (cons (vertex (x+1)))

def layerCleanupChain (x o p : Fin L) (j k : ℕ) (P next : Chain (Grid.Word L 3)) :
    Chain (Grid.Word L 4) :=
  cons (vertex (x+1)) (transverseCleanup o p j k (P + next)).sum

theorem layerBatches_sum (x o p : Fin L) (j k : ℕ) (P next : Chain (Grid.Word L 3)) :
    (layerBatches x o p j k P next).sum = cons (edge x) P + layerCleanupChain x o p j k P next := by
  simp only [layerBatches,layerCleanupChain,List.sum_cons,sum_map_vertex (n := 3)]

theorem layerCleanupChain_boundary (x o p : Fin L) (j k : ℕ) (hj : j < L) (hk : k < L)
    (tail : Fin 1 → Arc L) (P next U : Chain (Grid.Word L 3))
    (localP : P ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1)
    (localNext : next ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1)
    (outgoing : d 3 P = U) (incoming : d 3 next = U) :
    d 4 (layerCleanupChain x o p j k P next) = cons (vertex (x+1)) (P + next) := by
  have h := (transverseCleanup_spec o p j k hj hk tail _ (Submodule.add_mem _ localP localNext)
    (relay_layer_residual_closed P next U outgoing incoming)).2.1
  rw [layerCleanupChain, d_vertex, h]

theorem layerBatches_size (x o p : Fin L) (j k : ℕ) (hj : j < L) (hk : k < L)
    (tail : Fin 1 → Arc L) (P next U : Chain (Grid.Word L 3))
    (localP : P ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1)
    (localNext : next ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1)
    (outgoing : d 3 P = U) (incoming : d 3 next = U) :
    let bs := layerBatches x o p j k P next
    bs.length = (j+k) + 1 ∧
      ∀ F ∈ bs, (∀ w ∈ F.support, degree w = 2 ∧
        insideWord (leadingArc o j hj (leadingArc p k hk tail)) w.2) ∧
        F.support.card ≤ (P+next).support.card + P.support.card := by
  let rest := transverseCleanup o p j k (P + next)
  let up := cons (n := 3) (vertex (x+1))
  obtain ⟨length,_,each,_⟩ := transverseCleanup_spec o p j k hj hk tail _
    (Submodule.add_mem _ localP localNext) (relay_layer_residual_closed P next U outgoing incoming)
  change (cons (edge x) P :: rest.map up).length = (j+k) + 1 ∧ _
  refine ⟨by rw [List.length_cons,List.length_map,show rest.length = j+k from length],?_⟩
  intro F hF
  change F ∈ cons (edge x) P :: rest.map up at hF
  rcases List.mem_cons.mp hF with h | h
  · subst F
    refine ⟨?_, ?_⟩
    · rintro ⟨t,v⟩ hw
      obtain ⟨rfl,hv⟩ := (cons_support_parts (n := 3) (edge x) P (t,v)).mp hw
      exact ⟨congrArg (· + 1) (localP hv).2, (localP hv).1⟩
    · rw [cons_support_card]
      omega
  · obtain ⟨V,hV,rfl⟩ := List.mem_map.mp h
    obtain ⟨loc,cap⟩ := each V hV
    refine ⟨?_,?_⟩
    · rintro ⟨t,v⟩ hw
      obtain ⟨rfl,hv⟩ := (cons_support_parts (n := 3) (vertex (x+1)) V (t,v)).mp hw
      exact ⟨(loc hv).2,(loc hv).1⟩
    · change (cons (vertex (x+1)) V).support.card ≤ _
      rw [cons_support_card]
      omega

set_option maxHeartbeats 1300000 in
theorem layerBatches_prefix_outside (o₀ x o p : Fin L) (j k : ℕ) (hj : j < L) (hk : k < L)
    (tail : Fin 1 → Arc L) (done : Chain (Grid.Word L 4))
    (initial current next transverse U : Chain (Grid.Word L 3)) (E : Finset (Grid.Word L 4))
    (localP : transverse + current ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1)
    (localNext : next ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1)
    (outgoing : d 3 (transverse+current) = U) (incoming : d 3 next = U)
    (earlier : done.support ⊆ E)
    (through : (done + outgoingLayerEdges x transverse U).support ⊆ E) :
    let P := transverse + current
    let bs := layerBatches x o p j k P next
    let start := done + cons (vertex o₀) initial + cons (vertex x) current
    ∀ i (hi : i < bs.length) F, F.support ⊆ bs[i].support →
      ((start + d 4 ((bs.take i).sum+F)).support \ E).card ≤
        initial.support.card + current.support.card + next.support.card +
          4*P.support.card + 3*(P+next).support.card := by
  intro P bs start i hi F sub
  let R := P + next
  let rest := transverseCleanup o p j k R
  let up := cons (n := 3) (vertex (x+1))
  cases i with
  | zero =>
    have sub' : F.support ⊆ (cons (edge x) P).support := sub
    obtain ⟨eq,hQ⟩ := subchain_vertex_section sub'
    let Q := sectionAt (edge x) F
    have cardQ : Q.support.card ≤ P.support.card := Finset.card_le_card hQ
    have prism := prism_boundary_support_le x Q (fun w hw => (localP (hQ hw)).2)
    change (d 4 (cons (edge x) Q)).support.card ≤ 4 * Q.support.card at prism
    let D0 := cons (n := 3) (vertex o₀) initial
    let Dc := cons (n := 3) (vertex x) current
    have c1 := chainSupport_card_add_le D0 Dc
    have c2 := chainSupport_card_add_le (D0 + Dc) (d 4 (cons (edge x) Q))
    have d0card : D0.support.card = initial.support.card := cons_support_card _ _
    have dccard : Dc.support.card = current.support.card := cons_support_card _ _
    rw [d0card,dccard] at c1
    change ((done+D0+Dc+d 4 (0+F)).support \ E).card ≤ _
    rw [zero_add,eq, add_assoc done D0 Dc, add_assoc done (D0+Dc)]
    change ((done+((D0+Dc)+d 4 (cons (edge x) Q))).support \ E).card ≤ _
    exact (chainSupport_card_outside done _ E earlier).trans (by omega)
  | succ i =>
    have localR : R ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1 :=
      Submodule.add_mem _ localP localNext
    have closed := relay_layer_residual_closed P next U outgoing incoming
    have irest : i < rest.length := by simpa [bs,layerBatches,rest,R] using hi
    have sub' : F.support ⊆ (up rest[i]).support := by
      have imap : i < (rest.map up).length := by simpa using irest
      change F.support ⊆ ((rest.map up)[i]'imap).support at sub
      rw [List.getElem_map] at sub
      exact sub
    obtain ⟨eq,hA⟩ := subchain_vertex_section sub'
    let A := sectionAt (vertex (x+1)) F
    have cap := (transverseCleanup_spec o p j k hj hk tail R localR closed).2.2.2 i irest A hA
    let Q := (rest.take i).sum+A
    change (R + d 3 Q).support.card ≤ 3 * R.support.card at cap
    let T := done + outgoingLayerEdges x transverse U
    let I := cons (n := 3) (vertex o₀) initial
    have part : ((bs.take (i+1)).sum+F) = cons (edge x) P + up Q := by
      change ((cons (edge x) P :: rest.map up).take (i+1)).sum + F = _
      rw [List.take_succ_cons,List.sum_cons,← List.map_take,sum_map_vertex,eq,add_assoc]
      rw [show up = cons (vertex (x+1)) from rfl,← map_add]
    have rearrange : start + d 4 ((bs.take (i+1)).sum+F) =
        T + ((I + up next) + up (R + d 3 Q)) := by
      rw [part,map_add, ← add_assoc]
      change (done + I + cons (vertex x) current) + d 4 (cons (edge x) (transverse+current)) + d 4 (up Q) = _
      rw [relay_layer_prism_recurrence (n := 3) o₀ x done initial current transverse U outgoing]
      change T + I + up P + d 4 (up Q) = _
      rw [show d 4 (up Q) = up (d 3 Q) from d_vertex _ _]
      rw [show R = P + next from rfl]
      simp only [map_add]
      have twice : up next + up next = 0 := ZModModule.add_self _
      calc
        _ = (T + I + up P + up (d 3 Q)) + (up next + up next) := by rw [twice,add_zero]
        _ = _ := by ac_rfl
    rw [rearrange]
    have card1 := chainSupport_card_add_le I (up next)
    have card2 := chainSupport_card_add_le (I + up next) (up (R+d 3 Q))
    dsimp only [I,up] at card1 card2
    rw [cons_support_card,cons_support_card] at card1
    rw [cons_support_card] at card2
    have residue : ((I + up next) + up (R+d 3 Q)).support.card ≤
        (I + up next).support.card + (R+d 3 Q).support.card := card2
    have bound : (I + up next).support.card ≤ initial.support.card + next.support.card := card1
    change ((T + ((I + up next) + up (R+d 3 Q))).support \ E).card ≤
      initial.support.card + current.support.card + next.support.card + 4*P.support.card + 3*R.support.card
    exact (chainSupport_card_outside T _ E through).trans (by omega)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLayerBatches

-- P1 SOURCE PaperA.RelayLayerCutParity block
/-
module

public import PaperA.RelayCylinderLongitudinalCut
public import PaperA.RelayEndpointFillingClass

/-! Within the lifted travel interval, the parity of the edges crossing
an interior cut is the sum of the boundary charges on the lower side. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L : ℕ} [NeZero L]

def lastArcSideCharge (A : Arc L) (m : ℕ) : Chain (Grid.Word L 3) →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination _ (fun w : Grid.Word L 3 => if (coord w.2.2.1 - A.start).val ≤ m then 1 else 0)

def lastArcCrossing (A : Arc L) (m : ℕ) (u : Grid.Word L 3) : Prop :=
  match u.2.2.1 with
  | vertex _ => False
  | edge y => (y-A.start).val = m

def lastArcCrossers (A : Arc L) (m : ℕ) (P : Chain (Grid.Word L 3)) : Finset (Grid.Word L 3) :=
  P.support.filter (lastArcCrossing A m)

omit [NeZero L] in
theorem lastArcSideCharge_atom (A : Arc L) (m : ℕ) (w : Grid.Word L 3) :
    lastArcSideCharge A m (atom w) = if (coord w.2.2.1-A.start).val ≤ m then 1 else 0 := by
  simp [lastArcSideCharge,atom]

private theorem d_first_layer_edge (x y z : Fin L) :
    d 3 (atom (edge x,(vertex y,(vertex z,())))) =
      atom (vertex x,(vertex y,(vertex z,()))) + atom (vertex (x+1),(vertex y,(vertex z,()))) := by
  have zero : d 2 (atom (vertex y,(vertex z,()))) = 0 := d_vertex_atom _ rfl
  rw [← cons_atom (n := 2),d_edge,zero]
  simp only [map_zero,zero_add,cons_atom (n := 2)]

private theorem d_middle_layer_edge (x y z : Fin L) :
    d 3 (atom (vertex x,(edge y,(vertex z,())))) =
      atom (vertex x,(vertex y,(vertex z,()))) + atom (vertex x,(vertex (y+1),(vertex z,()))) := by
  have zero : d 1 (atom (vertex z,())) = 0 := d_vertex_atom _ rfl
  rw [← cons_atom (n := 2), d_vertex, ← cons_atom (n := 1), d_edge,zero]
  simp only [map_zero,zero_add,map_add,cons_atom (n := 1),cons_atom (n := 2)]

private theorem d_last_layer_edge (x y z : Fin L) :
    d 3 (atom (vertex x,(vertex y,(edge z,())))) =
      atom (vertex x,(vertex y,(vertex z,()))) + atom (vertex x,(vertex y,(vertex (z+1),()))) := by
  rw [← cons_atom (n := 2),d_vertex,← cons_atom (n := 1),d_vertex,← cons_atom (n := 0),d_edge]
  change cons (vertex x) (cons (vertex y) (cons (edge z) (0 : Chain (Grid.Word L 0)) + _ + _)) = _
  simp only [map_zero,zero_add,map_add,cons_atom (n := 0),cons_atom (n := 1),cons_atom (n := 2)]

theorem lastArcSideCharge_d_atom (A : Arc L) (m : ℕ) (w : Grid.Word L 3)
    (deg : degree w = 1) (contained : insideTile A w.2.2.1) :
    lastArcSideCharge A m (d 3 (atom w)) = if lastArcCrossing A m w then 1 else 0 := by
  obtain ⟨a,b,c,⟨⟩⟩ := w
  cases a <;> cases b <;> cases c <;> simp only [degree] at deg <;> try omega
  · rename_i x y z
    rw [d_last_layer_edge,map_add,lastArcSideCharge_atom,lastArcSideCharge_atom]
    have step := arc_offset_succ_of_inside_edge A z contained
    simp only [lastArcCrossing,coord]
    simp only [step]
    rcases lt_trichotomy (z-A.start).val m with left | atCut | right
    · simp [left.ne,left.le,show (z-A.start).val+1 ≤ m by omega,show (1 : ZMod 2)+1=0 by decide]
    · simp [atCut]
    · simp [right.ne',not_le_of_gt right,show ¬(z-A.start).val+1 ≤ m by omega]
  · rename_i x y z
    have none : ¬lastArcCrossing A m (vertex x,(edge y,(vertex z,()))) := id
    rw [d_middle_layer_edge,map_add,lastArcSideCharge_atom,lastArcSideCharge_atom,ite_eq_right none]
    exact ZModModule.add_self _
  · rename_i x y z
    have none : ¬lastArcCrossing A m (edge x,(vertex y,(vertex z,()))) := id
    rw [d_first_layer_edge,map_add,lastArcSideCharge_atom,lastArcSideCharge_atom,ite_eq_right none]
    exact ZModModule.add_self _

theorem lastArcCrossers_parity (B : Fin 3 → Arc L) (m : ℕ) (P : Chain (Grid.Word L 3))
    (inside : P ∈ localChains B 1) :
    ((lastArcCrossers (B 2) m P).card : ZMod 2) = lastArcSideCharge (B 2) m (d 3 P) := by
  have binary : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  conv_rhs => rw [← expand_atoms P,map_sum,map_sum]
  have count : (∑ _w ∈ lastArcCrossers (B 2) m P, (1 : ZMod 2)) =
      ((lastArcCrossers (B 2) m P).card : ZMod 2) := by simp
  rw [← count,lastArcCrossers,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w hw
  have h := inside hw
  have tile : insideTile (B 2) w.2.2.1 := h.1.2.2.1
  rw [map_smul,map_smul,binary _ (Finsupp.mem_support_iff.mp hw),one_smul,
    lastArcSideCharge_d_atom _ _ _ h.2 tile]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLayerCutParity

-- P1 SOURCE PaperA.RelayPaperFieldScanPhase block
/-
module

public import PaperA.RelayPaperFillingField
public import PaperA.RelayProjectedEndpointAgreement
public import PaperA.RelayTravelMembraneCoordinates

/-! Appendix U's native scan with the integer-lift filling field of
Appendix L, including the prescribed R1-B correction of the residual. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.PauliQuotient PaperA.LogicalFiber PaperA.Components
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.Relay.Tube PaperA.Relay.Marked PaperA.Relay.Current PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

theorem integerLiftableParts_eq_all_on_small {S : Finset (Bond L)} (hL : 5 ≤ L) {τ : ℕ}
    (room : 2*τ+1 < L) (small : ¬Large (graph L) supDistance (τ+1) S) :
    integerLiftableParts S = allParts (Adjacent (graph L)) S := by
  apply Finset.filter_eq_self.mpr
  intro C hc
  refine ⟨_,whole_component_consistent_lift hL ((mem_allParts_iff_whole _).mp hc) room small⟩

set_option maxHeartbeats 1500000 in
theorem integerLiftFillingSector_small_endpoint (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L)))
    (S : Finset (Bond L)) (p : physical (edgeBits S)) {τ : ℕ} (room : 2*τ+1 < L)
    (small : ¬Large (graph L) supDistance (τ+1) S) :
    integerLiftFillingSector hL ord (⟨edgeBits S,p⟩ : PhysicalSector L) =
      sectorClass (endpointTwoChain hL S ((physical_iff hL _).mp p).1 room small) := by
  let ev := ((physical_iff hL _).mp p).1
  let A := allParts (Adjacent (graph L)) S
  have all : integerLiftableParts S = A := integerLiftableParts_eq_all_on_small hL room small
  have residual : nonliftableResidual S = 0 := by
    rw [nonliftableResidual,all,sdiff_self]
    exact Finset.sum_empty
  have main : ∀ (x : EC L) (hx : FillableSector x), x = 0 → orderedR1BSectorClass hL ord x hx = 0 := by
    intro x hx eq
    subst x
    exact orderedR1BSectorClass_zero hL ord hx
  have form : integerLiftFillingSector hL ord (⟨edgeBits S,p⟩ : PhysicalSector L) =
      ∑ C ∈ integerLiftableParts S, integerLiftablePartClass hL S ev C := by
    unfold integerLiftFillingSector
    simp only [edgeSupport_edgeBits]
    rw [main _ _ (by rw [residual,map_zero]),zero_add]
  rw [form,all]
  let F (C : Finset (Bond L)) : TwoChain L := if h : C ∈ A then
    ⟨endpointComponentFilling C τ (by omega),fun w hw =>
      ((endpointComponentFilling_spec hL ((mem_allParts_iff_whole _).mp h) ev room small).1 hw).2⟩
    else 0
  have sum : endpointTwoChain hL S ev room small = ∑ C ∈ A, F C := by
    apply Subtype.ext
    change (∑ C ∈ A,endpointComponentFilling C τ (by omega)) = (grade (L := L) (n := 4) 2).subtype (∑ C ∈ A,F C)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro C hc
    simp only [F,dite_eq_left hc]
    rfl
  rw [sum]
  unfold sectorClass
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro C hc
  have member : C ∈ integerLiftableParts S := all.symm ▸ hc
  have whole := (mem_allParts_iff_whole _).mp hc
  rw [integerLiftablePartClass,dite_eq_left member]
  have eq := projectedComponentClass_eq_endpointBox hL whole ev room small (Finset.mem_filter.mp member).2
  simpa only [F,dite_eq_left hc,sectorClass] using eq

theorem integerLiftFillingSection_active_mask (hL : 5 ≤ L) (kind : PauliKind)
    (S : Finset (Bond L)) (phys : physical (edgeBits S)) {τ : ℕ} (room : 2*τ+1 < L)
    (small : ¬Large (graph L) supDistance (τ+1) S) (B : PhysicalSector L) :
    (integerLiftFillingSection hL (syndromeWithActiveMask kind ⟨edgeBits S,phys⟩ B)).val =
      placeSector kind (sectorClass (endpointTwoChain hL S ((physical_iff hL _).mp phys).1 room small))
        (integerLiftFillingSector hL (match kind with
          | .z => dualOrderWith physicalFaceOrder hL
          | .x => physicalFaceOrder) B) := by
  cases kind <;> simp only [integerLiftFillingSection,syndromeWithActiveMask,Equiv.symm_apply_apply,
    placeSector,integerLiftFillingSector_small_endpoint hL _ S phys room small]

theorem laneNativeWord_sign_integerLiftFillingSection (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u)
    (travelRoom : 2*laneCutRadius lane τ+1 < firstTravelGap lane)
    (parkRoom : parkOffset lane + laneCutRadius lane τ < L/2)
    (kind : PauliKind) (other : PhysicalSector L) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2)
    (detect : χ (laneLogicalMembrane lane τ hL kind) = 1) :
    signProduct hL (integerLiftFillingSection hL) χ
      (syndromeWithActiveMask kind ⟨edgeBits u.1,dom.1.1⟩ other) (laneNativeWord lane hL fits u kind) = -1 := by
  obtain ⟨⟨_,smallS⟩,⟨_,smallT⟩⟩ := good_endpoints_small_even lane hL cut gap dom
  let T := (lane.run (lane.M+2) u).1
  have ran := lane_run_has_types lane hL cut gap u ⟨dom.1,dom.2.1⟩ (lane.M+2) le_rfl (fun i _ => dom.2.2.1 i)
  have physT : physical (edgeBits T) := ran.1.1
  let room : 2*τ+1 < L := by omega
  let start := syndromeWithActiveMask kind ⟨edgeBits u.1,dom.1.1⟩ other
  let untouched := integerLiftFillingSector hL (match kind with
    | .z => dualOrderWith physicalFaceOrder hL
    | .x => physicalFaceOrder) other
  have first := integerLiftFillingSection_active_mask hL kind u.1 dom.1.1 room smallS other
  have last := integerLiftFillingSection_active_mask hL kind T physT room smallT other
  have ends : endState hL start (laneNativeWord lane hL fits u kind) = syndromeWithActiveMask kind ⟨edgeBits T,physT⟩ other :=
    laneNativeWord_endState_active_mask lane hL cut gap fits dom kind other physT
  have f₀ : (goodLanePhaseFillings lane hL cut gap dom).1 =
      endpointTwoChain hL u.1 ((physical_iff hL _).mp dom.1.1).1 room smallS := Subtype.ext rfl
  have f₁ : (goodLanePhaseFillings lane hL cut gap dom).2 =
      endpointTwoChain hL T ((physical_iff hL _).mp physT).1 room smallT := Subtype.ext rfl
  apply laneNativeWord_sign_of_endpoint_classes lane hL cut gap fits dom travelRoom parkRoom kind
    (integerLiftFillingSection hL) χ start untouched detect
  · rw [f₀]
    cases kind <;> exact first
  · rw [ends,f₁]
    cases kind <;> exact last

omit [NeZero L] in
theorem eventually_relay_native_scan_integerLiftFillingSection (m : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (f : Directions) (a : Vertex L)
      (sizes : LaneSizes L (m+logRadius A L) (boxEdgeBound (logRadius A L)) (stationCount L) (logRadius A L)),
      let lane := laneOfSizes f a sizes
      let τ := logRadius A L-1
      ∃ fits : LaneSweepFits lane τ (nativeScanBudget L),
        (nativeScanBudget L : ℝ) ≤ 120 * Real.sqrt L ∧
        ∀ (u : LaneTuple lane) (dom : lane.densityDomain τ u) (kind : PauliKind) (other : PhysicalSector L)
          (χ : logicalKernel sizes.torus →ₗ[ZMod 2] ZMod 2),
          χ (laneLogicalMembrane lane τ sizes.torus kind) = 1 →
          (laneNativeWord lane sizes.torus fits u kind).length = (lane.M+2)*L^2 ∧
          (∀ i : Fin (lane.M+2),
            let E := laneStageExchangeMask lane u i
            let w := stageWordOnTuple lane sizes.torus fits u i
            faceWordMask w = E ∧ ∀ n, ((faceWordMask (w.take n)) \ E).card ≤ nativeScanBudget L) ∧
          signProduct sizes.torus (integerLiftFillingSection sizes.torus) χ
            (syndromeWithActiveMask kind ⟨edgeBits u.1,dom.1.1⟩ other) (laneNativeWord lane sizes.torus fits u kind) = -1 := by
  filter_upwards [eventually_lane_sweep_fits m hA,eventually_lane_phase_cut_room m hA,nativeScanBudget_eventually] with L budget geom bound
  intro _ f a sizes lane τ
  let fits : LaneSweepFits lane τ (nativeScanBudget L) := budget f a sizes
  obtain ⟨travelRoom,parkRoom⟩ := geom f a sizes
  refine ⟨fits,bound,fun u dom kind other χ detect => ⟨?_,?_,?_⟩⟩
  · exact laneNativeWord_length lane sizes.torus sizes.room_box sizes.separation_margin fits dom kind
  · intro i
    have stage := stageWordOnTuple_spec lane sizes.torus sizes.room_box sizes.separation_margin fits dom i kind
    exact ⟨stage.2.1,stage.2.2.2⟩
  · exact laneNativeWord_sign_integerLiftFillingSection lane sizes.torus sizes.room_box sizes.separation_margin
      fits dom travelRoom parkRoom kind other χ detect

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayPaperFieldScanPhase

-- P1 SOURCE PaperA.RelayPaperFillingField block
/-
module

public import PaperA.RelayProjectedComponentClass
public import PaperA.R1BFullCorrection

/-! Appendix L's filling field uses the prescribed R1-B correction of
the nonliftable residual and the projected lifts of the removed components. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.PauliQuotient
open PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.Components
open PaperA.Relay.Exchange PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def integerLiftableParts (S : Finset (Bond L)) : Finset (Finset (Bond L)) :=
  (allParts (Adjacent (graph L)) S).filter integerLiftableComponent

def nonliftableResidual (S : Finset (Bond L)) : Bits (Bond L) :=
  ∑ C ∈ allParts (Adjacent (graph L)) S \ integerLiftableParts S, edgeBits C

theorem residual_add_liftableParts (S : Finset (Bond L)) :
    nonliftableResidual S + (∑ C ∈ integerLiftableParts S, edgeBits C) = edgeBits S := by
  unfold nonliftableResidual
  rw [Finset.sum_sdiff (show integerLiftableParts S ⊆ allParts (Adjacent (graph L)) S from Finset.filter_subset _ _),
    sum_edgeBits_allParts]

theorem integerLiftableParts_winding_zero (hL : 5 ≤ L) {S : Finset (Bond L)}
    (ev : even (graph L) (edgeBits S)) {C : Finset (Bond L)} (hC : C ∈ integerLiftableParts S) :
    h (edgeBits C) = 0 := by
  obtain ⟨whole,⟨s,valid⟩⟩ := Finset.mem_filter.mp hC
  have part := (mem_allParts_iff_whole _).mp whole
  have cyc : edgeBits C ∈ cycles (graph L) C :=
    ⟨boundary_of_closed_subset part.subset part.closed ev,fun e hn => by simp [edgeBits,hn]⟩
  exact supported_winding_eq_zero_of_consistent_lift hL C s valid ⟨edgeBits C,cyc⟩

theorem nonliftableResidual_physical (hL : 5 ≤ L) {S : Finset (Bond L)} (physicalS : physical (edgeBits S)) :
    physical (nonliftableResidual S) := by
  obtain ⟨ev,wind⟩ := (physical_iff hL _).mp physicalS
  apply (physical_iff hL _).mpr
  constructor
  · unfold nonliftableResidual even
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro C hC
    have whole := (mem_allParts_iff_whole _).mp (Finset.mem_sdiff.mp hC).1
    exact boundary_of_closed_subset whole.subset whole.closed ev
  · have zero : h (∑ C ∈ integerLiftableParts S, edgeBits C) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun C hC => integerLiftableParts_winding_zero hL ev hC
    have eq := congrArg (fun x => h x) (residual_add_liftableParts S)
    rw [map_add,zero,add_zero,wind] at eq
    exact eq

def integerLiftablePartClass (hL : 5 ≤ L) (S : Finset (Bond L)) (ev : even (graph L) (edgeBits S))
    (C : Finset (Bond L)) : SectorClass L :=
  if member : C ∈ integerLiftableParts S then
    let whole := (mem_allParts_iff_whole _).mp (Finset.mem_filter.mp member).1
    projectedComponentClass hL whole (boundary_of_closed_subset whole.subset whole.closed ev) (Finset.mem_filter.mp member).2
  else 0

theorem integerLiftablePartClass_boundary (hL : 5 ≤ L) (S : Finset (Bond L))
    (ev : even (graph L) (edgeBits S)) {C : Finset (Bond L)} (member : C ∈ integerLiftableParts S) :
    sectorBoundary hL (integerLiftablePartClass hL S ev C) = edgeEncoding (edgeBits C) := by
  unfold integerLiftablePartClass
  rw [dite_eq_left member]
  apply projectedComponentClass_boundary

def orderedR1BSectorClass (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L))) (x : EC L)
    (hx : FillableSector x) : SectorClass L :=
  let F := r1bFullSectorCorrection physicalEdgeOrder ord x hx
  sectorClass (⟨recode faceKey F,recode_faces_grade hL _ (r1bFullSectorCorrection_fills hL _ _ _ _).1⟩ : TwoChain L)

theorem orderedR1BSectorClass_boundary (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L))) (x : EC L)
    (hx : FillableSector x) : sectorBoundary hL (orderedR1BSectorClass hL ord x hx) = x := by
  let F := r1bFullSectorCorrection physicalEdgeOrder ord x hx
  have spec : fills x F := r1bFullSectorCorrection_fills hL _ _ _ _
  rw [orderedR1BSectorClass,sectorBoundary_class]
  change boundary₂ (faceCoordinates (recode faceKey F)) = x
  rw [physical_roundtrip hL spec.1,spec.2]

theorem orderedR1BSectorClass_zero (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L))) (hx : FillableSector (0 : EC L)) :
    orderedR1BSectorClass hL ord 0 hx = 0 := by
  have noComponents : allParts meet (0 : EC L).support = ∅ := by simp [allParts]
  have none : r1bRemainingComponents (0 : EC L) = ∅ := by
    unfold r1bRemainingComponents
    rw [noComponents,Finset.filter_empty]
  have noGroups : r1bNonzeroGroups physicalEdgeOrder (0 : EC L) hx = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro g hg
    obtain ⟨sub,nonempty,_⟩ := r1bNonzeroGroups_mem physicalEdgeOrder _ hx hg
    rw [none] at sub
    exact nonempty.ne_empty (Finset.subset_empty.mp sub)
  have zero : r1bFullSectorCorrection physicalEdgeOrder ord (0 : EC L) hx = 0 := by
    unfold r1bFullSectorCorrection
    simp only [noComponents,noGroups,Finset.filter_empty,Finset.sum_empty,List.map_nil,List.sum_nil,add_zero]
  let F : TwoChain L := ⟨recode faceKey (r1bFullSectorCorrection physicalEdgeOrder ord (0 : EC L) hx),
    recode_faces_grade hL _ (r1bFullSectorCorrection_fills hL _ _ _ _).1⟩
  have eq : F = 0 := by
    apply Subtype.ext
    change recode faceKey (r1bFullSectorCorrection physicalEdgeOrder ord (0 : EC L) hx) = 0
    rw [zero,map_zero]
  change sectorClass F = 0
  rw [eq]
  exact map_zero (cubeBoundaries L).mkQ

def integerLiftFillingSector (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L))) (A : PhysicalSector L) : SectorClass L :=
  let S := edgeSupport A.val
  have p : physical (edgeBits S) := by rw [show edgeBits S = A.val from edgeBits_edgeSupport A.val]; exact A.property
  orderedR1BSectorClass hL ord (edgeEncoding (nonliftableResidual S)) (nonliftableResidual_physical hL p) +
    ∑ C ∈ integerLiftableParts S, integerLiftablePartClass hL S ((physical_iff hL _).mp p).1 C

theorem integerLiftFillingSector_boundary (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L))) (A : PhysicalSector L) :
    sectorBoundary hL (integerLiftFillingSector hL ord A) = edgeEncoding A.val := by
  let S := edgeSupport A.val
  have phys : physical (edgeBits S) := by change physical (edgeBits (edgeSupport A.val)); rw [edgeBits_edgeSupport]; exact A.property
  have fill : FillableSector (edgeEncoding (nonliftableResidual S)) := nonliftableResidual_physical hL phys
  let F := orderedR1BSectorClass hL ord _ fill
  let U := (physical_iff hL _).mp phys
  change sectorBoundary hL (F + ∑ C ∈ integerLiftableParts S, integerLiftablePartClass hL S U.1 C) = _
  rw [map_add,map_sum]
  have rest : sectorBoundary hL F = edgeEncoding (nonliftableResidual S) := orderedR1BSectorClass_boundary hL ord _ fill
  rw [rest,Finset.sum_congr rfl (fun C hC => integerLiftablePartClass_boundary hL S U.1 hC),← map_sum,← map_add,
    residual_add_liftableParts]
  exact congrArg edgeEncoding (edgeBits_edgeSupport A.val)

def integerLiftFillingSection (hL : 5 ≤ L) : SyndromeSection hL :=
  fun s =>
    let A : PhysicalSector L × PhysicalSector L := physicalSectorsEquiv.symm s
    ⟨(integerLiftFillingSector hL physicalFaceOrder A.1,integerLiftFillingSector hL (dualOrderWith physicalFaceOrder hL) A.2),by
      calc
        syndrome hL (integerLiftFillingSector hL physicalFaceOrder A.1,
          integerLiftFillingSector hL (dualOrderWith physicalFaceOrder hL) A.2) = physicalSectorsEquiv A := by
          apply Subtype.ext
          exact Prod.ext (integerLiftFillingSector_boundary hL _ _) (integerLiftFillingSector_boundary hL _ _)
        _ = s := physicalSectorsEquiv.apply_symm_apply s⟩

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayPaperFillingField

-- P1 SOURCE PaperA.RelayParallelCylinder block
/-
module

public import PaperA.RelayPhysicalCylinderGeometry
public import PaperA.RelayCylinderCutBound

/-! Build the cylinder sweep input from a good exchange of two
parallel tubes and the canonical matching on every incoming cut. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast symmDiff
open PaperA.Cubical PaperA.Cubical.Grid Tile
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay.Tube PaperA.Relay.Exchange PaperA.Relay.Marked PaperA.NativeCellGap

variable {L : ℕ} [NeZero L]

def tubeScanArc (a : Vertex L) (r g : ℕ) (dir d : Axis) (room : g + 2*r < L) : Arc L :=
  ⟨a d - (r : Fin L), (if d = dir then g else 0)+2*r, by split <;> omega⟩

def tubeScanBox (a : Vertex L) (r g : ℕ) (dir : Axis) (frame : Equiv.Perm Axis)
    (room : g + 2*r < L) : Fin 3 → Arc L :=
  fun q => tubeScanArc a r g dir (frame q.succ) room

omit [NeZero L] in
theorem tubeScanBox_decompose (B : Fin 3 → Arc L) :
    B = leadingArc (B 0).start (B 0).width (B 0).width_lt
      (leadingArc (B 1).start (B 1).width (B 1).width_lt (fun _ : Fin 1 => B 2)) := by
  funext q
  fin_cases q <;> rfl

theorem shifted_tube_in_cylinder (f : Directions) (a : Vertex L) (r g : ℕ) (dir : Axis)
    (frame : Equiv.Perm Axis) (frameLong : frame 0 = f.long)
    (room : g+2*r < L) (q : ℕ) (qle : q ≤ g) :
    tube f.long r (shift dir q a) ⊆ cylinderVertexRegion frame (tubeScanBox a r g dir frame room) := by
  intro v hv i
  let d := frame i.succ
  have transverse : d ≠ f.long := by
    rw [← frameLong]
    exact frame.injective.ne (Fin.succ_ne_zero i)
  let step := if d = dir then q else 0
  have steple : step ≤ q := by dsimp [step]; split <;> omega
  have close := (coordDistance_le_iff_offset _ _ (by omega : 2*r < L)).mp (hv d transverse)
  let a₀ := a d - (r : Fin L)
  let diff := v d - (shift dir q a d - (r : Fin L))
  have diffle : diff.val ≤ 2*r := close
  have sum : v d - a₀ = diff + (step : Fin L) := by
    have moved : shift dir q a d = a d + (step : Fin L) := by
      dsimp [shift,step]
      split <;> simp
    dsimp only [diff,a₀]
    rw [moved]
    abel
  have stepval : (step : Fin L).val = step := by
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have cast : (diff + (step : Fin L)).val = diff.val + step := by
    rw [Fin.val_add_eq_of_add_lt (by rw [stepval]; omega),stepval]
  change (v d - a₀).val ≤ (if d = dir then g else 0)+2*r
  rw [sum,cast]
  dsimp only [step]
  split <;> omega

theorem cutRectangle_in_scan_box (f : Directions) (x : Fin L) (a : Vertex L)
    (r g : ℕ) (dir : Axis) (frame : Equiv.Perm Axis) (frameLong : frame 0 = f.long)
    (room : g+2*r < L) (v : Vertex L)
    (lift : ∃ z : LiftedVertex, projectLiftedVertex f.axes z = v ∧
      ∀ j, cutLiftLow f x a r j ≤ z j ∧
        z j ≤ cutLiftLow f x a r j + cutLiftWidth f r g dir j) :
    v (frame 0) = x ∧ v ∈ cylinderVertexRegion frame (tubeScanBox a r g dir frame room) := by
  obtain ⟨z,proj,bounds⟩ := lift
  have projected (j : Axis) : (z j : Fin L) = v (f.axes j) := by
    have atj := congrFun proj (f.axes j)
    simpa [projectLiftedVertex] using atj
  constructor
  · have eq : z 0 = x.val := by
      have h := bounds 0
      simp [cutLiftLow,cutLiftBase,cutLiftWidth] at h
      exact le_antisymm h.2 h.1
    have h := projected 0
    rw [eq,Fin.cast_val_eq_self] at h
    exact (congrArg v frameLong).trans h.symm
  · intro j
    let d := frame j.succ
    let q := f.axes.symm d
    have fq : f.axes q = d := f.axes.apply_symm_apply d
    have qne : q ≠ 0 := by
      intro eq
      apply Fin.succ_ne_zero j
      apply frame.injective
      change d = frame 0
      rw [frameLong,← fq,eq]
      rfl
    have box := bounds q
    let width := (if d = dir then g else 0)+2*r
    let start := a d - (r : Fin L)
    have dims : start.val ≤ z q ∧ z q ≤ start.val + width := by
      simpa [cutLiftLow,cutLiftBase,cutLiftWidth,qne,fq,start,width] using box
    have pos := projected q
    rw [fq] at pos
    change (v d - start).val ≤ width
    rw [← pos]
    have diff : (z q : Fin L) - start = ((z q - start.val : ℕ) : Fin L) := by
      rw [Arc.cast_diff dims.1,Fin.cast_val_eq_self]
    rw [diff,Fin.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

theorem cutEndpointSet_union (i : Axis) (k : Fin L) (upper : Bool)
    (A B : Finset (Bond L)) :
    cutEndpointSet i k upper (A ∪ B) = cutEndpointSet i k upper A ∪ cutEndpointSet i k upper B := by
  rw [cutEndpointSet,Finset.filter_union,Finset.image_union]
  rfl

def parallelTubeConnector (hL : 5 ≤ L) (f : Directions) (a : Vertex L) (r : ℕ)
    (E : Finset (Bond L)) (x : Fin L) : Finset (Bond L) :=
  canonicalConnector hL f.axes ((cutEndpointSet f.long (x-1) true E).image (cutLift f x a r))

set_option maxHeartbeats 3000000 in
theorem parallelTube_sweep_input (hL : 5 ≤ L) (f : Directions) (a : Vertex L)
    {dir : Axis} (transverse : dir ≠ f.long) (frame : Equiv.Perm Axis) (frameLong : frame 0 = f.long)
    {P : Finset (Bond L) × Finset (Bond L)} {otherU otherW : Set (Vertex L)}
    {ρ g τ : ℕ} (room : g + 2 * (ρ + (τ + 3)) + 1 < L)
    (exchange : TubeExchange P (tube f.long ρ a) (tube f.long ρ (shift dir g a)) otherU otherW τ
      (Pi.single f.long 1))
    (phys₁ : physical (edgeBits P.1)) (phys₂ : physical (edgeBits P.2)) :
    let r := ρ + (τ+3)
    let B := tubeScanBox a r g dir frame (by omega)
    let E := selected (graph L) P (tube f.long ρ a ∪ tube f.long ρ (shift dir g a))
    let H := max (g + 8*r + 2*((2*r+1)^3*(8*r))) (8*(2*r+1)^3)
    let S := fun x => transverseSection (framedMaskChain frame (parallelTubeConnector hL f a r E x)) x
    CylinderSweepInput (B 0).start (B 1).start (B 0).width (B 1).width (B 0).width_lt (B 1).width_lt
      (fun _ => B 2) (framedMaskChain frame E) S H := by
  intro r B E H S
  let U := tube f.long ρ a
  let W := tube f.long ρ (shift dir g a)
  let K := parallelTubeConnector hL f a r E
  have rRoom : g+2*r+1<L := room
  have unionE : E = selected (graph L) P U ∪ selected (graph L) P W := by
    unfold E Exchange.selected
    ext e
    rw [touching_union]
    simp only [Finset.mem_union]
    rfl
  have evenE : even (graph L) (edgeBits E) :=
    selected_closed_for_cut (U ∪ W) ((physical_iff hL _).mp phys₁).1 ((physical_iff hL _).mp phys₂).1
  have closed : d 4 (framedMaskChain frame E) = 0 := by
    rw [framedMaskChain,← axisWordEquiv_d,bondMaskChain_closed _ evenE,map_zero]
  have gap (i : Fin 3) : (B i).width + 1 < L := by
    change (if frame i.succ = dir then g else 0)+2*r+1 < L
    split <;> omega
  have inCylinder (e : Bond L) (he : e ∈ E) : Inside (graph L) (cylinderVertexRegion frame B) e := by
    rw [unionE,Finset.mem_union] at he
    rcases he with h | h
    · have hU := exchange.leftInside e h
      have inc := (neighbourhood_tube_in_expanded (i := f.long) (a := a) (r := ρ) (h := τ+3)).trans
        (by simpa only [shift_zero] using shifted_tube_in_cylinder f a r g dir frame frameLong (by omega) 0 (by omega))
      exact hU.mono inc
    · have inc := (neighbourhood_tube_in_expanded (i := f.long) (a := shift dir g a) (r := ρ) (h := τ+3)).trans
        (shifted_tube_in_cylinder f a r g dir frame frameLong (by omega) g le_rfl)
      exact (exchange.rightInside e h).mono inc
  have matchingData (x : Fin L) :
      ((incident (graph L)).mulVecLin (edgeBits (K x)) = edgeBits (cutEndpointSet f.long (x-1) true E)) ∧
      (K x).card ≤ H ∧ (∀ e ∈ K x, Inside (graph L) {v | v (frame 0) = x ∧ v ∈ cylinderVertexRegion frame B} e) := by
    have h := cylinder_cut_canonical_connector hL f (x-1) true a transverse (by omega : g+2*r<L)
      exchange phys₁ phys₂
    dsimp only at h
    have endpoints : cutEndpointSet f.long (x-1) true (selected (graph L) P U) ∪
        cutEndpointSet f.long (x-1) true (selected (graph L) P W) =
        cutEndpointSet f.long (x-1) true E := by
      rw [← cutEndpointSet_union,← unionE]
    change cutEndpointSet f.long (x-1) true (selected (graph L) P (tube f.long ρ a)) ∪
        cutEndpointSet f.long (x-1) true (selected (graph L) P (tube f.long ρ (shift dir g a))) =
        cutEndpointSet f.long (x-1) true E at endpoints
    simp only [ite_true,sub_add_cancel] at h
    rw [endpoints] at h
    obtain ⟨bound,length,inside⟩ := h
    refine ⟨bound,length.trans (le_max_left _ _),?_⟩
    intro e he
    have two := inside e he
    exact ⟨cutRectangle_in_scan_box f x a r g dir frame frameLong (by omega) _ two.1,
      cutRectangle_in_scan_box f x a r g dir frame frameLong (by omega) _ two.2⟩
  have sectionsBound (x : Fin L) : (transverseSection (framedMaskChain frame E) x).support.card ≤ H := by
    let A := (Finset.univ : Finset (Vertex L)).filter (fun v => v ∈ tube f.long r a ∧ v f.long = x)
    let B' := (Finset.univ : Finset (Vertex L)).filter (fun v => v ∈ tube f.long r (shift dir g a) ∧ v f.long = x)
    have sizeA := transverse_tube_fiber_card_le f x a (by omega : 2*r<L) A
      (fun _ hv => (Finset.mem_filter.mp hv).2.1) (fun _ hv => (Finset.mem_filter.mp hv).2.2)
    have sizeB' := transverse_tube_fiber_card_le f x (shift dir g a) (by omega : 2*r<L) B'
      (fun _ hv => (Finset.mem_filter.mp hv).2.1) (fun _ hv => (Finset.mem_filter.mp hv).2.2)
    have cap := transverseSection_count_bound hL frame E x (A ∪ B') (by
      intro e he layer
      rw [frameLong] at layer
      rw [unionE,Finset.mem_union] at he
      rcases he with aa | bb
      · have anchor := (physical_anchor_endpoints hL e (exchange.leftInside e aa)).1
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          neighbourhood_tube_in_expanded anchor,layer⟩))
      · have anchor := (physical_anchor_endpoints hL e (exchange.rightInside e bb)).1
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          neighbourhood_tube_in_expanded anchor,layer⟩)))
    have total := Finset.card_union_le A B'
    exact cap.trans ((show 4*(A ∪ B').card ≤ 8*(2*r+1)^3 by omega).trans (le_max_right _ _))
  have boxEq := tubeScanBox_decompose B
  have onLayer (x : Fin L) (e : Bond L) (he : e ∈ K x) : Inside (graph L) {v | v (frame 0) = x} e := by
    have incl : {v : Vertex L | v (frame 0) = x ∧ v ∈ cylinderVertexRegion frame B} ⊆
        {v : Vertex L | v (frame 0) = x} := by
      intro v hv
      exact (show v (frame 0) = x ∧ v ∈ cylinderVertexRegion frame B from hv).1
    exact ((matchingData x).2.2 e he).mono incl
  refine ⟨closed,?_,?_,?_,sectionsBound,?_⟩
  · intro x
    have data := matchingData x
    exact matchingSection_boundary hL frame E (K x) x
      (matching_on_layer_of_endpoints hL frame (K x) x (onLayer x))
      (by rw [frameLong]; exact data.1)
  · intro x
    rw [← boxEq]
    exact section_local_of_cylinder frame B E (framedMaskChain_in_cylinder hL frame B gap E inCylinder) x
  · intro x
    rw [← boxEq]
    have incl : {v : Vertex L | v (frame 0) = x ∧ v ∈ cylinderVertexRegion frame B} ⊆
        cylinderVertexRegion frame B := by
      intro v hv
      exact (show v (frame 0) = x ∧ v ∈ cylinderVertexRegion frame B from hv).2
    have inside : ∀ e ∈ K x, Inside (graph L) (cylinderVertexRegion frame B) e :=
      fun e he => ((matchingData x).2.2 e he).mono incl
    exact section_local_of_cylinder frame B (K x) (framedMaskChain_in_cylinder hL frame B gap (K x) inside) x
  · intro x
    exact (framed_connector_card hL frame (K x) x (onLayer x)).le.trans (matchingData x).2.1

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayParallelCylinder

-- P1 SOURCE PaperA.RelayProjectedComponentClass block
/-
module

public import PaperA.RelayCanonicalComponentLift
public import PaperA.RelayBoxedEndpointGauge

/-! Project a finite integer-box filling to the physical sector quotient.
Normalization at the component root removes the choice of lift. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.PauliQuotient PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def integerLiftableComponent (C : Finset (Bond L)) : Prop := ∃ s, ConsistentBondLift C s

def canonicalComponentCoverFilling (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) (ev : even (graph L) (edgeBits C)) {s : Vertex L → Axis → ℤ}
    (valid : ConsistentBondLift C s) : TwoChain (componentCoverPeriod C) :=
  ⟨cone (canonicalComponentCoverBox C) (componentChartChain (canonicalComponentChart C s) C),
    fun _ h => ((canonicalComponentCoverFill_spec hL whole ev valid).1 h).2⟩

theorem canonicalComponentCoverFilling_independent (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) (ev : even (graph L) (edgeBits C)) {p q : Vertex L → Axis → ℤ}
    (hp : ConsistentBondLift C p) (hq : ConsistentBondLift C q) :
    canonicalComponentCoverFilling hL whole ev hp = canonicalComponentCoverFilling hL whole ev hq := by
  apply Subtype.ext
  change cone (canonicalComponentCoverBox C) (componentChartChain (canonicalComponentChart C p) C) =
    cone (canonicalComponentCoverBox C) (componentChartChain (canonicalComponentChart C q) C)
  congr 1
  unfold componentChartChain
  apply Finset.sum_congr rfl
  intro e he
  unfold chartBondWord
  congr 1
  congr 1
  funext i
  exact congrArg Fin.intCast (normalizedLift_coordinate_eq hL hp hq
    (whole_root_reaches_bond_anchors hL whole e he).1 (componentLiftRadius C+1) i)

def projectedComponentClass (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) (ev : even (graph L) (edgeBits C))
    (liftable : integerLiftableComponent C) : SectorClass L :=
  sectorClass (reduceTwoChain (L := L) (canonicalComponentCoverFilling hL whole ev liftable.choose_spec))

theorem projectedComponentClass_eq (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) (ev : even (graph L) (edgeBits C))
    (liftable : integerLiftableComponent C) {s : Vertex L → Axis → ℤ} (valid : ConsistentBondLift C s) :
    projectedComponentClass hL whole ev liftable =
      sectorClass (reduceTwoChain (L := L) (canonicalComponentCoverFilling hL whole ev valid)) := by
  unfold projectedComponentClass
  rw [canonicalComponentCoverFilling_independent hL whole ev liftable.choose_spec valid]

theorem projectedComponentClass_boundary (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) (ev : even (graph L) (edgeBits C)) (liftable : integerLiftableComponent C) :
    sectorBoundary hL (projectedComponentClass hL whole ev liftable) = edgeEncoding (edgeBits C) := by
  let F := canonicalComponentCoverFilling hL whole ev liftable.choose_spec
  have boundary : d 4 F.val = componentChartChain (canonicalComponentChart C liftable.choose) C :=
    (canonicalComponentCoverFill_spec hL whole ev liftable.choose_spec).2
  have projected : d 4 (reduceTwoChain (L := L) F).val = bondMaskChain C := by
    change d 4 (recode (reduceWord (L := L)) F.val) = _
    rw [← reduce_d (componentCoverPeriod_multiple C),boundary]
    exact (canonicalComponentCoverChain_spec hL whole ev liftable.choose_spec).2.2
  exact sectorBoundary_of_bondMask_boundary hL (reduceTwoChain (L := L) F) C projected

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayProjectedComponentClass

-- P1 SOURCE PaperA.RelayProjectedEndpointAgreement block
/-
module

public import PaperA.RelayCoordinateBoxTransport
public import PaperA.RelayProjectedComponentClass

/-! Embed the small endpoint box in the canonical integer cover of its
component. The shift is a multiple of the physical period. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast Fin.IntCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.PauliQuotient
open PaperA.Relay.Exchange PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem liftedBoxWord_eq_transport (B : Axis → Arc L) (w : Grid.Word L 4) :
    liftedBoxWord B w = transportBoxWord (fun i => liftedBoxCoordinate (B i)) w := by
  unfold liftedBoxWord transportBoxWord
  apply congrArg four
  funext i
  cases tiles w i <;> rfl

set_option maxHeartbeats 1500000 in
theorem projectedComponentClass_eq_endpointBox (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) (ev : even (graph L) (edgeBits S)) {τ : ℕ}
    (room : 2*τ+1 < L) (small : ¬Large (graph L) supDistance (τ+1) S)
    (liftable : integerLiftableComponent C) :
    let F : TwoChain L := ⟨endpointComponentFilling C τ (by omega),fun w hw =>
      ((endpointComponentFilling_spec hL whole ev room small).1 hw).2⟩
    projectedComponentClass hL whole (boundary_of_closed_subset whole.subset whole.closed ev) liftable = sectorClass F := by
  intro F
  let a := endpointComponentCentre C
  let B := endpointBox a τ (by omega)
  let Q := fun j => liftedBoxArc (B j)
  let P := componentCoverPeriod C
  let R := componentLiftRadius C
  let s := boxLiftSheets B
  let k := fun j => ((R+1 : ℕ) : ℤ) - s a j
  let f (j : Axis) (x : Fin (2*L)) : Fin P := ((x.val : ℤ)+(L : ℤ)*k j : ℤ)
  let T := canonicalComponentCoverBox C
  have localLift : ConsistentBondLift C s := whole_component_consistent_lift hL whole room small
  have evenC := boundary_of_closed_subset whole.subset whole.closed ev
  have rootValue (j : Axis) :
      ((liftedBoxCoordinate (B j) (a j)).val : ℤ)+(L : ℤ)*k j = (componentCoverCenter C j : ℤ) := by
    rw [liftedBoxCoordinate_integer_value]
    dsimp only [liftCoordinate,k,componentCoverCenter,R,a]
    push_cast
    ring
  have smallWidth (j : Axis) : (Q j).width = 2*τ := rfl
  have rootRange (j : Axis) : (Q j).start.val ≤ (liftedBoxCoordinate (B j) (a j)).val ∧
      (liftedBoxCoordinate (B j) (a j)).val ≤ (Q j).start.val+(Q j).width := by
    have ha := (endpointBox_contains a a (by omega : 2*τ < L) j).mpr
      (show coordDistance (a j) (a j) ≤ τ from by simp [coordDistance,cycleNorm])
    change (a j-(B j).start).val ≤ (B j).width at ha
    change (B j).start.val+((B j).start-(B j).start).val ≤ (B j).start.val+(a j-(B j).start).val ∧
      (B j).start.val+(a j-(B j).start).val ≤ (B j).start.val+((B j).start-(B j).start).val+(B j).width
    rw [sub_self,Fin.val_zero,Nat.add_zero]
    omega
  have bounds (j : Axis) (x : Fin (2*L)) (hx : (Q j).contains x) :
      (componentCoverCenter C j : ℤ)-R ≤ (x.val : ℤ)+(L : ℤ)*k j ∧
        (x.val : ℤ)+(L : ℤ)*k j ≤ (componentCoverCenter C j : ℤ)+R := by
    have ⟨h₁,h₂⟩ := arc_contains_val_of_nonwrap (Q j) (liftedBoxArc_nonwrapping (B j)) x hx
    have ⟨h₃,h₄⟩ := rootRange j
    rw [smallWidth] at h₂ h₄
    have hR : L ≤ R := Nat.le_add_left _ _
    have eq := rootValue j
    omega
  have eval (j : Axis) (x : Fin (2*L)) (hx : (Q j).contains x) :
      ((f j x).val : ℤ) = (x.val : ℤ)+(L : ℤ)*k j := by
    obtain ⟨lo,hi⟩ := bounds j x hx
    obtain ⟨hc,period,_⟩ := componentCover_room C j
    exact bounded_intCast_fin_value (by omega) (by omega)
  have map (j : Axis) (x : Fin (2*L)) (hx : (Q j).contains x) : (T j).contains (f j x) := by
    obtain ⟨lo,hi⟩ := bounds j x hx
    have val := eval j x hx
    have h := (componentCover_room C j).1
    change (f j x - (T j).start).val ≤ 2*R
    have eq : (T j).start.val = componentCoverCenter C j-R := rfl
    rw [Fin.sub_val_of_le (by change (T j).start.val ≤ (f j x).val; omega)]
    omega
  have step (j : Axis) (x : Fin (2*L)) (hx : insideTile (Q j) (edge x)) : f j (x+1) = f j x+1 := by
    obtain ⟨left,right⟩ := inside_arc_edge_endpoints (Q j) x hx
    have xl := (arc_contains_val_of_nonwrap (Q j) (liftedBoxArc_nonwrapping (B j)) x left).1
    have before := eval j x left
    have after := eval j (x+1) right
    have lim : (Q j).start.val+(Q j).width < 2*L := liftedBoxArc_nonwrapping (B j)
    change (x-(Q j).start).val+1 ≤ (Q j).width at hx
    rw [Fin.sub_val_of_le xl] at hx
    have edgeRoom : x.val+1 < 2*L := by omega
    rw [Fin.val_add_one_of_lt' edgeRoom] at after
    apply Fin.ext
    rw [Fin.val_add_one_of_lt' (by have := (f j (x+1)).isLt; omega)]
    omega
  have anchor (v : Vertex L) (j : Axis) :
      f j (liftedBoxCoordinate (B j) (v j)) = canonicalComponentChart C s v j := by
    unfold f canonicalComponentChart integerLiftChart
    apply congrArg (fun z : ℤ => (z : Fin P))
    rw [liftedBoxCoordinate_integer_value]
    simp only [k,normalizedLiftSheets,liftCoordinate]
    ring
  have reduced (j : Axis) (x : Fin (2*L)) : reduceCoordinate (L := L) (f j x) = reduceCoordinate x := by
    apply Fin.ext
    unfold f
    rw [reduceCoordinate_intCast_value (componentCoverPeriod_multiple C),Int.add_mul_emod_self_left,
      Int.toNat_emod (by positivity) (by positivity),Int.toNat_natCast,Int.toNat_natCast,reduceCoordinate,Fin.val_natCast]
  let G := recode (liftedBoxWord B) F.val
  obtain ⟨oldLocal,oldBd,oldProject⟩ := endpointComponentFilling_projected_lift hL whole ev room small
  let G' := recode (transportBoxWord f) G
  have newLocal : G' ∈ localChains T 2 := transportBoxWord_local f Q T (fun j => (componentCover_room C j).2.2)
    map step oldLocal
  have transported : recode (transportBoxWord f) (recode (liftedBoxWord B) (bondMaskChain C)) =
      componentChartChain (canonicalComponentChart C s) C := by
    rw [bondMaskChain_sum,map_sum,map_sum,componentChartChain]
    apply Finset.sum_congr rfl
    intro e _
    rw [recode_atom,recode_atom,edgeKey_bond_anchor hL,liftedBoxWord_eq_transport,transportBoxWord_native,
      transportBoxWord_native,chartBondWord]
    exact congrArg (fun x => atom (native {(bondAnchor e).1} x)) (funext (anchor (bondAnchor e).2))
  have newBd : d 4 G' = componentChartChain (canonicalComponentChart C s) C := by
    change d 4 (recode (transportBoxWord f) G) = _
    rw [← transportBoxWord_d f Q G (fun w hw => (oldLocal hw).1) step,
      show d 4 G = _ from oldBd,transported]
  let H : TwoChain P := ⟨G',fun _ h => (newLocal h).2⟩
  have hproj : reduceTwoChain (L := L) H = F := by
    apply Subtype.ext
    change recode (reduceWord (L := L)) (recode (transportBoxWord f) G) = F.val
    rw [transportBoxWord_reduce f reduced]
    exact oldProject
  rw [projectedComponentClass_eq hL whole evenC liftable localLift,← hproj]
  refine projected_lifted_filling_class_unique (componentCoverPeriod_multiple C) T _ H ?_ newLocal ?_
  · exact (canonicalComponentCoverFill_spec hL whole evenC localLift).1
  · exact (canonicalComponentCoverFill_spec hL whole evenC localLift).2.trans newBd.symm

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayProjectedEndpointAgreement

-- P1 SOURCE PaperA.RelayScanPhase block
/-
module

public import PaperA.RelayNativeSystem
public import PaperA.IsingSpinBond

/-! Appendix U, relay:lem:scan. The sign of a native scan, including idle
slots, is the character of the applied chain closed by the endpoint sections. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical symmDiff BigOperators
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.Ising

variable {L : ℕ} [NeZero L]

abbrev Word (L : ℕ) [NeZero L] := List (Option (SingleFaceLabel L))

def endState (hL : 5 ≤ L) (s : Syndrome (L := L)) : Word L → Syndrome (L := L)
  | [] => s
  | none :: rest => endState hL s rest
  | some a :: rest => endState hL (updateSyndrome hL a s) rest

def appliedClass (hL : 5 ≤ L) : Word L → PauliClass L
  | [] => 0
  | none :: rest => appliedClass hL rest
  | some a :: rest => labelClass hL a + appliedClass hL rest

def totalIncrement (hL : 5 ≤ L) (base : SyndromeSection hL)
    (s : Syndrome (L := L)) : Word L → logicalKernel hL
  | [] => 0
  | none :: rest => totalIncrement hL base s rest
  | some a :: rest => sectionIncrement hL base s a +
    totalIncrement hL base (updateSyndrome hL a s) rest

def signProduct (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (s : Syndrome (L := L)) : Word L → ℝ
  | [] => 1
  | none :: rest => signProduct hL base χ s rest
  | some a :: rest => nativeSectionSign hL base χ s a *
    signProduct hL base χ (updateSyndrome hL a s) rest

theorem totalIncrement_val (hL : 5 ≤ L) (base : SyndromeSection hL)
    (s : Syndrome (L := L)) (word : Word L) :
    (totalIncrement hL base s word).val =
      (base s).val + appliedClass hL word - (base (endState hL s word)).val := by
  induction word generalizing s with
  | nil => simp [totalIncrement,appliedClass,endState]
  | cons step rest ih =>
    cases step with
    | none => exact ih s
    | some a =>
      change (sectionIncrement hL base s a).val +
        (totalIncrement hL base (updateSyndrome hL a s) rest).val =
        (base s).val + (labelClass hL a + appliedClass hL rest) -
          (base (endState hL (updateSyndrome hL a s) rest)).val
      rw [ih]
      change ((base s).val + labelClass hL a - (base (updateSyndrome hL a s)).val) +
        ((base (updateSyndrome hL a s)).val + appliedClass hL rest -
          (base (endState hL (updateSyndrome hL a s) rest)).val) = _
      abel

theorem signProduct_eq_character (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (s : Syndrome (L := L)) (word : Word L) :
    signProduct hL base χ s word = spinSign (χ (totalIncrement hL base s word)) := by
  induction word generalizing s with
  | nil => simp [signProduct,totalIncrement,spinSign]
  | cons step rest ih =>
    cases step with
    | none => exact ih s
    | some a =>
      simp only [signProduct,totalIncrement,map_add,spinSign_add,ih]
      rfl

/-- A geometric certificate only has to identify the class of the applied
word with its two endpoint fillings. In characteristic two, the difference
of the endpoint sections equals their sum. -/
theorem signProduct_eq_neg_one_of_closed_class (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (s : Syndrome (L := L)) (word : Word L)
    (sheet : logicalKernel hL) (detected : χ sheet = 1)
    (classEq : (base s).val + appliedClass hL word + (base (endState hL s word)).val = sheet.val) :
    signProduct hL base χ s word = -1 := by
  have h : totalIncrement hL base s word = sheet := by
    apply Subtype.ext
    rw [totalIncrement_val]
    have negative (x : PauliClass L) : -x = x := neg_eq_of_add_eq_zero_left (ZModModule.add_self x)
    rw [sub_eq_add_neg,negative]
    exact classEq
  rw [signProduct_eq_character,h,detected]
  simp [spinSign]

def padTo (n : ℕ) (word : Word L) : Word L :=
  word ++ List.replicate (n - word.length) none

theorem padTo_length (n : ℕ) (word : Word L) (bound : word.length ≤ n) :
    (padTo n word).length = n := by
  simp only [padTo,List.length_append,List.length_replicate]
  omega

theorem signProduct_append (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (s : Syndrome (L := L)) (word rest : Word L) :
    signProduct hL base χ s (word ++ rest) =
      signProduct hL base χ s word * signProduct hL base χ (endState hL s word) rest := by
  induction word generalizing s with
  | nil => simp [signProduct,endState]
  | cons step word ih =>
    cases step with
    | none => exact ih s
    | some a => simp only [List.cons_append,signProduct,endState,ih,mul_assoc]

theorem idle_signProduct (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (s : Syndrome (L := L)) (n : ℕ) :
    signProduct hL base χ s (List.replicate n none) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,signProduct] using ih

theorem padTo_signProduct (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (s : Syndrome (L := L)) (n : ℕ) (word : Word L) :
    signProduct hL base χ s (padTo n word) = signProduct hL base χ s word := by
  rw [padTo,signProduct_append,idle_signProduct,mul_one]

def paddedLayers (n : ℕ) (layers : List (Word L)) : Word L := layers.flatMap (padTo n)

theorem paddedLayers_length (n : ℕ) (layers : List (Word L))
    (fit : ∀ word ∈ layers, word.length ≤ n) :
    (paddedLayers n layers).length = layers.length * n := by
  induction layers with
  | nil => simp [paddedLayers]
  | cons word rest ih =>
    have hword := fit word List.mem_cons_self
    have hrest := ih (fun w hw => fit w (List.mem_cons_of_mem _ hw))
    change (padTo n word ++ paddedLayers n rest).length = (rest.length + 1) * n
    rw [List.length_append,padTo_length n word hword,hrest,Nat.add_mul,one_mul,Nat.add_comm]

theorem native_slot_budget (M : ℕ) (layers : List (Word L))
    (count : layers.length = (M + 2) * L) (fit : ∀ word ∈ layers, word.length ≤ L)
    (room : M + 2 ≤ L) :
    (paddedLayers L layers).length = (M + 2) * L ^ 2 ∧
      (paddedLayers L layers).length ≤ L ^ 3 := by
  rw [paddedLayers_length L layers fit,count,pow_two,Nat.mul_assoc]
  exact ⟨rfl, (Nat.mul_le_mul_right (L * L) room).trans (by rw [pow_succ,pow_two,Nat.mul_assoc])⟩

section Prefix
variable {E : Type*}

/-- A boundary prefix and a completed exchange may share edges freely. Only
the residual outside that exchange enters the density estimate. -/
theorem prefix_outside_le_residual (E₀ applied residual exchange : Finset E)
    (past : E₀ ⊆ exchange) (eqn : applied = E₀ ∆ residual) :
    (applied \ exchange).card ≤ residual.card := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨hm,hout⟩ := Finset.mem_sdiff.mp he
  rw [eqn] at hm
  exact (Finset.mem_symmDiff.mp hm).elim (fun h => (hout (past h.1)).elim) And.left

end Prefix

section Cut
open PaperA.FK
variable {V E : Type*} [Fintype E]

def cutEdges (G : Graph V E) (P : Finset E) (side : Finset V) : Finset E :=
  P.filter fun e => (G.src e ∈ side ∧ G.dst e ∉ side) ∨ (G.dst e ∈ side ∧ G.src e ∉ side)

/-- Sum a layer boundary over one side of a cut. Internal edges appear
twice, and each crossing edge appears once. -/
theorem cut_crossing_parity (G : Graph V E) (P : Finset E) (side : Finset V) :
    (∑ v ∈ side, (incident G).mulVecLin (edgeBits P) v) = ((cutEdges G P side).card : Bit) := by
  have endpoint (x : V) :
      (∑ v ∈ side, if v = x then (1 : Bit) else 0) = if x ∈ side then 1 else 0 := by
    by_cases h : x ∈ side <;> simp [h]
  have column (e : E) :
      (∑ v ∈ side, incident G v e) =
        if (G.src e ∈ side ∧ G.dst e ∉ side) ∨ (G.dst e ∈ side ∧ G.src e ∉ side) then 1 else 0 := by
    unfold incident
    rw [Finset.sum_add_distrib,endpoint,endpoint]
    by_cases hs : G.src e ∈ side <;> by_cases hd : G.dst e ∈ side <;>
      simp [hs,hd,show (1 : Bit) + 1 = 0 by decide]
  change (∑ v ∈ side, ∑ e : E, incident G v e * edgeBits P e) = _
  rw [Finset.sum_comm]
  have iP : (Finset.univ.filter fun e => e ∈ P) = P := by ext e; simp
  calc
    _ = ∑ e : E, if e ∈ P then ∑ v ∈ side, incident G v e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_mul]
      by_cases he : e ∈ P <;> simp [edgeBits,he]
    _ = ∑ e ∈ P, ∑ v ∈ side, incident G v e := by
      rw [← Finset.sum_filter,iP]
    _ = ∑ _e ∈ cutEdges G P side, (1 : Bit) := by
      simp only [column,cutEdges,Finset.sum_filter]
    _ = _ := by simp

theorem cut_crossings_odd_of_source_charge (G : Graph V E) (P : Finset E) (side : Finset V)
    (U : Bits V) (boundary : (incident G).mulVecLin (edgeBits P) = U)
    (charge : (∑ v ∈ side, U v) = 1) : (cutEdges G P side).card % 2 = 1 := by
  have hp := cut_crossing_parity G P side
  rw [boundary,charge] at hp
  exact (ZMod.natCast_eq_natCast_iff _ 1 2).mp hp.symm

end Cut
end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayScanPhase

-- P1 SOURCE PaperA.RelayTravelMembraneCoordinates block
/-
module

public import PaperA.RelayLaneLogicalPhase

/-! The representative chosen by the concrete cuts has the usual
physical membrane class, independently of the cut origins. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.PauliQuotient PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def physicalTravelDirection (frame : Equiv.Perm Axis) : MembraneDirection :=
  ⟨longitudinalTravelAxes.val.map frame.toEmbedding, by rw [Finset.card_map,longitudinalTravelAxes.property]⟩

omit [NeZero L] in
theorem dirs_axis_transport (f : Equiv.Perm Axis) (w : Grid.Word L 4) :
    dirs (axisWordEquiv f w) = (dirs w).map f.toEmbedding := by
  ext i
  obtain ⟨j,rfl⟩ := f.surjective i
  simp only [dirs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map_equiv,Equiv.symm_apply_apply]
  rw [axisWordEquiv_tiles]

omit [NeZero L] in
theorem usesClosingEdges_iff_all_tiles (w : Grid.Word L 4) :
    usesClosingEdges w ↔ ∀ (i : Axis) (x : Fin L), tiles w i = edge x → x.val+1 = L := by
  refine ⟨fun h _ _ eq => edge_closes_of_usesClosingEdges h eq,?_⟩
  obtain ⟨a,b,c,e,⟨⟩⟩ := w
  intro every
  have local₀ : ∀ x : Fin L, a = edge x → x.val+1=L := every 0
  have local₁ : ∀ x : Fin L, b = edge x → x.val+1=L := every 1
  have local₂ : ∀ x : Fin L, c = edge x → x.val+1=L := every 2
  have local₃ : ∀ x : Fin L, e = edge x → x.val+1=L := every 3
  cases a <;> cases b <;> cases c <;> cases e <;> simp only [usesClosingEdges] <;> grind

omit [NeZero L] in
theorem usesClosingEdges_axis_transport (f : Equiv.Perm Axis) (w : Grid.Word L 4) :
    usesClosingEdges (axisWordEquiv f w) ↔ usesClosingEdges w := by
  rw [usesClosingEdges_iff_all_tiles,usesClosingEdges_iff_all_tiles]
  constructor
  · intro h i x eq
    apply h (f i) x
    rwa [axisWordEquiv_tiles]
  · intro h i x eq
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [axisWordEquiv_tiles] at eq
    exact h j x eq

private theorem fullSweep_finSum {n : ℕ} (C : Chain (Grid.Word L n)) :
    sweep 0 L C = ∑ x : Fin L, cons (edge x) C := by
  rw [sweep,LinearMap.sum_apply,← Fin.sum_univ_eq_sum_range]
  simp only [zero_add,Fin.cast_val_eq_self]

def longitudinalTravelFace (x y : Fin L) : Grid.Word L 4 := (edge x,(vertex 0,(vertex 0,(edge y,()))))

theorem coordinateMembraneClass_travel_sum : coordinateMembraneClass (L := L) longitudinalTravelAxes =
    ∑ x : Fin L, ∑ y : Fin L, atom (longitudinalTravelFace x y) := by
  let unit : Chain (Grid.Word L 0) := atom ()
  have form (x y : Fin L) : atom (longitudinalTravelFace x y) =
      cons (edge x) (cons (vertex 0) (cons (vertex 0) (cons (edge y) unit))) := by
    simp only [unit,longitudinalTravelFace,cons_atom (n := 0),cons_atom (n := 1),cons_atom (n := 2),cons_atom (n := 3)]
  have representative : membraneRepresentative (L := L) longitudinalTravelAxes.val =
      longitudinalTravelFace closingCoordinate closingCoordinate := by rfl
  unfold coordinateMembraneClass
  rw [representative,form]
  rw [p_cons (n := 3),p_cons (n := 2),p_cons (n := 1),p_cons (n := 0)]
  simp only [circleP,closingCoordinate_val_add_one,ite_true]
  change sweep 0 L (cons (vertex 0) (cons (vertex 0) (sweep 0 L unit))) = _
  rw [fullSweep_finSum (n := 3),fullSweep_finSum (n := 0)]
  simp only [map_sum,form]

theorem physicalTravelMembrane_projection (frame : Equiv.Perm Axis) (s : Vertex L) :
    torusP 4 (physicalTravelMembrane frame s).val = coordinateMembraneClass (L := L) (physicalTravelDirection frame) := by
  let a := closingCoordinate (L := L) + s 0
  let b := closingCoordinate (L := L) + s 3
  let U := coordinateMembraneClass (L := L) (physicalTravelDirection frame)
  change torusP 4 (recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm
    (coordinateMembraneClass (L := L) longitudinalTravelAxes))) = U
  rw [coordinateMembraneClass_travel_sum]
  simp only [map_sum,recode_atom]
  have term (x y : Fin L) : torusP 4 (atom (axisWordEquiv frame ((shiftWordEquiv s).symm (longitudinalTravelFace x y)))) =
      if x = a ∧ y = b then U else 0 := by
    rw [torusP_atom_eq_representative,dirs_axis_transport]
    have orientation : dirs ((shiftWordEquiv s).symm (longitudinalTravelFace x y)) = longitudinalTravelAxes.val := by
      ext i
      simp only [dirs,Finset.mem_filter,Finset.mem_univ,true_and,longitudinalTravelAxes]
      fin_cases i
      · change true = true ↔ (0 : Axis) ∈ ({0,3} : Finset Axis); decide
      · change false = true ↔ (1 : Axis) ∈ ({0,3} : Finset Axis); decide
      · change false = true ↔ (2 : Axis) ∈ ({0,3} : Finset Axis); decide
      · change true = true ↔ (3 : Axis) ∈ ({0,3} : Finset Axis); decide
    rw [orientation]
    have closing : usesClosingEdges (axisWordEquiv frame ((shiftWordEquiv s).symm (longitudinalTravelFace x y))) ↔
        x = a ∧ y = b := by
      rw [usesClosingEdges_axis_transport]
      change ((x + -(s 0)).val+1=L ∧ (y + -(s 3)).val+1=L ∧ True) ↔ _
      have one (q t : Fin L) : (q + -t).val+1=L ↔ q = closingCoordinate + t := by
        constructor
        · intro h
          have eq : q + -t = closingCoordinate := Fin.ext (by
            have hc := closingCoordinate_val_add_one (L := L)
            omega)
          calc
            q = q + -t + t := by abel
            _ = _ := congrArg (·+t) eq
        · intro h
          rw [h,add_assoc,add_neg_cancel,add_zero,closingCoordinate_val_add_one]
      simp only [one,and_true,a,b]
    simp only [closing]
    rfl
  simp_rw [term]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ ne
    simp [ne]
  · simp

theorem laneTravelMembrane_physical_directions (lane : Lane L) :
    (physicalTravelDirection (stageCylinderFrame lane.f)).val = {lane.f.long,lane.f.travel} := by
  simp only [physicalTravelDirection,longitudinalTravelAxes,Finset.map_insert,Finset.map_singleton,
    Equiv.toEmbedding_apply,stageCylinderFrame_long,(stageCylinderFrame_transverse lane.f).2.2]

set_option maxHeartbeats 850000 in
theorem physicalTravelMembrane_class_eq_coordinate (frame : Equiv.Perm Axis) (s : Vertex L) :
    let M := (⟨coordinateMembraneClass (L := L) (physicalTravelDirection frame),
      (coordinateMembraneClass_grade_cycle (physicalTravelDirection frame)).1⟩ : TwoChain L)
    sectorClass (physicalTravelMembrane frame s) = sectorClass M := by
  intro M
  have closedM : d 4 M.val = 0 := (coordinateMembraneClass_grade_cycle (physicalTravelDirection frame)).2
  refine sectorClass_of_matching_membrane (physicalTravelMembrane frame s) M (physicalTravelMembrane_closed frame s) closedM ?_
  intro I
  have projM : torusP 4 M.val = M.val := torusP_idempotent 4 (atom (membraneRepresentative (L := L)
    (physicalTravelDirection frame).val))
  rw [physicalTravelMembrane_projection,projM]

theorem physicalTravelMembrane_class_independent_of_translation (frame : Equiv.Perm Axis) (s t : Vertex L) :
    sectorClass (physicalTravelMembrane frame s) = sectorClass (physicalTravelMembrane frame t) := by
  apply sectorClass_of_matching_membrane _ _ (physicalTravelMembrane_closed frame s) (physicalTravelMembrane_closed frame t)
  intro I
  rw [physicalTravelMembrane_projection,physicalTravelMembrane_projection]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayTravelMembraneCoordinates

-- P1 SOURCE PaperA.RelayTravelStageOddCut block
/-
module

public import PaperA.RelayPrismTravelCut
public import PaperA.RelayLaneScanChain

/-! At an interior travel cut separating the two enlarged tubes, the
native relay stage has odd longitudinal/travel double-cut parity. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Relay.Tube PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

theorem travel_box_offset_right (f : Directions) (a v : Vertex L) (frame : Equiv.Perm Axis)
    (frameLong : frame 0 = f.long) {r g : ℕ} (room : g+2*r < L)
    (inside : v ∈ tube f.long r (shift (frame 3) g a)) :
    g ≤ (v (frame 3) - (a (frame 3) - (r : Fin L))).val := by
  let j := frame 3
  have transverse : j ≠ f.long := by rw [← frameLong]; exact frame.injective.ne (by decide)
  let z := v j - (shift j g a j - (r : Fin L))
  have dz : z.val ≤ 2*r := (coordDistance_le_iff_offset _ _ (by omega : 2*r < L)).mp (inside j transverse)
  have delta : v j - (a j - (r : Fin L)) = z + (g : Fin L) := by
    dsimp [z]
    rw [shift_at]
    abel
  have cg : (g : Fin L).val = g := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  change g ≤ (v j-(a j-(r : Fin L))).val
  rw [delta,Fin.val_add_eq_of_add_lt (by rw [cg]; omega),cg]
  omega

set_option maxHeartbeats 850000 in
theorem parallelTubeNativeFaceWord_travel_doubleCut_odd (hL : 5 ≤ L) (f : Directions)
    (a : Vertex L) (frame : Equiv.Perm Axis) (frameLong : frame 0 = f.long)
    {P : Finset (Bond L) × Finset (Bond L)} {otherU otherW : Set (Vertex L)} {ρ g τ : ℕ}
    (room : g+2*(ρ+(τ+3))+1 < L)
    (ex : TubeExchange P (tube f.long ρ a) (tube f.long ρ (shift (frame 3) g a)) otherU otherW τ
      (Pi.single f.long 1))
    (phys₁ : physical (edgeBits P.1)) (phys₂ : physical (edgeBits P.2))
    (m : ℕ) (left : 2*(ρ+(τ+3)) ≤ m) (right : m < g) (s : Vertex L) (o₀ : Fin L)
    (travelShift : s 3 = closingCoordinate - (a (frame 3) - ((ρ+(τ+3) : ℕ) : Fin L) + (m : Fin L))) :
    let E := Exchange.selected (graph L) P (tube f.long ρ a ∪ tube f.long ρ (shift (frame 3) g a))
    let W := (faceWordTwoChain hL (parallelTubeNativeFaceWord hL f a (frame 3) frame o₀ ρ g τ room E)).val
    ((doubleCutFaces longitudinalTravelAxes (recode (shiftWordEquiv s) (recode (axisWordEquiv frame.symm) W))).card : ZMod 2) = 1 := by
  intro E W
  let r := ρ+(τ+3)
  let c := closingCoordinate (L := L) - s 0
  let B := tubeScanBox a r g (frame 3) frame (by omega)
  let S := fun x => transverseSection (framedMaskChain frame (parallelTubeConnector hL f a r E x)) x
  let T := transverseSection (framedMaskChain frame E) c + S c
  let V := tube f.long ρ a
  let X := tube f.long ρ (shift (frame 3) g a)
  have transverse : frame 3 ≠ f.long := by rw [← frameLong]; exact frame.injective.ne (by decide)
  have input := parallelTube_sweep_input hL f a transverse frame frameLong room ex phys₁ phys₂
  have phase := parallelTubeNativeFaceWord_longitudinal_doubleCut hL f a transverse frame frameLong
    room ex phys₁ phys₂ longitudinalTravelAxes (by decide) s o₀
  rw [phase]
  have localT : T ∈ localChains B 1 := by
    have loc := Submodule.add_mem _ (input.sections_local c) (input.connectors_local c)
    rw [← tubeScanBox_decompose B] at loc
    exact loc
  have mark : (B 2).start = a (frame 3) - (r : Fin L) := rfl
  have trans : s 3 = closingCoordinate - ((B 2).start + (m : Fin L)) := travelShift
  change ((doubleCutFaces longitudinalTravelAxes (recode (shiftWordEquiv s)
    (cons (edge c) T))).card : ZMod 2) = 1
  rw [prism_doubleCut_eq_side_charge s B m (by omega) trans c (by exact sub_add_cancel _ _) T localT,
    input.transport c,outgoingSection_cutEndpoint_sum hL,frameLong]
  let A := cutEndpointSet f.long c true (Exchange.selected (graph L) P V)
  let D := cutEndpointSet f.long c true (Exchange.selected (graph L) P X)
  obtain ⟨apart,oddA,_,nearA,nearD⟩ := tube_exchange_cut_endpoints hL f.long c true ex (by simp) phys₁ phys₂
  have unionE : E = Exchange.selected (graph L) P V ∪ Exchange.selected (graph L) P X := by
    unfold E Exchange.selected
    ext e
    rw [touching_union]
    simp only [Finset.mem_union]
    rfl
  change lastArcSideCharge (B 2) m (∑ v ∈ cutEndpointSet f.long c true E, atom (frameVertexWord frame v).2) = 1
  rw [unionE,cutEndpointSet_union,map_sum,Finset.sum_union apart]
  have lower (v : Vertex L) (hv : v ∈ A) : (v (frame 3) - (B 2).start).val ≤ m := by
    have hv' : v ∈ tube f.long r a := neighbourhood_tube_in_expanded (nearA v hv)
    rw [mark]
    exact ((coordDistance_le_iff_offset _ _ (by omega : 2*r < L)).mp (hv' _ transverse)).trans left
  have upper (v : Vertex L) (hv : v ∈ D) : ¬(v (frame 3) - (B 2).start).val ≤ m := by
    have hv' : v ∈ tube f.long r (shift (frame 3) g a) := neighbourhood_tube_in_expanded (nearD v hv)
    rw [mark]
    exact not_le_of_gt (right.trans_le (travel_box_offset_right f a v frame frameLong (by omega) hv'))
  have value (v : Vertex L) : lastArcSideCharge (B 2) m (atom (frameVertexWord frame v).2) =
      if (v (frame 3) - (B 2).start).val ≤ m then 1 else 0 := by
    rw [lastArcSideCharge_atom]
    rfl
  change (∑ v ∈ A, lastArcSideCharge (B 2) m (atom (frameVertexWord frame v).2)) +
    (∑ v ∈ D, lastArcSideCharge (B 2) m (atom (frameVertexWord frame v).2)) = 1
  rw [Finset.sum_congr rfl (fun v hv => (value v).trans (ite_eq_left (lower v hv))),
    Finset.sum_eq_zero (fun v hv => (value v).trans (ite_eq_right (upper v hv))),add_zero]
  have parity : (A.card : ZMod 2) = 1 :=
    (ZMod.natCast_eq_natCast_iff A.card 1 2).mpr (by
      change A.card % 2 = 1 % 2
      exact Nat.odd_iff.mp oddA)
  simpa using parity

set_option maxHeartbeats 850000 in
theorem relayStage_travel_doubleCut_odd (lane : Lane L) (hL : 5 ≤ L) {τ B : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) (fits : LaneSweepFits lane τ B)
    {u : LaneTuple lane} (dom : lane.densityDomain τ u) (i : Fin (lane.M+2))
    (first : i.val ≠ 0) (last : i.val ≠ lane.M+1)
    (m : ℕ) (left : 2*(lane.rho+(τ+3)) ≤ m) (right : m < stageCylinderGap lane i) (s : Vertex L)
    (travelShift : s 3 = closingCoordinate - ((stageSweepBox lane i τ (fits.room i) 2).start + (m : Fin L))) :
    let frame := stageCylinderFrame lane.f
    let W := (faceWordTwoChain hL (stageWordOnTuple lane hL fits u i)).val
    ((doubleCutFaces longitudinalTravelAxes (recode (shiftWordEquiv s) (recode (axisWordEquiv frame.symm) W))).card : ZMod 2) = 1 := by
  intro frame W
  let t := lane.run i.val u
  let a := stageCylinderCentre lane i
  have ran := lane_run_has_types lane hL cut gap u ⟨dom.1,dom.2.1⟩ i.val (by omega) (fun j _ => dom.2.2.1 j)
  obtain ⟨active,U,V,ex⟩ := stageCylinder_transverse_pair lane hL cut gap i (P := (t.1,t.2 i))
    ran.1.1 (ran.1.2 i) (dom.2.2.1 i)
  have dir : stageCylinderDirection lane i = frame 3 := by
    rw [show frame 3 = lane.f.travel from (stageCylinderFrame_transverse lane.f).2.2]
    simp only [stageCylinderDirection,first,last,or_self,ite_false]
  rw [dir] at ex
  have odd := parallelTubeNativeFaceWord_travel_doubleCut_odd hL lane.f a frame (stageCylinderFrame_long lane.f)
    (fits.room i) ex ran.1.1 (ran.1.2 i) m left right s (lane.a lane.f.long) travelShift
  change ((doubleCutFaces longitudinalTravelAxes (recode (shiftWordEquiv s) (recode (axisWordEquiv frame.symm)
    (faceWordTwoChain hL (stageFaceWord lane hL i τ (fits.room i)
      (PaperA.Relay.Density.scanDifference t.1 (t.2 i)))).val))).card : ZMod 2) = 1
  simpa only [stageFaceWord,PaperA.Relay.Density.scanDifference,Exchange.selected,active,dir] using odd

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayTravelStageOddCut
