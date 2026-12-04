module

public import PaperA.Incidence

/-!
# G.5 · Incidence

Paper label: ae:lem:incidence.

Checked Lean declarations:
- `PaperA.Incidence.incidence`
- `PaperA.Incidence.nativeCoupling_boundary`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FaceUpdate block
/-
module
public import PaperA.ComponentBox
public import PaperA.OccupiedComponents

/-! Locality of the residue for the componentwise branch of the fixed decoder. -/
@[expose] public section
namespace PaperA.Cubical
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Components
variable {L : ℕ} [NeZero L]

def contact (s t : Shape (Fin L)) := ∃ v, corner s v ∧ corner t v
def meet (e e' : Edge (Fin L)) := contact e.shape e'.shape
abbrev EC (L : ℕ) := Chain (Edge (Fin L))
abbrev FC (L : ℕ) := Chain (Face (Fin L))

def covers (B : ShortBox L) (C : Finset (Edge (Fin L))) := ∀ e ∈ C, localized B e.shape
def encloses (B I : ShortBox L) := ∀ i x, I.inside i x → B.inside i x

private def endpoints (C : Finset (Edge (Fin L))) (i : Axis) : Finset (Fin L) :=
  C.biUnion fun e => {(e.shape i).1, (e.shape i).2}

omit [NeZero L] in
private theorem all_endpoints {C : Finset (Edge (Fin L))} {B : ShortBox L} :
    covers B C ↔ ∀ i x, x ∈ endpoints C i → (B.arc i).contains x := by
  constructor
  · intro h i x hx
    obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_insert.mp hx with rfl | hlast
    · exact (h e he i).1
    · exact Finset.mem_singleton.mp hlast ▸ (h e he i).2
  · intro h e he i
    exact ⟨h i _ (Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_self ..⟩),
      h i _ (Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)⟩

/-- The intrinsic hull simultaneously minimizes all four coordinate intervals. -/
theorem intrinsic_component {C : Finset (Edge (Fin L))} (ne : C.Nonempty) {B : ShortBox L}
    (hB : covers B C) :
    ∃ I : ShortBox L, covers I C ∧ ∀ U : ShortBox L, covers U C → encloses U I := by
  have pick (i : Axis) :
      ∃ A : Arc L, 2 * A.width < L ∧ (∀ x ∈ endpoints C i, A.contains x) ∧
        ∀ T : Arc L, 2 * T.width < L → (∀ x ∈ endpoints C i, T.contains x) →
          ∀ x, A.contains x → T.contains x := by
    obtain ⟨e,he⟩ := ne
    have nonempty : (endpoints C i).Nonempty := ⟨_, Finset.mem_biUnion.mpr
      ⟨e,he,Finset.mem_insert_self ..⟩⟩
    obtain ⟨A, hshort, ha, _, _, hn⟩ := Arc.intrinsic nonempty (B.arc i) (B.short i)
      ((all_endpoints.mp hB) i)
    exact ⟨A, hshort, ha, hn⟩
  choose a hshort ha hn using pick
  let I : ShortBox L := ⟨fun i => (a i).start, fun i => (a i).width, hshort⟩
  exact ⟨I, all_endpoints.mpr ha, fun U hu i => hn i (U.arc i) (U.short i) ((all_endpoints.mp hu) i)⟩

def edgeChain (C : Finset (Edge (Fin L))) : EC L := ∑ e ∈ C, atom e

def good (s : EC L) (τ : ℕ) : Prop :=
  ∀ C ∈ allParts meet s.support, ∃ B : ShortBox L, (∀ i, B.width i ≤ τ) ∧ covers B C

def correction (F : Finset (Edge (Fin L)) → FC L) (s : EC L) : FC L :=
  ∑ C ∈ allParts meet s.support, F C

def faceSpace (B : ShortBox L) : Submodule (ZMod 2) (FC L) :=
  Finsupp.supported _ _ {p | localized B p.shape}

omit [NeZero L] in
theorem corner_of_slice {s : Shape (Fin L)} {i : Axis} {u : Fin L}
    (hu : u = (s i).1 ∨ u = (s i).2) {v : Vertex L} (hv : corner (slice s i u) v) : corner s v := by
  intro k
  by_cases hk : k = i
  · subst k
    have he : v i = u := by simpa [slice] using hv i
    exact he ▸ hu
  · simpa [slice, Function.update_of_ne hk] using hv k

omit [NeZero L] in
private theorem side_corners (s : Shape (Fin L)) (i j : Axis) {e : Edge (Fin L)}
    (he : e ∈ (sides s i j).support) : ∀ v, corner e.shape v → corner s v := by
  obtain h | h := Finset.mem_union.mp (Finsupp.support_add he)
  · have h' := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    subst e
    exact fun _ => corner_of_slice (Or.inl rfl)
  · have h' := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    subst e
    exact fun _ => corner_of_slice (Or.inr rfl)

omit [NeZero L] in
theorem boundary_corners (f : Face (Fin L)) {e : Edge (Fin L)} (he : e ∈ (boundaryFace f).support) :
    ∀ v, corner e.shape v → corner f.shape v := by
  rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h
  · exact side_corners _ f.first f.second h
  · exact side_corners _ f.second f.first h

private theorem face_local (f : Face (Fin L)) (base : Vertex L)
    (hf : f.shape = cellShape (fun i => i = f.first ∨ i = f.second) base)
    (τ : ℕ) (cut : 2*(2*τ+1)<L) : localized (updateBox f base τ cut) f.shape := by
  apply (localized_iff_corners ..).mpr
  intro v hv i
  have bound := corner_offset hf hv i
  change (v i - (base i - (τ : Fin L))).val ≤ 2*τ+faceStep f i
  rw [show v i - (base i - (τ : Fin L)) = (v i - base i) + τ by abel, Fin.val_add]
  have hτ : (τ : Fin L).val ≤ τ := Nat.mod_le ..
  exact (Nat.mod_le _ _).trans (by omega)

/-- From the old cutoff alone, every affected occupied edge, before or after
the update, fits in B_f. Unaffected components keep their complete edge lists. -/
theorem update_locality (s : EC L) (f : Face (Fin L)) (base : Vertex L)
    (hf : f.shape = cellShape (fun i => i = f.first ∨ i = f.second) base)
    (τ : ℕ) (cut : 2*(2*τ+1)<L) (hs : good s τ) :
    let B := updateBox f base τ cut
    let t := s + boundaryFace f
    let P := affected meet s.support (fun e => contact e.shape f.shape)
    (∀ e, (e ∈ s.support ∨ e ∈ t.support) → P e → localized B e.shape) ∧
    (∀ C ∈ allParts meet t.support, ∃ U : ShortBox L, covers U C) ∧
    ∀ F : Finset (Edge (Fin L)) → FC L,
      (∀ C, covers B C → F C ∈ faceSpace B) →
      correction F s + atom f + correction F t ∈ faceSpace B := by
  let B := updateBox f base τ cut
  let t := s + boundaryFace f
  let D := (boundaryFace f).support
  let touch := fun e : Edge (Fin L) => contact e.shape f.shape
  let P := affected meet s.support touch
  have hfB := face_local f base hf τ cut
  have diff (e : Edge (Fin L)) (hd : e ∉ D) : e ∈ s.support ↔ e ∈ t.support := by
    have hz := Finsupp.notMem_support_iff.mp hd
    simp [t,Finsupp.mem_support_iff,hz]
  have onD (e : Edge (Fin L)) (he : e ∈ D) : touch e := by
    let v : Vertex L := fun i => (e.shape i).1
    have hv : corner e.shape v := fun _ => Or.inl rfl
    exact ⟨v,hv,boundary_corners f he v hv⟩
  have near (e : Edge (Fin L)) (he : e ∈ D) (w : Edge (Fin L)) (h : meet e w) : touch w := by
    obtain ⟨v,ve,vw⟩ := h
    exact ⟨v,vw,boundary_corners f he v ve⟩
  have loc (e : Edge (Fin L)) (he : e ∈ s.support ∨ e ∈ t.support) (hm : P e) : localized B e.shape := by
    by_cases ho : e ∈ s.support
    · obtain ⟨a,ha,⟨v,va,vf⟩,conn⟩ := (affected_old meet ho).mp hm
      let C := part meet s.support a
      obtain ⟨U, hw, hC⟩ := hs C (Finset.mem_image_of_mem _ ha)
      have vaU := (localized_iff_corners ..).mp (hC a (Finset.mem_filter.mpr ⟨ha,.refl _⟩)) v va
      have inc := incident_inside_updateBox U f base hf τ cut hw v vf vaU
      have eU := hC e (Finset.mem_filter.mpr ⟨ho,conn⟩)
      exact fun i => ⟨inc i _ (eU i).1,inc i _ (eU i).2⟩
    · have hd : e ∈ D := by
        by_contra hn
        exact ho ((diff e hn).mpr (he.resolve_left ho))
      exact (localized_iff_corners ..).mpr fun v hv =>
        (localized_iff_corners ..).mp hfB v (boundary_corners f hd v hv)
  have sym {x y : Edge (Fin L)} : meet x y → meet y x := fun ⟨v,hx,hy⟩ => ⟨v,hy,hx⟩
  refine ⟨loc, ?_, ?_⟩
  · intro C hc
    by_cases all : ∀ e ∈ C, P e
    · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hc
      exact ⟨B, fun x hx => loc x (Or.inr (Finset.mem_filter.mp hx).1) (all x hx)⟩
    · have eqn := unchanged_parts meet sym s.support t.support D touch diff onD near
      have h : C ∈ (allParts meet t.support).filter (fun D => ¬∀ x ∈ D, P x) :=
        Finset.mem_filter.mpr ⟨hc, all⟩
      rw [← eqn] at h
      obtain ⟨U,_,hu⟩ := hs C (Finset.mem_filter.mp h).1
      exact ⟨U,hu⟩
  intro F hF
  have eqn := cancel_unchanged meet sym s.support t.support D touch diff onD near F
  have sumloc (U : Finset (Edge (Fin L))) (inc : ∀ x ∈ U, x ∈ s.support ∨ x ∈ t.support) :
      (∑ C ∈ (allParts meet U).filter (fun C => ∀ e ∈ C, P e), F C) ∈ faceSpace B := by
    apply Submodule.sum_mem
    intro C h
    obtain ⟨hc,active⟩ := Finset.mem_filter.mp h
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hc
    exact hF _ (fun e he => loc e (inc _ (Finset.mem_filter.mp he).1) (active e he))
  have fatom : atom f ∈ faceSpace B := by
    apply (Finsupp.mem_supported ..).mpr
    intro q hq
    exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hq)) ▸ hfB
  change correction F s + atom f + correction F t ∈ faceSpace B
  rw [add_right_comm, correction, correction, eqn]
  exact (faceSpace B).add_mem ((faceSpace B).add_mem (sumloc _ (fun _ h => Or.inl h))
    (sumloc _ (fun _ h => Or.inr h))) fatom

omit [NeZero L] in
/-- Boundary cancellation for any actual sections at the two syndromes. -/
theorem residue_cycle {s : EC L} {f : Face (Fin L)} {old new : FC L}
    (ho : boundary₂ old = s) (hn : boundary₂ new = s + boundaryFace f) :
    boundary₂ (old + atom f + new) = 0 := by
  rw [map_add, map_add, ho, hn]
  have hf : boundary₂ (atom f) = boundaryFace f := by simp [boundary₂,atom]
  rw [hf, ZModModule.add_self]

end
end PaperA.Cubical
-/
-- P1 END PaperA.FaceUpdate

-- P1 SOURCE PaperA.Incidence block
/-
module

public import PaperA.LocalAgreement
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Lemma G.5 of P1 (`ae:lem:incidence`), in positive-anchor torus coordinates. -/

@[expose] public section
namespace PaperA.Incidence
noncomputable section

open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

/-- An edge is its active axis and its positive anchor. A face has two active axes. -/
abbrev EdgeIndex (L : ℕ) := Axis × Vertex L
abbrev FaceAxes := {I : Finset Axis // I.card = 2}
abbrev FaceIndex (L : ℕ) := FaceAxes × Vertex L

def shift (x : Vertex L) (i : Axis) (d : Fin L) : Vertex L :=
  Function.update x i (x i + d)

private theorem shift_add (x : Vertex L) (i : Axis) (d e : Fin L) :
    shift (shift x i d) i e = shift x i (d + e) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [shift, add_assoc]
  · simp [shift, Function.update_of_ne hj]

private theorem shift_zero (x : Vertex L) (i : Axis) : shift x i 0 = x := by
  ext j
  by_cases hj : j = i <;> simp [shift, hj]

private theorem shift_ne (x : Vertex L) (i : Axis) {d : Fin L} (hd : d ≠ 0) :
    shift x i d ≠ x := by
  intro h
  have he := congrFun h i
  have hs : x i + d = x i + 0 := by simpa [shift] using he
  exact hd (add_left_cancel hs)

private theorem one_ne_zero_fin (hL : 3 ≤ L) : (1 : Fin L) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < L by omega)] at hv

private theorem two_ne_zero_fin (hL : 3 ≤ L) : (2 : Fin L) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 2 % L = 0 at hv
  rw [Nat.mod_eq_of_lt (show 2 < L by omega)] at hv
  omega

private theorem eq_of_shift_eq {x y : Vertex L} {i : Axis} {d : Fin L}
    (h : shift x i d = shift y i d) : x = y := by
  have he := congrArg (fun z => shift z i (-d)) h
  simpa only [shift_add, add_neg_cancel, shift_zero] using he

def anchors (x : Vertex L) (i : Axis) : Finset (Vertex L) :=
  {x, shift x i 1}

private theorem anchor_off {x y : Vertex L} {i j : Axis}
    (hx : x ∈ anchors y i) (hj : j ≠ i) : x j = y j := by
  rcases Finset.mem_insert.mp hx with rfl | hs
  · rfl
  · rw [Finset.mem_singleton.mp hs]
    simp [shift, Function.update_of_ne hj]

private theorem anchors_eq_of_two_common (hL : 3 ≤ L)
    {x y u v : Vertex L} {i : Axis} (huv : u ≠ v)
    (ux : u ∈ anchors x i) (vx : v ∈ anchors x i)
    (uy : u ∈ anchors y i) (vy : v ∈ anchors y i) : x = y := by
  simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at ux vx uy vy
  have reverseImpossible {z : Vertex L} (h : shift (shift z i 1) i 1 = z) : False := by
    have h2 : (1 : Fin L) + 1 = 2 := by
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < L by omega),
        Nat.mod_eq_of_lt (show 2 < L by omega)]
    rw [shift_add, h2] at h
    exact shift_ne z i (two_ne_zero_fin hL) h
  rcases ux with ux | ux <;> rcases uy with uy | uy
  · exact ux.symm.trans uy
  · have vx' := vx.resolve_left (fun h => huv (ux.trans h.symm))
    have vy' := vy.resolve_right (fun h => huv (uy.trans h.symm))
    exfalso
    apply reverseImpossible
    rw [← uy, ux, ← vx', vy']
  · have vx' := vx.resolve_right (fun h => huv (ux.trans h.symm))
    have vy' := vy.resolve_left (fun h => huv (uy.trans h.symm))
    exfalso
    apply reverseImpossible
    rw [← ux, uy, ← vy', vx']
  · exact eq_of_shift_eq (ux.symm.trans uy)

private theorem faceAxes_eq_pair (I : FaceAxes) {i j : Axis}
    (hi : i ∈ I.val) (hj : j ∈ I.val) (hne : i ≠ j) : I.val = {i, j} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
  · simp [I.property, Finset.card_pair hne]

private theorem other_eq {i j k : Axis} (hj : j ≠ i) (_hk : k ≠ i)
    (h : ({i, j} : Finset Axis) = {i, k}) : j = k := by
  have hm : j ∈ ({i, k} : Finset Axis) := h ▸ Finset.mem_insert_of_mem (by simp)
  exact (Finset.mem_insert.mp hm).resolve_left hj |> Finset.mem_singleton.mp

def otherAxis (I : FaceAxes) (i : I.val) : Axis :=
  (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem i.property, I.property] :
    (I.val.erase i).card = 1)).choose

private theorem otherAxis_spec (I : FaceAxes) (i : I.val) :
    otherAxis I i ≠ i.val ∧ I.val = {i.val, otherAxis I i} := by
  have h : I.val.erase i = {otherAxis I i} :=
    (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem i.property, I.property])).choose_spec
  have hm : otherAxis I i ∈ I.val.erase i := h.symm ▸ Finset.mem_singleton_self _
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hm
  exact ⟨hne, faceAxes_eq_pair I i.property hmem hne.symm⟩

def side (f : FaceIndex L) (q : f.1.val × Bool) : EdgeIndex L :=
  (q.1.val, if q.2 then shift f.2 (otherAxis f.1 q.1) 1 else f.2)

/-- The four edge checks of one face, in its own sector's coordinates. -/
def faceBoundary (f : FaceIndex L) : Finset (EdgeIndex L) :=
  Finset.univ.image (side f)

private theorem side_injective (hL : 3 ≤ L) (f : FaceIndex L) :
    Function.Injective (side f) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ he
  have hij : i = j := Subtype.ext (congrArg Prod.fst he)
  subst j
  have hx := congrArg Prod.snd he
  cases b <;> cases c
  · rfl
  · exact (shift_ne _ _ (one_ne_zero_fin hL) (by simpa [side] using hx.symm)).elim
  · exact (shift_ne _ _ (one_ne_zero_fin hL) (by simpa [side] using hx)).elim
  · rfl

theorem faceBoundary_card (hL : 3 ≤ L) (f : FaceIndex L) : (faceBoundary f).card = 4 := by
  rw [faceBoundary, Finset.card_image_of_injective _ (side_injective hL f)]
  simp [Fintype.card_coe, f.1.property]

theorem mem_faceBoundary_iff (e : EdgeIndex L) (f : FaceIndex L) :
    e ∈ faceBoundary f ↔ ∃ j, j ≠ e.1 ∧ f.1.val = {e.1, j} ∧ e.2 ∈ anchors f.2 j := by
  rw [faceBoundary, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, b⟩, _, rfl⟩
    obtain ⟨hn, he⟩ := otherAxis_spec f.1 i
    exact ⟨otherAxis f.1 i, hn, he, by cases b <;> simp [side, anchors]⟩
  · rintro ⟨j, hni, he, hx⟩
    let i : f.1.val := ⟨e.1, by simp [he]⟩
    have hj : otherAxis f.1 i = j :=
      other_eq (otherAxis_spec f.1 i).1 hni ((otherAxis_spec f.1 i).2.symm.trans he)
    simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · exact ⟨⟨i, false⟩, Finset.mem_univ _, Prod.ext rfl (by simpa [side] using hx.symm)⟩
    · exact ⟨⟨i, true⟩, Finset.mem_univ _, Prod.ext rfl (by simpa [side, hj] using hx.symm)⟩

def starFace (e : EdgeIndex L) (q : {j : Axis // j ≠ e.1} × Bool) : FaceIndex L :=
  (⟨{e.1, q.1.val}, Finset.card_pair q.1.property.symm⟩,
    if q.2 then shift e.2 q.1.val (-1) else e.2)

/-- The six candidates at one edge, indexed by transverse axis and side. -/
def edgeStar (e : EdgeIndex L) : Finset (FaceIndex L) := Finset.univ.image (starFace e)

private theorem starFace_injective (hL : 3 ≤ L) (e : EdgeIndex L) :
    Function.Injective (starFace e) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ he
  have h := congrArg (fun f : FaceIndex L => f.1.val) he
  have hij := Subtype.ext (other_eq i.property j.property h)
  subst j
  have hx := congrArg Prod.snd he
  have hn : (-1 : Fin L) ≠ 0 := neg_ne_zero.mpr (one_ne_zero_fin hL)
  cases b <;> cases c
  · rfl
  · exact (shift_ne _ _ hn (by simpa [starFace] using hx.symm)).elim
  · exact (shift_ne _ _ hn (by simpa [starFace] using hx)).elim
  · rfl

theorem edgeStar_card (hL : 3 ≤ L) (e : EdgeIndex L) : (edgeStar e).card = 6 := by
  rw [edgeStar, Finset.card_image_of_injective _ (starFace_injective hL e)]
  have three (i : Axis) : Fintype.card {j : Axis // j ≠ i} = 3 := by
    fin_cases i <;> decide
  simp [Fintype.card_prod, three e.1]

theorem mem_edgeStar_iff (e : EdgeIndex L) (f : FaceIndex L) :
    f ∈ edgeStar e ↔ e ∈ faceBoundary f := by
  rw [mem_faceBoundary_iff, edgeStar, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, b⟩, _, rfl⟩
    refine ⟨j, j.property, rfl, ?_⟩
    cases b
    · simp [anchors, starFace]
    · simp [anchors, starFace, shift_add, shift_zero]
  · rintro ⟨j, hj, he, hx⟩
    simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · exact ⟨⟨⟨j, hj⟩, false⟩, Finset.mem_univ _,
        Prod.ext (Subtype.ext he.symm) (by simpa [starFace] using hx)⟩
    · refine ⟨⟨⟨j, hj⟩, true⟩, Finset.mem_univ _, Prod.ext (Subtype.ext he.symm) ?_⟩
      change shift e.2 j (-1) = f.2
      rw [hx, shift_add, add_neg_cancel, shift_zero]

private theorem face_eq_of_common_edges (hL : 3 ≤ L) {e g : EdgeIndex L}
    {f k : FaceIndex L} (heg : e ≠ g)
    (ef : e ∈ faceBoundary f) (gf : g ∈ faceBoundary f)
    (ek : e ∈ faceBoundary k) (gk : g ∈ faceBoundary k) : f = k := by
  obtain ⟨i, hi, hfi, efi⟩ := (mem_faceBoundary_iff e f).mp ef
  obtain ⟨j, hj, hfj, gfj⟩ := (mem_faceBoundary_iff g f).mp gf
  obtain ⟨r, hr, hkr, ekr⟩ := (mem_faceBoundary_iff e k).mp ek
  obtain ⟨s, hs, hks, gks⟩ := (mem_faceBoundary_iff g k).mp gk
  by_cases ha : e.1 = g.1
  · have hji : j = i := other_eq (ha ▸ hj) hi (by rw [← hfi, hfj, ha])
    have hsr : s = r := other_eq (ha ▸ hs) hr (by rw [← hkr, hks, ha])
    subst j
    subst s
    have hb : e.2 ≠ g.2 := fun h => heg (Prod.ext ha h)
    have hir : i = r := by
      by_contra hn
      apply hb
      funext t
      by_cases ht : t = i
      · subst t
        exact (anchor_off ekr hn).trans (anchor_off gks hn).symm
      · exact (anchor_off efi ht).trans (anchor_off gfj ht).symm
    subst r
    exact Prod.ext (Subtype.ext (hfi.trans hkr.symm))
      (anchors_eq_of_two_common hL hb efi gfj ekr gks)
  · have other {A : FaceAxes} {u v t : Axis} (h : A.val = {u, t})
        (hv : v ∈ A.val) (hne : v ≠ u) : t = v := by
      have hv' := Finset.mem_insert.mp (h ▸ hv)
      exact (Finset.mem_singleton.mp (hv'.resolve_left hne)).symm
    have hi' : i = g.1 := other hfi (by simp [hfj]) (Ne.symm ha)
    have hj' : j = e.1 := other hfj (by simp [hfi]) ha
    have hr' : r = g.1 := other hkr (by simp [hks]) (Ne.symm ha)
    have hs' : s = e.1 := other hks (by simp [hkr]) ha
    subst i
    subst j
    subst r
    subst s
    refine Prod.ext (Subtype.ext (hfi.trans hkr.symm)) ?_
    funext t
    by_cases ht : t = g.1
    · subst t
      exact (anchor_off gfj (Ne.symm ha)).symm.trans (anchor_off gks (Ne.symm ha))
    · exact (anchor_off efi ht).symm.trans (anchor_off ekr ht)

theorem faceBoundary_inter_card_le_one (hL : 3 ≤ L) {f k : FaceIndex L}
    (hfk : f ≠ k) : (faceBoundary f ∩ faceBoundary k).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he g hg
  by_contra hne
  exact hfk (face_eq_of_common_edges hL hne (Finset.mem_inter.mp he).1
    (Finset.mem_inter.mp hg).1 (Finset.mem_inter.mp he).2 (Finset.mem_inter.mp hg).2)

/-- Coupling and check coordinates in the two disjoint sectors. An X coupling
uses the face in the shifted dual grid. -/
abbrev CouplingIndex (L : ℕ) := PauliKind × FaceIndex L
abbrev CheckIndex (L : ℕ) := PauliKind × EdgeIndex L

def inSector {α : Type*} (k : PauliKind) : α ↪ PauliKind × α :=
  ⟨Prod.mk k, fun _ _ h => congrArg Prod.snd h⟩

def couplingBoundary (a : CouplingIndex L) : Finset (CheckIndex L) :=
  (faceBoundary a.2).map (inSector a.1)

def checkStar (c : CheckIndex L) : Finset (CouplingIndex L) :=
  (edgeStar c.2).map (inSector c.1)

theorem mem_couplingBoundary (a : CouplingIndex L) (c : CheckIndex L) :
    c ∈ couplingBoundary a ↔ c.1 = a.1 ∧ c.2 ∈ faceBoundary a.2 := by
  rw [couplingBoundary, Finset.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨rfl, he⟩
  · rintro ⟨ha, he⟩
    exact ⟨c.2, he, Prod.ext ha.symm rfl⟩

theorem mem_checkStar (a : CouplingIndex L) (c : CheckIndex L) :
    a ∈ checkStar c ↔ c ∈ couplingBoundary a := by
  rw [checkStar, Finset.mem_map, mem_couplingBoundary]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨rfl, (mem_edgeStar_iff _ _).mp hf⟩
  · rintro ⟨ha, he⟩
    exact ⟨a.2, (mem_edgeStar_iff _ _).mpr he, Prod.ext ha rfl⟩

theorem couplingBoundary_card (hL : 3 ≤ L) (a : CouplingIndex L) :
    (couplingBoundary a).card = 4 := by
  simpa [couplingBoundary] using faceBoundary_card hL a.2

theorem checkStar_card (hL : 3 ≤ L) (c : CheckIndex L) : (checkStar c).card = 6 := by
  simpa [checkStar] using edgeStar_card hL c.2

theorem different_sectors_disjoint {a b : CouplingIndex L} (hab : a.1 ≠ b.1) :
    Disjoint (couplingBoundary a) (couplingBoundary b) := by
  apply Finset.disjoint_left.mpr
  intro c hc hd
  exact hab (((mem_couplingBoundary a c).mp hc).1.symm.trans ((mem_couplingBoundary b c).mp hd).1)

theorem couplingBoundary_inter_card_le_one (hL : 3 ≤ L) {a b : CouplingIndex L} (hab : a ≠ b) :
    (couplingBoundary a ∩ couplingBoundary b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro c hc d hd
  obtain ⟨hca, hca'⟩ := (mem_couplingBoundary a c).mp (Finset.mem_inter.mp hc).1
  obtain ⟨hcb, hcb'⟩ := (mem_couplingBoundary b c).mp (Finset.mem_inter.mp hc).2
  obtain ⟨hda, hda'⟩ := (mem_couplingBoundary a d).mp (Finset.mem_inter.mp hd).1
  obtain ⟨_, hdb'⟩ := (mem_couplingBoundary b d).mp (Finset.mem_inter.mp hd).2
  refine Prod.ext (hca.trans hda.symm) ?_
  by_contra hcd
  have hef := face_eq_of_common_edges hL hcd hca' hda' hcb' hdb'
  exact hab (Prod.ext (hca.symm.trans hcb) hef)

/-- The manuscript's N(b), including b since its boundary is nonempty. -/
def neighbors (b : CouplingIndex L) : Finset (CouplingIndex L) :=
  Finset.univ.filter fun a => (couplingBoundary a ∩ couplingBoundary b).Nonempty

theorem mem_neighbors (a b : CouplingIndex L) :
    a ∈ neighbors b ↔ (couplingBoundary a ∩ couplingBoundary b).Nonempty := by
  simp [neighbors]

theorem neighbors_card_le_21 (hL : 3 ≤ L) (b : CouplingIndex L) :
    (neighbors b).card ≤ 21 := by
  let S := (couplingBoundary b).biUnion fun c => (checkStar c).erase b
  have hsub : neighbors b ⊆ insert b S := by
    intro a ha
    by_cases hab : a = b
    · simp [hab]
    obtain ⟨c, hc⟩ := (mem_neighbors a b).mp ha
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨c, (Finset.mem_inter.mp hc).2,
      Finset.mem_erase.mpr ⟨hab, (mem_checkStar a c).mpr (Finset.mem_inter.mp hc).1⟩⟩
  have hcard (c : CheckIndex L) (hc : c ∈ couplingBoundary b) :
      ((checkStar c).erase b).card = 5 := by
    rw [Finset.card_erase_of_mem ((mem_checkStar b c).mpr hc), checkStar_card hL c]
  have hS : S.card ≤ 20 := calc
    S.card ≤ ∑ c ∈ couplingBoundary b, ((checkStar c).erase b).card := Finset.card_biUnion_le
    _ = ∑ _c ∈ couplingBoundary b, 5 := Finset.sum_congr rfl hcard
    _ = 20 := by simp [couplingBoundary_card hL b]
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))

theorem neighbors_union_card_le_40 (hL : 3 ≤ L) {a b : CouplingIndex L}
    (h : (couplingBoundary a ∩ couplingBoundary b).Nonempty) :
    (neighbors a ∪ neighbors b).card ≤ 40 := by
  have ha := neighbors_card_le_21 hL a
  have hb := neighbors_card_le_21 hL b
  by_cases hab : a = b
  · subst b
    simpa using ha.trans (show 21 ≤ 40 by decide)
  have haa (c : CouplingIndex L) : c ∈ neighbors c := by
    apply (mem_neighbors c c).mpr
    rw [Finset.inter_self, ← Finset.card_pos, couplingBoundary_card hL c]
    decide
  have hba : b ∈ neighbors a := (mem_neighbors b a).mpr (by simpa [Finset.inter_comm] using h)
  have hab' : a ∈ neighbors b := (mem_neighbors a b).mpr h
  have hin : ({a, b} : Finset (CouplingIndex L)) ⊆ neighbors a ∩ neighbors b := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨Finset.mem_inter.mpr ⟨haa a, hab'⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hba, haa b⟩)⟩
  have hc : 2 ≤ (neighbors a ∩ neighbors b).card := by
    simpa [Finset.card_pair hab] using Finset.card_le_card hin
  have he := Finset.card_union_add_card_inter (neighbors a) (neighbors b)
  omega

/-- Lemma G.5 in both sectors of the periodic four-dimensional lattice. -/
theorem incidence (hL : 3 ≤ L) :
    (∀ a : CouplingIndex L, (couplingBoundary a).card = 4) ∧
    (∀ c : CheckIndex L, (checkStar c).card = 6 ∧
      ∀ a : CouplingIndex L, a ∈ checkStar c ↔ c ∈ couplingBoundary a) ∧
    (∀ a b : CouplingIndex L, a ≠ b → (couplingBoundary a ∩ couplingBoundary b).card ≤ 1) ∧
    (∀ a b : CouplingIndex L, a.1 ≠ b.1 → Disjoint (couplingBoundary a) (couplingBoundary b)) ∧
    (∀ b : CouplingIndex L, (neighbors b).card ≤ 21) ∧
    (∀ a b : CouplingIndex L, (couplingBoundary a ∩ couplingBoundary b).Nonempty →
      (neighbors a ∪ neighbors b).card ≤ 40) :=
  ⟨couplingBoundary_card hL, fun c => ⟨checkStar_card hL c, fun a => mem_checkStar a c⟩,
    fun _ _ => couplingBoundary_inter_card_le_one hL, fun _ _ => different_sectors_disjoint,
    neighbors_card_le_21 hL, fun _ _ => neighbors_union_card_le_40 hL⟩

/-- The positive-anchor coordinates of a physical face. -/
def faceCoordinatesOf (p : Face (Fin L)) : FaceIndex L :=
  (⟨{p.first, p.second}, Finset.card_pair p.ordered.ne⟩,
    readAnchor (fun i => i = p.first ∨ i = p.second) p.shape)

private theorem shape_of_coordinates (hL : 5 ≤ L) {active : Axis → Prop}
    {s : Shape (Fin L)} (h : legal active s) :
    cellShape active (readAnchor active s) = s := by
  obtain ⟨x, hx, _⟩ := (legal_iff_unique_anchor hL active s).mp h
  rw [← hx, read_cell hL]

def edgeAt (e : EdgeIndex L) : Edge (Fin L) :=
  ⟨e.1, cellShape (· = e.1) e.2⟩

theorem edgeAt_injective (hL : 5 ≤ L) : Function.Injective (edgeAt (L := L)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have he := congrArg Edge.axis h
  change i = j at he
  subst j
  have hs := congrArg (fun e => readAnchor (· = i) e.shape) h
  change readAnchor (· = i) (cellShape (· = i) x) =
    readAnchor (· = i) (cellShape (· = i) y) at hs
  rw [read_cell hL, read_cell hL] at hs
  exact Prod.ext rfl hs

def edgeEmbedding (hL : 5 ≤ L) : EdgeIndex L ↪ Edge (Fin L) :=
  ⟨edgeAt, edgeAt_injective hL⟩

private def sideEdges (p : Face (Fin L)) (i j : Axis) : Finset (Edge (Fin L)) :=
  {⟨i, slice p.shape j (p.shape j).1⟩, ⟨i, slice p.shape j (p.shape j).2⟩}

omit [NeZero L] in
private theorem sideEdges_axis {p : Face (Fin L)} {i j : Axis} {e : Edge (Fin L)}
    (he : e ∈ sideEdges p i j) : e.axis = i := by
  rcases Finset.mem_insert.mp he with he | he
  · rw [he]
  · rw [Finset.mem_singleton.mp he]

omit [NeZero L] in
private theorem sides_support (p : Face (Fin L)) (i j : Axis) (h : spans p.shape j) :
    (sides p.shape j i).support = sideEdges p i j := by
  let e : Edge (Fin L) := ⟨i, slice p.shape j (p.shape j).1⟩
  let f : Edge (Fin L) := ⟨i, slice p.shape j (p.shape j).2⟩
  have hef : e ≠ f := by
    intro he
    apply h
    simpa [e, f, slice] using congrArg (fun a : Edge (Fin L) => (a.shape j).1) he
  change (atom e + atom f).support = {e, f}
  have hd : Disjoint (atom e).support (atom f).support := by
    simpa [atom] using (show Disjoint ({e} : Finset (Edge (Fin L))) {f} by simpa using hef)
  rw [Finsupp.support_add_eq hd]
  simp [atom]

private theorem boundary_support (p : Face (Fin L)) (hp : legalFace p) :
    (boundaryFace p).support = sideEdges p p.first p.second ∪ sideEdges p p.second p.first := by
  have hf := sides_support p p.second p.first ((hp p.first).2.1 (Or.inl rfl)).1
  have hs := sides_support p p.first p.second ((hp p.second).2.1 (Or.inr rfl)).1
  have hd : Disjoint (sides p.shape p.first p.second).support
      (sides p.shape p.second p.first).support := by
    rw [hf, hs]
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      p.ordered.ne ((sideEdges_axis h₂).symm.trans (sideEdges_axis h₁))
  rw [boundaryFace, Finsupp.support_add_eq hd, hf, hs, Finset.union_comm]

private theorem sideEdges_eq (hL : 5 ≤ L) (p : Face (Fin L)) (hp : legalFace p)
    {i j : Axis} (hne : i ≠ j)
    (haxes : ∀ a, (a = p.first ∨ a = p.second) ↔ (a = i ∨ a = j)) :
    sideEdges p i j =
      {edgeAt (i, (faceCoordinatesOf p).2),
        edgeAt (i, shift (faceCoordinatesOf p).2 j 1)} := by
  let x := (faceCoordinatesOf p).2
  have hshape : p.shape = cellShape (fun a => a = i ∨ a = j) x := by
    have hh := (shape_of_coordinates hL hp).symm
    -- The anchor is defined from the original face, independent of the order of its axes.
    change p.shape = cellShape (fun a => a = p.first ∨ a = p.second) x at hh
    rw [show (fun a => a = p.first ∨ a = p.second) = (fun a => a = i ∨ a = j) from
      funext fun a => propext (haxes a)] at hh
    exact hh
  have hslice (z : Fin L) :
      slice p.shape j z = cellShape (· = i) (Function.update x j z) := by
    rw [hshape]
    funext a
    by_cases hj : a = j
    · subst a
      simp [slice, cellShape, Ne.symm hne]
    · simp [slice, cellShape, hj]
  have hends : p.shape j = (min (x j) (x j + 1), max (x j) (x j + 1)) := by
    rw [hshape]
    simp [cellShape]
  change sideEdges p i j = {edgeAt (i, x), edgeAt (i, shift x j 1)}
  unfold sideEdges
  simp only [hslice, hends]
  rcases le_total (x j) (x j + 1) with h | h
  · simp only [min_eq_left h, max_eq_right h, Function.update_eq_self, shift, edgeAt]
  · simp only [min_eq_right h, max_eq_left h, Function.update_eq_self, shift, edgeAt]
    exact Finset.pair_comm _ _

private theorem faceBoundary_coordinates (p : Face (Fin L)) :
    faceBoundary (faceCoordinatesOf p) =
      ({(p.first, (faceCoordinatesOf p).2),
        (p.first, shift (faceCoordinatesOf p).2 p.second 1)} : Finset (EdgeIndex L)) ∪
      {(p.second, (faceCoordinatesOf p).2),
        (p.second, shift (faceCoordinatesOf p).2 p.first 1)} := by
  let x := (faceCoordinatesOf p).2
  ext e
  rw [mem_faceBoundary_iff]
  change (∃ j, j ≠ e.1 ∧ ({p.first, p.second} : Finset Axis) = {e.1, j} ∧ e.2 ∈ anchors x j)
    ↔ e ∈ ({(p.first, x), (p.first, shift x p.second 1)} : Finset (EdgeIndex L)) ∪
      {(p.second, x), (p.second, shift x p.first 1)}
  rcases e with ⟨i, y⟩
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hni, he, hy⟩
    have hmem : i ∈ ({p.first, p.second} : Finset Axis) := he.symm ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with hi | hi
    · subst i
      have hj := other_eq hni p.ordered.ne.symm he.symm
      subst j
      simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at hy
      exact Or.inl (hy.elim (fun h => Or.inl ⟨rfl, h⟩) (fun h => Or.inr ⟨rfl, h⟩))
    · have h := Finset.mem_singleton.mp hi
      subst i
      have hj := other_eq hni p.ordered.ne (he.symm.trans (Finset.pair_comm _ _))
      subst j
      simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at hy
      exact Or.inr (hy.elim (fun h => Or.inl ⟨rfl, h⟩) (fun h => Or.inr ⟨rfl, h⟩))
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
    · exact ⟨p.second, p.ordered.ne.symm, rfl, by simp [anchors]⟩
    · exact ⟨p.second, p.ordered.ne.symm, rfl, by simp [anchors]⟩
    · exact ⟨p.first, p.ordered.ne, Finset.pair_comm _ _, by simp [anchors]⟩
    · exact ⟨p.first, p.ordered.ne, Finset.pair_comm _ _, by simp [anchors]⟩

theorem faceBoundary_map_edgeEmbedding (hL : 5 ≤ L) (p : Face (Fin L)) (hp : legalFace p) :
    (faceBoundary (faceCoordinatesOf p)).map (edgeEmbedding hL) = (boundaryFace p).support := by
  rw [faceBoundary_coordinates, boundary_support p hp, Finset.map_union,
    sideEdges_eq hL p hp p.ordered.ne (fun _ => Iff.rfl),
    sideEdges_eq hL p hp p.ordered.ne.symm (fun _ => or_comm)]
  simp [edgeEmbedding]

private theorem faceCoordinatesOf_bijective (hL : 5 ≤ L) :
    Function.Bijective (fun p : PaperA.NativePauli.PhysicalFace (L := L) => faceCoordinatesOf p.val) := by
  constructor
  · intro p q he
    change faceCoordinatesOf p.val = faceCoordinatesOf q.val at he
    apply Subtype.ext
    apply faceKey_injective hL p.property q.property
    have readKey (u : PaperA.NativePauli.PhysicalFace (L := L)) :
        faceKey u.val = native (faceCoordinatesOf u.val).1.val (faceCoordinatesOf u.val).2 := by
      have hh := shape_of_coordinates hL u.property
      change word {u.val.first, u.val.second} u.val.shape =
        native {u.val.first, u.val.second} (faceCoordinatesOf u.val).2
      rw [← word_realize hL]
      congr 1
      simpa only [Finset.mem_insert, Finset.mem_singleton, faceCoordinatesOf] using hh.symm
    rw [readKey p, readKey q, he]
  · rintro ⟨I, x⟩
    obtain ⟨i, j, hne, hI⟩ := Finset.card_eq_two.mp I.property
    have construct {i j : Axis} (hlt : i < j) (he : I.val = {i, j}) :
        ∃ p : PaperA.NativePauli.PhysicalFace (L := L), faceCoordinatesOf p.val = (I, x) := by
      let p : Face (Fin L) := ⟨i, j, hlt, cellShape (fun a => a = i ∨ a = j) x⟩
      have hp : legalFace p := legal_realize hL (fun a => a = i ∨ a = j) x
      exact ⟨⟨p, hp⟩, Prod.ext (Subtype.ext he.symm)
        (read_cell hL (fun a => a = i ∨ a = j) x)⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact construct hlt hI
    · exact construct hlt (hI.trans (Finset.pair_comm _ _))

/-- Relabel the actual physical X/Z couplings by their own sector's face anchors. -/
def nativeCouplingIndex (hL : 5 ≤ L) (a : SingleFaceLabel L) : CouplingIndex L :=
  match a.kind with
  | .z => (.z, faceCoordinatesOf a.face)
  | .x => (.x, faceCoordinatesOf ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩).val)

theorem nativeCouplingIndex_bijective (hL : 5 ≤ L) :
    Function.Bijective (nativeCouplingIndex (L := L) hL) := by
  have hf := faceCoordinatesOf_bijective (L := L) hL
  constructor
  · rintro ⟨k, p, hp⟩ ⟨j, q, hq⟩ he
    cases k <;> cases j
    · have h := hf.1 (congrArg Prod.snd he)
      have h' := (dualToPhysicalFace hL).symm.injective h
      cases congrArg Subtype.val h'
      rfl
    · have h : PauliKind.x = .z := congrArg Prod.fst he
      cases h
    · have h : PauliKind.z = .x := congrArg Prod.fst he
      cases h
    · have h : (⟨p, hp⟩ : PaperA.NativePauli.PhysicalFace (L := L)) = ⟨q, hq⟩ :=
        hf.1 (show faceCoordinatesOf p = faceCoordinatesOf q from congrArg Prod.snd he)
      cases congrArg Subtype.val h
      rfl
  · rintro ⟨k, f⟩
    obtain ⟨p, hp⟩ := hf.2 f
    cases k
    · let q := dualToPhysicalFace hL p
      refine ⟨⟨.x, q.val, q.property⟩, Prod.ext rfl ?_⟩
      simpa [nativeCouplingIndex, q] using hp
    · exact ⟨⟨.z, p.val, p.property⟩, Prod.ext rfl hp⟩

/-- The two check sectors in the matrix model are listed as physical and
shifted-dual edge records. -/
def nativeCheckAt (c : CheckIndex L) : PaperA.ThermalFrame.Check (L := L) :=
  match c.1 with
  | .z => .inl (edgeAt c.2)
  | .x => .inr (edgeAt c.2)

def nativeCheckEmbedding (hL : 5 ≤ L) : CheckIndex L ↪ PaperA.ThermalFrame.Check (L := L) :=
  ⟨nativeCheckAt, by
    rintro ⟨k, e⟩ ⟨j, f⟩ h
    cases k <;> cases j
    · exact Prod.ext rfl (edgeAt_injective hL (Sum.inr.inj h))
    · cases h
    · cases h
    · exact Prod.ext rfl (edgeAt_injective hL (Sum.inl.inj h))⟩

theorem range_nativeCheckAt (hL : 5 ≤ L) (c : PaperA.ThermalFrame.Check (L := L)) :
    c ∈ Set.range (nativeCheckAt (L := L)) ↔ PaperA.NativeCheckAlgebra.LegalCheck c := by
  have fromIndex (e : EdgeIndex L) : legalEdge (edgeAt e) := legal_realize hL _ e.2
  have toIndex (e : Edge (Fin L)) (he : legalEdge e) : ∃ t, edgeAt t = e := by
    obtain ⟨i, s⟩ := e
    let x := readAnchor (· = i) s
    have hx : cellShape (· = i) x = s := shape_of_coordinates hL he
    exact ⟨(i, x), congrArg (Edge.mk i) hx⟩
  constructor
  · rintro ⟨⟨k, e⟩, rfl⟩
    cases k <;> exact fromIndex e
  · cases c with
    | inl e =>
        intro h
        obtain ⟨t, ht⟩ := toIndex e h
        exact ⟨(.z, t), congrArg Sum.inl ht⟩
    | inr e =>
        intro h
        obtain ⟨t, ht⟩ := toIndex e h
        exact ⟨(.x, t), congrArg Sum.inr ht⟩

/-- Under the coordinate change, the four edges are exactly the checks
flipped by the native physical coupling used in G.7. -/
theorem nativeCoupling_boundary (hL : 5 ≤ L) (a : SingleFaceLabel L) :
    (couplingBoundary (nativeCouplingIndex hL a)).map (nativeCheckEmbedding hL) =
      PaperA.LocalAgreement.couplingChecks hL a := by
  let C := PaperA.LocalAgreement.couplingChecks (L := L) hL
  have bits (a : SingleFaceLabel L) :
      C a = (singleFaceSyndromeDelta hL a).1.support.disjSum
        (singleFaceSyndromeDelta hL a).2.support := by
    ext c
    cases c <;> simp [C, PaperA.LocalAgreement.couplingChecks,
      PaperA.NativeCheckAlgebra.nativeCheckCouplingFlip_eq_singleFaceDeltaBit,
      PaperA.NativeCheckAlgebra.singleFaceDeltaBit,
      PaperA.NativeCheckAlgebra.decide_coeff_one_iff_mem_support]
  change _ = C a
  rw [bits]
  rcases a with ⟨k, p, hp⟩
  rw [couplingBoundary, Finset.map_map]
  cases k
  · let f := (dualToPhysicalFace hL).symm ⟨p, hp⟩
    change (faceBoundary (faceCoordinatesOf f.val)).map
      ((edgeEmbedding hL).trans Function.Embedding.inr) = _
    rw [← Finset.map_map, faceBoundary_map_edgeEmbedding hL f.val f.property]
    simp [singleFaceSyndromeDelta, f]
  · change (faceBoundary (faceCoordinatesOf p)).map
      ((edgeEmbedding hL).trans Function.Embedding.inl) = _
    rw [← Finset.map_map, faceBoundary_map_edgeEmbedding hL p hp]
    simp [singleFaceSyndromeDelta]

end
end PaperA.Incidence
-/
-- P1 END PaperA.Incidence

-- P1 SOURCE PaperA.NativePauli block
/-
module
public import PaperA.ThermalDynamics
public import PaperA.ThermalFrameBridge
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# R4: native bitstring Pauli primitives

The Hilbert basis is the set of Boolean assignments to the actual legal
physical faces.  Thus one coordinate is one physical face qubit; malformed
endpoint records are not included.  This module establishes the single-site
Pauli algebra.  Check incidence products and the full stabilizer projector
are the next layer and are not claimed here.
-/

@[expose] public section

namespace PaperA.NativePauli

noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical
open PaperA.Cubical.Grid
open PaperA.ThermalDynamics
open PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

/-- The actual physical qubit labels: legal two-dimensional faces of the
periodic cubical lattice. -/
abbrev PhysicalFace := {p : Face (Fin L) // legalFace p}

noncomputable instance physicalFaceFintype : Fintype (PhysicalFace (L := L)) :=
  Fintype.ofFinite _

/-- Computational-basis configurations, with one Boolean occupation bit per
physical face qubit. -/
abbrev PhysicalConfig := PhysicalFace (L := L) → Bool

noncomputable instance physicalConfigFintype : Fintype (PhysicalConfig (L := L)) :=
  Fintype.ofFinite _

noncomputable instance physicalFaceDecidableEq : DecidableEq (PhysicalFace (L := L)) :=
  Classical.decEq _

noncomputable instance physicalConfigDecidableEq : DecidableEq (PhysicalConfig (L := L)) :=
  Classical.decEq _

/-- The six unoriented coordinate two-planes in four dimensions. -/
inductive AxisPair where
  | p01 | p02 | p03 | p12 | p13 | p23
  deriving DecidableEq

/-- Ordered active coordinate directions for each of the six face
orientations. -/
def axesOfPair : AxisPair → Axis × Axis
  | .p01 => (0, 1)
  | .p02 => (0, 2)
  | .p03 => (0, 3)
  | .p12 => (1, 2)
  | .p13 => (1, 3)
  | .p23 => (2, 3)

theorem axesOfPair_ordered (q : AxisPair) :
    (axesOfPair q).1 < (axesOfPair q).2 := by
  cases q <;> decide

/-- Convert an increasing pair of axes to its unique one of the six
orientation labels. -/
def pairOfAxes (i j : Axis) (hij : i < j) : AxisPair :=
  if hi : i = 0 then
    if hj : j = 1 then .p01 else if hj2 : j = 2 then .p02 else .p03
  else if hi1 : i = 1 then
    if hj : j = 2 then .p12 else .p13
  else
    .p23

theorem axesOfPair_pairOfAxes (i j : Axis) (hij : i < j) :
    axesOfPair (pairOfAxes i j hij) = (i, j) := by
  revert i j
  decide

theorem pairOfAxes_axesOfPair (q : AxisPair) :
    pairOfAxes (axesOfPair q).1 (axesOfPair q).2 (axesOfPair_ordered q) = q := by
  cases q <;> simp [pairOfAxes, axesOfPair]

def axisPairToFin : AxisPair → Fin 6
  | .p01 => 0
  | .p02 => 1
  | .p03 => 2
  | .p12 => 3
  | .p13 => 4
  | .p23 => 5

def finToAxisPair (i : Fin 6) : AxisPair :=
  if i.val = 0 then .p01 else
  if i.val = 1 then .p02 else
  if i.val = 2 then .p03 else
  if i.val = 3 then .p12 else
  if i.val = 4 then .p13 else .p23

def axisPairEquivFin : AxisPair ≃ Fin 6 where
  toFun := axisPairToFin
  invFun := finToAxisPair
  left_inv := by
    intro q
    cases q <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> simp [axisPairToFin, finToAxisPair]

noncomputable instance : Fintype AxisPair := Fintype.ofEquiv (Fin 6) axisPairEquivFin.symm

theorem axisPair_card : Fintype.card AxisPair = 6 := by
  rw [Fintype.card_congr axisPairEquivFin]
  simp

/-- A face is uniquely specified by its orientation and its four base
coordinates. -/
abbrev PhysicalFaceIndex := AxisPair × Vertex L

/-- Construct the legal physical face indexed by an orientation and base
vertex, using the same positive-direction convention as `cellShape`. -/
noncomputable def physicalFaceOfIndex (hL : 5 ≤ L)
    (q : PhysicalFaceIndex (L := L)) : PhysicalFace (L := L) := by
  let ij := axesOfPair q.1
  let active : Axis → Prop := fun k => k = ij.1 ∨ k = ij.2
  refine ⟨⟨ij.1, ij.2, axesOfPair_ordered q.1, cellShape active q.2⟩, ?_⟩
  simpa [legalFace, active, ij] using legal_realize hL active q.2

/-- Read the unique orientation/base-coordinate index of a legal physical
face. -/
noncomputable def physicalFaceToIndex
    (p : PhysicalFace (L := L)) : PhysicalFaceIndex (L := L) :=
  (pairOfAxes p.1.first p.1.second p.1.ordered,
    readAnchor (fun k => k = p.1.first ∨ k = p.1.second) p.1.shape)

theorem physicalFaceToIndex_ofIndex (hL : 5 ≤ L)
    (q : PhysicalFaceIndex (L := L)) :
    physicalFaceToIndex (physicalFaceOfIndex hL q) = q := by
  rcases q with ⟨ij, x⟩
  cases ij <;>
    simp [physicalFaceToIndex, physicalFaceOfIndex, axesOfPair, pairOfAxes,
      read_cell hL]

theorem physicalFaceOfIndex_toIndex (hL : 5 ≤ L)
    (p : PhysicalFace (L := L)) :
    physicalFaceOfIndex hL (physicalFaceToIndex p) = p := by
  rcases p with ⟨⟨i, j, hij, sh⟩, hp⟩
  let active : Axis → Prop := fun k => k = i ∨ k = j
  have hlegal : legal active sh := by
    simpa [active, legalFace] using hp
  obtain ⟨x, hx, _hunique⟩ :=
    (legal_iff_unique_anchor hL active sh).mp hlegal
  have hread : readAnchor active sh = x := by
    calc
      readAnchor active sh = readAnchor active (cellShape active x) := by rw [hx]
      _ = x := read_cell hL active x
  have hpair := axesOfPair_pairOfAxes i j hij
  apply Subtype.ext
  simp [physicalFaceOfIndex, physicalFaceToIndex, active, hpair, hread, hx]

/-- Explicit finite equivalence between physical faces and six orientations
per unit-cell vertex. -/
noncomputable def physicalFaceIndexEquiv (hL : 5 ≤ L) :
    PhysicalFace (L := L) ≃ PhysicalFaceIndex (L := L) where
  toFun := physicalFaceToIndex
  invFun := physicalFaceOfIndex hL
  left_inv := physicalFaceOfIndex_toIndex hL
  right_inv := physicalFaceToIndex_ofIndex hL

theorem physicalFace_card (hL : 5 ≤ L) :
    Fintype.card (PhysicalFace (L := L)) = 6 * L ^ 4 := by
  rw [Fintype.card_congr (physicalFaceIndexEquiv hL)]
  simp [PhysicalFaceIndex, Vertex, Axis, Fintype.card_fun, axisPair_card]

theorem physicalConfig_card (hL : 5 ≤ L) :
    Fintype.card (PhysicalConfig (L := L)) = 2 ^ (6 * L ^ 4) := by
  let e : PhysicalConfig (L := L) ≃ (Fin (6 * L ^ 4) → Bool) :=
    Equiv.arrowCongr (Fintype.equivFinOfCardEq (physicalFace_card hL)) (Equiv.refl Bool)
  rw [Fintype.card_congr e]
  simp

/-- Flip exactly the bit associated with one physical face. -/
def flipAt (f : PhysicalFace (L := L)) (b : PhysicalConfig (L := L)) :
    PhysicalConfig (L := L) :=
  Function.update b f (!b f)

theorem flipAt_apply_same (f : PhysicalFace (L := L))
    (b : PhysicalConfig (L := L)) : flipAt f b f = !b f := by
  simp [flipAt]

theorem flipAt_apply_ne (f g : PhysicalFace (L := L))
    (hfg : g ≠ f) (b : PhysicalConfig (L := L)) :
    flipAt f b g = b g := by
  simp [flipAt, hfg]

theorem flipAt_involutive (f : PhysicalFace (L := L))
    (b : PhysicalConfig (L := L)) : flipAt f (flipAt f b) = b := by
  funext g
  by_cases h : g = f
  · subst g
    simp [flipAt]
  · simp [flipAt, h]

theorem flipAt_commute (f g : PhysicalFace (L := L)) (hfg : f ≠ g)
    (b : PhysicalConfig (L := L)) :
    flipAt f (flipAt g b) = flipAt g (flipAt f b) := by
  funext q
  by_cases hqf : q = f
  · subst q
    simp [flipAt, hfg, hfg.symm]
  · by_cases hqg : q = g
    · subst q
      simp [flipAt, hfg, hfg.symm]
    · simp [flipAt, hqf, hqg]

/-- The real eigenvalue carried by a computational-basis bit. -/
def pauliSign (b : Bool) : ℂ := if b then -1 else 1

theorem pauliSign_sq (b : Bool) : pauliSign b * pauliSign b = 1 := by
  cases b <;> simp [pauliSign]

theorem pauliSign_conj (b : Bool) : star (pauliSign b) = pauliSign b := by
  cases b <;> simp [pauliSign]

/-- Native X on face `f`: it flips that computational-basis bit. -/
def pauliX (f : PhysicalFace (L := L)) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  fun out input => if out = flipAt f input then 1 else 0

/-- Native Z on face `f`: it multiplies a basis state by `(-1)^{b_f}`. -/
def pauliZ (f : PhysicalFace (L := L)) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  fun out input => if out = input then pauliSign (input f) else 0

theorem pauliX_mul_self (f : PhysicalFace (L := L)) :
    pauliX f * pauliX f = 1 := by
  classical
  ext out input
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (flipAt f input)]
  · simp [pauliX, flipAt_involutive, Matrix.one_apply]
  · intro k hk hne
    simp [pauliX, hne]
  · simp

theorem pauliZ_mul_self (f : PhysicalFace (L := L)) :
    pauliZ f * pauliZ f = 1 := by
  classical
  ext out input
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single out]
  · by_cases h : out = input <;> simp [pauliZ, Matrix.one_apply, h, pauliSign_sq]
  · intro k hk hne
    simp [pauliZ, hne, hne.symm]
  · simp

theorem pauliX_selfAdjoint (f : PhysicalFace (L := L)) :
    Matrix.conjTranspose (pauliX f) = pauliX f := by
  classical
  ext out input
  by_cases h : input = flipAt f out
  · have h' : out = flipAt f input := by
      have hh := congrArg (flipAt f) h
      simpa only [flipAt_involutive] using hh.symm
    simp only [pauliX, Matrix.conjTranspose_apply, ite_eq_left h, ite_eq_left h', star_one]
  · have h' : out ≠ flipAt f input := by
      intro hh
      have hh' := congrArg (flipAt f) hh
      apply h
      simpa only [flipAt_involutive] using hh'.symm
    simp only [pauliX, Matrix.conjTranspose_apply, ite_eq_right h, ite_eq_right h', star_zero]

theorem pauliZ_selfAdjoint (f : PhysicalFace (L := L)) :
    Matrix.conjTranspose (pauliZ f) = pauliZ f := by
  classical
  ext out input
  by_cases h : out = input
  · subst out
    simpa only [pauliZ, Matrix.conjTranspose_apply, ite_true, ite_self, eq_self] using pauliSign_conj (input f)
  · simp [pauliZ, Matrix.conjTranspose_apply, h, Ne.symm h]

/-- Matrix entry of `X_f Z_g`; the frequency/bath layer never enters this
single-site identity. -/
theorem pauliX_mul_pauliZ_entry
    (f g : PhysicalFace (L := L)) (out input : PhysicalConfig (L := L)) :
    (pauliX f * pauliZ g) out input =
      if out = flipAt f input then pauliSign (input g) else 0 := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single input]
  · simp [pauliX, pauliZ]
  · intro k hk hne
    simp [pauliZ, hne, hne.symm]
  · simp

/-- Matrix entry of `Z_g X_f`. -/
theorem pauliZ_mul_pauliX_entry
    (f g : PhysicalFace (L := L)) (out input : PhysicalConfig (L := L)) :
    (pauliZ g * pauliX f) out input =
      if out = flipAt f input then pauliSign (out g) else 0 := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single out]
  · simp [pauliX, pauliZ]
  · intro k hk hne
    simp [pauliZ, hne, hne.symm]
  · simp

private theorem unitary_mul {H : Type*} [Fintype H] [DecidableEq H] (A B : Matrix H H ℂ)
    (hA : A.conjTranspose * A = 1) (hB : B.conjTranspose * B = 1) :
    (A * B).conjTranspose * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.conjTranspose,
    hA, Matrix.one_mul, hB]

/-- Use the fixed enumeration of the support for a noncommutative product. -/
theorem finsetProduct_unitary {α : Type*} [DecidableEq α] (S : Finset α)
    (U : α → Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ)
    (hU : ∀ a ∈ S, (U a).conjTranspose * U a = 1) :
    (S.toList.map U).prod.conjTranspose * (S.toList.map U).prod = 1 := by
  suffices allLists : ∀ xs : List α, (∀ a ∈ xs, (U a).conjTranspose * U a = 1) →
      (xs.map U).prod.conjTranspose * (xs.map U).prod = 1 by
    exact allLists S.toList (by simpa using hU)
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro hu
    exact unitary_mul _ _ (hu a (by simp)) (ih (fun x hx => hu x (List.mem_cons_of_mem _ hx)))

/-- X-type Pauli correction on a face chain.  Invalid endpoint records are
assigned the identity; actual R1-B fillings have legal support. -/
noncomputable def pauliXChain (c : FC L) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  (c.support.toList.map fun p => if hp : legalFace p then pauliX ⟨p, hp⟩ else 1).prod

/-- Z-type Pauli correction on a face chain. -/
noncomputable def pauliZChain (c : FC L) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  (c.support.toList.map fun p => if hp : legalFace p then pauliZ ⟨p, hp⟩ else 1).prod

theorem pauliXChain_unitary (c : FC L) :
    Matrix.conjTranspose (pauliXChain c) * pauliXChain c = 1 := by
  classical
  unfold pauliXChain
  apply finsetProduct_unitary
  intro p hp
  by_cases h : legalFace p <;>
    simp [h, pauliX_selfAdjoint, pauliX_mul_self]

theorem pauliZChain_unitary (c : FC L) :
    Matrix.conjTranspose (pauliZChain c) * pauliZChain c = 1 := by
  classical
  unfold pauliZChain
  apply finsetProduct_unitary
  intro p hp
  by_cases h : legalFace p <;>
    simp [h, pauliZ_selfAdjoint, pauliZ_mul_self]

/-- The fixed CSS convention for the physical R1-B correction:
`X` on the shifted-dual correction followed by `Z` on the primal correction. -/
noncomputable def nativeCorrectionPauli (faces : FC L × FC L) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  pauliXChain faces.2 * pauliZChain faces.1

theorem nativeCorrectionPauli_unitary (faces : FC L × FC L) :
    Matrix.conjTranspose (nativeCorrectionPauli faces) *
      nativeCorrectionPauli faces = 1 := by
  exact unitary_mul _ _ (pauliXChain_unitary _) (pauliZChain_unitary _)

/-- The native physical Pauli correction associated with an R1-B data object.
Its two chain factors use the actual primal and shifted-dual physical faces. -/
noncomputable def r1bNativeCorrection
    (R : R1BData (L := L)) (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  nativeCorrectionPauli (r1bPhysicalFaces R hL s)

theorem r1bNativeCorrection_unitary
    (R : R1BData (L := L)) (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    Matrix.conjTranspose (r1bNativeCorrection R hL s) *
      r1bNativeCorrection R hL s = 1 := by
  exact nativeCorrectionPauli_unitary _

/-- The native Hilbert-space specialization of the generic frame interface.
Its basis consists of all Boolean face configurations and has dimension
`2^(6 L^4)` by `physicalConfig_card`. -/
abbrev NativeBitstringFrameGeometry (L : ℕ) [NeZero L] :=
  FrameGeometry (Syndrome (L := L)) (Check (L := L))
    (Fin 64) (PhysicalConfig (L := L))

/-- Assemble the native bitstring frame geometry once the physical check
matrices, fixed encoder, and range-identification theorem are supplied.  The
R1-B correction and its unitarity are no longer abstract inputs: they are the
native Pauli matrices defined above.  `hRange` is exactly the remaining
physical identity `D_s V V† D_s† = P_s`. -/
noncomputable def nativeFrameGeometryOfRange
    (R : R1BData (L := L)) (hL : 5 ≤ L)
    (check : Check (L := L) →
      Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ)
    (bit : Syndrome (L := L) → Check (L := L) → Bool)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Matrix.conjTranspose V * V = 1)
    (hRange : ∀ s : Syndrome (L := L),
      r1bNativeCorrection R hL s * V * Matrix.conjTranspose V *
        Matrix.conjTranspose (r1bNativeCorrection R hL s) =
          stabilizerProjector check bit s)
    (hOrth : ∀ s t : Syndrome (L := L), s ≠ t →
      stabilizerProjector check bit s * stabilizerProjector check bit t = 0)
    (hComplete : ∑ s : Syndrome (L := L), stabilizerProjector check bit s = 1) :
    NativeBitstringFrameGeometry (L := L) where
  check := check
  bit := bit
  V := V
  VAdj := Matrix.conjTranspose V
  correction := r1bNativeCorrection R hL
  correctionAdj := fun s => Matrix.conjTranspose (r1bNativeCorrection R hL s)
  VAdj_spec := rfl
  correctionAdj_spec := by intro s; rfl
  V_isometry := hV
  correction_unitary := r1bNativeCorrection_unitary R hL
  frame_range_identification := hRange
  projector_orthogonal := hOrth
  projectors_complete := hComplete

/-- Once the logical encoder is isometric, every native corrected frame
`D_s V` is itself an isometry.  This proves the rank-64 lower bound on each
syndrome block; identifying its range with the full syndrome eigenspace is
still the separate `hRange` obligation. -/
theorem nativeFrameBlock_isometry
    (G : NativeBitstringFrameGeometry (L := L)) (s : Syndrome (L := L)) :
    Matrix.conjTranspose (G.correction s * G.V) * (G.correction s * G.V) = 1 := by
  change (frameOperator G s).conjTranspose * frameOperator G s = 1
  rw [← frameOperatorAdj_is_adjoint, frameOperator_isometry]

/-- The actual Davies coupling operator associated with a physical label
`(X,f)` or `(Z,f)`. -/
def nativeCouplingPauli (a : SingleFaceLabel L) :
    Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ :=
  match a.kind with
  | .x => pauliX ⟨a.face, a.legal⟩
  | .z => pauliZ ⟨a.face, a.legal⟩

theorem nativeCouplingPauli_selfAdjoint (a : SingleFaceLabel L) :
    Matrix.conjTranspose (nativeCouplingPauli a) = nativeCouplingPauli a := by
  cases hk : a.kind <;> simp [nativeCouplingPauli, hk, pauliX_selfAdjoint, pauliZ_selfAdjoint]

theorem nativeCouplingPauli_unitary (a : SingleFaceLabel L) :
    Matrix.conjTranspose (nativeCouplingPauli a) * nativeCouplingPauli a = 1 := by
  cases hk : a.kind <;>
    simp [nativeCouplingPauli, hk, pauliX_selfAdjoint, pauliZ_selfAdjoint,
      pauliX_mul_self, pauliZ_mul_self]

/-- Different physical faces commute: in particular X at one face commutes
with Z at every other face. -/
theorem pauliX_pauliZ_commute_of_ne
    (f g : PhysicalFace (L := L)) (hfg : f ≠ g) :
    pauliX f * pauliZ g = pauliZ g * pauliX f := by
  classical
  ext out input
  rw [pauliX_mul_pauliZ_entry, pauliZ_mul_pauliX_entry]
  by_cases h : out = flipAt f input
  · subst out
    have hbit := flipAt_apply_ne f g hfg.symm input
    simp [hbit]
  · simp [h]

/-- On the same physical face X and Z anticommute. -/
theorem pauliX_pauliZ_anticommute
    (f : PhysicalFace (L := L)) :
    pauliX f * pauliZ f = -(pauliZ f * pauliX f) := by
  classical
  ext out input
  rw [Matrix.neg_apply, pauliX_mul_pauliZ_entry, pauliZ_mul_pauliX_entry]
  by_cases h : out = flipAt f input
  · subst out
    cases hb : input f <;> simp [flipAt_apply_same, pauliSign, hb]
  · simp [h]

theorem pauliX_mul_pauliX_entry
    (f g : PhysicalFace (L := L)) (out input : PhysicalConfig (L := L)) :
    (pauliX f * pauliX g) out input =
      if out = flipAt f (flipAt g input) then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (flipAt g input)]
  · simp [pauliX]
  · intro k hk hne
    simp [pauliX, hne]
  · simp

/-- X operators on distinct physical faces commute. -/
theorem pauliX_commute
    (f g : PhysicalFace (L := L)) : pauliX f * pauliX g = pauliX g * pauliX f := by
  classical
  by_cases h : f = g
  · subst g
    rfl
  · ext out input
    rw [pauliX_mul_pauliX_entry, pauliX_mul_pauliX_entry]
    simp [flipAt_commute f g h]

theorem pauliZ_mul_pauliZ_entry
    (f g : PhysicalFace (L := L)) (out input : PhysicalConfig (L := L)) :
    (pauliZ f * pauliZ g) out input =
      if out = input then pauliSign (input f) * pauliSign (input g) else 0 := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single out]
  · by_cases h : out = input <;> simp [pauliZ, h]
  · intro k hk hne
    simp [pauliZ, hne, hne.symm]
  · simp

/-- Z operators on distinct physical faces commute (in fact all Z operators
do, since they are diagonal). -/
theorem pauliZ_commute
    (f g : PhysicalFace (L := L)) : pauliZ f * pauliZ g = pauliZ g * pauliZ f := by
  classical
  ext out input
  rw [pauliZ_mul_pauliZ_entry, pauliZ_mul_pauliZ_entry]
  simp [mul_comm]

#print axioms PaperA.NativePauli.physicalFace_card
#print axioms PaperA.NativePauli.physicalConfig_card
#print axioms PaperA.NativePauli.flipAt_involutive
#print axioms PaperA.NativePauli.pauliX_mul_self
#print axioms PaperA.NativePauli.pauliZ_mul_self
#print axioms PaperA.NativePauli.pauliX_pauliZ_commute_of_ne
#print axioms PaperA.NativePauli.pauliX_pauliZ_anticommute
#print axioms PaperA.NativePauli.nativeCouplingPauli_unitary
#print axioms PaperA.NativePauli.r1bNativeCorrection_unitary
#print axioms PaperA.NativePauli.nativeFrameGeometryOfRange

end
end PaperA.NativePauli
-/
-- P1 END PaperA.NativePauli
