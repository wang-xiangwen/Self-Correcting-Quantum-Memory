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
      ∃ A : Arc L, (∀ x ∈ endpoints C i, A.contains x) ∧
        ∀ T : Arc L, (∀ x ∈ endpoints C i, T.contains x) → ∀ x, A.contains x → T.contains x := by
    obtain ⟨e,he⟩ := ne
    have nonempty : (endpoints C i).Nonempty := ⟨_, Finset.mem_biUnion.mpr
      ⟨e,he,Finset.mem_insert_self ..⟩⟩
    obtain ⟨A,ha,_,_,hn⟩ := Arc.intrinsic nonempty (B.arc i) ((all_endpoints.mp hB) i)
    exact ⟨A,ha,hn⟩
  choose a ha hn using pick
  let I : ShortBox L := ⟨fun i => (a i).start, fun i => (a i).width, fun i => (a i).short⟩
  exact ⟨I, all_endpoints.mpr ha, fun U hu i => hn i (U.arc i) ((all_endpoints.mp hu) i)⟩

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
