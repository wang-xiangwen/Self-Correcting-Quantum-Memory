module
public import PaperA.CellCoordinates
public import PaperA.ComponentCycles

/-! One-sided projection safety in either sector's own cubical coordinates. -/
@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Components
variable {L : ℕ} [NeZero L]

private def validEdges : Submodule (ZMod 2) (EC L) := Finsupp.supported _ _ {e | legalEdge e}
private def validFaces : Submodule (ZMod 2) (FC L) := Finsupp.supported _ _ {p | legalFace p}

private theorem via_basis {A D : Type*} (F : Map A D) (S : Submodule (ZMod 2) (Chain D))
    (c : Chain A) (h : ∀ a ∈ c.support, F (atom a) ∈ S) : F c ∈ S := by
  rw [← expand_atoms c,map_sum]
  exact S.sum_mem fun a ha => by rw [map_smul]; exact S.smul_mem _ (h a ha)

private theorem atom_valid {p : Face (Fin L)} (hp : legalFace p) : atom p ∈ validFaces := by
  intro _ hx
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hx) ▸ hp

private theorem boundary_valid {c : FC L} (hc : c ∈ validFaces) : boundary₂ c ∈ validEdges := by
  apply via_basis boundary₂ _ c
  intro p hp
  have h : boundary₂ (atom p) = boundaryFace p := by simp [boundary₂,atom]
  rw [h]; exact fun {_} he => boundary_legal (hc hp) _ he

private theorem encoded_edges (hL : 5 ≤ L) {c : EC L} {B : ShortBox L}
    (valid : c ∈ validEdges) (loc : ∀ e ∈ c.support, localized B e.shape) :
    recode edgeKey c ∈ localChains B.arc 1 := by
  intro w hw
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  simpa [edgeKey] using word_local hL B {e.axis} e.shape
    (by simpa [legal,legalEdge] using valid he) (loc e he)

private theorem encoded_faces (hL : 5 ≤ L) {c : FC L} {B : ShortBox L}
    (valid : c ∈ validFaces) (loc : c ∈ faceSpace B) :
    recode faceKey c ∈ localChains B.arc 2 := by
  intro w hw
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  simpa [faceKey,p.ordered.ne] using word_local hL B {p.first,p.second} p.shape
    (by simpa [legal,legalFace] using valid hp) (loc hp)

def decodeFace (w : Word L 4) : FC L :=
  if h : ∃ p, legalFace p ∧ faceKey p = w then atom h.choose else 0

def faceCoordinates : Map (Word L 4) (Face (Fin L)) := Finsupp.linearCombination _ decodeFace

private theorem face_coordinates_valid (c : Chain (Word L 4)) : faceCoordinates c ∈ validFaces := by
  apply via_basis faceCoordinates
  intro w _
  simp only [faceCoordinates,atom,Finsupp.linearCombination_single,one_smul,decodeFace]
  split
  next h => exact atom_valid h.choose_spec.1
  next => exact Submodule.zero_mem _

theorem face_roundtrip (hL : 5 ≤ L) (c : Chain (Word L 4)) (deg : ∀ w ∈ c.support, degree w = 2) :
    recode faceKey (faceCoordinates c) = c := by
  apply on_support ((recode faceKey).comp faceCoordinates) LinearMap.id c
  intro w hw
  have h := every_face hL w (deg w hw)
  simp only [LinearMap.comp_apply,faceCoordinates,atom,Finsupp.linearCombination_single,one_smul,
    decodeFace,dite_eq_left h,LinearMap.id_apply]
  exact (recode_atom faceKey h.choose).trans (congrArg atom h.choose_spec.2)

theorem faceKey_injective (hL : 5 ≤ L) {p q : Face (Fin L)} (hp : legalFace p) (hq : legalFace q)
    (eqn : faceKey p = faceKey q) : p = q := by
  obtain ⟨i,j,lt,s⟩ := p; obtain ⟨k,l,lt',t⟩ := q
  obtain ⟨di,si⟩ := word_shape hL {i,j} s (by simpa [legal,legalFace] using hp)
  obtain ⟨dj,sj⟩ := word_shape hL {k,l} t (by simpa [legal,legalFace] using hq)
  change word {i,j} s = word {k,l} t at eqn
  have equalDirs := di.symm.trans ((congrArg dirs eqn).trans dj)
  have same (a : Axis) : a = i ∨ a = j ↔ a = k ∨ a = l := by
    simpa using (show a ∈ ({i,j} : Finset Axis) ↔ a ∈ ({k,l} : Finset Axis) from equalDirs ▸ Iff.rfl)
  have hi := (same i).mp (Or.inl rfl)
  have hk := (same k).mpr (Or.inl rfl)
  have hj := (same j).mp (Or.inr rfl)
  have hik : i=k := le_antisymm
    (hk.elim (fun e => e ▸ le_refl _) (fun e => e ▸ le_of_lt lt))
    (hi.elim (fun e => e ▸ le_refl _) (fun e => e ▸ le_of_lt lt'))
  subst k
  have hjl : j=l := hj.resolve_left lt.ne.symm
  subst l
  rw [eqn,sj] at si; subst s; rfl

theorem physical_roundtrip (hL : 5 ≤ L) {c : FC L} (valid : ∀ p ∈ c.support, legalFace p) :
    faceCoordinates (recode faceKey c) = c := by
  apply on_support (faceCoordinates.comp (recode faceKey)) LinearMap.id c
  intro p hp
  have h : ∃ q, legalFace q ∧ faceKey q = faceKey p := ⟨p,valid p hp,rfl⟩
  rw [LinearMap.comp_apply,recode_atom]
  simp [faceCoordinates,atom,decodeFace,h,faceKey_injective hL h.choose_spec.1 (valid p hp) h.choose_spec.2]

theorem fills_of_word_boundary (hL : 5 ≤ L) (b : EC L) (valid : ∀ e ∈ b.support, legalEdge e)
    (q : Chain (Word L 4)) (deg : ∀ w ∈ q.support, degree w = 2)
    (eqn : d 4 q = recode edgeKey b) : ∃ c, fills b c := by
  let c := faceCoordinates q
  have hc : c ∈ validFaces := face_coordinates_valid _
  have eqc : recode faceKey c = q := face_roundtrip hL q deg
  refine ⟨c,fun _ hp => hc hp,?_⟩
  apply Finsupp.mapDomain_injOn {e | legalEdge e} (fun _ he _ hg h => key_injective hL he hg h)
    (boundary_valid hc) (fun {_} he => valid _ he)
  exact (d_faces c (fun _ hp => hc hp)).symm.trans ((congrArg (d 4) eqc).trans eqn)

theorem short_cycle_fills (hL : 5 ≤ L) (B : ShortBox L) (b : EC L)
    (valid : ∀ e ∈ b.support, legalEdge e) (loc : ∀ e ∈ b.support, localized B e.shape)
    (closed : boundary₁ b = 0) : ∃ c, fills b c := by
  let u := recode edgeKey b
  have hu := encoded_edges hL (fun {_} he => valid _ he) loc
  have hz : d 4 u = 0 := by rw [show d 4 u = _ from d_edges b valid,closed,map_zero]
  obtain ⟨hQ,eqn⟩ := box_exact B.arc (by decide : 0 < 1) u hu hz
  exact fills_of_word_boundary hL b valid _ (fun _ hw => (hQ hw).2) eqn

theorem component_candidates (hL : 5 ≤ L) {s : EC L} (valid : ∀ e ∈ s.support, legalEdge e)
    (closed : boundary₁ s = 0) (C : Finset (Edge (Fin L))) (hc : C ∈ allParts meet s.support)
    {B : ShortBox L} (cover : covers B C) : (candidates C).Nonempty := by
  have ⟨a,ha,eqn⟩ := Finset.mem_image.mp hc
  have sub : C ⊆ s.support := eqn ▸ Finset.filter_subset ..
  have nonempty : C.Nonempty := ⟨a,eqn ▸ Finset.mem_filter.mpr ⟨ha,.refl _⟩⟩
  exact candidates_nonempty nonempty cover (fun e he => valid e (sub he))
    (short_cycle_fills hL B _ (fun e he => valid e (sub (edgeChain_support_le C he)))
      (fun e he => cover e (edgeChain_support_le C he)) (component_closed s closed C hc))

/-- The six physical faces of each elementary cube, extended linearly over F₂. -/
def physicalBoundary₃ : Map (Word L 4) (Face (Fin L)) := faceCoordinates.comp (d 4)

variable [LinearOrder (Face (Fin L))]

/-- For every physical syndrome and face, under the initial cutoff only, the
original minimum/lex short-branch residue is a sum of boundaries of genuine
three-dimensional cubes. They all belong to the same short torus box. -/
theorem projection_certificate (hL : 32 ≤ L) (s : EC L) (physical : ∃ c, fills s c)
    (f : Face (Fin L)) (hf : legalFace f) (τ : ℕ) (cut : 2*(2*τ+1)<L) (hs : good s τ) :
    let r := localCorrection s + atom f + localCorrection (s + boundaryFace f)
    ∃ (B : ShortBox L) (g : Chain (Word L 4)), g ∈ localChains B.arc 3 ∧
      (∀ p ∈ r.support, legalFace p) ∧ d 4 g = recode faceKey r ∧ physicalBoundary₃ g = r := by
  have size : 5 ≤ L := by omega
  obtain ⟨x,hx,_⟩ := (legal_iff_unique_anchor size _ _).mp hf
  let B := updateBox f x τ cut
  let t := s + boundaryFace f
  obtain ⟨p,hp⟩ := physical
  have valid : s ∈ validEdges := hp.2 ▸ boundary_valid (fun {_} h => hp.1 _ h)
  have closed : boundary₁ s = 0 := hp.2 ▸ boundary_boundary p
  have vf : boundaryFace f ∈ validEdges := fun {_} he => boundary_legal hf _ he
  have vt : t ∈ validEdges := Submodule.add_mem _ valid vf
  have zf : boundary₁ (boundaryFace f) = 0 := by simpa [boundary₂,atom] using boundary_boundary (atom f)
  have zt : boundary₁ t = 0 := by simp [t,closed,zf]
  have pre (C) (hc : C ∈ allParts meet s.support) : (candidates C).Nonempty := by
    obtain ⟨U,_,hu⟩ := hs C hc
    exact component_candidates size (fun _ he => valid he) closed C hc hu
  have post (C) (hc : C ∈ allParts meet t.support) : (candidates C).Nonempty := by
    obtain ⟨U,hu⟩ := (update_locality s f x hx.symm τ cut hs).2.1 C hc
    exact component_candidates size (fun _ he => vt he) zt C hc hu
  let r := localCorrection s + atom f + localCorrection t
  obtain ⟨loc,cycle⟩ := local_residue s f x hx.symm τ cut hs pre post
  have corr (a : EC L) (ha : ∀ C ∈ allParts meet a.support, (candidates C).Nonempty) :
      localCorrection a ∈ validFaces := by
    apply Submodule.sum_mem
    exact fun C hc {_} hp => (localFill_spec (ha C hc)).1.1.1 _ hp
  have vr : r ∈ validFaces := Submodule.add_mem _ (Submodule.add_mem _ (corr s pre) (atom_valid hf)) (corr t post)
  have rz : d 4 (recode faceKey r) = 0 := by
    rw [d_faces r (fun _ h => vr h),show boundary₂ r = 0 from cycle,map_zero]
  obtain ⟨hg,heq⟩ := box_exact B.arc (by decide : 0 < 2) _ (encoded_faces size vr loc) rz
  exact ⟨B,_,hg,fun _ hp => vr hp,heq,
    (congrArg faceCoordinates heq).trans (physical_roundtrip size fun _ h => vr h)⟩

theorem projection_safety (hL : 32 ≤ L) (s : EC L) (physical : ∃ c, fills s c)
    (f : Face (Fin L)) (hf : legalFace f) (τ : ℕ) (cut : 2*(2*τ+1)<L) (hs : good s τ) :
    ∃ (B : ShortBox L) (g : Chain (Word L 4)), g ∈ localChains B.arc 3 ∧
      physicalBoundary₃ g = localCorrection s + atom f + localCorrection (s + boundaryFace f) := by
  obtain ⟨B,g,hg,_,_,eqn⟩ := projection_certificate hL s physical f hf τ cut hs
  exact ⟨B,g,hg,eqn⟩

end
end PaperA.Cubical.Grid
