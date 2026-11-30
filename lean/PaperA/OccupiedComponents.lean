module
public import PaperA.Cubical
public import Mathlib.Logic.Relation

/-! Components of finite occupied edge sets, with adjacency by a shared vertex.
The combinatorial cancellation works for any symmetric adjacency. -/
@[expose] public section
namespace PaperA.Components
noncomputable section
open scoped Classical
variable {E : Type*} (adj : E → E → Prop)

def Connected (S : Finset E) := Relation.EqvGen (fun x y => x ∈ S ∧ y ∈ S ∧ adj x y)
def part (S : Finset E) (x : E) := S.filter (Connected adj S x)
def allParts (S : Finset E) := S.image (part adj S)

theorem same_part {S : Finset E} {x y : E} (h : Connected adj S x y) :
    part adj S x = part adj S y := by
  ext z
  simp only [part, Finset.mem_filter]
  exact and_congr_right fun _ => ⟨fun a => .trans _ _ _ (.symm _ _ h) a, fun a => .trans _ _ _ h a⟩

theorem sum_parts {A : Type*} [AddCommMonoid A] (S : Finset E) (g : E → A) :
    ∑ C ∈ allParts adj S, ∑ x ∈ C, g x = ∑ x ∈ S, g x := by
  have fiber (C) (hC : C ∈ allParts adj S) : S.filter (fun e => part adj S e = C) = C := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hC
    ext x
    constructor
    · intro h
      obtain ⟨hx, he⟩ := Finset.mem_filter.mp h
      have mem : x ∈ part adj S x := Finset.mem_filter.mpr ⟨hx,.refl _⟩
      rw [show part adj S x = part adj S y from he] at mem
      exact mem
    · intro h
      obtain ⟨hx, conn⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hx, (same_part adj conn).symm⟩
  calc
    _ = ∑ C ∈ allParts adj S, ∑ x ∈ S.filter (fun e => part adj S e = C), g x := by
      apply Finset.sum_congr rfl; intro C hC; rw [fiber C hC]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx) _

/-- Edges in original components touching the updated face, together with all
edges touching that face directly. -/
def affected (S : Finset E) (touch : E → Prop) (x : E) : Prop :=
  touch x ∨ ∃ a ∈ S, touch a ∧ Connected adj S a x

theorem affected_old {S : Finset E} {touch : E → Prop} {x : E} (hx : x ∈ S) :
    affected adj S touch x ↔ ∃ a ∈ S, touch a ∧ Connected adj S a x :=
  ⟨fun h => h.elim (fun ht => ⟨x,hx,ht,.refl _⟩) id, Or.inr⟩

private theorem along {S : Finset E} {P : E → Prop}
    (step : ∀ x ∈ S, ∀ y ∈ S, adj x y → (P x ↔ P y)) {x y} (h : Connected adj S x y) :
    P x ↔ P y := by
  induction h with
  | rel x y h => exact step x h.1 y h.2.1 h.2.2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem transfer {S T : Finset E} {P : E → Prop}
    (step : ∀ x ∈ S, ∀ y ∈ S, adj x y → (P x ↔ P y))
    (incl : ∀ x, ¬P x → x ∈ S → x ∈ T) {x y} (h : Connected adj S x y) :
    ¬P x → Connected adj T x y := by
  induction h with
  | rel x y h =>
    intro hx
    exact .rel _ _ ⟨incl x hx h.1, incl y (hx ∘ (step x h.1 y h.2.1 h.2.2).mpr) h.2.1, h.2.2⟩
  | refl => exact fun _ => .refl _
  | symm x y h ih => exact fun hy => .symm _ _ (ih (hy ∘ (along adj step h).mp))
  | trans x y z h _ ih₁ ih₂ =>
    exact fun hx => .trans _ _ _ (ih₁ hx) (ih₂ (hx ∘ (along adj step h).mpr))

private theorem exterior_eq {S T : Finset E} {P : E → Prop}
    (ss : ∀ x ∈ S, ∀ y ∈ S, adj x y → (P x ↔ P y))
    (st : ∀ x ∈ T, ∀ y ∈ T, adj x y → (P x ↔ P y))
    (mem : ∀ x, ¬P x → (x ∈ S ↔ x ∈ T)) {x} (hx : ¬P x) : part adj S x = part adj T x := by
  ext y
  simp only [part, Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨(mem y (hx ∘ (along adj ss h).mpr)).mp hy, transfer adj ss (fun z hz => (mem z hz).mp) h hx⟩
  · rintro ⟨hy, h⟩
    exact ⟨(mem y (hx ∘ (along adj st h).mpr)).mpr hy, transfer adj st (fun z hz => (mem z hz).mpr) h hx⟩

private theorem exterior_parts {S T : Finset E} {P : E → Prop}
    (ss : ∀ x ∈ S, ∀ y ∈ S, adj x y → (P x ↔ P y))
    (st : ∀ x ∈ T, ∀ y ∈ T, adj x y → (P x ↔ P y))
    (mem : ∀ x, ¬P x → (x ∈ S ↔ x ∈ T)) :
    (allParts adj S).filter (fun C => ¬∀ x ∈ C, P x) =
    (allParts adj T).filter (fun C => ¬∀ x ∈ C, P x) := by
  have incl (U V : Finset E) (mv : ∀ x, ¬P x → x ∈ U → x ∈ V)
      (eqv : ∀ x, ¬P x → part adj U x = part adj V x)
      {C : Finset E} (hc : C ∈ allParts adj U) (outside : ¬∀ x ∈ C, P x) : C ∈ allParts adj V := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hc
    simp only [not_forall] at outside
    obtain ⟨x, hx, hn⟩ := outside
    obtain ⟨hu, conn⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_image.mpr ⟨x, mv x hn hu, (eqv x hn).symm.trans (same_part adj conn).symm⟩
  ext C
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨incl S T (fun x hn => (mem x hn).mp) (fun _ => exterior_eq adj ss st mem) h.1 h.2,h.2⟩,
    fun h => ⟨incl T S (fun x hn => (mem x hn).mpr) (fun _ hn => (exterior_eq adj ss st mem hn).symm) h.1 h.2,h.2⟩⟩

/-- Every component containing an unaffected edge keeps its complete edge list. -/
theorem unchanged_parts
    (sym : ∀ {x y}, adj x y → adj y x) (S T D : Finset E) (touch : E → Prop)
    (flip : ∀ x, x ∉ D → (x ∈ S ↔ x ∈ T)) (hit : ∀ x ∈ D, touch x)
    (near : ∀ x ∈ D, ∀ y, adj x y → touch y) :
    (allParts adj S).filter (fun C => ¬∀ x ∈ C, affected adj S touch x) =
    (allParts adj T).filter (fun C => ¬∀ x ∈ C, affected adj S touch x) := by
  let P := affected adj S touch
  have step {x y : E} (hx : x ∈ S ∨ x ∈ D) (hy : y ∈ S ∨ y ∈ D) (h : adj x y) : P x ↔ P y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [show P x ↔ _ from affected_old adj hx, show P y ↔ _ from affected_old adj hy]
      have link : Connected adj S x y := .rel _ _ ⟨hx,hy,h⟩
      exact ⟨fun ⟨a,ha,t,r⟩ => ⟨a,ha,t,.trans _ _ _ r link⟩,
        fun ⟨a,ha,t,r⟩ => ⟨a,ha,t,.trans _ _ _ r (.symm _ _ link)⟩⟩
    · exact ⟨fun _ => Or.inl (hit y hy), fun _ => Or.inl (near y hy x (sym h))⟩
    · exact ⟨fun _ => Or.inl (near x hx y h), fun _ => Or.inl (hit x hx)⟩
    · exact ⟨fun _ => Or.inl (hit y hy), fun _ => Or.inl (hit x hx)⟩
  have covers {x} (h : x ∈ T) : x ∈ S ∨ x ∈ D := by
    by_cases hd : x ∈ D
    · exact Or.inr hd
    · exact Or.inl ((flip x hd).mpr h)
  exact exterior_parts adj (P := P) (fun _ hx _ hy => step (Or.inl hx) (Or.inl hy))
    (fun _ hx _ hy => step (covers hx) (covers hy)) (fun x hn => flip x (fun hd => hn (Or.inl (hit x hd))))
/-- A fixed function of the component edge list cancels on all unchanged components. -/
theorem cancel_unchanged {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (sym : ∀ {x y}, adj x y → adj y x) (S T D : Finset E) (touch : E → Prop)
    (flip : ∀ x, x ∉ D → (x ∈ S ↔ x ∈ T)) (hit : ∀ x ∈ D, touch x)
    (near : ∀ x ∈ D, ∀ y, adj x y → touch y) (F : Finset E → A) :
    (∑ C ∈ allParts adj S, F C) + (∑ C ∈ allParts adj T, F C) =
      (∑ C ∈ (allParts adj S).filter (fun C => ∀ x ∈ C, affected adj S touch x), F C) +
      (∑ C ∈ (allParts adj T).filter (fun C => ∀ x ∈ C, affected adj S touch x), F C) := by
  have eqn := unchanged_parts adj sym S T D touch flip hit near
  let good := fun C : Finset E => ∀ x ∈ C, affected adj S touch x
  rw [← Finset.sum_filter_add_sum_filter_not (allParts adj S) good F,
    ← Finset.sum_filter_add_sum_filter_not (allParts adj T) good F, eqn, add_add_add_comm,
    ZModModule.add_self, add_zero]

end
end PaperA.Components
