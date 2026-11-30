module
public import PaperA.BoxHomotopy
public import PaperA.LocalDecoder
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

/-! Identify the physical (direction, sorted endpoints) chain groups with the
positive cubical words in degrees one and two, preserving the boundary. -/
@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section
open scoped Classical Fin.NatCast
open Tile
variable {L : ℕ} [NeZero L]

def four (t : Axis → Tile L) : Word L 4 := (t 0,t 1,t 2,t 3,())
def fact (I : Finset Axis) (s : Shape (Fin L)) (i : Axis) : Tile L :=
  if i ∈ I then edge (readAnchor (· ∈ I) s i) else vertex (s i).1
def word (I : Finset Axis) (s : Shape (Fin L)) := four (fact I s)
def edgeKey (e : Edge (Fin L)) := word {e.axis} e.shape
def faceKey (p : Face (Fin L)) := word {p.first,p.second} p.shape
def vertexKey (s : Shape (Fin L)) := word ∅ s

def recode {A B : Type*} (f : A → B) : Map A B := Finsupp.lmapDomain _ _ f
@[simp] theorem recode_atom {A B : Type*} (f : A → B) (a : A) :
    recode f (atom a) = atom (f a) := Finsupp.mapDomain_single

private def endTerms (t : Axis → Tile L) (i : Axis) : Chain (Word L 4) :=
  match t i with
  | vertex _ => 0
  | edge x => atom (four (Function.update t i (vertex x))) +
    atom (four (Function.update t i (vertex (x+1))))

private theorem d_cons (a : Tile L) {n : ℕ} (w : Word L n) :
    d (n+1) (atom (Prod.mk a w : Word L (n+1))) =
    cons a (d n (atom w)) + (match a with
      | vertex _ => 0
      | edge x => atom (Prod.mk (vertex x) w : Word L (n+1)) +
        atom (Prod.mk (vertex (x+1)) w : Word L (n+1))) := by
  cases a with
  | vertex x => rw [← cons_atom (n:=n), d_vertex, add_zero]
  | edge x => rw [← cons_atom (n:=n), d_edge, add_assoc, cons_atom (n:=n), cons_atom (n:=n)]

private theorem d_four (t : Axis → Tile L) : d 4 (atom (four t)) = ∑ i, endTerms t i := by
  rw [Fin.sum_univ_four]
  have dz : d (L:=L) 0 (atom ()) = 0 := rfl
  simp only [four,d_cons (n:=3),d_cons (n:=2),d_cons (n:=1),d_cons (n:=0),dz,map_zero,zero_add]
  cases h₀ : t 0 <;> cases h₁ : t 1 <;> cases h₂ : t 2 <;> cases h₃ : t 3 <;>
    simp [endTerms,four,Function.update,h₀,h₁,h₂,h₃,cons_atom (n:=1),cons_atom (n:=2),cons_atom (n:=3)] <;> ac_rfl

private theorem fact_slice (I : Finset Axis) (s : Shape (Fin L)) (i : Axis) (x : Fin L) :
    fact (I.erase i) (slice s i x) = Function.update (fact I s) i (vertex x) := by
  funext k
  by_cases hk : k=i
  · subst k; simp [fact,slice]
  · by_cases h : k ∈ I <;> simp [fact,slice,readAnchor,hk,h]

theorem d_word (I : Finset Axis) (s : Shape (Fin L)) (hs : legal (· ∈ I) s) :
    d 4 (atom (word I s)) = ∑ i ∈ I,
      (atom (word (I.erase i) (slice s i (s i).1)) + atom (word (I.erase i) (slice s i (s i).2))) := by
  rw [word,d_four]
  symm
  calc
    _ = ∑ i ∈ I, endTerms (fact I s) i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [endTerms, fact, hi, ite_true, word, fact_slice]
      by_cases h : (s i).1 + 1 = (s i).2
      · simp [readAnchor, hi,h]
      · have back := ((hs i).2.1 hi).2.resolve_left h
        simp [readAnchor,hi,h,back,add_comm]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [endTerms,fact,hi])

theorem d_faceKey {p : Face (Fin L)} (hp : legalFace p) :
    d 4 (atom (faceKey p)) = recode edgeKey (boundaryFace p) := by
  have hs : legal (· ∈ ({p.first,p.second} : Finset Axis)) p.shape := by simpa [legal,legalFace] using hp
  rw [faceKey,d_word _ _ hs]
  have erase : ({p.first,p.second} : Finset Axis).erase p.second = {p.first} := by
    ext i; by_cases h : i = p.second <;> simp [h,p.ordered.ne.symm]
  simp [boundaryFace,sides,edgeKey,p.ordered.ne,erase,add_assoc]

theorem d_edgeKey {e : Edge (Fin L)} (he : legalEdge e) :
    d 4 (atom (edgeKey e)) = recode vertexKey (boundaryEdge e) := by
  have hs : legal (· ∈ ({e.axis} : Finset Axis)) e.shape := by simpa [legal,legalEdge] using he
  rw [edgeKey,d_word _ _ hs]
  simp [boundaryEdge,vertexKey,map_add]

theorem on_support {A B : Type*} (F G : Map A B) (c : Chain A)
    (h : ∀ a ∈ c.support, F (atom a) = G (atom a)) : F c = G c := by
  rw [← expand_atoms c]; simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun a ha => congrArg (c a • ·) (h a ha)

theorem d_faces (c : FC L) (legalC : ∀ p ∈ c.support, legalFace p) :
    d 4 (recode faceKey c) = recode edgeKey (boundary₂ c) := by
  apply on_support ((d 4).comp _) ((recode edgeKey).comp _) c
  intro p hp
  simpa [boundary₂,atom,LinearMap.comp_apply,recode,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single] using d_faceKey (legalC p hp)

theorem d_edges (c : EC L) (legalC : ∀ e ∈ c.support, legalEdge e) :
    d 4 (recode edgeKey c) = recode vertexKey (boundary₁ c) := by
  apply on_support ((d 4).comp _) ((recode vertexKey).comp _) c
  intro e he
  simpa [boundary₁,atom,LinearMap.comp_apply,recode,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single] using d_edgeKey (legalC e he)

end
end PaperA.Cubical.Grid
