module

public import PaperA.DualSafety
public import PaperA.ProjectionSafety
public import PaperA.R1BAlgorithm

/-!
# A.2 · Projection-good noncriticality

Paper label: lem:projection-safety.

Checked Lean declarations:
- `PaperA.Cubical.Grid.projection_safety`
- `PaperA.Cubical.Grid.dual_projection_safety`
- `PaperA.ThermalFrameBridge.canonicalR1B_primal_residue`
- `PaperA.ThermalFrameBridge.canonicalR1B_dual_residue`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.ComponentCycles block
/-
module
public import PaperA.LocalDecoder

@[expose] public section
namespace PaperA.Cubical
noncomputable section
open scoped Classical
open PaperA.Components
variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem edgeChain_support_le (C : Finset (Edge (Fin L))) : (edgeChain C).support ⊆ C := by
  have h : edgeChain C ∈ Finsupp.supported (ZMod 2) (ZMod 2) (C : Set _) := by
    apply Submodule.sum_mem
    intro e he _ h
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset h) ▸ he
  exact h

omit [NeZero L] in
private theorem endpoint_corner (e : Edge (Fin L)) (v : Shape (Fin L))
    (h : boundaryEdge e v ≠ 0) : corner e.shape (fun i => (v i).1) := by
  have h' := Finsupp.support_add (Finsupp.mem_support_iff.mpr h :
    v ∈ (boundaryEdge e).support)
  rcases Finset.mem_union.mp h' with a | a <;>
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset a)
  · exact corner_of_slice (Or.inl rfl) fun _ => Or.inl rfl
  · exact corner_of_slice (Or.inr rfl) fun _ => Or.inl rfl

omit [NeZero L] in
theorem component_closed (s : EC L) (closed : boundary₁ s = 0)
    (C : Finset (Edge (Fin L))) (hc : C ∈ allParts meet s.support) :
    boundary₁ (edgeChain C) = 0 := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hc
  have coeff (S : Finset (Edge (Fin L))) (v : Shape (Fin L)) :
      boundary₁ (edgeChain S) v = ∑ e ∈ S, boundaryEdge e v := by
    simp [edgeChain,boundary₁,atom]
  ext v
  rw [coeff]
  by_cases hn : ∃ e ∈ part meet s.support a, boundaryEdge e v ≠ 0
  · obtain ⟨e,he,hv⟩ := hn
    obtain ⟨hes,hconn⟩ := Finset.mem_filter.mp he
    calc
      _ = ∑ w ∈ s.support, boundaryEdge w v := by
        apply Finset.sum_subset (show part meet s.support a ⊆ s.support from Finset.filter_subset ..)
        intro w hw outside
        by_contra nonzero
        have linked : Connected meet s.support e w := .rel _ _ ⟨hes,hw,_,
          endpoint_corner e v hv,endpoint_corner w v nonzero⟩
        exact outside (Finset.mem_filter.mpr ⟨hw,.trans _ _ _ hconn linked⟩)
      _ = _ := by rw [← coeff,support_edgeChain,closed]
  · push Not at hn
    exact Finset.sum_eq_zero hn

theorem side_legal {s : Shape (Fin L)} {i j : Axis} (ne : i ≠ j)
    (hs : legal (fun k => k = i ∨ k = j) s) (x : Fin L) :
    legalEdge ⟨j,slice s i x⟩ := by
  intro k
  by_cases hk : k = i
  · subst k; simp [slice,ne]
  · simpa [slice,spans,Function.update_of_ne hk,hk] using hs k

theorem boundary_legal {f : Face (Fin L)} (hf : legalFace f) :
    ∀ e ∈ (boundaryFace f).support, legalEdge e := by
  have side {s : Shape (Fin L)} {i j : Axis} (ne : i ≠ j)
      (hs : legal (fun k => k = i ∨ k = j) s) :
      ∀ e ∈ (sides s i j).support, legalEdge e := by
    intro e he
    rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h <;>
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h) <;> exact side_legal ne hs _
  intro e he
  rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h
  · exact side f.ordered.ne hf e h
  · exact side f.ordered.ne.symm (by simpa only [legalFace,or_comm] using hf) e h

end
end PaperA.Cubical
-/
-- P1 END PaperA.ComponentCycles

-- P1 SOURCE PaperA.DualSafety block
/-
module
public import PaperA.ProjectionSafety

/-! The shifted dual cell correspondence and the physical edge stabilizers. -/
@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section
open scoped Classical Fin.NatCast
open Tile
variable {L : ℕ} [NeZero L]

/-- An active dual interval at x becomes a primal vertex at x+1. -/
def dualTile : Tile L → Tile L | vertex x => edge x | edge x => vertex (x+1)
def undoTile : Tile L → Tile L | vertex x => edge (x-1) | edge x => vertex x
def tileMap (f : Tile L → Tile L) : {n : ℕ} → Word L n → Word L n
  | 0, _ => ()
  | _+1, (a,w) => (f a,tileMap f w)

/-- Pulling back a forward-shifted cubical word recovers its coordinates. -/
theorem undo_word {n : ℕ} (w : Word L n) :
    tileMap undoTile (tileMap dualTile w) = w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a <;> simp [tileMap,undoTile,dualTile,ih w]

/-- The reverse composite is also the identity.  This direction is the one
needed when a dual edge is pulled back to its primal three-cell. -/
theorem dual_undo_word {n : ℕ} (w : Word L n) :
    tileMap dualTile (tileMap undoTile w) = w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a with
    | vertex x =>
        simp only [tileMap, undoTile, dualTile]
        rw [show x - 1 + 1 = x by abel, ih w]
    | edge x =>
        simp [tileMap, undoTile, dualTile, ih w]

theorem dual_degree {n : ℕ} (w : Word L n) : degree (tileMap dualTile w) + degree w = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    have h := ih w
    cases a <;> simp only [tileMap,dualTile,degree] <;> omega

theorem dual_native (I : Finset Axis) (y : Vertex L) :
    tileMap dualTile (native I y) = native Iᶜ (fun i => if i ∈ I then y i+1 else y i) := by
  have map_four (t : Axis → Tile L) : tileMap dualTile (four t) = four (fun i => dualTile (t i)) := rfl
  rw [native,map_four,native]
  congr 1; funext i
  by_cases hi : i ∈ I <;> simp [hi,dualTile]

/-- Cellular coboundary on primal cells. A vertex at x is incident to the
positive edges based at x-1 and x. In degree one this gives the edge star. -/
def coboundary : (n : ℕ) → Map (Word L n) (Word L n)
  | 0 => 0
  | n+1 => extend fun a => match a with
    | edge x => (cons (edge x)).comp (coboundary n)
    | vertex x => (cons (vertex x)).comp (coboundary n) + cons (edge (x-1)) + cons (edge x)

def dualChain (n : ℕ) : Map (Word L n) (Word L n) := recode (tileMap dualTile)

private theorem co_edge {n} (x : Fin L) (c : Chain (Word L n)) :
    coboundary (n+1) (cons (edge x) c) = cons (edge x) (coboundary n c) := by
  rw [coboundary,extend_cons]; rfl

private theorem co_vertex {n} (x : Fin L) (c : Chain (Word L n)) :
    coboundary (n+1) (cons (vertex x) c) = cons (vertex x) (coboundary n c) +
      cons (edge (x-1)) c + cons (edge x) c := by
  rw [coboundary,extend_cons]; rfl

/-- Coefficient-level incidence reciprocity: the coefficient of a cell in
`coboundary` of a lower cell is the coefficient of the lower cell in the
boundary of the upper cell.  This is the transpose identity needed to turn
the dualized chain equality into the exact face/edge incidence equivalence. -/
theorem coboundary_coefficient :
    ∀ {n : ℕ} (w q : Word L n),
      (coboundary n (atom w)) q = (d n (atom q)) w := by
  intro n
  induction n with
  | zero =>
      intro w q
      cases w
      cases q
      simp [coboundary, d]
  | succ n ih =>
      intro w q
      obtain ⟨a,w⟩ := w
      obtain ⟨b,q⟩ := q
      rw [← cons_atom (n := n) a w, ← cons_atom (n := n) b q]
      have hatom : atom q w = atom w q := by
        by_cases h : w = q
        · subst q
          rfl
        · simp [atom, h, Ne.symm h]
      cases a with
      | edge x =>
        cases b with
        | vertex y =>
          simp [co_edge (n := n), d_vertex (n := n), cons_coefficient (n := n)]
        | edge y =>
          simp only [co_edge (n := n), d_edge (n := n), Finsupp.add_apply,
            cons_coefficient (n := n), Tile.edge.injEq, reduceCtorEq, ite_false,
            add_zero, ih]
          by_cases h : x = y
          · subst y
            rfl
          · simp [h, Ne.symm h]
      | vertex x =>
        cases b with
        | vertex y =>
          simp only [co_vertex (n := n), d_vertex (n := n), Finsupp.add_apply,
            cons_coefficient (n := n), Tile.vertex.injEq, reduceCtorEq, ite_false,
            add_zero, ih]
          by_cases h : x = y
          · subst y
            rfl
          · simp [h, Ne.symm h]
        | edge y =>
          have hshift : x - 1 = y ↔ y + 1 = x := by
            rw [sub_eq_iff_eq_add, eq_comm]
          simp only [co_vertex (n := n), d_edge (n := n), Finsupp.add_apply,
            cons_coefficient (n := n), Tile.vertex.injEq, Tile.edge.injEq, reduceCtorEq,
            ite_false, zero_add, hatom, hshift]
          by_cases h : x = y
          · subst y
            exact add_comm _ _
          · simp [h, Ne.symm h]

private theorem dual_cons {n} (a : Tile L) (c : Chain (Word L n)) :
    dualChain (n+1) (cons a c) = cons (dualTile a) (dualChain n c) := by
  apply on_support ((dualChain (n+1)).comp (cons a)) ((cons (dualTile a)).comp (dualChain n)) c
  intro w _
  simp only [LinearMap.comp_apply,dualChain,cons_atom (n:=n),recode_atom,tileMap]

theorem dual_boundary (n : ℕ) (c : Chain (Word L n)) :
    dualChain n (d n c) = coboundary n (dualChain n c) := by
  induction n with
  | zero => simp [d,coboundary]
  | succ n ih =>
    apply on_support ((dualChain (n+1)).comp (d (n+1))) ((coboundary (n+1)).comp (dualChain (n+1))) c
    rintro ⟨a,w⟩ _
    simp only [LinearMap.comp_apply,← cons_atom (n:=n) a w]
    cases a with
    | vertex x =>
      rw [d_vertex,dual_cons,dual_cons,dualTile,co_edge,ih]
    | edge x =>
      rw [d_edge,map_add,map_add,dual_cons,dual_cons,dual_cons,dual_cons]
      simp only [dualTile,co_vertex (n:=n),show x+1-1=x by abel,ih]

/-- The inverse cubical duality sends primal words back to dual coordinates. -/
def undoChain (n : ℕ) : Map (Word L n) (Word L n) := recode (tileMap undoTile)

private theorem undo_cons {n} (a : Tile L) (c : Chain (Word L n)) :
    undoChain (n+1) (cons a c) = cons (undoTile a) (undoChain n c) := by
  apply on_support ((undoChain (n+1)).comp (cons a))
    ((cons (undoTile a)).comp (undoChain n)) c
  intro w _
  simp only [LinearMap.comp_apply, undoChain, cons_atom (n := n), recode_atom, tileMap]

/-- Pulling a primal boundary back gives the coboundary of its dual cell. -/
theorem undo_boundary (n : ℕ) (c : Chain (Word L n)) :
    undoChain n (d n c) = coboundary n (undoChain n c) := by
  induction n with
  | zero => simp [d, coboundary]
  | succ n ih =>
    apply on_support ((undoChain (n+1)).comp (d (n+1)))
      ((coboundary (n+1)).comp (undoChain (n+1))) c
    rintro ⟨a,w⟩ _
    simp only [LinearMap.comp_apply, ← cons_atom (n := n) a w]
    cases a with
    | vertex x =>
      rw [d_vertex, undo_cons, undo_cons, undoTile, co_edge, ih]
    | edge x =>
      rw [d_edge, map_add, map_add, undo_cons, undo_cons, undo_cons, undo_cons]
      simp only [undoTile, co_vertex (n := n), show x + 1 - 1 = x by abel, ih]

theorem dual_exists (hL : 5 ≤ L) {p : Face (Fin L)} (hp : legalFace p) :
    ∃ q, legalFace q ∧ faceKey q = tileMap dualTile (faceKey p) := by
  obtain ⟨di,_⟩ := word_shape hL {p.first,p.second} p.shape (by simpa [legal,legalFace] using hp)
  have hd : degree (faceKey p) = 2 := by rw [degree_dirs,faceKey,di]; simp [p.ordered.ne]
  have hh := dual_degree (faceKey p)
  exact every_face hL _ (by omega)

/-- On legal faces this is equation (B-dual-map). The total extension fixes
unused malformed endpoint records so the physical order pulls back verbatim. -/
def dualFace (hL : 5 ≤ L) (p : Face (Fin L)) : Face (Fin L) :=
  if hp : legalFace p then (dual_exists hL hp).choose else p

theorem dualFace_spec (hL : 5 ≤ L) {p : Face (Fin L)} (hp : legalFace p) :
    legalFace (dualFace hL p) ∧ faceKey (dualFace hL p) = tileMap dualTile (faceKey p) := by
  simpa only [dualFace,dite_eq_left hp] using (dual_exists hL hp).choose_spec

theorem dualFace_injective (hL : 5 ≤ L) : Function.Injective (dualFace (L:=L) hL) := by
  intro p q eqn
  by_cases hp : legalFace p <;> by_cases hq : legalFace q
  · apply faceKey_injective hL hp hq
    have h := (dualFace_spec hL hp).2.symm.trans ((congrArg faceKey eqn).trans (dualFace_spec hL hq).2)
    simpa only [undo_word] using congrArg (tileMap undoTile) h
  · rw [show dualFace hL q = q by simp [dualFace,hq]] at eqn
    exact (hq (eqn ▸ (dualFace_spec hL hp).1)).elim
  · have same : dualFace hL p = p := by simp [dualFace,hp]
    exact (hp ((same.symm.trans eqn) ▸ (dualFace_spec hL hq).1)).elim
  · simpa [dualFace,hp,hq] using eqn

@[instance_reducible] def dualOrder [LinearOrder (Face (Fin L))] (hL : 5 ≤ L) : LinearOrder (Face (Fin L)) :=
  LinearOrder.lift' (dualFace hL) (dualFace_injective hL)

theorem dual_face_chain_recode (hL : 5 ≤ L) (c : FC L) (hc : ∀ p ∈ c.support, legalFace p) :
    recode faceKey (recode (dualFace hL) c) = dualChain 4 (recode faceKey c) := by
  apply on_support ((recode faceKey).comp _) ((dualChain 4).comp _) c
  intro p hp
  simp only [LinearMap.comp_apply,dualChain,recode_atom,(dualFace_spec hL (hc p hp)).2]

/-- The dual residue on physical faces is a sum of primal edge stars. All
minimum-filling ties are resolved in the supplied physical face order. -/
theorem dual_projection_safety [LinearOrder (Face (Fin L))] (hL : 32 ≤ L)
    (s : EC L) (physical : ∃ c, fills s c) (f : Face (Fin L)) (hf : legalFace f)
    (τ : ℕ) (cut : 2*(2*τ+1)<L) (hs : good s τ) :
    let size : 5 ≤ L := by omega
    letI := dualOrder (L:=L) size
    let r := localCorrection s + atom f + localCorrection (s + boundaryFace f)
    ∃ g : Chain (Word L 4), (∀ w ∈ g.support, degree w = 1) ∧
      coboundary 4 g = recode faceKey (recode (dualFace size) r) := by
  let size : 5 ≤ L := by omega
  let := dualOrder (L:=L) size
  let r := localCorrection s + atom f + localCorrection (s + boundaryFace f)
  obtain ⟨B,g,hg,hr,er,_⟩ := projection_certificate hL s physical f hf τ cut hs
  refine ⟨dualChain 4 g,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    have deg := (hg hv).2
    have sum := dual_degree v
    omega
  · change coboundary 4 (dualChain 4 g) = recode faceKey (recode (dualFace size) r)
    rw [← dual_boundary,dual_face_chain_recode size r hr,er]

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.DualSafety

-- P1 SOURCE PaperA.LocalDecoder block
/-
module
public import PaperA.FaceUpdate
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Set.Finite.Lemmas

/-! The deterministic short-component branch, in the prescribed physical face
order. Its domain of application is recorded separately from its total extension. -/
@[expose] public section
namespace PaperA.Cubical
noncomputable section
open scoped Classical
open PaperA.Components
variable {L : ℕ} [NeZero L]

instance finiteFaces : Finite (Face (Fin L)) := Finite.of_injective
  (fun p : Face (Fin L) => (p.first,p.second,p.shape)) (by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩; simp)

instance finiteFaceChains : Finite (FC L) := Finite.of_injective
  (fun c : FC L => (fun p : Face (Fin L) => c p)) (fun _ _ h => Finsupp.ext (congrFun h))

def candidates (C : Finset (Edge (Fin L))) : Set (FC L) :=
  {c | fills (edgeChain C) c ∧ ∀ B : ShortBox L, covers B C → c ∈ faceSpace B}

theorem candidates_nonempty {C : Finset (Edge (Fin L))} (hne : C.Nonempty)
    {B : ShortBox L} (cover : covers B C) (legalC : ∀ e ∈ C, legalEdge e)
    (fill : ∃ c, fills (edgeChain C) c) : (candidates C).Nonempty := by
  obtain ⟨I,hi,minimal⟩ := intrinsic_component hne cover
  obtain ⟨c,hc⟩ := fill
  have supported : edgeChain C ∈ Finsupp.supported (ZMod 2) (ZMod 2) (C : Set _) := by
    apply Submodule.sum_mem
    intro e he
    exact fun _ h => Finset.mem_singleton.mp (Finsupp.support_single_subset h) ▸ he
  obtain ⟨⟨hf,hbox⟩,_⟩ := retract_filling I
    (b := edgeChain C) (fun e he => ⟨legalC e (supported he), hi e (supported he)⟩) hc
  refine ⟨_,hf,fun U hu p hp i => ?_⟩
  have h := hbox p hp i
  exact ⟨minimal U hu i _ h.1,minimal U hu i _ h.2⟩

section
variable [LinearOrder (Face (Fin L))]

def preference (c : FC L) : Lex (ℕ × List (Face (Fin L))) :=
  toLex (c.support.card, c.support.sort)

theorem best_exists (C : Finset (Edge (Fin L))) (h : (candidates C).Nonempty) :
    ∃ c ∈ candidates C, ∀ d ∈ candidates C, preference c ≤ preference d :=
  Set.exists_min_image _ _ (Set.toFinite _) h

def localFill (C : Finset (Edge (Fin L))) : FC L :=
  if h : (candidates C).Nonempty then (best_exists C h).choose else 0

theorem localFill_spec {C : Finset (Edge (Fin L))} (h : (candidates C).Nonempty) :
    localFill C ∈ candidates C ∧ ∀ d ∈ candidates C, preference (localFill C) ≤ preference d := by
  simpa only [localFill, dite_eq_left h] using (best_exists C h).choose_spec

theorem localFill_inside (C : Finset (Edge (Fin L))) (B : ShortBox L) (hB : covers B C) :
    localFill C ∈ faceSpace B := by
  by_cases h : (candidates C).Nonempty
  · exact (localFill_spec h).1.2 B hB
  · simp [localFill,h]

def localCorrection (s : EC L) : FC L := correction localFill s

omit [NeZero L] [LinearOrder (Face (Fin L))] in
theorem support_edgeChain (s : EC L) : edgeChain s.support = s := by
  have one (e) (he : e ∈ s.support) : s e = 1 := by
    have hn := Finsupp.mem_support_iff.mp he
    change (s e : Fin 2) = 1
    apply Fin.ext
    have hh : (s e : Fin 2).val < 2 := Fin.isLt (s e)
    have nz : (s e : Fin 2).val ≠ 0 := fun hz => hn (Fin.ext hz)
    change (s e : Fin 2).val = 1
    omega
  calc
    edgeChain s.support = ∑ e ∈ s.support, Finsupp.single e (s e) := by
      apply Finset.sum_congr rfl; intro e he; rw [one e he]; rfl
    _ = s := Finsupp.sum_single s

theorem correction_boundary {s : EC L}
    (fill : ∀ C ∈ allParts meet s.support, (candidates C).Nonempty) :
    boundary₂ (localCorrection s) = s := by
  simp only [localCorrection, correction, map_sum]
  calc
    _ = ∑ C ∈ allParts meet s.support, edgeChain C := by
      apply Finset.sum_congr rfl
      exact fun C hc => (localFill_spec (fill C hc)).1.1.2
    _ = edgeChain s.support := sum_parts meet s.support atom
    _ = s := support_edgeChain s

/-- The degree-two residue and the prescribed physical-face tie rule. -/
theorem local_residue (s : EC L) (f : Face (Fin L)) (base : Vertex L)
    (hf : f.shape = cellShape (fun i => i = f.first ∨ i = f.second) base)
    (τ : ℕ) (cut : 2*(2*τ+1)<L) (hs : good s τ)
    (before : ∀ C ∈ allParts meet s.support, (candidates C).Nonempty)
    (after : ∀ C ∈ allParts meet (s + boundaryFace f).support, (candidates C).Nonempty) :
    let residue := localCorrection s + atom f + localCorrection (s + boundaryFace f)
    residue ∈ faceSpace (updateBox f base τ cut) ∧ boundary₂ residue = 0 :=
  ⟨(update_locality s f base hf τ cut hs).2.2 _ (fun C => localFill_inside C _),
    residue_cycle (correction_boundary before) (correction_boundary after)⟩
end
end
end PaperA.Cubical
-/
-- P1 END PaperA.LocalDecoder

-- P1 SOURCE PaperA.R1BAlgorithm block
/-
module
public import PaperA.ThermalFrameBridge
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.OfFn

/-!
# R4: explicit finite R1-B singleton branch

This file formalizes the finite component ordering, the zero-winding singleton
partition, and the local minimum/physical-face tie rule already established by
`singleton_decoder_agreement`.  It also gives a total `R1BData` completion
whose behavior on the short-component domain is exactly the R1-B singleton
branch.  Outside that domain its fallback is merely a chosen filling; it is
NOT claimed to implement the full nonlocal R1-B algorithm.
-/

@[expose] public section

namespace PaperA.ThermalFrameBridge

open scoped Classical
open PaperA.Cubical
open PaperA.Cubical.Grid
open PaperA.Components
open PaperA.ThermalFrame
open PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

def shapeList (s : Shape (Fin L)) : List (Lex (Fin L × Fin L)) :=
  List.ofFn fun i : Axis => toLex (s i)

private theorem shapeList_injective : Function.Injective (shapeList (L := L)) := by
  intro s t h
  have he : (fun i : Axis => toLex (s i)) = (fun i : Axis => toLex (t i)) := List.ofFn_injective h
  exact funext fun i => congrArg ofLex (congrFun he i)

/-- Order edges by axis, then by the four endpoint pairs in axis order. -/
noncomputable def physicalEdgeOrder : LinearOrder (Edge (Fin L)) :=
  LinearOrder.lift' (fun e => toLex (e.axis, shapeList e.shape)) (by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    have eqn : (i, shapeList s) = (j, shapeList t) := congrArg ofLex h
    obtain ⟨rfl, hs⟩ := Prod.mk.inj eqn
    have st : s = t := shapeList_injective hs
    subst t
    rfl)

/-- Use the two active axes followed by the same four endpoint pairs. -/
noncomputable def physicalFaceOrder : LinearOrder (Face (Fin L)) :=
  LinearOrder.lift' (fun p => toLex (toLex (p.first, p.second), shapeList p.shape)) (by
    rintro ⟨i,j,hij,s⟩ ⟨k,l,hkl,t⟩ h
    have eqn : (toLex (i,j), shapeList s) = (toLex (k,l), shapeList t) := congrArg ofLex h
    obtain ⟨hij', hs⟩ := Prod.mk.inj eqn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg ofLex hij')
    have st : s = t := shapeList_injective hs
    subst t
    rfl)

/-- A component is ordered by its sorted edge list, not by an arbitrary
Finset representation or a hash. -/
noncomputable def componentOrder
    (edgeOrd : LinearOrder (Edge (Fin L))) : LinearOrder (Finset (Edge (Fin L))) := by
  letI : LinearOrder (Edge (Fin L)) := edgeOrd
  exact LinearOrder.lift' (fun C : Finset (Edge (Fin L)) => C.sort)
    (by
      intro C D h
      have h' := congrArg List.toFinset h
      simpa using h')

/-- The ordered list of occupied components, with each component represented
by its increasing physical edge list. -/
noncomputable def orderedComponents
    (edgeOrd : LinearOrder (Edge (Fin L))) (s : EC L) : List (Finset (Edge (Fin L))) := by
  letI : LinearOrder (Finset (Edge (Fin L))) := componentOrder edgeOrd
  exact (allParts meet s.support).sort (componentOrder edgeOrd).le

theorem orderedComponents_toFinset
    (edgeOrd : LinearOrder (Edge (Fin L))) (s : EC L) :
    (orderedComponents edgeOrd s).toFinset = allParts meet s.support := by
  classical
  letI : LinearOrder (Finset (Edge (Fin L))) := componentOrder edgeOrd
  simp [orderedComponents]

/-- A component is zero-winding iff all four cut parities vanish. -/
def componentZeroWinding (C : Finset (Edge (Fin L))) : Prop :=
  ∀ k : Axis, winding k (edgeChain C) = 0

theorem good_components_zeroWinding
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L)
    {s : EC L} (hfill : FillableSector s) (hshort : hasShortComponents s) :
    ∀ C ∈ allParts meet s.support, componentZeroWinding C := by
  exact short_components_zero_winding ord hL hfill hshort

/-- The nonzero-winding components left after the prescribed first pass. -/
noncomputable def r1bRemainingComponents (s : EC L) : Finset (Finset (Edge (Fin L))) :=
  (allParts meet s.support).filter fun C => ¬ componentZeroWinding C

/-- The first R1-B grouping pass: each zero-winding component is a singleton
group.  The remaining nonzero-winding components are handled by the separate
minimum zero-sum-subcollection recursion in the full algorithm. -/
noncomputable def r1bZeroWindingSingletonGroups (s : EC L) :
    Finset (Finset (Finset (Edge (Fin L)))) :=
  ((allParts meet s.support).filter componentZeroWinding).image
    (fun C => ({C} : Finset (Finset (Edge (Fin L)))))

/-- If every occupied component has zero winding, the nonzero-winding queue
is empty. -/
theorem r1bRemainingComponents_empty
    (s : EC L)
    (hzero : ∀ C ∈ allParts meet s.support, componentZeroWinding C) :
    r1bRemainingComponents s = ∅ := by
  classical
  unfold r1bRemainingComponents
  apply Finset.filter_eq_empty_iff.mpr
  intro C hC hnot
  exact hnot (hzero C hC)

/-- On the all-zero-winding domain, the prescribed first pass consists of
exactly one singleton group for each component. -/
theorem r1bZeroWindingSingletonGroups_all
    (s : EC L)
    (hzero : ∀ C ∈ allParts meet s.support, componentZeroWinding C) :
    r1bZeroWindingSingletonGroups s =
      (allParts meet s.support).image
        (fun C => ({C} : Finset (Finset (Edge (Fin L))))) := by
  classical
  unfold r1bZeroWindingSingletonGroups
  have hf : (allParts meet s.support).filter componentZeroWinding =
      allParts meet s.support := by
    apply Finset.filter_eq_self.mpr
    exact hzero
  rw [hf]

/-- The exact R1-B first-pass partition on the short-component domain:
all components are zero-winding, each is a singleton group, and the
nonzero-winding grouping queue is empty. -/
theorem r1b_short_branch_grouping
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L)
    {s : EC L} (hfill : FillableSector s) (hshort : hasShortComponents s) :
    r1bRemainingComponents s = ∅ ∧
      r1bZeroWindingSingletonGroups s =
        (allParts meet s.support).image
          (fun C => ({C} : Finset (Finset (Edge (Fin L))))) := by
  have hz := good_components_zeroWinding ord hL hfill hshort
  exact ⟨r1bRemainingComponents_empty s hz,
    r1bZeroWindingSingletonGroups_all s hz⟩

/-- Every group produced by the zero-winding first pass has exactly one
component. -/
theorem r1b_zeroWindingGroup_card_one
    {s : EC L} {G : Finset (Finset (Edge (Fin L)))}
    (hG : G ∈ r1bZeroWindingSingletonGroups s) : G.card = 1 := by
  classical
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hG
  simp

/-- The local filling preference is the exact pair used by R1-B:
face count first, then the sorted selected physical-face list. -/
noncomputable def r1bLocalPreference
    (ord : LinearOrder (Face (Fin L))) (c : FC L) :
    Lex (ℕ × List (Face (Fin L))) := by
  letI := ord
  exact preference c

/-- The already-proved singleton agreement, exposed in R1-B terminology.
The chosen local filling is the unique intrinsic-box filling minimizing
(face count, sorted physical-face list) lexicographically. -/
theorem r1bLocalFill_exact
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L)
    {s : EC L} (hfill : FillableSector s) (hshort : hasShortComponents s)
    {C : Finset (Edge (Fin L))} (hC : C ∈ allParts meet s.support) :
    ∃ I : ShortBox L, covers I C ∧
      (∀ B : ShortBox L, covers B C → encloses B I) ∧
      ∀ c : FC L,
        c = localFill C ↔
          fillsInside I (edgeChain C) c ∧
          ∀ d : FC L, fillsInside I (edgeChain C) d →
            r1bLocalPreference ord c ≤ r1bLocalPreference ord d := by
  letI := ord
  obtain ⟨hvalid, hclosed⟩ := fillable_sector_geometry hfill
  obtain ⟨B, hB⟩ := hshort C hC
  obtain ⟨_hwinding, I, hI, hleast, hmin⟩ :=
    singleton_decoder_agreement hL hvalid hclosed hC hB
  refine ⟨I, hI, hleast, ?_⟩
  simpa [r1bLocalPreference] using hmin

/-- If every component has a short box, every localFill candidate set is
nonempty and the componentwise local correction is an actual filling. -/
theorem localCorrectionWith_fills
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L)
    {s : EC L} (hfill : FillableSector s) (hshort : hasShortComponents s) :
    fills s (localCorrectionWith ord s) := by
  classical
  letI := ord
  obtain ⟨hvalid, hclosed⟩ := fillable_sector_geometry hfill
  have hcand : ∀ C ∈ allParts meet s.support, (candidates C).Nonempty := by
    intro C hC
    obtain ⟨B, hB⟩ := hshort C hC
    exact component_candidates hL hvalid hclosed C hC hB
  have hlegal : localCorrection s ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {p : Face (Fin L) | legalFace p} := by
    unfold localCorrection correction
    apply Submodule.sum_mem
    intro C hC
    intro p hp
    exact (localFill_spec (hcand C hC)).1.1.1 p hp
  change fills s (localCorrection s)
  exact ⟨(fun p hp => hlegal hp), correction_boundary hcand⟩

/-- A total completion of the singleton branch.  On every state whose
components fit in short boxes it is exactly the prescribed local R1-B branch.
Outside that domain the chosen witness is only a totality fallback and is
not asserted to be the global R1-B minimum/grouping rule. -/
noncomputable def r1bShortBranchExtension
    (ord : LinearOrder (Face (Fin L))) (s : EC L)
    (hfill : FillableSector s) : FC L :=
  if hshort : hasShortComponents s then
    localCorrectionWith ord s
  else
    Classical.choose hfill

theorem r1bShortBranchExtension_fills
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L)
    (s : EC L) (hfill : FillableSector s) :
    fills s (r1bShortBranchExtension ord s hfill) := by
  classical
  unfold r1bShortBranchExtension
  split
  · rename_i hshort
    exact localCorrectionWith_fills ord hL hfill hshort
  · exact Classical.choose_spec hfill

/-- A total pair of sector corrections extending the finite R1-B singleton
branch.  The shifted-dual sector uses the physical face-order pullback
`dualOrderWith`, as required by Eq. (B-dual-map). -/
noncomputable def r1bShortBranchDataExtension
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L) :
    R1BData (L := L) where
  primalCorrection s := r1bShortBranchExtension ord s.val.1 s.property.1
  dualCorrection s := r1bShortBranchExtension (dualOrderWith ord hL) s.val.2 s.property.2
  primal_fills s := r1bShortBranchExtension_fills ord hL s.val.1 s.property.1
  dual_fills s := r1bShortBranchExtension_fills (dualOrderWith ord hL) hL s.val.2 s.property.2

/-- The R1-B singleton law is now instantiated without an axiom or an
assumed singleton-law field.  Its proof is the definition of the explicit
short branch, while the local minimum and tie-break semantics are supplied
by `r1bLocalFill_exact`. -/
theorem r1bShortBranchDataExtension_singletonLaw
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L) :
    R1BSingletonLaw hL ord (r1bShortBranchDataExtension ord hL) := by
  constructor
  · intro s hshort _hzero
    simp [r1bShortBranchDataExtension, r1bShortBranchExtension, hshort]
  · intro s hshort _hzero
    simp [r1bShortBranchDataExtension, r1bShortBranchExtension, hshort]

/-- The canonical lexicographic physical-face order yields a concrete
short-branch data object and a proved singleton-law instance. -/
noncomputable def canonicalR1BShortBranchDataExtension (hL : 5 ≤ L) :
    R1BData (L := L) :=
  r1bShortBranchDataExtension (physicalFaceOrder (L := L)) hL

theorem canonicalR1BShortBranchDataExtension_singletonLaw (hL : 5 ≤ L) :
    R1BSingletonLaw hL (physicalFaceOrder (L := L))
      (canonicalR1BShortBranchDataExtension hL) := by
  exact r1bShortBranchDataExtension_singletonLaw (physicalFaceOrder (L := L)) hL

/-- With the canonical physical face order, the singleton-branch extension
agrees with the prescribed R1-B rule on every good pre-update syndrome and
its one-face successor; the fallback branch is never used.  The resulting
chain has the required physical three-boundary residue. -/
theorem canonicalR1B_primal_residue
    (hL : 5 ≤ L) (hL32 : 32 ≤ L)
    (s : Syndrome (L := L)) (f : Face (Fin L)) (hf : legalFace f)
    (τ : ℕ) (hcut : 2 * (2 * τ + 1) < L)
    (hs : good s.val.1 τ) :
    ∃ g : Chain (Word L 4),
      physicalBoundary₃ g =
        (canonicalR1BShortBranchDataExtension hL).primalCorrection s + atom f +
          (canonicalR1BShortBranchDataExtension hL).primalCorrection
            (updateSyndrome hL ⟨.z, f, hf⟩ s) := by
  exact r1b_primal_residue (physicalFaceOrder (L := L)) hL hL32
    (canonicalR1BShortBranchDataExtension hL)
    (canonicalR1BShortBranchDataExtension_singletonLaw hL)
    s f hf τ hcut hs

/-- The shifted-dual analogue, with the dual physical-face map and pulled-back
physical tie order retained exactly. -/
theorem canonicalR1B_dual_residue
    (hL : 5 ≤ L) (hL32 : 32 ≤ L)
    (s : Syndrome (L := L)) (f : Face (Fin L)) (hf : legalFace f)
    (τ : ℕ) (hcut : 2 * (2 * τ + 1) < L)
    (hs : good s.val.2 τ) :
    ∃ g : Chain (Word L 4),
      coboundary 4 g =
        recode faceKey (recode (dualFace hL)
          ((canonicalR1BShortBranchDataExtension hL).dualCorrection s +
            atom ((dualToPhysicalFace hL).symm ⟨f, hf⟩).val +
            (canonicalR1BShortBranchDataExtension hL).dualCorrection
              (updateSyndrome hL ⟨.x, f, hf⟩ s))) := by
  exact r1b_dual_residue (physicalFaceOrder (L := L)) hL hL32
    (canonicalR1BShortBranchDataExtension hL)
    (canonicalR1BShortBranchDataExtension_singletonLaw hL)
    s f hf τ hcut hs

end PaperA.ThermalFrameBridge

#print axioms PaperA.ThermalFrameBridge.r1bRemainingComponents_empty
#print axioms PaperA.ThermalFrameBridge.r1bZeroWindingSingletonGroups_all
#print axioms PaperA.ThermalFrameBridge.r1bLocalFill_exact
#print axioms PaperA.ThermalFrameBridge.localCorrectionWith_fills
#print axioms PaperA.ThermalFrameBridge.r1bShortBranchDataExtension_singletonLaw
#print axioms PaperA.ThermalFrameBridge.canonicalR1B_primal_residue
#print axioms PaperA.ThermalFrameBridge.canonicalR1B_dual_residue
-/
-- P1 END PaperA.R1BAlgorithm

-- P1 SOURCE PaperA.ThermalDynamics block
/-
module
public import PaperA.ThermalFrame
public import PaperA.DualSafety
public import PaperA.FaceUpdate
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Actual single-face updates and KMS pairing for the thermal frame

This module adds the physical X_f/Z_f label set and the induced involution on
valid periodic syndromes.  The Bohr-frequency projector is defined by a
single finite fiber, so equal frequencies are aggregated before a dissipator
is formed.

The module deliberately does not identify an abstract matrix family with the
native tensor-product Pauli matrices.  That remaining representation bridge,
and the trace-norm/semigroup estimates, are recorded in the R2 handoff.
-/

@[expose] public section

namespace PaperA.ThermalDynamics

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical
open PaperA.Cubical.Grid
open PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

noncomputable instance faceFintype : Fintype (Face (Fin L)) := Fintype.ofFinite _

/-- The two physical single-face Pauli types. -/
inductive PauliKind where
  | x
  | z
  deriving DecidableEq

instance : Fintype PauliKind where
  elems := {.x, .z}
  complete a := by cases a <;> simp

/-- A physical coupling label: one Pauli type on one legal physical face. -/
structure SingleFaceLabel (L : ℕ) [NeZero L] where
  kind : PauliKind
  face : Face (Fin L)
  legal : legalFace face

noncomputable instance singleFaceLabelFintype : Fintype (SingleFaceLabel L) := by
  let encode (a : SingleFaceLabel L) := (a.kind, a.face)
  have hinj : Function.Injective encode := by
    rintro ⟨k,f,h⟩ ⟨k',f',h'⟩ eqn
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eqn
    rfl
  letI := Finite.of_injective encode hinj
  exact Fintype.ofFinite _

/-- Appendix A gives the dual-to-physical permutation of legal faces. -/
def dualToPhysicalFace (hL : 5 ≤ L) :
    Equiv.Perm {f : Face (Fin L) // legalFace f} := by
  let d (f : {f : Face (Fin L) // legalFace f}) :=
    (⟨dualFace hL f.val, (dualFace_spec hL f.property).1⟩ : {f : Face (Fin L) // legalFace f})
  have inj : Function.Injective d :=
    fun _ _ he => Subtype.ext (dualFace_injective hL (congrArg Subtype.val he))
  exact Equiv.ofBijective d ⟨inj, Finite.surjective_of_injective inj⟩

/-- The dual face toggled by a physical X label maps back to that same physical face. -/
theorem dualFace_inverse_label (hL : 5 ≤ L) (a : SingleFaceLabel L) :
    dualFace hL ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩).val = a.face :=
  congrArg Subtype.val ((dualToPhysicalFace hL).apply_symm_apply ⟨a.face, a.legal⟩)

/-- The actual syndrome increment of one physical face.

`Z_f` flips the four primal edge checks.  `X_f` flips the four dual edge
checks, with the shifted-dual face supplied by the inverse of `dualFace` (equation
`eq:core-dual-map`), not by an unshifted identification.
-/
def singleFaceSyndromeDelta (hL : 5 ≤ L) (a : SingleFaceLabel L) :
    EC L × EC L :=
  match a.kind with
  | .x => (0, boundaryFace ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩).val)
  | .z => (boundaryFace a.face, 0)

/-- Adding one legal face boundary preserves the physical filling property. -/
theorem fills_add_face {s : EC L} {c : FC L} (hc : fills s c)
    (f : Face (Fin L)) (hf : legalFace f) :
    fills (s + boundaryFace f) (c + atom f) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
    · exact hc.1 p h
    · have hpf : p = f := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
      subst p
      exact hf
  · rw [map_add, hc.2]
    simp [boundary₂, atom]

/-- The actual single-face update, as a map on the full legal syndrome set. -/
def updateSyndrome (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) : Syndrome (L := L) := by
  refine ⟨s.val + singleFaceSyndromeDelta hL a, ?_⟩
  cases hk : a.kind with
  | x =>
      constructor
      · simpa [singleFaceSyndromeDelta, hk] using s.property.1
      · rcases s.property.2 with ⟨c, hc⟩
        let f := (dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩
        refine ⟨c + atom f.val, ?_⟩
        simpa [singleFaceSyndromeDelta, hk, f] using (fills_add_face hc f.val f.property)
  | z =>
      constructor
      · rcases s.property.1 with ⟨c, hc⟩
        refine ⟨c + atom a.face, ?_⟩
        simpa [singleFaceSyndromeDelta, hk] using fills_add_face hc a.face a.legal
      · simpa [singleFaceSyndromeDelta, hk] using s.property.2

/-- Each physical Pauli toggles its own syndrome increment twice to zero. -/
theorem singleFaceSyndromeDelta_add_self (hL : 5 ≤ L)
    (a : SingleFaceLabel L) :
    singleFaceSyndromeDelta hL a + singleFaceSyndromeDelta hL a = 0 := by
  cases a.kind <;> simp [singleFaceSyndromeDelta, ZModModule.add_self]

/-- The physical single-face update is an involution on all valid syndromes. -/
theorem updateSyndrome_involutive (hL : 5 ≤ L)
    (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    updateSyndrome hL a (updateSyndrome hL a s) = s := by
  apply Subtype.ext
  change (s.val + singleFaceSyndromeDelta hL a) +
      singleFaceSyndromeDelta hL a = s.val
  rw [add_assoc, singleFaceSyndromeDelta_add_self]
  simp

/-- Energy drop of the actual coupling on a syndrome block. -/
def bohrDrop (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (s : Syndrome (L := L)) : ℝ :=
  syndromeEnergy wX wZ s -
    syndromeEnergy wX wZ (updateSyndrome hL a s)

/-- Reversing the single-face update reverses its Bohr frequency. -/
theorem bohrDrop_update (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    bohrDrop hL wX wZ a (updateSyndrome hL a s) =
      -bohrDrop hL wX wZ a s := by
  unfold bohrDrop
  rw [updateSyndrome_involutive]
  ring

/-- The finite set of distinct Bohr frequencies of one complete coupling.

This is the frequency aggregation used in the paper: different syndrome
patterns with the same value occur in one fiber. -/
def bohrFrequencies (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) : Finset ℝ :=
  Finset.univ.image (bohrDrop hL wX wZ a)

/-- The aggregated syndrome projector `Q_{a,ω}`.  It is one sum over the
entire equal-frequency fiber, not a list of separate pattern jumps. -/
def aggregatedFrequencyProjector
    (F : NativeFrameGeometry L) (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (a : SingleFaceLabel L) (ω : ℝ) :
    Matrix (Fin (2 ^ (6 * L ^ 4))) (Fin (2 ^ (6 * L ^ 4))) ℂ :=
  ∑ s ∈ (Finset.univ.filter fun s : Syndrome (L := L) =>
      bohrDrop hL wX wZ a s = ω),
    stabilizerProjector F.check F.bit s

/-- The Davies jump operator after equal-frequency patterns have been
aggregated: `A_{a,ω}=S_a Q_{a,ω}`. -/
def aggregatedJump {H : Type*} [Fintype H] (S Q : Matrix H H ℂ) : Matrix H H ℂ :=
  S * Q

/-- For a unitary physical Pauli and a Hermitian frequency projector,
`A†A=Q`; this is the anticommutator input in the complete-coupling drift. -/
theorem aggregatedJump_adjoint_mul
    {H : Type*} [Fintype H] [DecidableEq H]
    (S Q : Matrix H H ℂ)
    (hS : Matrix.conjTranspose S * S = 1)
    (hQstar : Matrix.conjTranspose Q = Q)
    (hQidem : Q * Q = Q) :
    Matrix.conjTranspose (aggregatedJump S Q) * aggregatedJump S Q = Q := by
  calc
    Matrix.conjTranspose (aggregatedJump S Q) * aggregatedJump S Q =
        (Matrix.conjTranspose Q * Matrix.conjTranspose S) * S * Q := by
          simp [aggregatedJump, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Q := by
          rw [Matrix.mul_assoc _ (Matrix.conjTranspose S) S, hQstar, hS]
          simp [hQidem]

/-- The Gibbs probability of a valid syndrome for a specified profile. -/
def syndromeGibbsWeight (wX wZ : Edge (Fin L) → ℝ)
    (s : Syndrome (L := L)) : ℝ :=
  gibbsWeight (syndromeEnergy wX wZ) s

/-- The finite syndrome partition function is strictly positive. -/
theorem syndromePartitionFunction_pos (wX wZ : Edge (Fin L) → ℝ) :
    0 < partitionFunction (syndromeEnergy wX wZ) := by
  unfold partitionFunction
  exact Finset.sum_pos' (fun _ _ => (Real.exp_pos _).le)
    ⟨zeroSyndrome, Finset.mem_univ _, Real.exp_pos _⟩

/-- The actual Gibbs law on the legal periodic syndrome space. -/
noncomputable def syndromeGibbsLaw (wX wZ : Edge (Fin L) → ℝ) :
    GibbsWeights (Syndrome (L := L)) :=
  GibbsWeights.ofEnergy (syndromeEnergy wX wZ)
    (syndromePartitionFunction_pos wX wZ)

theorem syndromeGibbsLaw_weight (wX wZ : Edge (Fin L) → ℝ)
    (s : Syndrome (L := L)) :
    (syndromeGibbsLaw wX wZ).weight s = syndromeGibbsWeight wX wZ s := rfl

/-- Rate data for the complete physical single-face KMS bath. -/
structure SingleFaceKMSRates where
  gamma0 : ℝ
  gamma0_pos : 0 < gamma0
  rate : SingleFaceLabel L → ℝ → ℝ
  rate_nonneg : ∀ a ω, 0 ≤ rate a ω
  rate_cap : ∀ a ω, rate a ω ≤ gamma0
  kms : ∀ a ω, rate a (-ω) = Real.exp (-ω) * rate a ω

/-- Gibbs detailed balance for the actual single-face update.

The rate condition is exactly the paper's KMS convention
`r(-ω)=exp(-ω)r(ω)`, with `ω=E(s)-E(T_a s)`. -/
theorem syndromeGibbs_KMS_balance
    (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (s : Syndrome (L := L))
    (r : ℝ → ℝ)
    (hKMS : ∀ ω, r (-ω) = Real.exp (-ω) * r ω) :
    syndromeGibbsWeight wX wZ s * r (bohrDrop hL wX wZ a s) =
      syndromeGibbsWeight wX wZ (updateSyndrome hL a s) *
        r (bohrDrop hL wX wZ a (updateSyndrome hL a s)) := by
  let E : Syndrome (L := L) → ℝ := syndromeEnergy wX wZ
  let ω : ℝ := bohrDrop hL wX wZ a s
  have hω : bohrDrop hL wX wZ a (updateSyndrome hL a s) = -ω := by
    exact bohrDrop_update hL wX wZ a s
  have hE : E (updateSyndrome hL a s) = E s - ω := by
    dsimp [E, ω, bohrDrop]
    ring
  have hexp : Real.exp (-E (updateSyndrome hL a s)) =
      Real.exp (-E s) * Real.exp ω := by
    rw [hE]
    have harg : -(E s - ω) = -E s + ω := by ring
    rw [harg, Real.exp_add]
  have hcancel : Real.exp ω * Real.exp (-ω) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold syndromeGibbsWeight gibbsWeight
  change (Real.exp (-E s) / partitionFunction E) *
      r (bohrDrop hL wX wZ a s) =
    (Real.exp (-E (updateSyndrome hL a s)) / partitionFunction E) *
      r (bohrDrop hL wX wZ a (updateSyndrome hL a s))
  rw [hω, hKMS ω]
  calc
    (Real.exp (-E s) / partitionFunction E) * r ω =
        (Real.exp (-E s) / partitionFunction E) *
          (Real.exp ω * Real.exp (-ω)) * r ω := by rw [hcancel]; ring
    _ = (Real.exp (-E (updateSyndrome hL a s)) /
          partitionFunction E) * (Real.exp (-ω) * r ω) := by rw [hexp]; ring

theorem syndromeGibbs_KMS_balance_of_profile
    (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (R : SingleFaceKMSRates (L := L))
    (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    syndromeGibbsWeight wX wZ s * R.rate a (bohrDrop hL wX wZ a s) =
      syndromeGibbsWeight wX wZ (updateSyndrome hL a s) *
        R.rate a (bohrDrop hL wX wZ a (updateSyndrome hL a s)) := by
  exact syndromeGibbs_KMS_balance hL wX wZ a s (R.rate a) (R.kms a)

/-- A finite involution with an invariant coefficient cancels pure transport.
This is the algebraic core of equation `eq:B-KMS-cancellation`. -/
theorem involutive_weighted_transport_cancel
    {S M : Type*} [Fintype S] [AddCommGroup M] [Module ℝ M]
    (T : S → S) (hT : ∀ s, T (T s) = s)
    (c : S → ℝ) (hc : ∀ s, c s = c (T s)) (τ : S → M) :
    ∑ s, c s • (τ (T s) - τ s) = 0 := by
  classical
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib]
  let e : S ≃ S := Function.Involutive.toPerm T hT
  have hsum :
      (∑ s, c s • τ (T s)) = ∑ s, c (T s) • τ s := by
    have h := Equiv.sum_comp e (fun u => c (T u) • τ u)
    change (∑ x, c (T (T x)) • τ (T x)) = _ at h
    simpa only [hT] using h
  rw [hsum]
  have hcoeff :
      (∑ s, c (T s) • τ s) = ∑ s, c s • τ s := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [← hc s]
  rw [hcoeff]
  simp

/-- The KMS cancellation for any operator-valued syndrome family. -/
theorem syndrome_KMS_transport_cancel
    (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (a : SingleFaceLabel L) (r : ℝ → ℝ)
    (hKMS : ∀ ω, r (-ω) = Real.exp (-ω) * r ω)
    {M : Type*} [AddCommGroup M] [Module ℝ M]
    (τ : Syndrome (L := L) → M) :
    ∑ s, (syndromeGibbsWeight wX wZ s *
        r (bohrDrop hL wX wZ a s)) •
        (τ (updateSyndrome hL a s) - τ s) = 0 := by
  apply involutive_weighted_transport_cancel
    (T := updateSyndrome hL a)
    (hT := updateSyndrome_involutive hL a)
    (c := fun s => syndromeGibbsWeight wX wZ s *
      r (bohrDrop hL wX wZ a s))
    (τ := τ)
  intro s
  exact syndromeGibbs_KMS_balance hL wX wZ a s r hKMS

end
end PaperA.ThermalDynamics

#print axioms PaperA.ThermalDynamics.updateSyndrome_involutive
#print axioms PaperA.ThermalDynamics.syndromeGibbs_KMS_balance
#print axioms PaperA.ThermalDynamics.syndrome_KMS_transport_cancel
-/
-- P1 END PaperA.ThermalDynamics

-- P1 SOURCE PaperA.ThermalFrame block
/-
module

public import PaperA.DecoderAgreement
public import PaperA.DualSafety
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Thermal-frame channel interface for Paper A

This module separates (i) the finite syndrome geometry already present in
PaperA.Cubical from (ii) the finite-dimensional operator identities needed
for the thermal-frame channel.

The field `frame_range_identification` is deliberately exposed: its native
instantiation is the physical statement that the R1-B Pauli correction sends
the code space onto the full stabilizer syndrome eigenspace.  It is not
silently assumed to have been proved by the geometric files.
-/

@[expose] public section

namespace PaperA.ThermalFrame

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical
open PaperA.Cubical.Grid

variable {L : ℕ} [NeZero L]

/-- A sector syndrome is a physical edge 1-chain which admits a legal
physical-face filling.  The two factors below are the primal and shifted-dual
sectors, respectively. -/
def FillableSector (s : EC L) : Prop :=
  ∃ c : FC L, fills s c

/-- The actual joint legal syndrome space of the periodic face code.
The proof of fillability is propositional data and does not add labels. -/
abbrev Syndrome :=
  { s : EC L × EC L // FillableSector s.1 ∧ FillableSector s.2 }

/-- The listed X-checks and Z-checks, represented in their own cubical
coordinates. -/
abbrev Check := Sum (Edge (Fin L)) (Edge (Fin L))

/-- The violated-check bit read from the corresponding edge-chain
coefficient. -/
def syndromeBit (s : Syndrome (L := L)) : Check (L := L) → Bool
  | .inl e => decide (s.val.1 e = 1)
  | .inr e => decide (s.val.2 e = 1)

/-- The finite edge-cell type has the expected coordinate enumeration. -/
noncomputable instance edgeFintype : Fintype (Edge (Fin L)) := by
  classical
  let e : (Axis × Shape (Fin L)) ≃ Edge (Fin L) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => (x.axis, x.shape)
      left_inv := by intro x; cases x; rfl
      right_inv := by intro x; cases x; rfl }
  exact Fintype.ofEquiv (Axis × Shape (Fin L)) e

noncomputable instance syndromeFintype : Fintype (Syndrome (L := L)) := by
  classical
  exact Fintype.ofFinite _

/-- The zero syndrome is legal in both sectors. -/
def zeroSyndrome : Syndrome (L := L) := by
  refine ⟨(0, 0), ?_⟩
  constructor <;> exact ⟨0, by simp [fills]⟩

/-- The two chain corrections selected by the prescribed R1-B rule.
The fields record the filling equations.  The group-selection, minimum-face,
and lexicographic tie-breaking construction is a separate implementation
obligation; the current geometric modules establish its short-component
branch on the good set. -/
structure R1BData where
  primalCorrection : Syndrome (L := L) → FC L
  dualCorrection : Syndrome (L := L) → FC L
  primal_fills : ∀ s, fills s.val.1 (primalCorrection s)
  dual_fills : ∀ s, fills s.val.2 (dualCorrection s)

/-- Convert the shifted-dual correction to physical primal-face coordinates.
This is exactly the map `eq:B-dual-map` formalized in `PaperA.DualSafety`. -/
def physicalDualCorrection (hL : 5 ≤ L) (c : FC L) : FC L :=
  recode (dualFace hL) c

/-- The pair of physical face chains whose Pauli product is the R1-B
correction D_s. -/
def r1bPhysicalFaces (R : R1BData (L := L)) (hL : 5 ≤ L)
    (s : Syndrome (L := L)) : FC L × FC L :=
  (R.primalCorrection s, physicalDualCorrection hL (R.dualCorrection s))

/-- D_s is the Pauli representation of the primal correction and the
basepoint-shifted dual correction. -/
def r1bPauliCorrection {H : Type*} (R : R1BData (L := L))
    (hL : 5 ≤ L) (pauli : FC L × FC L → Matrix H H ℂ)
    (s : Syndrome (L := L)) : Matrix H H ℂ :=
  pauli (r1bPhysicalFaces R hL s)

/-- A check with syndrome bit b has stabilizer eigenvalue (-1)^b.
The product is taken over all listed checks, including redundant checks. -/
def stabilizerFactor {H : Type*} [DecidableEq H] (G : Matrix H H ℂ) (b : Bool) :
    Matrix H H ℂ :=
  (1 / 2 : ℂ) •
    ((1 : Matrix H H ℂ) + (if b then (-1 : ℂ) else 1) • G)

/-- Multiply the check factors in one fixed enumeration. For the physical
commuting checks their product is independent of this enumeration. -/
def stabilizerProjector {S C H : Type*} [Fintype C] [Fintype H] [DecidableEq H]
    (G : C → Matrix H H ℂ) (bit : S → C → Bool) (s : S) :
    Matrix H H ℂ :=
  ((Finset.univ : Finset C).toList.map (fun c => stabilizerFactor (G c) (bit s c))).prod

/-- Gibbs weights on the finite valid syndrome set.  `amplitude` is the
positive square-root Kraus coefficient; `amplitude_sq` records its exact
normalization. -/
structure GibbsWeights (S : Type*) [Fintype S] where
  weight : S → ℝ
  amplitude : S → ℂ
  weight_nonneg : ∀ s, 0 ≤ weight s
  normalized : ∑ s, weight s = 1
  amplitude_sq : ∀ s,
    star (amplitude s) * amplitude s = Complex.ofReal (weight s)

/-- The finite-volume partition function for a specified syndrome energy. -/
def partitionFunction {S : Type*} [Fintype S] (energy : S → ℝ) : ℝ :=
  ∑ s, Real.exp (-energy s)

/-- The normalized finite-volume Gibbs weight. -/
def gibbsWeight {S : Type*} [Fintype S] (energy : S → ℝ) (s : S) : ℝ :=
  Real.exp (-energy s) / partitionFunction energy

theorem gibbsWeight_sum {S : Type*} [Fintype S] (energy : S → ℝ)
    (hZ : 0 < partitionFunction energy) :
    ∑ s, gibbsWeight energy s = 1 := by
  classical
  simp only [gibbsWeight, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hZ.ne'

theorem gibbsWeight_nonneg {S : Type*} [Fintype S] (energy : S → ℝ)
    (hZ : 0 < partitionFunction energy) (s : S) :
    0 ≤ gibbsWeight energy s := by
  unfold gibbsWeight
  exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ)

/-- The positive real square root gives a Kraus amplitude for the Gibbs law. -/
def gibbsAmplitude {S : Type*} [Fintype S] (energy : S → ℝ) (s : S) : ℂ :=
  Complex.ofReal (Real.sqrt (gibbsWeight energy s))

theorem gibbsAmplitude_sq {S : Type*} [Fintype S] (energy : S → ℝ)
    (hZ : 0 < partitionFunction energy) (s : S) :
    star (gibbsAmplitude energy s) * gibbsAmplitude energy s =
      Complex.ofReal (gibbsWeight energy s) := by
  simp [gibbsAmplitude, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (gibbsWeight_nonneg energy hZ s)]

/-- The normalized Gibbs weights and their canonical Kraus amplitudes. -/
def GibbsWeights.ofEnergy {S : Type*} [Fintype S] (energy : S → ℝ)
    (hZ : 0 < partitionFunction energy) : GibbsWeights S where
  weight := gibbsWeight energy
  amplitude := gibbsAmplitude energy
  weight_nonneg := gibbsWeight_nonneg energy hZ
  normalized := gibbsWeight_sum energy hZ
  amplitude_sq := gibbsAmplitude_sq energy hZ

/-- Energy of a joint syndrome for edge-dependent penalties.  This is the
chain-support form of w·s; the native profile indexing is connected by the
edge-coordinate enumeration in the model-instantiation task. -/
def syndromeEnergy (wX wZ : Edge (Fin L) → ℝ) (s : Syndrome (L := L)) : ℝ :=
  (∑ e ∈ s.val.1.support, wX e) + (∑ e ∈ s.val.2.support, wZ e)

/-- The physical frame data. `V` is the fixed 64-dimensional logical
isometry, `D s` is the physical Pauli generated by the R1-B correction, and
`P_s` is not an arbitrary block: it is the explicit product of the listed
stabilizer spectral projections.

The `frame_range_identification` field is the one physical identification
which remains to be derived from the native stabilizer/Pauli representation.
-/
structure FrameGeometry
    (S C Logical Physical : Type*)
    [Fintype S] [Fintype C] [Fintype Logical] [DecidableEq Logical]
    [Fintype Physical] [DecidableEq Physical] where
  check : C → Matrix Physical Physical ℂ
  bit : S → C → Bool
  V : Matrix Physical Logical ℂ
  VAdj : Matrix Logical Physical ℂ
  correction : S → Matrix Physical Physical ℂ
  correctionAdj : S → Matrix Physical Physical ℂ
  VAdj_spec : VAdj = Matrix.conjTranspose V
  correctionAdj_spec : ∀ s, correctionAdj s = Matrix.conjTranspose (correction s)
  V_isometry : VAdj * V = 1
  correction_unitary : ∀ s, correctionAdj s * correction s = 1
  frame_range_identification : ∀ s,
    correction s * V * VAdj * correctionAdj s =
      stabilizerProjector check bit s
  projector_orthogonal : ∀ s t, s ≠ t →
    stabilizerProjector check bit s * stabilizerProjector check bit t = 0
  projectors_complete :
    ∑ s, stabilizerProjector check bit s = 1

/-- The native specialization: six logical qubits and 6 L^4 physical
qubits.  Its `bit` field must be instantiated by `syndromeBit`; its
`correction` field must be `r1bPauliCorrection`. -/
abbrev NativeFrameGeometry (L : ℕ) [NeZero L] :=
  FrameGeometry (Syndrome (L := L)) (Check (L := L))
    (Fin 64) (Fin (2 ^ (6 * L ^ 4)))

variable {S C Logical Physical : Type*}
variable [Fintype S] [Fintype C] [Fintype Logical] [DecidableEq Logical]
variable [Fintype Physical] [DecidableEq Physical]

/-- W_s = D_s V: the logical isometry into the syndrome-s eigenspace. -/
def frameOperator (F : FrameGeometry S C Logical Physical) (s : S) :
    Matrix Physical Logical ℂ :=
  F.correction s * F.V

/-- W_s† = V† D_s†. -/
def frameOperatorAdj (F : FrameGeometry S C Logical Physical) (s : S) :
    Matrix Logical Physical ℂ :=
  F.VAdj * F.correctionAdj s

theorem frameOperatorAdj_is_adjoint
    (F : FrameGeometry S C Logical Physical) (s : S) :
    frameOperatorAdj F s = Matrix.conjTranspose (frameOperator F s) := by
  simp [frameOperatorAdj, frameOperator, F.VAdj_spec, F.correctionAdj_spec,
    Matrix.conjTranspose_mul]

/-- W_s† W_s = I_64.  This follows from V†V=I and D_s†D_s=I. -/
theorem frameOperator_isometry
    (F : FrameGeometry S C Logical Physical) (s : S) :
    frameOperatorAdj F s * frameOperator F s = 1 := by
  unfold frameOperatorAdj frameOperator
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.correctionAdj s), F.correction_unitary,
    Matrix.one_mul, F.V_isometry]

/-- W_s W_s† = P_s.  This is the physical range-identification input. -/
theorem frameOperator_range
    (F : FrameGeometry S C Logical Physical) (s : S) :
    frameOperator F s * frameOperatorAdj F s =
      stabilizerProjector F.check F.bit s := by
  simpa [frameOperator, frameOperatorAdj, Matrix.mul_assoc] using
    F.frame_range_identification s

/-- Orthogonal syndrome blocks imply W_s†W_t=0 for s≠t, while the diagonal
block is the logical identity. -/
theorem frameOperatorAdj_mul_frameOperator
    (F : FrameGeometry S C Logical Physical) (s t : S) :
    frameOperatorAdj F s * frameOperator F t =
      if s = t then 1 else 0 := by
  classical
  by_cases hst : s = t
  · subst t
    simp [frameOperator_isometry]
  · have hs :
        frameOperatorAdj F s * stabilizerProjector F.check F.bit s =
          frameOperatorAdj F s := by
      calc
        _ = frameOperatorAdj F s *
            (frameOperator F s * frameOperatorAdj F s) := by
              rw [← frameOperator_range]
        _ = (frameOperatorAdj F s * frameOperator F s) *
            frameOperatorAdj F s := by rw [Matrix.mul_assoc]
        _ = _ := by rw [frameOperator_isometry]; simp
    have ht :
        stabilizerProjector F.check F.bit t * frameOperator F t =
          frameOperator F t := by
      calc
        _ = (frameOperator F t * frameOperatorAdj F t) *
            frameOperator F t := by
              rw [← frameOperator_range]
        _ = frameOperator F t *
            (frameOperatorAdj F t * frameOperator F t) := by
              rw [Matrix.mul_assoc]
        _ = _ := by rw [frameOperator_isometry]; simp
    rw [ite_eq_right hst]
    calc
      _ = (frameOperatorAdj F s * stabilizerProjector F.check F.bit s) *
          (stabilizerProjector F.check F.bit t * frameOperator F t) := by rw [hs, ht]
      _ = frameOperatorAdj F s *
            (stabilizerProjector F.check F.bit s *
              stabilizerProjector F.check F.bit t) *
            frameOperator F t := by
              simp [Matrix.mul_assoc]
      _ = 0 := by
        rw [F.projector_orthogonal s t hst]
        simp

/-- An operator-sum representation of a completely positive map. -/
def krausMap {K Input Output : Type*} [Fintype K]
    [Fintype Input] [Fintype Output]
    (k : K → Matrix Output Input ℂ)
    (kAdj : K → Matrix Input Output ℂ)
    (ρ : Matrix Input Input ℂ) : Matrix Output Output ℂ :=
  ∑ a, k a * ρ * kAdj a

/-- Kraus completeness: the operator-sum map is trace preserving. -/
def KrausComplete {K Input Output : Type*} [Fintype K]
    [Fintype Input] [Fintype Output] [DecidableEq Input]
    (k : K → Matrix Output Input ℂ)
    (kAdj : K → Matrix Input Output ℂ) : Prop :=
  ∑ a, kAdj a * k a = 1

/-- The thermal encoder Kraus operators K_s=sqrt(pi_s) W_s. -/
def encoderKraus (F : FrameGeometry S C Logical Physical)
    (q : GibbsWeights S) (s : S) : Matrix Physical Logical ℂ :=
  q.amplitude s • frameOperator F s

/-- Their adjoints K_s†=sqrt(pi_s) W_s†. -/
def encoderKrausAdj (F : FrameGeometry S C Logical Physical)
    (q : GibbsWeights S) (s : S) : Matrix Logical Physical ℂ :=
  star (q.amplitude s) • frameOperatorAdj F s

/-- The recovery Kraus operators are R_s=W_s†=V†D_s†P_s. -/
def decoderKraus (F : FrameGeometry S C Logical Physical)
    (s : S) : Matrix Logical Physical ℂ :=
  frameOperatorAdj F s

def decoderKrausAdj (F : FrameGeometry S C Logical Physical)
    (s : S) : Matrix Physical Logical ℂ :=
  frameOperator F s

theorem encoder_kraus_complete
    (F : FrameGeometry S C Logical Physical) (q : GibbsWeights S) :
    KrausComplete (encoderKraus F q) (encoderKrausAdj F q) := by
  classical
  unfold KrausComplete
  calc
    (∑ s, encoderKrausAdj F q s * encoderKraus F q s)
        = ∑ s, (star (q.amplitude s) * q.amplitude s) •
            (frameOperatorAdj F s * frameOperator F s) := by
              apply Finset.sum_congr rfl
              intro s hs
              simp only [encoderKrausAdj, encoderKraus, Matrix.smul_mul,
                Matrix.mul_smul, smul_smul, mul_comm (q.amplitude s)]
    _ = ∑ s, (Complex.ofReal (q.weight s)) •
          (1 : Matrix Logical Logical ℂ) := by
            simp only [q.amplitude_sq, frameOperator_isometry]
    _ = 1 := by
      calc
        _ = Complex.ofReal (∑ s, q.weight s) •
              (1 : Matrix Logical Logical ℂ) := by
                rw [← Finset.sum_smul, Complex.ofReal_sum]
        _ = 1 := by simp [q.normalized]

theorem decoder_kraus_complete
    (F : FrameGeometry S C Logical Physical) :
    KrausComplete (decoderKraus F) (decoderKrausAdj F) := by
  classical
  unfold KrausComplete decoderKraus decoderKrausAdj
  calc
    (∑ s, frameOperator F s * frameOperatorAdj F s)
        = ∑ s, stabilizerProjector F.check F.bit s := by
            apply Finset.sum_congr rfl
            intro s hs
            exact frameOperator_range F s
    _ = 1 := F.projectors_complete

/-- The weighted mixture form of the thermal encoder. -/
def thermalEncode (F : FrameGeometry S C Logical Physical)
    (q : GibbsWeights S) (ρ : Matrix Logical Logical ℂ) :
    Matrix Physical Physical ℂ :=
  ∑ s, Complex.ofReal (q.weight s) •
    (frameOperator F s * ρ * frameOperatorAdj F s)

/-- The R1-B recovery channel. -/
def thermalDecode (F : FrameGeometry S C Logical Physical)
    (X : Matrix Physical Physical ℂ) : Matrix Logical Logical ℂ :=
  ∑ s, frameOperatorAdj F s * X * frameOperator F s

theorem thermalEncode_has_kraus_form
    (F : FrameGeometry S C Logical Physical) (q : GibbsWeights S)
    (ρ : Matrix Logical Logical ℂ) :
    thermalEncode F q ρ =
      krausMap (encoderKraus F q) (encoderKrausAdj F q) ρ := by
  classical
  unfold thermalEncode krausMap
  apply Finset.sum_congr rfl
  intro s hs
  simp only [encoderKraus, encoderKrausAdj, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, q.amplitude_sq]

theorem thermalDecode_has_kraus_form
    (F : FrameGeometry S C Logical Physical) :
    (fun X => thermalDecode F X) =
      fun X => krausMap (decoderKraus F) (decoderKrausAdj F) X := by
  rfl

theorem thermalDecode_sum
    (F : FrameGeometry S C Logical Physical)
    (X : S → Matrix Physical Physical ℂ) :
    thermalDecode F (∑ s, X s) = ∑ s, thermalDecode F (X s) := by
  classical
  simp only [thermalDecode, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

theorem thermalDecode_smul
    (F : FrameGeometry S C Logical Physical)
    (c : ℂ) (X : Matrix Physical Physical ℂ) :
    thermalDecode F (c • X) = c • thermalDecode F X := by
  simp only [thermalDecode, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem thermalDecode_frame_block
    (F : FrameGeometry S C Logical Physical)
    (s : S) (ρ : Matrix Logical Logical ℂ) :
    thermalDecode F
      (frameOperator F s * ρ * frameOperatorAdj F s) = ρ := by
  classical
  unfold thermalDecode
  have block (t : S) :
      frameOperatorAdj F t * (frameOperator F s * ρ * frameOperatorAdj F s) * frameOperator F t =
      (frameOperatorAdj F t * frameOperator F s) * ρ *
        (frameOperatorAdj F s * frameOperator F t) := by simp only [Matrix.mul_assoc]
  simp_rw [block]
  rw [Finset.sum_eq_single s]
  · simp [frameOperator_isometry]
  · intro t ht hts
    have hcross :
        frameOperatorAdj F t * frameOperator F s = 0 := by
      rw [frameOperatorAdj_mul_frameOperator]
      simp [hts]
    simp [hcross]
  · simp

/-- Exact left inverse on every logical operator, not merely on density
operators. -/
theorem decoder_left_inverse
    (F : FrameGeometry S C Logical Physical) (q : GibbsWeights S)
    (ρ : Matrix Logical Logical ℂ) :
    thermalDecode F (thermalEncode F q ρ) = ρ := by
  calc
    thermalDecode F (thermalEncode F q ρ)
        = ∑ s, Complex.ofReal (q.weight s) •
            thermalDecode F
              (frameOperator F s * ρ * frameOperatorAdj F s) := by
                rw [thermalEncode, thermalDecode_sum]
                simp_rw [thermalDecode_smul]
    _ = ∑ s, Complex.ofReal (q.weight s) • ρ := by
          simp_rw [thermalDecode_frame_block]
    _ = ρ := by
          calc
            _ = (∑ s, Complex.ofReal (q.weight s)) • ρ := by
                  rw [← Finset.sum_smul]
            _ = ρ := by
                  have hq : (∑ s, Complex.ofReal (q.weight s)) = 1 := by
                    rw [← Complex.ofReal_sum, q.normalized]
                    simp
                  rw [hq]
                  simp

/-- The decoder Kraus operators are exactly V†D_s†P_s, since W_sW_s†=P_s. -/
theorem decoderKraus_eq_projected
    (F : FrameGeometry S C Logical Physical) (s : S) :
    decoderKraus F s =
      F.VAdj * F.correctionAdj s *
        stabilizerProjector F.check F.bit s := by
  change frameOperatorAdj F s = frameOperatorAdj F s * stabilizerProjector F.check F.bit s
  rw [← frameOperator_range, ← Matrix.mul_assoc, frameOperator_isometry, Matrix.one_mul]

end
end PaperA.ThermalFrame

#print axioms PaperA.ThermalFrame.encoder_kraus_complete
#print axioms PaperA.ThermalFrame.decoder_kraus_complete
#print axioms PaperA.ThermalFrame.decoder_left_inverse
-/
-- P1 END PaperA.ThermalFrame

-- P1 SOURCE PaperA.ThermalFrameBridge block
/-
module
public import PaperA.ThermalDynamics
public import PaperA.DecoderAgreement
public import PaperA.DualSafety

/-!
# R1-B / thermal-frame geometry bridge

This module turns the already verified one-sided projection-safety results
into a reusable statement about the *actual* correction fields in
`R1BData`.  The only decoder-algorithm input is isolated as
`R1BSingletonLaw`: on a syndrome whose occupied components all have zero
winding, the prescribed grouping consists of singletons and each singleton
uses the intrinsic-box minimum/physical lexicographic rule.

The geometric facts proved here are unconditional consequences of the
existing cubical development: a good syndrome has short components; after a
single face update every successor component still fits in a short box; and
all such components have zero winding.  Thus the singleton law is the only
remaining R1-B grouping/selection bridge in this layer.
-/

@[expose] public section

namespace PaperA.ThermalFrameBridge

noncomputable section

open scoped Classical
open PaperA.Cubical
open PaperA.Cubical.Grid
open PaperA.Components
open PaperA.ThermalFrame
open PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

/-- Every occupied component admits some cyclic short-box cover.  This is
weaker than the initial uniform cutoff `good`; it is exactly the domain on
which the prescribed singleton decoder branch is defined. -/
def hasShortComponents (s : EC L) : Prop :=
  ∀ C ∈ allParts meet s.support, ∃ B : ShortBox L, covers B C

/-- The componentwise decoder, with its tie order made explicit.  For the
primal sector `ord` is the physical face order; for the shifted-dual sector
it is the pullback of that physical order through `dualFace`. -/
noncomputable def localCorrectionWith
    (ord : LinearOrder (Face (Fin L))) (s : EC L) : FC L := by
  letI := ord
  exact localCorrection s

/-- The dual tie order is the physical face order pulled back through the
shifted-dual face correspondence. -/
noncomputable def dualOrderWith
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L) :
    LinearOrder (Face (Fin L)) := by
  letI := ord
  exact dualOrder hL

theorem good_hasShortComponents (s : EC L) (τ : ℕ)
    (hs : good s τ) : hasShortComponents s := by
  intro C hC
  obtain ⟨B, _hwidth, hcover⟩ := hs C hC
  exact ⟨B, hcover⟩

/-- The one-face update can enlarge a component, but every successor
component still has a containing short box.  No destination-good assumption
is used. -/
theorem face_update_hasShortComponents
    (hL : 5 ≤ L) (s : EC L) (f : Face (Fin L)) (hf : legalFace f)
    (τ : ℕ) (hcut : 2 * (2 * τ + 1) < L) (hs : good s τ) :
    hasShortComponents (s + boundaryFace f) := by
  obtain ⟨x, hx, _hunique⟩ := (legal_iff_unique_anchor hL _ _).mp hf
  exact (update_locality s f x hx.symm τ hcut hs).2.1

/-- Fillability is preserved by adding the boundary of an actual physical
face. -/
theorem face_update_fillable
    {s : EC L} (hfill : FillableSector s)
    (f : Face (Fin L)) (hf : legalFace f) :
    FillableSector (s + boundaryFace f) := by
  rcases hfill with ⟨c, hc⟩
  exact ⟨c + atom f, fills_add_face hc f hf⟩

private def validEdges : Submodule (ZMod 2) (EC L) :=
  Finsupp.supported _ _ {e | legalEdge e}

private theorem map_mem_supported
    {A D : Type*} (F : Map A D) (S : Submodule (ZMod 2) (Chain D))
    (c : Chain A) (h : ∀ a ∈ c.support, F (atom a) ∈ S) : F c ∈ S := by
  rw [← expand_atoms c, map_sum]
  exact S.sum_mem fun a ha => by
    rw [map_smul]
    exact S.smul_mem _ (h a ha)

private theorem boundary_valid
    {c : FC L} (hc : ∀ p ∈ c.support, legalFace p) :
    boundary₂ c ∈ validEdges := by
  apply map_mem_supported boundary₂ _ c
  intro p hp
  have h : boundary₂ (atom p) = boundaryFace p := by
    simp [boundary₂, atom]
  rw [h]
  exact fun {_} he => boundary_legal (hc p hp) _ he

/-- A fillable syndrome is a legal closed edge chain.  This is the small
support lemma needed to invoke the componentwise singleton agreement. -/
theorem fillable_sector_geometry
    {s : EC L} (hfill : FillableSector s) :
    (∀ e ∈ s.support, legalEdge e) ∧ boundary₁ s = 0 := by
  rcases hfill with ⟨c, hc⟩
  have hv : boundary₂ c ∈ validEdges := boundary_valid hc.1
  constructor
  · intro e he
    have he' : e ∈ (boundary₂ c).support := by
      simpa only [hc.2] using he
    exact hv he'
  · rw [← hc.2]
    exact boundary_boundary c

/-- A component that fits in a short box is null-homologous.  This uses the
actual winding map and the already verified singleton decoder theorem; it is
not a claim that arbitrary even components have zero winding. -/
theorem short_components_zero_winding
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L)
    {s : EC L} (hfill : FillableSector s) (hshort : hasShortComponents s) :
    ∀ C ∈ allParts meet s.support, ∀ k : Axis,
      winding k (edgeChain C) = 0 := by
  letI := ord
  obtain ⟨hvalid, hclosed⟩ := fillable_sector_geometry hfill
  intro C hC k
  obtain ⟨B, hcover⟩ := hshort C hC
  exact (singleton_decoder_agreement hL hvalid hclosed hC hcover).1 k

/-- The successor of a good physical syndrome has only zero-winding
components, even though it need not remain in the original cutoff set. -/
theorem face_update_zero_winding_components
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L)
    {s : EC L} (hfill : FillableSector s)
    (f : Face (Fin L)) (hf : legalFace f)
    (τ : ℕ) (hcut : 2 * (2 * τ + 1) < L) (hs : good s τ) :
    ∀ C ∈ allParts meet (s + boundaryFace f).support,
      ∀ k : Axis, winding k (edgeChain C) = 0 := by
  exact short_components_zero_winding ord hL
    (face_update_fillable hfill f hf)
    (face_update_hasShortComponents hL s f hf τ hcut hs)

/-- Exact R1-B singleton-branch interface.

The fields say that whenever every occupied component has a short-box
cover and zero winding, R1-B selects the singleton grouping and its
prescribed intrinsic-box minimum/physical lexicographic fill.
`singleton_decoder_agreement` proves that `localFill` on the right is
precisely that local rule.  This record does *not* assume projection safety
or a Pauli-matrix identity. -/
structure R1BSingletonLaw
    (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L)))
    (R : R1BData (L := L)) : Prop where
  primal : ∀ s : Syndrome (L := L),
    hasShortComponents s.val.1 →
    (∀ C ∈ allParts meet s.val.1.support,
      ∀ k : Axis, winding k (edgeChain C) = 0) →
    R.primalCorrection s = localCorrectionWith ord s.val.1
  dual : ∀ s : Syndrome (L := L),
    hasShortComponents s.val.2 →
    (∀ C ∈ allParts meet s.val.2.support,
      ∀ k : Axis, winding k (edgeChain C) = 0) →
    R.dualCorrection s = localCorrectionWith (dualOrderWith ord hL) s.val.2

theorem r1b_local_primal
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L)
    (R : R1BData (L := L)) (hR : R1BSingletonLaw hL ord R)
    (s : Syndrome (L := L)) (hshort : hasShortComponents s.val.1) :
    R.primalCorrection s = localCorrectionWith ord s.val.1 := by
  exact hR.primal s hshort
    (short_components_zero_winding ord hL s.property.1 hshort)

theorem r1b_local_dual
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L)
    (R : R1BData (L := L)) (hR : R1BSingletonLaw hL ord R)
    (s : Syndrome (L := L)) (hshort : hasShortComponents s.val.2) :
    R.dualCorrection s = localCorrectionWith (dualOrderWith ord hL) s.val.2 := by
  exact hR.dual s hshort
    (short_components_zero_winding (dualOrderWith ord hL) hL s.property.2 hshort)

/-- On a state with short components in both sectors, the physical face
chains defining `D_s` are exactly the two local singleton-branch chains,
with the dual one pulled back to the original physical face order. -/
theorem r1bPhysicalFaces_eq_local
    (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L)
    (R : R1BData (L := L)) (hR : R1BSingletonLaw hL ord R)
    (s : Syndrome (L := L))
    (hX : hasShortComponents s.val.1) (hZ : hasShortComponents s.val.2) :
    r1bPhysicalFaces R hL s =
      (localCorrectionWith ord s.val.1,
       recode (dualFace hL) (localCorrectionWith (dualOrderWith ord hL) s.val.2)) := by
  change (R.primalCorrection s,
      recode (dualFace hL) (R.dualCorrection s)) = _
  rw [r1b_local_primal ord hL R hR s hX,
    r1b_local_dual ord hL R hR s hZ]

/-- The primal part of the actual R1-B frame residue is a sum of physical
three-cell boundaries.  The only decoder input is the singleton law above. -/
theorem r1b_primal_residue
    (ord : LinearOrder (Face (Fin L)))
    (hL : 5 ≤ L) (hL32 : 32 ≤ L)
    (R : R1BData (L := L)) (hR : R1BSingletonLaw hL ord R)
    (s : Syndrome (L := L)) (f : Face (Fin L)) (hf : legalFace f)
    (τ : ℕ) (hcut : 2 * (2 * τ + 1) < L)
    (hs : good s.val.1 τ) :
    ∃ g : Chain (Word L 4),
      physicalBoundary₃ g =
        R.primalCorrection s + atom f +
          R.primalCorrection (updateSyndrome hL ⟨.z, f, hf⟩ s) := by
  letI := ord
  let a : SingleFaceLabel L := ⟨.z, f, hf⟩
  let s' : Syndrome (L := L) := updateSyndrome hL a s
  have hbeforeShort : hasShortComponents s.val.1 :=
    good_hasShortComponents s.val.1 τ hs
  have hafterShort : hasShortComponents s'.val.1 := by
    simpa [s', a, updateSyndrome, singleFaceSyndromeDelta] using
      (face_update_hasShortComponents hL s.val.1 f hf τ hcut hs)
  have hbefore := r1b_local_primal ord hL R hR s hbeforeShort
  have hafter := r1b_local_primal ord hL R hR s' hafterShort
  have hval : s'.val.1 = s.val.1 + boundaryFace f := by
    simp [s', a, updateSyndrome, singleFaceSyndromeDelta]
  rcases projection_safety hL32 s.val.1 s.property.1 f hf τ hcut hs with
    ⟨B, g, _hlocal, heq⟩
  refine ⟨g, ?_⟩
  rw [hbefore, hafter, hval]
  exact heq

/-- The shifted-dual part of the actual R1-B frame residue is a sum of
physical primal edge-star stabilizers, expressed in the native word complex.
The `dualOrder` pullback preserves the original physical face tie order. -/
theorem r1b_dual_residue
    (ord : LinearOrder (Face (Fin L)))
    (hL : 5 ≤ L) (hL32 : 32 ≤ L)
    (R : R1BData (L := L)) (hR : R1BSingletonLaw hL ord R)
    (s : Syndrome (L := L)) (f : Face (Fin L)) (hf : legalFace f)
    (τ : ℕ) (hcut : 2 * (2 * τ + 1) < L)
    (hs : good s.val.2 τ) :
    ∃ g : Chain (Word L 4),
      coboundary 4 g =
        recode faceKey (recode (dualFace hL)
          (R.dualCorrection s + atom ((dualToPhysicalFace hL).symm ⟨f, hf⟩).val +
            R.dualCorrection (updateSyndrome hL ⟨.x, f, hf⟩ s))) := by
  letI := ord
  let fD := ((dualToPhysicalFace hL).symm ⟨f, hf⟩).val
  have hfD : legalFace fD := ((dualToPhysicalFace hL).symm ⟨f, hf⟩).property
  let a : SingleFaceLabel L := ⟨.x, f, hf⟩
  let s' : Syndrome (L := L) := updateSyndrome hL a s
  have hbeforeShort : hasShortComponents s.val.2 :=
    good_hasShortComponents s.val.2 τ hs
  have hafterShort : hasShortComponents s'.val.2 := by
    simpa [s', a, fD, updateSyndrome, singleFaceSyndromeDelta] using
      (face_update_hasShortComponents hL s.val.2 fD hfD τ hcut hs)
  have hbefore := r1b_local_dual ord hL R hR s hbeforeShort
  have hafter := r1b_local_dual ord hL R hR s' hafterShort
  have hval : s'.val.2 = s.val.2 + boundaryFace fD := by
    simp [s', a, fD, updateSyndrome, singleFaceSyndromeDelta]
  rcases dual_projection_safety hL32 s.val.2 s.property.2 fD hfD τ hcut hs with
    ⟨g, _hdegree, heq⟩
  refine ⟨g, ?_⟩
  rw [hbefore, hafter, hval]
  exact heq

end
end PaperA.ThermalFrameBridge
-/
-- P1 END PaperA.ThermalFrameBridge
