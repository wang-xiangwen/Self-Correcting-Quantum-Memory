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
