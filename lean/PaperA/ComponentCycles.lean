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
