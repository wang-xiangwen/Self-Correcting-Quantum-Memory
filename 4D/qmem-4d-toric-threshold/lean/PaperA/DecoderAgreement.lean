module
public import PaperA.ProjectionSafety

/-! Agreement with the singleton branch on the full domain used by the lemma. -/
@[expose] public section
namespace PaperA.Cubical
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Components Grid
variable {L : ℕ} [NeZero L]

def cutValue (k : Axis) (e : Edge (Fin L)) : ZMod 2 :=
  if e.axis = k ∧ e.shape e.axis = (0,-1) then 1 else 0

def winding (k : Axis) : EC L →ₗ[ZMod 2] ZMod 2 := Finsupp.linearCombination _ (cutValue k)

theorem winding_boundary (k : Axis) (c : FC L) : winding k (boundary₂ c) = 0 := by
  have sides_zero (s : Shape (Fin L)) (i j : Axis) (h : j ≠ i) : winding k (sides s i j) = 0 := by
    simp [sides,winding,atom,cutValue,slice,Function.update_of_ne h,ZModModule.add_self]
  suffices eqn : (winding k).comp (boundary₂ (V:=Fin L)) = 0 from LinearMap.congr_fun eqn c
  apply Finsupp.lhom_ext
  intro p v
  simp [boundary₂,boundaryFace,sides_zero _ _ _ p.ordered.ne,sides_zero _ _ _ p.ordered.ne.symm]

variable [LinearOrder (Face (Fin L))]

omit [NeZero L] in
theorem preference_injective : Function.Injective (preference (L:=L)) := by
  intro a b h
  have hs : a.support = b.support := by
    simpa [preference] using congrArg (fun u : Lex (ℕ × List (Face (Fin L))) => (ofLex u).2.toFinset) h
  rw [← support_edgeChain_faces a,← support_edgeChain_faces b,hs]
where
  support_edgeChain_faces (a : FC L) : ∑ p ∈ a.support, atom p = a := by
    calc
      _ = ∑ p ∈ a.support, Finsupp.single p (a p) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hn := Finsupp.mem_support_iff.mp hp
        have h : a p = 1 := by
          apply Fin.ext
          have hlt : (a p : Fin 2).val < 2 := Fin.isLt (a p)
          have nz : (a p : Fin 2).val ≠ 0 := fun hz => hn (Fin.ext hz)
          change (a p : Fin 2).val = 1
          omega
        rw [h]; rfl
      _ = _ := Finsupp.sum_single a

/-- Every covered occupied component has winding zero, the prescribed
singleton grouping, and the unique minimum in its intrinsic box ranked by
face count followed by the sorted physical list. -/
theorem singleton_decoder_agreement (hL : 5 ≤ L) {s : EC L} (valid : ∀ e ∈ s.support, legalEdge e)
    (closed : boundary₁ s = 0) {C : Finset (Edge (Fin L))} (hc : C ∈ allParts meet s.support)
    {U : ShortBox L} (cover : covers U C) :
    (∀ k, winding k (edgeChain C) = 0) ∧
    ∃ I : ShortBox L, covers I C ∧ (∀ B, covers B C → encloses B I) ∧
      ∀ c : FC L, c = localFill C ↔
        fillsInside I (edgeChain C) c ∧ ∀ d, fillsInside I (edgeChain C) d → preference c ≤ preference d := by
  obtain ⟨a,ha,eqn⟩ := Finset.mem_image.mp hc
  have nonempty : C.Nonempty := ⟨a,eqn ▸ Finset.mem_filter.mpr ⟨ha,.refl _⟩⟩
  obtain ⟨I,coverI,least⟩ := intrinsic_component nonempty cover
  have h := localFill_spec (component_candidates hL valid closed C hc cover)
  have inside (c : FC L) : c ∈ candidates C ↔ fillsInside I (edgeChain C) c := by
    refine ⟨fun hc => ⟨hc.1,fun _ hp => hc.2 _ coverI hp⟩,?_⟩
    intro hi
    refine ⟨hi.1,fun B hb p hp i => ?_⟩
    have e := hi.2 p hp i
    exact ⟨least B hb i _ e.1,least B hb i _ e.2⟩
  refine ⟨fun k => ?_,I,coverI,least,fun c => ⟨?_,?_⟩⟩
  · rw [← h.1.1.2,winding_boundary]
  · rintro rfl
    exact ⟨(inside _).mp h.1,fun d hd => h.2 d ((inside _).mpr hd)⟩
  · rintro ⟨hc,minimum⟩
    exact preference_injective (le_antisymm (minimum _ ((inside _).mp h.1)) (h.2 _ ((inside _).mpr hc)))

end
end PaperA.Cubical
