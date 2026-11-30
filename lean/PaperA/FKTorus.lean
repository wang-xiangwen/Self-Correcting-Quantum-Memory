module
public import PaperA.FKConditioning
public import PaperA.DecoderAgreement

/-! The paper's vertex-edge graph and winding map, in the same physical edge
coordinates used by the decoder. -/
@[expose] public section
namespace PaperA.FK.Torus
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid
variable {L : ℕ} [NeZero L]

abbrev Bond (L : ℕ) [NeZero L] := {e : Edge (Fin L) // legalEdge e}
instance bondFinite : Finite (Bond L) := Finite.of_injective
  (fun e : Bond L => (e.val.axis,e.val.shape)) (by rintro ⟨⟨i,s⟩,h⟩ ⟨⟨j,t⟩,h'⟩; simp)
noncomputable instance bondFintype : Fintype (Bond L) := Fintype.ofFinite _

def graph (L : ℕ) [NeZero L] : Graph (Vertex L) (Bond L) where
  src e i := (e.val.shape i).1
  dst e i := (e.val.shape i).2

def edgeEncoding : Bits (Bond L) →ₗ[Bit] EC L :=
  Fintype.linearCombination _ (fun e : Bond L => atom e.val)
def h : Bits (Bond L) →ₗ[Bit] Bits (Fin 4) := LinearMap.pi fun k => (winding k).comp edgeEncoding

theorem edgeEncoding_read (s : Bits (Bond L)) (e : Bond L) : edgeEncoding s e.val = s e := by
  simp [edgeEncoding,Fintype.linearCombination_apply,Finset.sum_apply',atom,Finsupp.single_apply,
    Subtype.val_injective.eq_iff]

theorem edgeEncoding_injective : Function.Injective (edgeEncoding (L:=L)) := by
  intro s t eqn; funext e
  rw [← edgeEncoding_read s e,eqn,edgeEncoding_read]

def diagonal (v : Vertex L) : Shape (Fin L) := fun i => (v i,v i)
def vertexEncoding (s : Bits (Vertex L)) := ∑ v, s v • atom (diagonal v)

omit [NeZero L] in
theorem vertexEncoding_injective : Function.Injective (vertexEncoding (L:=L)) := by
  have inj : Function.Injective (diagonal (L:=L)) := by
    intro v u h; funext i; exact congrArg (fun z : Shape (Fin L) => (z i).1) h
  have atV (s : Bits (Vertex L)) (v : Vertex L) : vertexEncoding s (diagonal v) = s v := by
    simp [vertexEncoding,Finset.sum_apply',atom,Finsupp.single_apply,inj.eq_iff]
  intro a b h
  funext v; rw [← atV a v,h,atV]

theorem boundary_single (e : Bond L) :
    boundaryEdge e.val = atom (diagonal ((graph L).src e)) + atom (diagonal ((graph L).dst e)) := by
  unfold boundaryEdge
  congr 2 <;> funext i
  · by_cases hi : i = e.val.axis <;> simp [slice,diagonal,graph,hi]
    exact Prod.ext rfl ((e.property i).2.2 hi).symm
  · by_cases hi : i = e.val.axis <;> simp [slice,diagonal,graph,hi]
    exact Prod.ext ((e.property i).2.2 hi) rfl

theorem boundary_encoding (s : Bits (Bond L)) :
    boundary₁ (edgeEncoding s) = vertexEncoding ((incident (graph L)).mulVecLin s) := by
  simp only [edgeEncoding,Fintype.linearCombination_apply,map_sum,map_smul,vertexEncoding,
    Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have basis : boundary₁ (atom e.val) = boundaryEdge e.val := by simp [boundary₁,atom]
  rw [basis,boundary_single,smul_add]
  simp [incident,add_mul,add_smul,ite_mul,ite_smul,Finset.sum_add_distrib]

theorem even_iff (s : Bits (Bond L)) : even (graph L) s ↔ boundary₁ (edgeEncoding s) = 0 := by
  rw [boundary_encoding]
  have hz : vertexEncoding (L:=L) 0 = 0 := by simp [vertexEncoding]
  exact ⟨fun e => e ▸ hz,fun e => vertexEncoding_injective (e.trans hz.symm)⟩

theorem encoding_legal (s : Bits (Bond L)) : ∀ e ∈ (edgeEncoding s).support, legalEdge e := by
  have sub : edgeEncoding s ∈ Finsupp.supported Bit Bit {e | legalEdge e} := by
    change (∑ e : Bond L, s e • atom e.val) ∈ _
    apply Submodule.sum_mem
    intro e _
    apply Submodule.smul_mem
    exact fun _ hx => (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)) ▸ e.property
  exact fun _ he => sub he

theorem all_legal_chains (b : EC L) (valid : ∀ e ∈ b.support, legalEdge e) :
    edgeEncoding (fun e : Bond L => b e.val) = b := by
  ext e
  by_cases he : legalEdge e
  · exact edgeEncoding_read _ (⟨e,he⟩ : Bond L)
  · have hz : e ∉ b.support := fun hb => he (valid e hb)
    have hz' : e ∉ (edgeEncoding (fun a : Bond L => b a.val)).support :=
      fun hb => he (encoding_legal _ e hb)
    rw [Finsupp.notMem_support_iff.mp hz,Finsupp.notMem_support_iff.mp hz']

theorem torus_normalizer (w : Bond L → ℝ) (hw : ∀ e, 0 ≤ w e) :
    normalizer (graph L) (parameter w) h =
      ∑ η, graphLaw (graph L) (parameter w) η / (2:ℝ)^windRank (graph L) h η ∧
    1/16 ≤ normalizer (graph L) (parameter w) h :=
  rank_normalizer _ (parameter_mem hw) _

end
end PaperA.FK.Torus
