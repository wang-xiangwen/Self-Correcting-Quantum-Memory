module

public import PaperA.NativeExponentialUpperScale

/-!
# V.5 · All-temperature exponential upper scale

Paper label: thm:upper-scale.

Checked Lean declarations:
- `PaperA.LowTemperature.native_all_temperature_exponential_upper_scale`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.IsingStaticCavityInsertion block
/-
module

public import PaperA.IsingSourcePaths
public import PaperA.RelayCavityFactorization
public import Mathlib.Data.Finset.Powerset

/-! The exact change of the even partition when one available bond
is inserted in a deleted-edge graph. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Relay.Marked

variable {V E : Type*} [Fintype V] [Fintype E]

def restrictedSourceSum (G : Graph V E) (A : Finset E) (x : ℝ) (a : Bits V) : ℝ :=
  ∑ Y ∈ A.powerset, if (incident G).mulVecLin (edgeBits Y) = a then x^Y.card else 0

theorem restrictedSourceSum_eq_masked (G : Graph V E) (A : Finset E) (x : ℝ) (a : Bits V) :
    restrictedSourceSum G A x a = sourceSum G (cavityActivity A (fun _ => x)) a := by
  unfold restrictedSourceSum sourceSum
  rw [← Finset.sum_subset (Finset.subset_univ A.powerset)]
  · apply Finset.sum_congr rfl
    intro S hS
    have hsub := Finset.mem_powerset.mp hS
    have hw : sourceWeight (cavityActivity A (fun _ => x)) S = x^S.card := by
      unfold sourceWeight
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun e he => by simp [cavityActivity,hsub he]
    rw [hw]
  · intro S _ hs
    by_cases h : (incident G).mulVecLin (edgeBits S) = a
    · rw [ite_eq_left h]
      obtain ⟨e,he,hA⟩ : ∃ e ∈ S, e ∉ A := by
        by_contra! hno
        exact hs (Finset.mem_powerset.mpr hno)
      unfold sourceWeight
      exact Finset.prod_eq_zero he (by simp [cavityActivity,hA])
    · rw [ite_eq_right h]

private theorem incidence_edge_insert (G : Graph V E) {e : E} {S : Finset E} (he : e ∉ S) :
    (incident G).mulVecLin (edgeBits (insert e S)) =
      (incident G).mulVecLin (edgeBits S) + twoSource (G.src e) (G.dst e) := by
  have hw : edgeBits (insert e S) = edgeBits S + edgeBits {e} := by
    funext f
    by_cases hf : f = e
    · subst f
      simp [edgeBits,he]
    · simp [edgeBits,hf]
  rw [hw,map_add,boundary_singleton]

theorem restrictedSourceSum_insert (G : Graph V E) (A : Finset E) (x : ℝ) (a : Bits V)
    (e : E) (he : e ∉ A) :
    restrictedSourceSum G (insert e A) x a =
      restrictedSourceSum G A x a +
        x * restrictedSourceSum G A x (a + twoSource (G.src e) (G.dst e)) := by
  unfold restrictedSourceSum
  rw [Finset.powerset_insert]
  have hdis : Disjoint A.powerset (A.powerset.image (insert e)) := by
    apply Finset.disjoint_left.mpr
    intro S hS hh
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hh
    exact he ((Finset.mem_powerset.mp hS) (Finset.mem_insert_self _ _))
  rw [Finset.sum_union hdis,Finset.sum_image,Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro S hS
    have hnot : e ∉ S := fun h => he ((Finset.mem_powerset.mp hS) h)
    rw [incidence_edge_insert G hnot,Finset.card_insert_of_notMem hnot]
    let t := twoSource (G.src e) (G.dst e)
    have hiff (b : Bits V) : b + t = a ↔ b = a+t := by
      constructor <;> intro hb
      · have hh := congrArg (fun z => z+t) hb
        simpa only [add_assoc,ZModModule.add_self,add_zero] using hh
      · rw [hb,add_assoc,ZModModule.add_self,add_zero]
    change (if (incident G).mulVecLin (edgeBits S) + t = a then x ^ (S.card+1) else 0) =
      x * (if (incident G).mulVecLin (edgeBits S) = a+t then x ^ S.card else 0)
    by_cases hw : (incident G).mulVecLin (edgeBits S) = a+t
    · have hleft := (hiff _).mpr hw
      rw [ite_eq_left hleft,ite_eq_left hw,pow_succ]
      ring
    · have hleft : ¬ (incident G).mulVecLin (edgeBits S) + t = a := fun h => hw ((hiff _).mp h)
      rw [ite_eq_right hleft,ite_eq_right hw,mul_zero]
  · intro S hS T hT h
    have hs : e ∉ S := fun h => he ((Finset.mem_powerset.mp hS) h)
    have ht : e ∉ T := fun h => he ((Finset.mem_powerset.mp hT) h)
    have hh := congrArg (fun U : Finset E => U.erase e) h
    simpa only [Finset.erase_insert hs,Finset.erase_insert ht] using hh

def cavityEvenPartition (G : Graph V E) (A : Finset E) (x : ℝ) : ℝ :=
  sourceSum G (cavityActivity A (fun _ => x)) 0

def cavityBondCorrelation (G : Graph V E) (A : Finset E) (x : ℝ) (e : E) : ℝ :=
  sourceCorrelation G (cavityActivity A (fun _ => x)) (G.src e) (G.dst e)

theorem cavityEvenPartition_pos (G : Graph V E) (A : Finset E) {x : ℝ} (hx : 0 ≤ x) :
    0 < cavityEvenPartition G A x :=
  sourceSum_zero_pos G (cavityActivity A (fun _ => x)) (fun e => by unfold cavityActivity; split <;> positivity)

theorem cavityBondCorrelation_nonneg (G : Graph V E) (A : Finset E) {x : ℝ} (hx : 0 ≤ x) (e : E) :
    0 ≤ cavityBondCorrelation G A x e :=
  sourceCorrelation_nonneg G (cavityActivity A (fun _ => x)) (fun e => by unfold cavityActivity; split <;> positivity) _ _

theorem cavityEvenPartition_insert (G : Graph V E) (A : Finset E) {x : ℝ}
    (hx : 0 ≤ x) (e : E) (he : e ∉ A) :
    cavityEvenPartition G (insert e A) x =
      cavityEvenPartition G A x * (1+x*cavityBondCorrelation G A x e) := by
  have hpos := cavityEvenPartition_pos G A hx
  have h := restrictedSourceSum_insert G A x 0 e he
  rw [zero_add,restrictedSourceSum_eq_masked,restrictedSourceSum_eq_masked,restrictedSourceSum_eq_masked] at h
  unfold cavityBondCorrelation sourceCorrelation
  change cavityEvenPartition G (insert e A) x =
    cavityEvenPartition G A x * (1+x*(sourceSum G (cavityActivity A (fun _ => x)) (twoSource (G.src e) (G.dst e)) /
      cavityEvenPartition G A x))
  rw [show cavityEvenPartition G (insert e A) x = cavityEvenPartition G A x +
    x*sourceSum G (cavityActivity A (fun _ => x)) (twoSource (G.src e) (G.dst e)) from h]
  field_simp

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCavityInsertion

-- P1 SOURCE PaperA.IsingStaticCoverComponents block
/-
module

public import PaperA.IsingStaticWholeComponents

/-! A section copy keeps the entire occupied edge set, including its
evenness, and a consistent integer lift of a copy would lift the base
component as well. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus
open PaperA.Relay.Exchange PaperA.Relay.Marked PaperA.Components

variable {L : ℕ} [NeZero L] [NeZero (2*L)]

def coverSectionVertexEmbedding (s : Vertex L → Bits Axis) (t : Bits Axis) :
    Vertex L ↪ Vertex (2*L) where
  toFun := coverSectionVertex s t
  inj' := by
    intro a b h
    simpa only [coverBase_section] using congrArg (coverBase (L := L)) h

def coverSectionBondEmbedding (hL : 5 ≤ L) (s : Vertex L → Bits Axis) (t : Bits Axis) :
    Bond L ↪ Bond (2*L) where
  toFun := coverSectionBond hL s t
  inj' := by
    intro a b h
    have hh := congrArg (coverBondBase hL) h
    simpa only [coverSectionBond,coverBondBase_coverBond] using hh

def coverSectionEdges (hL : 5 ≤ L) (s : Vertex L → Bits Axis) (t : Bits Axis)
    (A : Finset (Bond L)) : Finset (Bond (2*L)) :=
  A.map (coverSectionBondEmbedding hL s t)

theorem coverSectionEdges_card (hL : 5 ≤ L) (s : Vertex L → Bits Axis) (t : Bits Axis)
    (A : Finset (Bond L)) : (coverSectionEdges hL s t A).card = A.card :=
  Finset.card_map _

theorem coverSectionEdges_project (hL : 5 ≤ L) (s : Vertex L → Bits Axis) (t : Bits Axis)
    (A : Finset (Bond L)) : (coverSectionEdges hL s t A).image (coverBondBase hL) = A := by
  ext e
  constructor
  · intro hm
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hf
    change coverBondBase hL (coverSectionBond hL s t b) ∈ A
    rwa [coverSectionBond,coverBondBase_coverBond]
  · intro he
    exact Finset.mem_image.mpr ⟨coverSectionBond hL s t e,Finset.mem_map.mpr ⟨e,he,rfl⟩,
      coverBondBase_coverBond hL e _⟩

theorem coverSection_hit (hL : 5 ≤ L) {A : Finset (Bond L)} {s : Vertex L → Bits Axis}
    (hS : DoubleSection A s) (t : Bits Axis) {e : Bond L} (he : e ∈ A) {v : Vertex L}
    (hv : Hits (graph L) {v} e) :
    Hits (graph (2*L)) {coverSectionVertex s t v} (coverSectionBond hL s t e) := by
  have hp := coverSectionBond_ends hL hS t e he
    (Or.inl ⟨rfl,rfl⟩ : OrientedEnds (graph L) e ((graph L).src e) ((graph L).dst e))
  rcases hv with a | b <;> rcases hp with h | h
  · exact Or.inl (h.1.trans (congrArg (coverSectionVertex s t) a))
  · exact Or.inr (h.2.trans (congrArg (coverSectionVertex s t) a))
  · exact Or.inr (h.2.trans (congrArg (coverSectionVertex s t) b))
  · exact Or.inl (h.1.trans (congrArg (coverSectionVertex s t) b))

theorem coverSectionEdges_markedVertices (hL : 5 ≤ L) {A : Finset (Bond L)}
    {s : Vertex L → Bits Axis} (hS : DoubleSection A s) (t : Bits Axis) (v : Vertex (2*L)) :
    v ∈ markedVertices (graph (2*L)) (coverSectionEdges hL s t A) ↔
      ∃ u ∈ markedVertices (graph L) A, coverSectionVertex s t u = v := by
  constructor
  · rintro ⟨f,hf,hv⟩
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hf
    have hp := coverSectionBond_ends hL hS t e he
      (Or.inl ⟨rfl,rfl⟩ : OrientedEnds (graph L) e ((graph L).src e) ((graph L).dst e))
    rcases hv with hh | hh <;> rcases hp with h | h
    · exact ⟨_,⟨e,he,.inl rfl⟩,h.1.symm.trans hh⟩
    · exact ⟨_,⟨e,he,.inr rfl⟩,h.1.symm.trans hh⟩
    · exact ⟨_,⟨e,he,.inr rfl⟩,h.2.symm.trans hh⟩
    · exact ⟨_,⟨e,he,.inl rfl⟩,h.2.symm.trans hh⟩
  · rintro ⟨u,⟨e,he,hu⟩,rfl⟩
    exact ⟨coverSectionBond hL s t e,Finset.mem_map.mpr ⟨e,he,rfl⟩,
      coverSection_hit hL hS t he hu⟩

theorem coverSectionEdges_whole (hL : 5 ≤ L) {A : Finset (Bond L)}
    {s : Vertex L → Bits Axis} (hS : DoubleSection A s) (t : Bits Axis)
    (hC : Whole (graph L) A A) :
    Whole (graph (2*L)) (coverSectionEdges hL s t A) (coverSectionEdges hL s t A) := by
  refine ⟨?_,Finset.Subset.rfl,?_,fun _ _ _ he _ => he⟩
  · obtain ⟨e,he⟩ := hC.nonempty
    exact ⟨coverSectionBond hL s t e,Finset.mem_map.mpr ⟨e,he,rfl⟩⟩
  · have liftPath {a b : Bond L} (path : Connected (Adjacent (graph L)) A a b) :
        Connected (Adjacent (graph (2*L))) (coverSectionEdges hL s t A)
          (coverSectionBond hL s t a) (coverSectionBond hL s t b) := by
      induction path with
      | rel a b h =>
        obtain ⟨ha,hb,v,hv,hw⟩ := h
        exact .rel _ _ ⟨Finset.mem_map.mpr ⟨a,ha,rfl⟩,Finset.mem_map.mpr ⟨b,hb,rfl⟩,
          coverSectionVertex s t v,coverSection_hit hL hS t ha hv,coverSection_hit hL hS t hb hw⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    intro e he f hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hf
    exact liftPath (hC.connected a ha b hb)

theorem coverSectionEdges_even (hL : 5 ≤ L) {A : Finset (Bond L)}
    {s : Vertex L → Bits Axis} (hS : DoubleSection A s) (t : Bits Axis)
    (hA : even (graph L) (edgeBits A)) : even (graph (2*L)) (edgeBits (coverSectionEdges hL s t A)) := by
  unfold even
  funext v
  rw [incident_edgeBits_apply_eq_sum]
  change (∑ e ∈ coverSectionEdges hL s t A, incident (graph (2*L)) v e) = 0
  rw [coverSectionEdges,Finset.sum_map]
  let f := coverSectionVertexEmbedding s t
  let g := coverSectionBondEmbedding hL s t
  change (∑ e ∈ A, incident (graph (2*L)) v (g e)) = 0
  have he (e : Bond L) (h : e ∈ A) :
      OrientedEnds (graph (2*L)) (g e) (f ((graph L).src e)) (f ((graph L).dst e)) :=
    coverSectionBond_ends hL hS t e h (.inl ⟨rfl,rfl⟩)
  by_cases hv : v ∈ Set.range f
  · obtain ⟨u,rfl⟩ := hv
    have hs : ∑ e ∈ A, incident (graph (2*L)) (f u) (g e) =
        ∑ e ∈ A, incident (graph L) u e := by
      apply Finset.sum_congr rfl
      intro e hm
      rcases he e hm with hh | hh <;>
        simp only [incident,hh.1,hh.2,f.injective.eq_iff,add_comm] <;>
        by_cases hs : u = (graph L).src e <;> by_cases hd : u = (graph L).dst e <;>
        simp only [hs,hd,ite_true,ite_false]
    rw [hs,← incident_edgeBits_apply_eq_sum]
    exact congrFun hA u
  · apply Finset.sum_eq_zero
    intro e hm
    rcases he e hm with hh | hh
    · have h₁ : v ≠ f ((graph L).src e) := fun h => hv ⟨_,h.symm⟩
      have h₂ : v ≠ f ((graph L).dst e) := fun h => hv ⟨_,h.symm⟩
      simp only [incident,hh.1,hh.2,h₁,h₂,ite_false,add_zero]
    · have h₁ : v ≠ f ((graph L).src e) := fun h => hv ⟨_,h.symm⟩
      have h₂ : v ≠ f ((graph L).dst e) := fun h => hv ⟨_,h.symm⟩
      simp only [incident,hh.1,hh.2,h₁,h₂,ite_false,add_zero]

theorem coverSectionEdges_nonliftable (hL : 5 ≤ L) {A : Finset (Bond L)}
    {s : Vertex L → Bits Axis} (hS : DoubleSection A s) (t : Bits Axis)
    (hA : NonliftableSupport A) : NonliftableSupport (coverSectionEdges hL s t A) := by
  rintro ⟨q,hq⟩
  let f := coverSectionVertex s t
  let p (v : Vertex L) (j : Axis) : ℤ := (if (s v+t) j = 0 then 0 else 1) + 2*q (f v) j
  have hp (v : Vertex L) (j : Axis) :
      liftCoordinate p v j = liftCoordinate q (f v) j := by
    change ((v j).val : ℤ) + (L : ℤ)*((if (s v+t) j = 0 then 0 else 1) + 2*q (f v) j) =
      (((v j).val + (if (s v+t) j = 0 then 0 else L) : ℕ) : ℤ) + ((2*L : ℕ) : ℤ)*q (f v) j
    by_cases h : (s v+t) j = 0
    · simp only [h,ite_true,zero_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
    · simp only [h,ite_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
  apply hA
  refine ⟨p,?_⟩
  intro e he j
  let e₂ := coverSectionBond hL s t e
  have he₂ : e₂ ∈ coverSectionEdges hL s t A := Finset.mem_map.mpr ⟨e,he,rfl⟩
  have ha : bondAnchor e₂ = ((bondAnchor e).1,f (bondAnchor e).2) := by
    unfold e₂ coverSectionBond coverBond
    rw [bondAnchor_bondOfAnchor]
    rfl
  have hg := hq e₂ he₂ j
  rw [ha] at hg
  change liftCoordinate q (forwardVertex (bondAnchor e).1 (f (bondAnchor e).2)) j -
    liftCoordinate q (f (bondAnchor e).2) j = if j = (bondAnchor e).1 then 1 else 0 at hg
  rw [show forwardVertex (bondAnchor e).1 (f (bondAnchor e).2) =
      f (forwardVertex (bondAnchor e).1 (bondAnchor e).2) from coverSection_forward hL hS t e he,
    ← hp,← hp] at hg
  exact hg

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCoverComponents

-- P1 SOURCE PaperA.IsingStaticCoverRoot block
/-
module

public import PaperA.IsingCertificateTranslate
public import PaperA.IsingStaticCoverComponents

/-! Normalizing the sheet at one root preserves the far separation
condition, because the change is a translation on the doubled torus. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus
open PaperA.Relay.Exchange PaperA.Relay.Marked

variable {L : ℕ} [NeZero L] [NeZero (2*L)]

def coverDeckShift (t : Bits Axis) : Vertex (2*L) :=
  fun j => if t j = 0 then 0 else ⟨L,by have := NeZero.pos L; omega⟩

theorem coverVertex_add_sheet (v : Vertex L) (s t : Bits Axis) :
    coverVertex v (s+t) = coverVertex v s + coverDeckShift (L := L) t := by
  funext j
  apply Fin.ext
  change (v j).val + (if s j+t j = 0 then 0 else L) =
    ((⟨(v j).val + (if s j = 0 then 0 else L),_⟩ : Fin (2*L)) +
      (if t j = 0 then 0 else ⟨L,_⟩ : Fin (2*L))).val
  rcases bit_eq_zero_or_one (t j) with ht | ht
  · simp [ht]
  · have hL := (v j).isLt
    rcases bit_eq_zero_or_one (s j) with hs | hs
    · simp [ht,hs,Fin.val_add,Nat.mod_eq_of_lt (by omega : (v j).val+L < 2*L)]
    · simp only [hs,ht,ZModModule.add_self,one_ne_zero,ite_false,ite_true,add_zero,Fin.val_add]
      rw [show (v j).val+L+L = (v j).val+(2*L) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : (v j).val < 2*L)]

theorem doubleSection_shift {A : Finset (Bond L)} {s : Vertex L → Bits Axis}
    (hS : DoubleSection A s) (t : Bits Axis) : DoubleSection A (fun v => s v+t) := by
  intro e he
  dsimp only
  rw [hS e he]
  abel

theorem deckCopiesNear_shift (A : Finset (Bond L)) (a : Vertex L)
    (s : Vertex L → Bits Axis) (t : Bits Axis) (r : ℕ) :
    deckCopiesNear A a (fun v => s v+t) r ↔ deckCopiesNear A a s r := by
  have hd (u v : Vertex L) (k : Bits Axis) :
      distance (coverSectionVertex (fun v => s v+t) 0 u)
        (coverSectionVertex (fun v => s v+t) k v) =
      distance (coverSectionVertex s 0 u) (coverSectionVertex s k v) := by
    unfold coverSectionVertex
    simp only [add_zero]
    rw [show s v+t+k = (s v+k)+t by abel,coverVertex_add_sheet,coverVertex_add_sheet,
      distance_translate]
  constructor
  · rintro ⟨u,v,hu,hv,k,hk,h⟩
    exact ⟨u,v,hu,hv,k,hk,(hd u v k) ▸ h⟩
  · rintro ⟨u,v,hu,hv,k,hk,h⟩
    exact ⟨u,v,hu,hv,k,hk,(hd u v k).symm ▸ h⟩

theorem whole_eq_of_shared_vertex {V E : Type*} {G : Graph V E} {S A B : Finset E}
    (hA : Whole G S A) (hB : Whole G S B) {v : V}
    (ha : v ∈ markedVertices G A) (hb : v ∈ markedVertices G B) : A = B := by
  obtain ⟨e,he,hv⟩ := ha
  obtain ⟨f,hf,hw⟩ := hb
  exact whole_eq_of_shared_edge hA hB he (hB.closed f hf e (hA.subset he) ⟨v,hw,hv⟩)

theorem coverSectionEdges_contains_root (hL : 5 ≤ L) (A : Finset (Bond L)) (a : Vertex L)
    {s : Vertex L → Bits Axis} (hS : DoubleSection (componentBondSet A a) s)
    (hC : (componentBondSet A a).Nonempty) (hz : s a = 0) :
    coverVertex a 0 ∈ markedVertices (graph (2*L))
      (coverSectionEdges hL s 0 (componentBondSet A a)) := by
  apply (coverSectionEdges_markedVertices hL hS 0 _).mpr
  refine ⟨a,(componentBondSet_markedVertices A a hC _).mpr rfl,?_⟩
  simp [coverSectionVertex,hz]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCoverRoot

-- P1 SOURCE PaperA.IsingStaticFarCavity block
/-
module

public import PaperA.IsingStaticCoverCut
public import PaperA.IsingStaticCavityCutTrace
public import PaperA.IsingStaticCavityWholeMass

/-! The far-cavity estimate for the actual doubled torus. Its analytic
input bounds the two-point difference on each paired deletion prefix. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus PaperA.Ising.Xi
open PaperA.FiniteBadEvents PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L] [NeZero (2*L)]

def FarCavityLocality (hL : 5 ≤ L) (r : ℕ) (x δ : ℝ) : Prop :=
  ∀ (A : Finset (Bond L)) (a : Vertex L) (s : Vertex L → Bits Axis),
    NonliftableSupport (componentBondSet A a) →
    DoubleSection (componentBondSet A a) s → (¬ deckCopiesNear A a s r) →
    ∀ T ⊆ componentCut (graph (2*L)) (coverSectionEdges hL s 0 (componentBondSet A a)),
      ∀ e ∈ T,
        |cavityBondCorrelation (graph L) (Finset.univ \ T.image (coverBondBase hL)) x
            (coverBondBase hL e) -
          cavityBondCorrelation (graph (2*L)) (Finset.univ \ T) x e| ≤ δ

theorem componentCut_card_le (hL : 5 ≤ L) (A : Finset (Bond L)) :
    ((componentCut (graph L) A).card : ℝ) ≤ 4 * (L : ℝ)^4 := by
  have hcard : Fintype.card (Bond L) = 4*L^4 := by
    rw [Fintype.card_congr (bondAnchorEquiv hL)]
    simp [Fintype.card_prod,Axis,Vertex]
  have hn := Finset.card_le_univ (componentCut (graph L) A)
  rw [hcard] at hn
  exact_mod_cast hn

theorem complement_componentCut {V E : Type*} [Fintype E] [DecidableEq E]
    (G : Graph V E) (A : Finset E) :
    Finset.univ \ componentCut G A = cavity G A := by
  ext e
  simp [componentCut]

set_option maxHeartbeats 1000000 in
theorem far_whole_component_mass_le (hL : 5 ≤ L) {r : ℕ} (hr : 1 ≤ r)
    {x δ : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hδ : 0 ≤ δ)
    (hLocal : FarCavityLocality hL r x δ)
    (A : Finset (Bond L)) (a : Vertex L) (s : Vertex L → Bits Axis)
    (he : even (graph L) (edgeBits A)) (hNo : ¬ hasNonzeroChargedSubchain A)
    (hN : NonliftableSupport (componentBondSet A a))
    (hS : DoubleSection (componentBondSet A a) s) (hFar : ¬ deckCopiesNear A a s r) :
    eventMass (nullSubgraphLaw (graph L) (fun _ => x) h)
      (fun S => Whole (graph L) S (componentBondSet A a)) ≤
      16 * Real.exp (4*δ*(L : ℝ)^4) *
        eventMass (nullSubgraphLaw (graph (2*L)) (fun _ => x)
          (0 : Bits (Bond (2*L)) →ₗ[Bit] Bits Axis))
          (fun S => Whole (graph (2*L)) S (coverSectionEdges hL s 0 (componentBondSet A a))) := by
  let C := componentBondSet A a
  let B := coverSectionEdges hL s 0 C
  let D := componentCut (graph L) C
  let D₂ := componentCut (graph (2*L)) B
  have hn : C.Nonempty := nonliftable_component_nonempty hN
  have hc : Whole (graph L) C C :=
    whole_restrict (componentBondSet_whole A a hn) Finset.Subset.rfl (componentBondSet_subset A a)
  have hev : even (graph L) (edgeBits C) := componentBondSet_even A a he
  have hh : h (edgeBits C) = 0 := by
    by_contra hnz
    exact hNo ⟨_,hnz,⟨⟨C,hev,rfl⟩,componentBondSet_subset A a⟩⟩
  have hκ : x*δ*(D.card : ℝ) ≤ 4*δ*(L : ℝ)^4 := by
    calc
      _ ≤ δ*(D.card : ℝ) := mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx₁ hδ) (by positivity)
      _ ≤ δ*(4*(L : ℝ)^4) := mul_le_mul_of_nonneg_left (componentCut_card_le hL C) hδ
      _ = _ := by ring
  have hBij : Set.BijOn (coverBondBase hL) (↑D₂ : Set (Bond (2*L))) (↑D : Set (Bond L)) :=
    cover_cut_projection_bijective hL A a s hS hn hr hFar
  have hCav := paired_cavity_ratio_of_bijective_cut (graph L) (graph (2*L))
    (coverBondBase hL) hx D D₂ hBij (hLocal A a s hN hS hFar) hκ
  have hD₁ : Finset.univ \ D = cavity (graph L) C := complement_componentCut _ _
  have hD₂ : Finset.univ \ D₂ = cavity (graph (2*L)) B := complement_componentCut _ _
  rw [hD₁,hD₂] at hCav
  exact whole_component_mass_le_of_cavity_ratio _ _ hx hx₁ h ⟨hev,hh⟩
    (coverSectionEdges_even hL hS 0 hev) hc (coverSectionEdges_whole hL hS 0 hc)
    (coverSectionEdges_card hL s 0 C).symm hCav

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticFarCavity

-- P1 SOURCE PaperA.NativeExplicitLowTemperature block
/-
module

public import PaperA.NativeProtectionFiniteError
public import PaperA.R1BFullAgreement
public import Mathlib.Analysis.SpecificLimits.Normed

/-! The exact coefficient of the explicit low-temperature theorem, and
its native arbitrary-reference consequence under the witness and
one-face safety inputs. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.PauliQuotient
open PaperA.LogicalFiber PaperA.Relay PaperA.DiamondNorm PaperA.CompletePauliLift PaperA.ThermalFrameBridge

def fourthMomentKernel (z : ℝ) : ℝ :=
  (1 + 11*z + 11*z^2 + z^3) / (1 - z)^5

def explicitLowTemperatureConstant (w : ℝ) : ℝ :=
  3840 * (8 / 7 : ℝ)^5 * fourthMomentKernel (7 * Real.exp (-w))

set_option maxHeartbeats 1500000 in
theorem hasSum_fourthMomentKernel {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1)^4 * z^j) (fourthMomentKernel z) := by
  have hn : ‖z‖ < 1 := by rw [Real.norm_of_nonneg hz.le]; exact hz1
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_pow_mul_geometric_of_norm_lt_one 4 hn)
  have f (j : ℕ) : ((j : ℝ) + 1)^4 * z^j =
      z⁻¹ * (((j + 1 : ℕ) : ℝ)^4 * z^(j+1)) := by
    push_cast
    rw [pow_succ]
    field_simp
    exact (pow_succ z j).symm
  have hValue :
      z⁻¹ * ((∑ j ∈ Finset.range (4+1),
        (Nat.stirlingSecond 4 j : ℝ) * (j.factorial : ℝ) * z^j / (1-z)^(j+1)) -
        ∑ j ∈ Finset.range 1, (j : ℝ)^4 * z^j) = fourthMomentKernel z := by
    have h0 : Nat.stirlingSecond 4 0 = 0 := by decide
    have h1 : Nat.stirlingSecond 4 1 = 1 := by decide
    have h2 : Nat.stirlingSecond 4 2 = 7 := by decide
    have h3 : Nat.stirlingSecond 4 3 = 6 := by decide
    have h4 : Nat.stirlingSecond 4 4 = 1 := by decide
    norm_num [Finset.sum_range_succ,h0,h1,h2,h3,h4,Nat.factorial,fourthMomentKernel]
    field_simp [hz.ne', sub_ne_zero.mpr (ne_of_gt hz1)]
    <;> ring
  rw [← hValue]
  convert h.mul_left z⁻¹ using 1
  funext j
  exact f j

theorem weighted_witness_length_tail {z : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (b N : ℕ) (hb : 1 ≤ b) :
    (∑ j ∈ Finset.range N, (((b+j : ℕ) : ℝ)^4 * z^(b+j))) ≤
      (b : ℝ)^4 * z^b * fourthMomentKernel z := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  calc
    _ ≤ ∑ j ∈ Finset.range N, ((b : ℝ)^4 * z^b) * (((j : ℝ) + 1)^4 * z^j) := by
      apply Finset.sum_le_sum
      intro j _
      have h : (b : ℝ) + (j : ℝ) ≤ (b : ℝ) * ((j : ℝ) + 1) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hb') (show (0 : ℝ) ≤ j by positivity)]
      push_cast
      rw [pow_add]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 4) (by positivity)).trans_eq ?_
      ring
    _ = ((b : ℝ)^4 * z^b) * ∑ j ∈ Finset.range N, ((j : ℝ)+1)^4 * z^j :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← (hasSum_fourthMomentKernel hz hz1).tsum_eq]
      exact (hasSum_fourthMomentKernel hz hz1).summable.sum_le_tsum _ (fun j _ => by positivity)

variable {L : ℕ} [NeZero L]

theorem native_gaugeActivity_le_one_sided_bad_mass (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (rates : SingleFaceKMSRates (L := L))
    (K : SyndromeSection hL) (bad : Syndrome (L := L) → Prop)
    (support : ∀ s a, ¬ bad s → sectionIncrement hL K s a = 0) :
    gaugeActivity hL wX wZ rates.rate K ≤
      12 * rates.gamma0 * (L : ℝ)^4 * syndromeEventMass wX wZ bad := by
  unfold gaugeActivity gaugeActivityRate
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _a : SingleFaceLabel L, rates.gamma0 * syndromeEventMass wX wZ bad := by
      apply Finset.sum_le_sum
      intro a _
      unfold syndromeEventMass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      have hp := (syndromeGibbsLaw wX wZ).weight_nonneg s
      by_cases hg : bad s
      · rw [if_pos hg,mul_one,mul_comm rates.gamma0]
        apply mul_le_mul_of_nonneg_left _ hp
        split
        · exact rates.gamma0_pos.le
        · exact rates.rate_cap _ _
      · simp [hg,support s a hg]
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,native_singleFaceLabel_card hL]
      push_cast
      ring

theorem native_prescribed_error_le_one_sided_bad_mass (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (R : R1BData (L := L)) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (bad : Syndrome (L := L) → Prop)
    (support : ∀ s a, ¬ bad s → sectionIncrement hL (correctionRepresentative hL R) s a = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ rates.rate HLS R V t) - LinearMap.id) ≤
      min 2 (24 * rates.gamma0 * t * (L : ℝ)^4 * syndromeEventMass wX wZ bad) := by
  let K := correctionRepresentative hL R
  have h := warm_original_logical_mass_le_endpoints_and_activity hL wX wZ rates R K t ht
  have mismatch : syndromeEventMass wX wZ (sectionMismatch hL K K) = 0 := by
    simp [syndromeEventMass, sectionMismatch]
  change warmLogicalErrorMass hL wX wZ rates.rate R t ≤
      2 * syndromeEventMass wX wZ (sectionMismatch hL K K) +
        t * gaugeActivity hL wX wZ rates.rate K at h
  rw [mismatch,mul_zero,zero_add] at h
  have hact := native_gaugeActivity_le_one_sided_bad_mass hL wX wZ rates K bad support
  refine (native_prescribed_error_le_min_two_logical_mass hL wX wZ rates.rate
    rates.rate_nonneg HLS ha hs R V hV hCode t ht).trans (min_le_min_left _ ?_)
  exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hact ht)) (by norm_num)).trans_eq
    (by ring)

theorem native_explicit_low_temperature_tail_of_witness_count (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) {w : ℝ} (hw : Real.log 7 < w)
    (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (bad : Syndrome (L := L) → Prop)
    (support : ∀ s a, ¬ bad s →
      sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a = 0)
    (N : ℕ)
    (witness_count : let z := 7 * Real.exp (-w)
      syndromeEventMass wX wZ bad ≤ 10 * ((8 / 7 : ℝ)*(L : ℝ)^4)^5 *
        ∑ j ∈ Finset.range N, (((2*L+j : ℕ) : ℝ)^4 * z^(2*L+j)))
    (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ rates.rate HLS R V t) - LinearMap.id) ≤
      min 2 (explicitLowTemperatureConstant w * rates.gamma0 * t * (L : ℝ)^28 *
        Real.exp (-2*(w - Real.log 7)*(L : ℝ))) := by
  let z := 7 * Real.exp (-w)
  have hz : 0 < z := by positivity
  have zexp : z = Real.exp (Real.log 7 - w) := by
    unfold z
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ) < 7),Real.exp_neg,div_eq_mul_inv]
  have hz1 : z < 1 := by rw [zexp, Real.exp_lt_one_iff]; linarith
  have zpower : z^(2*L) = Real.exp (-2*(w - Real.log 7)*(L : ℝ)) := by
    rw [zexp,← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hbound := weighted_witness_length_tail hz hz1 (2*L) N (by omega)
  let c := 10 * ((8 / 7 : ℝ)*(L : ℝ)^4)^5
  have hmass := witness_count.trans (mul_le_mul_of_nonneg_left hbound (show 0 ≤ c by positivity))
  have hop := native_prescribed_error_le_one_sided_bad_mass hL wX wZ rates HLS ha hs
    (canonicalR1BFullData hL) V hV hCode bad support t ht
  refine hop.trans (min_le_min_left _ ((mul_le_mul_of_nonneg_left hmass ?_).trans_eq ?_))
  · positivity [rates.gamma0_pos]
  · change 24 * rates.gamma0 * t * (L : ℝ)^4 *
        (c * (((2*L : ℕ) : ℝ)^4 * z^(2*L) * fourthMomentKernel z)) = _
    rw [zpower]
    unfold explicitLowTemperatureConstant c
    change _ = 3840 * (8 / 7 : ℝ)^5 * fourthMomentKernel z * rates.gamma0 * t *
      (L : ℝ)^28 * Real.exp (-2*(w - Real.log 7)*(L : ℝ))
    push_cast
    ring

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeExplicitLowTemperature

-- P1 SOURCE PaperA.NativeExponentialUpperScale block
/-
module

public import PaperA.NativeLowTemperaturePaperCoefficient

/-! The all-temperature exponential upper scale (V.5) for the canonical
thermal-frame encoder and the complete single-face KMS bath. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped ENNReal
open PaperA.AllDecoderConverse PaperA.CompletePauliLift PaperA.DiamondNorm
open PaperA.NativeDavies PaperA.Targets PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

theorem native_all_temperature_exponential_upper_scale
    (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) {w g : ℝ}
    (hw : 0 < w) (hg : 0 < g) (floor : NativeHomogeneousBathFloor hL F w g) :
    NativeHomogeneousFiberGap hL F w g ∧
      (∀ t ≥ 0, diamondNorm (nativeLowTemperatureEncoded hL F w t -
          replacer (physicalGibbsState hL (fun _ => w) (fun _ => w))) ≤
        min 2 (Real.sqrt 4095 * Real.exp (-(nativeLowTemperatureGapBound w g L) * t))) ∧
      (∀ ε, admissible ε →
        lifetime (nativeLowTemperatureError hL F w .optimal) ε ≤
          ENNReal.ofReal ((L : ℝ)^2 * Real.exp (2*w*((L : ℝ)+1)) / (2*g) *
            Real.log (Real.sqrt 4095 / (replacementThreshold - ε)))) := by
  have gap := native_homogeneous_membrane_gap hL F hw.le hg floor
  refine ⟨gap, ?_, ?_⟩
  · intro t ht
    simpa only [nativeLowTemperatureEncoded] using
      nativeDiamond_le_of_fiberGap hL (fun _ => w) (fun _ => w) F.rates.rate
        F.rates.rate_nonneg F.rates.kms F.lambShift F.lambShift_allowed F.lambShift_selfAdjoint
        (canonicalR1BFullData hL) F.basis F.basis_isometry F.basis_code
        (nativeLowTemperatureGapBound w g L) gap t ht
  · intro ε hε
    exact native_low_temperature_lifetime_upper_of_gap hL F hg hε gap .optimal

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeExponentialUpperScale

-- P1 SOURCE PaperA.NativeLowTemperatureBohrFloor block
/-
module

public import PaperA.NativeLowTemperatureFillingMinima

/-! The homogeneous complete single-face generator only realizes the
five Bohr frequencies of the rate-floor assumption. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical symmDiff
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.NativePauli

variable {L : ℕ} [NeZero L]

private theorem face_boundary_count_drop (hL : 5 ≤ L) (c : EC L) (f : PhysicalFace (L := L)) :
    ∃ j : Fin 5,
      (c.support.card : ℝ) - (c+boundaryFace f.val).support.card = 2*(j.val : ℝ)-4 := by
  let k := (c.support ∩ (boundaryFace f.val).support).card
  have cap : k ≤ 4 := by
    calc
      _ ≤ (boundaryFace f.val).support.card := Finset.card_le_card Finset.inter_subset_right
      _ = 4 := physical_face_boundary_card hL f
  have h : (c+boundaryFace f.val).support.card + 2*k = c.support.card+4 := by
    rw [PaperA.LocalAgreement.support_add_symmDiff,← physical_face_boundary_card hL f]
    exact PaperA.LocalAgreement.card_symmDiff_add_inter _ _
  have realEq : ((c+boundaryFace f.val).support.card : ℝ) + 2*(k : ℝ) = c.support.card+4 := by
    exact_mod_cast h
  exact ⟨⟨k,by omega⟩,by dsimp; linarith⟩

theorem homogeneous_syndrome_energy_counts (w : ℝ) (s : Syndrome (L := L)) :
    syndromeEnergy (fun _ => w) (fun _ => w) s =
      w * ((s.val.1.support.card : ℝ) + s.val.2.support.card) := by
  simp [syndromeEnergy,Finset.sum_const,nsmul_eq_mul]
  ring

theorem native_homogeneous_bohr_on_five_frequencies (hL : 5 ≤ L)
    (w : ℝ) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    ∃ j : Fin 5, bohrDrop hL (fun _ => w) (fun _ => w) a s = w * (2*(j.val : ℝ)-4) := by
  unfold bohrDrop
  rw [homogeneous_syndrome_energy_counts,homogeneous_syndrome_energy_counts]
  cases kind : a.kind with
  | x =>
    let f := (dualToPhysicalFace hL).symm ⟨a.face,a.legal⟩
    obtain ⟨j,drop⟩ := face_boundary_count_drop hL s.val.2 f
    refine ⟨j,?_⟩
    have fst : (updateSyndrome hL a s).val.1 = s.val.1 := by
      simp [updateSyndrome,singleFaceSyndromeDelta,kind]
    have snd : (updateSyndrome hL a s).val.2 = s.val.2 + boundaryFace f.val := by
      simp [updateSyndrome,singleFaceSyndromeDelta,kind,f]
    rw [fst,snd]
    linear_combination w * drop
  | z =>
    let f : PhysicalFace (L := L) := ⟨a.face,a.legal⟩
    obtain ⟨j,drop⟩ := face_boundary_count_drop hL s.val.1 f
    refine ⟨j,?_⟩
    have fst : (updateSyndrome hL a s).val.1 = s.val.1 + boundaryFace f.val := by
      simp [updateSyndrome,singleFaceSyndromeDelta,kind,f]
    have snd : (updateSyndrome hL a s).val.2 = s.val.2 := by
      simp [updateSyndrome,singleFaceSyndromeDelta,kind]
    rw [fst,snd]
    linear_combination w * drop

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureBohrFloor

-- P1 SOURCE PaperA.NativeLowTemperatureDistance block
/-
module

public import PaperA.NativeLowTemperatureMembraneCuts
public import PaperA.NativeProtectionIntegerComponent

/-! A closed physical two-chain with a nonzero torus class has at
least `L^2` faces. The proof uses all translated coordinate cuts. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.Relay.Scan
open PaperA.PauliQuotient

variable {L : ℕ} [NeZero L]

theorem closed_chain_coefficient_translation (C : TwoChain L)
    (closed : d 4 C.val = 0) (I : MembraneDirection) (s : Vertex L) :
    (torusP 4 (recode (shiftWordEquiv s) C.val)) (membraneRepresentative I.val) =
      (torusP 4 C.val) (membraneRepresentative I.val) := by
  let R : Map (Word L 4) (Word L 4) := recode (shiftWordEquiv s)
  let P := torusP 4 C.val
  have hg : P ∈ grade 2 := torusP_grade_of_cycle C.property closed
  have hp : d 4 P = 0 := torusP_cycle _ _
  have proj : torusP 4 (R C.val) = torusP 4 (R P) := by
    obtain ⟨g,gg,hd⟩ := (torusP_eq_iff_boundary_of_cycles C.property hg closed hp).mp
      (torusP_idempotent_of_cycle closed).symm
    have hc : d 4 (R C.val) = 0 := by
      change d 4 (recode (shiftWordEquiv s) C.val) = 0
      rw [← shiftWordEquiv_d,closed,map_zero]
    have hP : d 4 (R P) = 0 := by
      change d 4 (recode (shiftWordEquiv s) P) = 0
      rw [← shiftWordEquiv_d,hp,map_zero]
    apply (torusP_eq_iff_boundary_of_cycles (shift_native_grade s C.property)
      (shift_native_grade s hg) hc hP).mpr
    refine ⟨R g,shift_native_grade s gg,?_⟩
    change d 4 (recode (shiftWordEquiv s) g) = R C.val + R P
    rw [← shiftWordEquiv_d,hd,map_add]
  change (torusP 4 (R C.val)) (membraneRepresentative I.val) = _
  rw [proj,show P = _ from torusP_twoChain_expansion C.val C.property]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply]
  have entry (J : MembraneDirection) :
      (torusP 4 (R (coordinateMembraneClass (L := L) J))) (membraneRepresentative I.val) =
        if I = J then 1 else 0 := shifted_coordinateMembraneClass_coefficient I J s
  simp only [entry]
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ h
    simp [Ne.symm h]
  · simp

theorem closed_chain_support_ge_of_coordinate (C : TwoChain L) (closed : d 4 C.val = 0)
    (I : MembraneDirection) (detected : (torusP 4 C.val) (membraneRepresentative I.val) ≠ 0) :
    L^2 ≤ C.val.support.card := by
  let shift (a : ↥I.val → Fin L) : Vertex L :=
    fun i => if hi : i ∈ I.val then closingCoordinate - a ⟨i,hi⟩ else 0
  have realize (a : ↥I.val → Fin L) :
      ∃ v ∈ C.val.support, ∀ i : ↥I.val, baseOf v i = a i := by
    let s := shift a
    let c := recode (shiftWordEquiv s) C.val
    have nz : ((doubleCutFaces I c).card : ZMod 2) ≠ 0 := by
      rw [← membrane_coefficient_eq_doubleCut]
      exact (closed_chain_coefficient_translation C closed I s).trans_ne detected
    have ne : (doubleCutFaces I c).Nonempty := by
      by_contra hn
      have empty := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [empty] at nz
    obtain ⟨v,hv⟩ := ne
    obtain ⟨hvc,hdir,hclose⟩ := Finset.mem_filter.mp hv
    have carrier : c.support = C.val.support.image (shiftWordEquiv s) :=
      Finsupp.mapDomain_support_of_injective (shiftWordEquiv s).injective _
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (carrier ▸ hvc)
    refine ⟨w,hw,?_⟩
    intro i
    have active : activeTile (tiles (shiftWordEquiv s w) i.val) = true :=
      (Finset.mem_filter.mp (hdir.symm ▸ i.property : i.val ∈ dirs (shiftWordEquiv s w))).2
    cases eq : tiles (shiftWordEquiv s w) i.val with
    | vertex x => simp [eq,activeTile] at active
    | edge x =>
      have hlast := edge_closes_of_usesClosingEdges hclose eq
      have hx : x = closingCoordinate := Fin.ext (by
        change x.val = L-1
        omega)
      have hbase : baseOf (shiftWordEquiv s w) i.val = closingCoordinate := by simp [baseOf,eq,coord,hx]
      rw [base_shiftWordEquiv] at hbase
      have hs : s i.val = closingCoordinate - a i := by simp [s,shift,i.property]
      rw [hs] at hbase
      have target : a i + (closingCoordinate - a i) = (closingCoordinate (L := L)) := by abel
      exact add_right_cancel (hbase.trans target.symm)
  choose select hs hcoord using realize
  let embed (a : ↥I.val → Fin L) : ↥C.val.support := ⟨select a,hs a⟩
  have inj : Function.Injective embed := by
    intro a b h
    have hEq : select a = select b := congrArg Subtype.val h
    funext i
    rw [← hcoord a i,hEq,hcoord b i]
  simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,I.property] using
    Fintype.card_le_of_injective embed inj

theorem sectorClass_zero_of_small_closed_chain (C : TwoChain L) (closed : d 4 C.val = 0)
    (small : C.val.support.card < L^2) : sectorClass C = 0 := by
  have no_coordinates (I : MembraneDirection) :
      (torusP 4 C.val) (membraneRepresentative I.val) = 0 := by
    by_contra detected
    exact (not_le_of_gt small) (closed_chain_support_ge_of_coordinate C closed I detected)
  have project_zero : torusP 4 C.val = 0 := by
    rw [torusP_twoChain_expansion C.val C.property]
    apply Finset.sum_eq_zero
    intro I _
    rw [no_coordinates,zero_smul]
  obtain ⟨g,hg,hd⟩ := (torusP_eq_iff_boundary_of_cycles C.property
    (Submodule.zero_mem (grade 2)) closed (map_zero _)).mp (project_zero.trans (map_zero _).symm)
  rw [add_zero] at hd
  have same : C = (⟨d 4 g,d_grade hg⟩ : TwoChain L) := Subtype.ext hd.symm
  rw [same]
  exact sectorClass_cube_boundary ⟨g,hg⟩

theorem legalFaceClass_zero_of_small_closed (hL : 5 ≤ L) (F : FC L)
    (legal : ∀ f ∈ F.support, legalFace f) (closed : boundary₂ F = 0)
    (small : F.support.card < L^2) : PaperA.CompletePauliLift.legalFaceClass hL F legal = 0 := by
  apply sectorClass_zero_of_small_closed_chain
  · change d 4 (recode faceKey F) = 0
    rw [d_faces F legal,closed,map_zero]
  · change (recode faceKey F).support.card < L^2
    exact ((Finset.card_le_card (Finsupp.mapDomain_support : (recode faceKey F).support ⊆
      F.support.image faceKey)).trans Finset.card_image_le).trans_lt small

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureDistance

-- P1 SOURCE PaperA.NativeLowTemperatureErasure block
/-
module

public import PaperA.NativeExplicitLowTemperature
public import PaperA.LocalAgreement

/-! Legal occupied witnesses can be deleted in the original Gibbs space.
A counted covering family gives the finite low-temperature mass bound. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Matrix symmDiff
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.CompletePauliLift PaperA.LocalAgreement PaperA.NativePauli PaperA.DiamondNorm
open PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.Relay PaperA.LogicalFiber
open PaperA.ThermalFrameBridge PaperA.PauliQuotient

variable {L : ℕ} [NeZero L]

def containsWitness (u s : Syndrome (L := L)) : Prop :=
  u.val.1.support ⊆ s.val.1.support ∧ u.val.2.support ⊆ s.val.2.support

def witnessLength (u : Syndrome (L := L)) : ℕ :=
  u.val.1.support.card + u.val.2.support.card

private theorem support_add_of_containment {s u : EC L} (h : u.support ⊆ s.support) :
    (s+u).support = s.support \ u.support := by
  rw [support_add_symmDiff]
  ext a
  simp only [Finset.mem_symmDiff,Finset.mem_sdiff]
  exact ⟨fun ha => ha.elim id fun hu => (hu.2 (h hu.1)).elim, Or.inl⟩

theorem syndromeEnergy_delete_witness
    (wX wZ : Edge (Fin L) → ℝ) (u s : Syndrome (L := L))
    (h : containsWitness u s) :
    syndromeEnergy wX wZ (addSyndromes s u) + syndromeEnergy wX wZ u = syndromeEnergy wX wZ s := by
  unfold syndromeEnergy
  change (∑ e ∈ (s.val.1+u.val.1).support, wX e) + (∑ e ∈ (s.val.2+u.val.2).support, wZ e) +
    ((∑ e ∈ u.val.1.support, wX e) + (∑ e ∈ u.val.2.support, wZ e)) =
      (∑ e ∈ s.val.1.support, wX e) + (∑ e ∈ s.val.2.support, wZ e)
  rw [support_add_of_containment h.1,support_add_of_containment h.2]
  calc
    _ = ((∑ e ∈ s.val.1.support \ u.val.1.support, wX e) + ∑ e ∈ u.val.1.support, wX e) +
        ((∑ e ∈ s.val.2.support \ u.val.2.support, wZ e) + ∑ e ∈ u.val.2.support, wZ e) := by abel
    _ = _ := by rw [Finset.sum_sdiff h.1,Finset.sum_sdiff h.2]

theorem syndromeEventMass_le_exp_of_legal_witness
    (wX wZ : Edge (Fin L) → ℝ) (u : Syndrome (L := L)) :
    syndromeEventMass wX wZ (containsWitness u) ≤ Real.exp (-syndromeEnergy wX wZ u) := by
  let π := syndromeGibbsWeight wX wZ
  let erase (s : Syndrome (L := L)) := addSyndromes s u
  let U := Finset.univ.filter (containsWitness u)
  have erase_inj : Function.Injective erase := by
    intro s t h
    apply Subtype.ext
    have hv := congrArg Subtype.val h
    change s.val + u.val = t.val + u.val at hv
    exact add_right_cancel hv
  have ratio (s : Syndrome (L := L)) (hs : s ∈ U) :
      π s = Real.exp (-syndromeEnergy wX wZ u) * π (erase s) := by
    have energy := syndromeEnergy_delete_witness wX wZ u s ((Finset.mem_filter.mp hs).2)
    unfold π syndromeGibbsWeight gibbsWeight
    rw [← energy,neg_add,Real.exp_add]
    ring
  have hU : ∑ s ∈ U, π (erase s) ≤ 1 := by
    rw [← Finset.sum_image (s := U) (f := π) erase_inj.injOn]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun s _ _ => (syndromeGibbsLaw wX wZ).weight_nonneg s)).trans_eq (syndromeGibbsLaw wX wZ).normalized
  unfold syndromeEventMass
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  change (∑ s ∈ U, π s) ≤ _
  rw [Finset.sum_congr rfl ratio,← Finset.mul_sum]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (Real.exp_pos _).le

theorem syndromeEnergy_ge_length (wX wZ : Edge (Fin L) → ℝ)
    {w : ℝ} (hX : ∀ e, w ≤ wX e) (hZ : ∀ e, w ≤ wZ e)
    (u : Syndrome (L := L)) :
    w * (witnessLength u : ℝ) ≤ syndromeEnergy wX wZ u := by
  have hx := Finset.sum_le_sum (s := u.val.1.support) (fun e _ => hX e)
  have hz := Finset.sum_le_sum (s := u.val.2.support) (fun e _ => hZ e)
  unfold syndromeEnergy witnessLength
  push_cast
  rw [mul_add,mul_comm w (u.val.1.support.card : ℝ),mul_comm w (u.val.2.support.card : ℝ)]
  simpa only [Finset.sum_const,nsmul_eq_mul] using add_le_add hx hz

/-- All candidates are legal joint syndromes of the indicated length. -/
structure LowTemperatureWitnessCover (L : ℕ) [NeZero L] (bad : Syndrome (L := L) → Prop) (N : ℕ) where
  count : Fin N → ℕ
  witness : ∀ j, Fin (count j) → Syndrome (L := L)
  length_eq : ∀ j u, witnessLength (witness j u) = 2*L+(j : ℕ)
  cover : ∀ s, bad s → ∃ j u, containsWitness (witness j u) s
  count_bound : ∀ j, (count j : ℝ) ≤
    10 * ((8 / 7 : ℝ) * (L : ℝ)^4)^5 * (((2*L+(j : ℕ) : ℕ) : ℝ)^4 * (7 : ℝ)^(2*L+(j : ℕ)))

theorem syndromeEventMass_le_counted_witness_tail
    (wX wZ : Edge (Fin L) → ℝ) {w : ℝ} (hX : ∀ e, w ≤ wX e) (hZ : ∀ e, w ≤ wZ e)
    {bad : Syndrome (L := L) → Prop} {N : ℕ} (C : LowTemperatureWitnessCover L bad N) :
    syndromeEventMass wX wZ bad ≤ 10 * ((8 / 7 : ℝ)*(L : ℝ)^4)^5 *
      ∑ j ∈ Finset.range N, (((2*L+j : ℕ) : ℝ)^4 * (7 * Real.exp (-w))^(2*L+j)) := by
  let c := 10 * ((8 / 7 : ℝ)*(L : ℝ)^4)^5
  let z := 7 * Real.exp (-w)
  let π := syndromeGibbsWeight wX wZ
  have indic (s : Syndrome (L := L)) :
      (if bad s then (1 : ℝ) else 0) ≤
        ∑ j : Fin N, ∑ u : Fin (C.count j), if containsWitness (C.witness j u) s then 1 else 0 := by
    have nonneg (j : Fin N) (u : Fin (C.count j)) :
        0 ≤ (if containsWitness (C.witness j u) s then (1 : ℝ) else 0) := by split <;> norm_num
    by_cases h : bad s
    · obtain ⟨j,u,hu⟩ := C.cover s h
      rw [if_pos h]
      have hOne : (if containsWitness (C.witness j u) s then (1 : ℝ) else 0) = 1 := if_pos hu
      calc
        1 = (if containsWitness (C.witness j u) s then (1 : ℝ) else 0) := hOne.symm
        _ ≤ ∑ u' : Fin (C.count j), if containsWitness (C.witness j u') s then 1 else 0 :=
          Finset.single_le_sum (fun u' _ => nonneg j u') (Finset.mem_univ u)
        _ ≤ _ := Finset.single_le_sum
          (f := fun j' : Fin N => ∑ u' : Fin (C.count j'), if containsWitness (C.witness j' u') s then 1 else 0)
          (fun j' _ => Finset.sum_nonneg fun u' _ => nonneg j' u') (Finset.mem_univ j)
    · rw [if_neg h]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun u _ => nonneg j u
  have cover_bound : syndromeEventMass wX wZ bad ≤
      ∑ j : Fin N, ∑ u : Fin (C.count j), syndromeEventMass wX wZ (containsWitness (C.witness j u)) := by
    unfold syndromeEventMass
    change (∑ s, π s * (if bad s then 1 else 0)) ≤ _
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Syndrome (L := L))))
      (fun s _ => mul_le_mul_of_nonneg_left (indic s) ((syndromeGibbsLaw wX wZ).weight_nonneg s))
    refine h.trans_eq ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  refine cover_bound.trans ?_
  rw [Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro j _
  let k := 2*L+(j : ℕ)
  have hE (u : Fin (C.count j)) :
      syndromeEventMass wX wZ (containsWitness (C.witness j u)) ≤ (Real.exp (-w))^k := by
    refine (syndromeEventMass_le_exp_of_legal_witness wX wZ (C.witness j u)).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h := syndromeEnergy_ge_length wX wZ hX hZ (C.witness j u)
    rw [C.length_eq] at h
    change -(syndromeEnergy wX wZ (C.witness j u)) ≤ (k : ℝ) * (-w)
    linarith only [h, show (k : ℝ) = ((2*L+(j : ℕ) : ℕ) : ℝ) from rfl]
  calc
    _ ≤ ∑ _u : Fin (C.count j), (Real.exp (-w))^k := Finset.sum_le_sum fun u _ => hE u
    _ = (C.count j : ℝ) * (Real.exp (-w))^k := by simp
    _ ≤ (c * ((k : ℝ)^4 * (7 : ℝ)^k)) * (Real.exp (-w))^k :=
      mul_le_mul_of_nonneg_right (C.count_bound j) (by positivity)
    _ = _ := by
      change (c * ((k : ℝ)^4 * (7 : ℝ)^k)) * (Real.exp (-w))^k = c * ((k : ℝ)^4 * z^k)
      rw [show z = 7 * Real.exp (-w) from rfl,mul_pow]
      ring

theorem native_explicit_low_temperature_tail_of_legal_witnesses (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) {w : ℝ} (hw : Real.log 7 < w)
    (hX : ∀ e, w ≤ wX e) (hZ : ∀ e, w ≤ wZ e)
    (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (bad : Syndrome (L := L) → Prop)
    (support : ∀ s a, ¬ bad s →
      sectionIncrement hL (correctionRepresentative hL (canonicalR1BFullData hL)) s a = 0)
    {N : ℕ} (C : LowTemperatureWitnessCover L bad N) (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ rates.rate HLS R V t) - LinearMap.id) ≤
      min 2 (explicitLowTemperatureConstant w * rates.gamma0 * t * (L : ℝ)^28 *
        Real.exp (-2*(w - Real.log 7)*(L : ℝ))) :=
  native_explicit_low_temperature_tail_of_witness_count hL wX wZ hw rates HLS ha hs V hV hCode
    bad support N (syndromeEventMass_le_counted_witness_tail wX wZ hX hZ C) t ht


end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureErasure

-- P1 SOURCE PaperA.NativeLowTemperatureIncidentBudget block
/-
module

public import PaperA.NativeLowTemperaturePaperCover
public import PaperA.NativeLowTemperatureDistance
public import PaperA.NativeProtectionIntegerIncrement

/-! Cancel the unchanged null exterior of the canonical decoder and
reduce a one-face update to the area of its two incident fillings. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift PaperA.NativePauli PaperA.PauliQuotient
open PaperA.Relay PaperA.LogicalFiber PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.DiamondNorm
open scoped Matrix

variable {L : ℕ} [NeZero L]

def incidentSectorChain (s : EC L) (f : Face (Fin L)) : EC L :=
  componentGroupChain (faceIncidentRawComponents s f)

theorem incidentSectorChain_card (s : EC L) (f : Face (Fin L)) :
    (incidentSectorChain s f).support.card = ∑ C ∈ faceIncidentRawComponents s f, C.card := by
  let G := faceIncidentRawComponents s f
  have sub : G ⊆ allParts meet s.support := Finset.filter_subset _ _
  change (componentGroupChain G).support.card = _
  rw [componentGroupChain_eq_union sub,raw_edgeChain_support]
  exact Finset.card_biUnion (fun C hC D hD hne => raw_parts_disjoint (sub hC) (sub hD) hne)

theorem incidentSectorChain_add_exterior (s : EC L) (f : Face (Fin L)) :
    incidentSectorChain s f + componentGroupChain (faceExteriorRawComponents s f) = s := by
  unfold incidentSectorChain componentGroupChain faceIncidentRawComponents faceExteriorRawComponents
  rw [Finset.sum_filter_add_sum_filter_not]
  exact (sum_parts meet s.support atom).trans (support_edgeChain s)

theorem incidentSectorChain_update (s : EC L) (f : Face (Fin L)) :
    incidentSectorChain (s + boundaryFace f) f = incidentSectorChain s f + boundaryFace f := by
  have after := incidentSectorChain_add_exterior (s + boundaryFace f) f
  rw [← faceExteriorRawComponents_invariant s f] at after
  apply add_right_cancel (b := componentGroupChain (faceExteriorRawComponents s f))
  calc
    _ = s + boundaryFace f := after
    _ = _ := by rw [add_right_comm,incidentSectorChain_add_exterior]

private theorem decoder_remove_exterior (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L)))
    (s : EC L) (hs : FillableSector s) (f : Face (Fin L))
    (null : ∀ C ∈ faceExteriorRawComponents s f, componentZeroWinding C) :
    ∃ hi : FillableSector (incidentSectorChain s f),
      r1bFullSectorCorrection physicalEdgeOrder ord s hs =
        r1bFullSectorCorrection physicalEdgeOrder ord (incidentSectorChain s f) hi +
          ∑ C ∈ faceExteriorRawComponents s f, r1bSingletonFill ord C := by
  have sub : faceExteriorRawComponents s f ⊆ (allParts meet s.support).filter componentZeroWinding := by
    intro C hc
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,null C hc⟩
  letI : DecidableEq (Edge (Fin L)) := @LinearOrder.toDecidableEq _ physicalEdgeOrder
  have remain : faceIncidentRawComponents s f =
      allParts meet s.support \ faceExteriorRawComponents s f := by
    ext C
    simp only [faceIncidentRawComponents,faceExteriorRawComponents,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  simpa only [incidentSectorChain,remain] using
    r1bFullCorrection_remove_zero_components hL physicalEdgeOrder ord s hs (faceExteriorRawComponents s f) sub

private theorem face_add_legal {F G : FC L}
    (hF : ∀ p ∈ F.support, legalFace p) (hG : ∀ p ∈ G.support, legalFace p) :
    ∀ p ∈ (F+G).support, legalFace p := by
  intro p hp
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
  · exact hF p h
  · exact hG p h

private theorem face_atom_legal (f : PhysicalFace (L := L)) :
    ∀ p ∈ (atom f.val : FC L).support, legalFace p := by
  intro p hp
  have eq : p = f.val := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  exact eq.symm ▸ f.property

private theorem faceClass_of_add (hL : 5 ≤ L) {F G : FC L}
    (hF : ∀ p ∈ F.support, legalFace p) (hG : ∀ p ∈ G.support, legalFace p) :
    legalFaceClass hL (F+G) (face_add_legal hF hG) = legalFaceClass hL F hF + legalFaceClass hL G hG := by
  unfold legalFaceClass sectorClass
  rw [← map_add]
  congr 1
  apply Subtype.ext
  exact map_add (recode faceKey) F G

private theorem faceClass_of_eq (hL : 5 ≤ L) {F G : FC L} (eq : F = G)
    (hF : ∀ p ∈ F.support, legalFace p) (hG : ∀ p ∈ G.support, legalFace p) :
    legalFaceClass hL F hF = legalFaceClass hL G hG := by
  subst G
  rfl

private theorem card_face_add_le (F G : FC L) :
    (F+G).support.card ≤ F.support.card + G.support.card :=
  (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

private theorem local_residue_zero_of_area (hL : 5 ≤ L)
    (ord : LinearOrder (Face (Fin L))) (s : EC L) (f : PhysicalFace (L := L))
    (old : FillableSector (incidentSectorChain s f.val))
    (new : FillableSector (incidentSectorChain (s + boundaryFace f.val) f.val))
    (size : (r1bFullSectorCorrection physicalEdgeOrder ord (incidentSectorChain s f.val) old).support.card +
      (r1bFullSectorCorrection physicalEdgeOrder ord
        (incidentSectorChain (s + boundaryFace f.val) f.val) new).support.card + 1 < L^2) :
    let F := r1bFullSectorCorrection physicalEdgeOrder ord (incidentSectorChain s f.val) old
    let G := r1bFullSectorCorrection physicalEdgeOrder ord (incidentSectorChain (s + boundaryFace f.val) f.val) new
    legalFaceClass hL F (r1bFullSectorCorrection_fills hL _ _ _ old).1 +
      sectorClass (faceChain hL f) +
      legalFaceClass hL G (r1bFullSectorCorrection_fills hL _ _ _ new).1 = 0 := by
  let F := r1bFullSectorCorrection physicalEdgeOrder ord (incidentSectorChain s f.val) old
  let G := r1bFullSectorCorrection physicalEdgeOrder ord (incidentSectorChain (s + boundaryFace f.val) f.val) new
  have hF := r1bFullSectorCorrection_fills hL physicalEdgeOrder ord _ old
  have hG := r1bFullSectorCorrection_fills hL physicalEdgeOrder ord _ new
  let p : FC L := atom f.val
  have hp := face_atom_legal f
  have hcp : legalFaceClass hL p hp = sectorClass (faceChain hL f) := by
    unfold legalFaceClass faceChain
    congr 1
    apply Subtype.ext
    exact recode_atom faceKey f.val
  change legalFaceClass hL F hF.1 + sectorClass (faceChain hL f) + legalFaceClass hL G hG.1 = 0
  rw [← hcp,← faceClass_of_add hL hF.1 hp,← faceClass_of_add hL (face_add_legal hF.1 hp) hG.1]
  apply legalFaceClass_zero_of_small_closed
  · rw [map_add,map_add,hF.2,hG.2,incidentSectorChain_update]
    have one : boundary₂ (atom f.val) = boundaryFace f.val := by simp [boundary₂,atom]
    rw [one]
    exact ZModModule.add_self _
  · have hpCard : p.support.card ≤ 1 := by
      exact (Finset.card_le_card Finsupp.support_single_subset).trans_eq (Finset.card_singleton _)
    have hCard₁ := card_face_add_le F p
    have hCard₂ := card_face_add_le (F+p) G
    change F.support.card + G.support.card + 1 < L^2 at size
    change (F+p+G).support.card < L^2
    omega

/-- Only the areas of the incident fillings remain. The exterior
cancels even if the updated incident block contains winding components. -/
theorem full_sector_correction_safe_of_incident_area (hL : 5 ≤ L)
    (ord : LinearOrder (Face (Fin L))) (s : EC L) (f : PhysicalFace (L := L))
    (hs : FillableSector s) (ht : FillableSector (s + boundaryFace f.val))
    (null : ∀ C ∈ allParts meet s.support, componentZeroWinding C)
    (size : ∀ (old : FillableSector (incidentSectorChain s f.val))
        (new : FillableSector (incidentSectorChain (s + boundaryFace f.val) f.val)),
      (r1bFullSectorCorrection physicalEdgeOrder ord (incidentSectorChain s f.val) old).support.card +
      (r1bFullSectorCorrection physicalEdgeOrder ord
        (incidentSectorChain (s + boundaryFace f.val) f.val) new).support.card + 1 < L^2) :
    let F := r1bFullSectorCorrection physicalEdgeOrder ord s hs
    let G := r1bFullSectorCorrection physicalEdgeOrder ord (s + boundaryFace f.val) ht
    legalFaceClass hL F (r1bFullSectorCorrection_fills hL _ _ _ hs).1 +
      sectorClass (faceChain hL f) +
      legalFaceClass hL G (r1bFullSectorCorrection_fills hL _ _ _ ht).1 = 0 := by
  have hNullOld : ∀ C ∈ faceExteriorRawComponents s f.val, componentZeroWinding C :=
    fun C hC => null C (Finset.mem_filter.mp hC).1
  have extEq := faceExteriorRawComponents_invariant s f.val
  have hNullNew : ∀ C ∈ faceExteriorRawComponents (s + boundaryFace f.val) f.val, componentZeroWinding C := by
    rw [← extEq]
    exact hNullOld
  obtain ⟨hOld,splitOld⟩ := decoder_remove_exterior hL ord s hs f.val hNullOld
  obtain ⟨hNew,splitNew⟩ := decoder_remove_exterior hL ord _ ht f.val hNullNew
  let F := r1bFullSectorCorrection physicalEdgeOrder ord (incidentSectorChain s f.val) hOld
  let G := r1bFullSectorCorrection physicalEdgeOrder ord
    (incidentSectorChain (s + boundaryFace f.val) f.val) hNew
  let D := ∑ C ∈ faceExteriorRawComponents s f.val, r1bSingletonFill ord C
  have hD : ∀ p ∈ D.support, legalFace p := by
    let legal : Submodule (ZMod 2) (FC L) :=
      Finsupp.supported (ZMod 2) (ZMod 2) {p : Face (Fin L) | legalFace p}
    have h : D ∈ legal := Submodule.sum_mem _ (fun C hC =>
      (r1bSingletonFill_fills hL ord s hs (Finset.mem_filter.mp hC).1 (hNullOld C hC)).1)
    exact h
  let FF := r1bFullSectorCorrection physicalEdgeOrder ord s hs
  let GG := r1bFullSectorCorrection physicalEdgeOrder ord (s + boundaryFace f.val) ht
  have hf : FF = F+D := splitOld
  have hg : GG = G+D := by rw [← extEq] at splitNew; exact splitNew
  have legalF := (r1bFullSectorCorrection_fills hL physicalEdgeOrder ord _ hOld).1
  have legalG := (r1bFullSectorCorrection_fills hL physicalEdgeOrder ord _ hNew).1
  change legalFaceClass hL FF (r1bFullSectorCorrection_fills hL _ _ _ hs).1 +
      sectorClass (faceChain hL f) +
      legalFaceClass hL GG (r1bFullSectorCorrection_fills hL _ _ _ ht).1 = 0
  rw [faceClass_of_eq hL hf _ (face_add_legal legalF hD),
    faceClass_of_eq hL hg _ (face_add_legal legalG hD),
    faceClass_of_add hL legalF hD,faceClass_of_add hL legalG hD]
  let dClass := legalFaceClass hL D hD
  calc
    _ = (legalFaceClass hL F legalF + sectorClass (faceChain hL f) +
      legalFaceClass hL G legalG) + (dClass+dClass) := by dsimp only [dClass,F,G]; ac_rfl
    _ = _ := by
      rw [ZModModule.add_self,add_zero]
      exact local_residue_zero_of_area hL ord s f hOld hNew (size hOld hNew)

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureIncidentBudget

-- P1 SOURCE PaperA.NativeLowTemperatureLifetime block
/-
module

public import PaperA.NativeLowTemperaturePaperTail
public import PaperA.LowTemperatureCoefficient
public import PaperA.NativeProtectionReadout

/-! Initial-interval lifetimes for the fixed homogeneous thermal encoder.
The lower bound comes from the explicit tail. The upper endpoint uses
the native complete-KMS logical-fiber form. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped ENNReal Topology Matrix
open Filter PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.CompletePauliLift
open PaperA.DiamondNorm PaperA.AllDecoderConverse PaperA.Targets PaperA.PauliQuotient PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

structure NativeLowTemperatureData (hL : 5 ≤ L) where
  rates : SingleFaceKMSRates (L := L)
  lambShift : NativeOperator L
  lambShift_allowed : lambShift ∈ nativeStabilizerAlgebra hL
  lambShift_selfAdjoint : lambShiftᴴ = lambShift
  basis : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ
  basis_isometry : basisᴴ * basis = 1
  basis_code : nativeSyndromeProjector hL zeroSyndrome * basis = basis

abbrev NativeLowTemperatureFamily :=
  ∀ (w : ℝ) (L : ℕ) [NeZero L] (hL : 5 ≤ L), NativeLowTemperatureData hL

def nativeLowTemperatureEncoded (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) (w t : ℝ) :
    Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] NativeOperator L :=
  encodedEvolution hL (fun _ => w) (fun _ => w) F.rates.rate F.lambShift
    (canonicalR1BFullData hL) F.basis t

def nativeLowTemperatureRecovery (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) :
    Decoder (PhysicalConfig (L := L)) 64 :=
  nativePrescribedRecovery hL (canonicalR1BFullData hL) F.basis F.basis_isometry F.basis_code

def nativeLowTemperatureError (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (w : ℝ) (X : Readout) (t : ℝ) : ℝ :=
  match X with
  | .prescribed => diamondNorm ((nativeLowTemperatureRecovery hL F).val.comp
        (nativeLowTemperatureEncoded hL F w t) - LinearMap.id)
  | .optimal => optimalDecoderError 64 (nativeLowTemperatureEncoded hL F w t)

def nativeLowTemperatureLife (F : NativeLowTemperatureFamily) (w ε : ℝ)
    (X : Readout) (L : ℕ) : ℝ≥0∞ :=
  if hL : 5 ≤ L then
    letI : NeZero L := ⟨by omega⟩
    lifetime (nativeLowTemperatureError hL (F w L hL) w X) ε
  else 0

def nativeLowTemperatureGapBound (w g : ℝ) (L : ℕ) : ℝ :=
  (2*g/(L : ℝ)^2) * Real.exp (-2*w*((L : ℝ)+1))

def NativeHomogeneousFiberGap (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (w g : ℝ) : Prop :=
  ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
    nativeLowTemperatureGapBound w g L * weightedNormSq hL (fun _ => w) (fun _ => w) f ≤
      dirichletForm hL (fun _ => w) (fun _ => w) F.rates.rate f

theorem explicitLowTemperatureConstant_pos {w : ℝ} (hw : Real.log 7 < w) :
    0 < explicitLowTemperatureConstant w := by
  let z := 7 * Real.exp (-w)
  have hz : 0 < z := by dsimp [z]; positivity
  have zone : z < 1 := by
    have eq : z = Real.exp (Real.log 7 - w) := by
      unfold z
      rw [Real.exp_sub,Real.exp_log (by norm_num : (0 : ℝ) < 7),Real.exp_neg,div_eq_mul_inv]
    rw [eq,Real.exp_lt_one_iff]
    linarith
  change 0 < 3840 * (8 / 7 : ℝ)^5 * ((1+11*z+11*z^2+z^3)/(1-z)^5)
  have denom : 0 < 1-z := sub_pos.mpr zone
  positivity

theorem native_low_temperature_error_le_prescribed (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    (w : ℝ) (X : Readout) (t : ℝ) :
    nativeLowTemperatureError hL F w X t ≤ nativeLowTemperatureError hL F w .prescribed t := by
  cases X
  · exact le_rfl
  · unfold nativeLowTemperatureError optimalDecoderError
    apply ciInf_le _ (nativeLowTemperatureRecovery hL F)
    refine ⟨0,?_⟩
    rintro _ ⟨D,rfl⟩
    exact protectionDiamond_nonneg _

theorem native_low_temperature_lifetime_lower (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    {w ε : ℝ} (hw : Real.log 7 < w) (hε : 0 < ε) (X : Readout) :
    ENNReal.ofReal (ε * Real.exp (2*(w-Real.log 7)*(L : ℝ)) /
      (explicitLowTemperatureConstant w * F.rates.gamma0 * (L : ℝ)^28)) ≤
      lifetime (nativeLowTemperatureError hL F w X) ε := by
  let A := explicitLowTemperatureConstant w
  let K := A * F.rates.gamma0 * (L : ℝ)^28
  let exponent := 2*(w-Real.log 7)*(L : ℝ)
  let T := ε * Real.exp exponent / K
  have hA : 0 < A := explicitLowTemperatureConstant_pos hw
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hK : 0 < K := by dsimp [K]; positivity [F.rates.gamma0_pos]
  have hT : 0 ≤ T := by dsimp [T]; positivity
  change ENNReal.ofReal T ≤ _
  apply PaperA.GibbsRegional.lifetime_lower_of_interval_bound _ _ _ hT
  intro t ht
  have tail := native_explicit_low_temperature_tail hL (fun _ => w) (fun _ => w) hw
    (fun _ => le_rfl) (fun _ => le_rfl) F.rates F.lambShift F.lambShift_allowed
    F.lambShift_selfAdjoint F.basis F.basis_isometry F.basis_code t ht.1
  rw [show -2 * (w-Real.log 7) * (L : ℝ) = -exponent by dsimp [exponent]; ring] at tail
  have exactTail : nativeLowTemperatureError hL F w .prescribed t ≤ K*t*Real.exp (-exponent) := by
    change nativeLowTemperatureError hL F w .prescribed t ≤
      min 2 (A*F.rates.gamma0*t*(L : ℝ)^28*Real.exp (-exponent)) at tail
    dsimp [K]
    rw [mul_right_comm (A * F.rates.gamma0) _ t]
    exact tail.trans (min_le_right _ _)
  calc
    _ ≤ K*t*Real.exp (-exponent) :=
      (native_low_temperature_error_le_prescribed hL F w X t).trans exactTail
    _ ≤ K*T*Real.exp (-exponent) := by gcongr; exact ht.2
    _ = ε := by
      dsimp [T]
      rw [Real.exp_neg]
      field_simp [hK.ne', (Real.exp_pos exponent).ne']

theorem native_low_temperature_lifetime_upper_of_gap (hL : 5 ≤ L) (F : NativeLowTemperatureData hL)
    {w g ε : ℝ} (hg : 0 < g) (hε : admissible ε) (gap : NativeHomogeneousFiberGap hL F w g)
    (X : Readout) :
    lifetime (nativeLowTemperatureError hL F w X) ε ≤
      ENNReal.ofReal ((L : ℝ)^2 * Real.exp (2*w*((L : ℝ)+1)) / (2*g) *
        Real.log (Real.sqrt 4095 / (replacementThreshold - ε))) := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let gapLower := nativeLowTemperatureGapBound w g L
  have hgap : 0 < gapLower := by dsimp [gapLower,nativeLowTemperatureGapBound]; positivity
  have up : lifetime (nativeLowTemperatureError hL F w .optimal) ε ≤
      ENNReal.ofReal (Real.log (Real.sqrt 4095 / (replacementThreshold - ε)) / gapLower) :=
    native_optimalLifetime_le_of_fiberGap hL (fun _ => w) (fun _ => w) F.rates.rate
      F.rates.rate_nonneg F.rates.kms F.lambShift F.lambShift_allowed F.lambShift_selfAdjoint
      (canonicalR1BFullData hL) F.basis F.basis_isometry F.basis_code gapLower hgap gap ε hε.1 hε.2
  have monotone : lifetime (nativeLowTemperatureError hL F w X) ε ≤
      lifetime (nativeLowTemperatureError hL F w .optimal) ε := by
    cases X
    · unfold lifetime
      refine iSup_le fun T => iSup_le fun hT => iSup_le fun hgood => ?_
      apply le_iSup_of_le T
      apply le_iSup_of_le hT
      refine le_iSup_of_le ?_ le_rfl
      intro t ht
      exact (native_low_temperature_error_le_prescribed hL F w .optimal t).trans (hgood t ht)
    · exact le_rfl
  refine monotone.trans (up.trans_eq (congrArg ENNReal.ofReal ?_))
  dsimp [gapLower,nativeLowTemperatureGapBound]
  rw [show -2*w*((L : ℝ)+1) = -(2*w*((L : ℝ)+1)) by ring,Real.exp_neg]
  field_simp [hg.ne',hL'.ne',(Real.exp_pos (2*w*((L : ℝ)+1))).ne']

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureLifetime

-- P1 SOURCE PaperA.NativeLowTemperatureSheetEnergy block
/-
module

public import PaperA.NativeLowTemperatureSheetLabels
public import PaperA.NativeLowTemperatureBohrFloor

/-! The row-major boundary estimate bounds the energy rise of each
physical word prefix on every quotient background. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.CompletePauliLift

variable {L : ℕ} [NeZero L]

theorem sector_boundary_card_eq_word_boundary (hL : 5 ≤ L) (c : TwoChain L) :
    (sectorBoundary hL (sectorClass c)).support.card = (d 4 c.val).support.card := by
  let F := faceCoordinates c.val
  have vF := faceCoordinates_legal c.val
  have eq : recode edgeKey (boundary₂ F) = d 4 c.val := by
    rw [← d_faces F vF,face_roundtrip hL c.val c.property]
  have legal : ∀ e ∈ (boundary₂ F).support, legalEdge e := boundary₂_valid_of_faces vF
  have inj : Set.InjOn (edgeKey (L := L)) ↑(boundary₂ F).support :=
    fun e he f hf eq => key_injective hL (legal e he) (legal f hf) eq
  rw [sectorBoundary_class,← eq]
  change (boundary₂ F).support.card = ((boundary₂ F).mapDomain edgeKey).support.card
  rw [Finsupp.mapDomain_support_of_injOn _ inj,Finset.card_image_of_injOn inj]

theorem membrane_prefix_boundary_card (hL : 5 ≤ L) (j : SlabDirection) (n : ℕ) :
    (sectorBoundary hL (sectorClass (membranePrefixChain j n))).support.card ≤ 2*L+2 := by
  rw [sector_boundary_card_eq_word_boundary]
  change (d 4 (recode (axisWordEquiv (slabAxisFrame j)) (sheetPrefix membraneRoot n))).support.card ≤ _
  rw [← axisWordEquiv_d,axisWordEquiv_support,Finset.card_image_of_injective _ (axisWordEquiv _).injective]
  exact sheetPrefix_boundary_card membraneRoot rfl n

private theorem homogeneous_quotient_energy (hL : 5 ≤ L) (w : ℝ) (x : PauliClass L) :
    syndromeEnergy (fun _ => w) (fun _ => w) (syndrome hL x) =
      w * (((sectorBoundary hL x.1).support.card : ℝ) + (sectorBoundary hL x.2).support.card) :=
  homogeneous_syndrome_energy_counts w (syndrome hL x)

private theorem edge_support_card_add_le (c e : EC L) :
    (c+e).support.card ≤ c.support.card + e.support.card :=
  (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

theorem homogeneous_energy_rise_le (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w) (x y : PauliClass L) :
    syndromeEnergy (fun _ => w) (fun _ => w) (syndrome hL (x+y)) -
        syndromeEnergy (fun _ => w) (fun _ => w) (syndrome hL x) ≤
      w*(((sectorBoundary hL y.1).support.card : ℝ)+(sectorBoundary hL y.2).support.card) := by
  have bounds : (sectorBoundary hL (x+y).1).support.card +
        (sectorBoundary hL (x+y).2).support.card ≤
      (sectorBoundary hL x.1).support.card + (sectorBoundary hL x.2).support.card +
        ((sectorBoundary hL y.1).support.card + (sectorBoundary hL y.2).support.card) := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    have b₁ := edge_support_card_add_le (sectorBoundary hL x.1) (sectorBoundary hL y.1)
    have b₂ := edge_support_card_add_le (sectorBoundary hL x.2) (sectorBoundary hL y.2)
    omega
  have castBounds :
      ((sectorBoundary hL (x+y).1).support.card : ℝ) + (sectorBoundary hL (x+y).2).support.card ≤
      (sectorBoundary hL x.1).support.card + (sectorBoundary hL x.2).support.card +
        ((sectorBoundary hL y.1).support.card + (sectorBoundary hL y.2).support.card) := by
    exact_mod_cast bounds
  rw [homogeneous_quotient_energy,homogeneous_quotient_energy]
  have h := mul_le_mul_of_nonneg_left castBounds hw
  linarith

theorem membrane_prefix_energy_rise_le (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w)
    (j : SlabDirection) (n : ℕ) (x : PauliClass L) :
    syndromeEnergy (fun _ => w) (fun _ => w)
        (syndrome hL (x+faceWordPrefix hL (membraneLabel hL j) n)) -
      syndromeEnergy (fun _ => w) (fun _ => w) (syndrome hL x) ≤ 2*w*((L : ℝ)+1) := by
  rw [membrane_word_prefix]
  have count : ((sectorBoundary hL (sectorClass (membranePrefixChain j n))).support.card : ℝ) ≤
      2*(L : ℝ)+2 := by
    exact_mod_cast membrane_prefix_boundary_card hL j n
  have rise := homogeneous_energy_rise_le hL w hw x (placeMembraneChain j (membranePrefixChain j n))
  have small := mul_le_mul_of_nonneg_left count hw
  cases j with
  | inl I =>
    change _ ≤ w * (((sectorBoundary hL (sectorClass (membranePrefixChain (.inl I) n))).support.card : ℝ) +
      (sectorBoundary hL 0).support.card) at rise
    simp only [map_zero,Finsupp.support_zero,Finset.card_empty,Nat.cast_zero,add_zero] at rise
    linarith
  | inr I =>
    change _ ≤ w * ((↑(sectorBoundary hL 0).support.card : ℝ) +
      (sectorBoundary hL (sectorClass (membranePrefixChain (.inr I) n))).support.card) at rise
    simp only [map_zero,Finsupp.support_zero,Finset.card_empty,Nat.cast_zero,zero_add] at rise
    linarith

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureSheetEnergy

-- P1 SOURCE PaperA.NativeLowTemperatureSheetLabels block
/-
module

public import PaperA.NativeLowTemperatureSheetPrefixes
public import PaperA.PauliSlabSheet

/-! The row-major words use the original physical single-face couplings.
Their twelve sheets have pairwise disjoint lists of coupling labels. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.ThermalDynamics PaperA.NativePauli
open PaperA.PauliQuotient PaperA.PauliSlabScan PaperA.PauliSlabPotential
open PaperA.LogicalFiber PaperA.LogicalSignDecomposition

variable {L : ℕ} [NeZero L]

def membraneRoot : Word L 2 := (vertex 0, vertex 0, ())

def framedSheetFaceWord (j : SlabDirection) (n : ℕ) : Word L 4 :=
  axisWordEquiv (slabAxisFrame j) (sheetFaceWord membraneRoot n)

private theorem tangent_pair (j : SlabDirection) :
    {slabAxisFrame j 0,slabAxisFrame j 1} = (tangentDirection j).val := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact slabAxisFrame_tangent j 0
    · rw [Finset.mem_singleton] at hi
      rw [hi]
      exact slabAxisFrame_tangent j 1
  · rw [(tangentDirection j).property,Finset.card_pair]
    intro h
    exact (by decide : (0 : Axis) ≠ 1) ((slabAxisFrame j).injective h)

theorem framed_sheet_face_dirs (j : SlabDirection) (n : ℕ) :
    dirs (framedSheetFaceWord (L := L) j n) = (tangentDirection j).val := by
  rw [← tangent_pair]
  ext i
  obtain ⟨i,rfl⟩ := (slabAxisFrame j).surjective i
  simp only [dirs,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton,Equiv.apply_eq_iff_eq]
  rw [framedSheetFaceWord,axisWordEquiv_tiles (slabAxisFrame j) _ i]
  fin_cases i
  · change true = true ↔ (0 : Axis) = 0 ∨ (0 : Axis) = 1
    decide
  · change true = true ↔ (1 : Axis) = 0 ∨ (1 : Axis) = 1
    decide
  · change false = true ↔ (2 : Axis) = 0 ∨ (2 : Axis) = 1
    decide
  · change false = true ↔ (3 : Axis) = 0 ∨ (3 : Axis) = 1
    decide

theorem framed_sheet_face_degree (j : SlabDirection) (n : ℕ) :
    degree (framedSheetFaceWord (L := L) j n) = 2 := by
  rw [degree_dirs,framed_sheet_face_dirs]
  exact (tangentDirection j).property

theorem framed_sheet_face_atom_grade (j : SlabDirection) (n : ℕ) :
    (atom (framedSheetFaceWord (L := L) j n)) ∈ grade 2 := by
  intro v hv
  have eq := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
  subst v
  exact framed_sheet_face_degree j n

def membranePhysicalFace (hL : 5 ≤ L) (j : SlabDirection) (n : ℕ) : PhysicalFace (L := L) :=
  let h := every_face hL (framedSheetFaceWord j n) (framed_sheet_face_degree j n)
  ⟨h.choose,h.choose_spec.1⟩

theorem membranePhysicalFace_key (hL : 5 ≤ L) (j : SlabDirection) (n : ℕ) :
    faceKey (membranePhysicalFace hL j n).val = framedSheetFaceWord j n :=
  (every_face hL (framedSheetFaceWord j n) (framed_sheet_face_degree j n)).choose_spec.2

def membraneLabel (hL : 5 ≤ L) (j : SlabDirection) (n : ℕ) : SingleFaceLabel L :=
  let p := membranePhysicalFace hL j n
  match j with
  | .inl _ => ⟨.z,p.val,p.property⟩
  | .inr _ =>
    let f := dualToPhysicalFace hL p
    ⟨.x,f.val,f.property⟩

theorem membraneLabel_kind (hL : 5 ≤ L) (j : SlabDirection) (n : ℕ) :
    (membraneLabel hL j n).kind = slabKind j := by cases j <;> rfl

private theorem membranePhysicalFace_of_label_eq (hL : 5 ≤ L) {j k : SlabDirection} {i l : ℕ}
    (eq : membraneLabel (L := L) hL j i = membraneLabel hL k l) :
    membranePhysicalFace hL j i = membranePhysicalFace hL k l := by
  have typ := congrArg SingleFaceLabel.kind eq
  have face := congrArg SingleFaceLabel.face eq
  cases j <;> cases k
  · exact Subtype.ext face
  · exact (PauliKind.noConfusion typ)
  · exact (PauliKind.noConfusion typ)
  · apply (dualToPhysicalFace hL).injective
    exact Subtype.ext face

theorem membraneLabel_unique (hL : 5 ≤ L) (j k : SlabDirection) (i l : ℕ)
    (hi : i < L^2) (hl : l < L^2) (eq : membraneLabel hL j i = membraneLabel hL k l) :
    j = k ∧ i = l := by
  have typ := congrArg SingleFaceLabel.kind eq
  rw [membraneLabel_kind,membraneLabel_kind] at typ
  have faceEq := membranePhysicalFace_of_label_eq hL eq
  have words := congrArg (fun p : PhysicalFace (L := L) => faceKey p.val) faceEq
  simp only [membranePhysicalFace_key] at words
  have dirsEq := congrArg dirs words
  rw [framed_sheet_face_dirs,framed_sheet_face_dirs] at dirsEq
  have jEq : j = k := by
    have I : tangentDirection j = tangentDirection k := Subtype.ext dirsEq
    cases j <;> cases k <;> simp_all [slabKind,tangentDirection]
  subst k
  have basic := (axisWordEquiv (slabAxisFrame j)).injective words
  have row : ((i/L : ℕ) : Fin L) = ((l/L : ℕ) : Fin L) := by
    have r := congrArg (fun z : Word L 4 => z.1) basic
    exact Tile.edge.inj r
  have col : ((i%L : ℕ) : Fin L) = ((l%L : ℕ) : Fin L) := by
    have r := congrArg (fun z : Word L 4 => z.2.1) basic
    exact Tile.edge.inj r
  have pos : 0 < L := by omega
  have rowlt (x : ℕ) (hx : x < L^2) : x/L < L :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [← pow_two])
  have q := congrArg Fin.val row
  have r := congrArg Fin.val col
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt (rowlt i hi),Nat.mod_eq_of_lt (rowlt l hl)] at q
  simp only [Fin.val_natCast,Nat.mod_mod] at r
  refine ⟨rfl,?_⟩
  calc
    i = L*(i/L)+i%L := (Nat.div_add_mod i L).symm
    _ = L*(l/L)+l%L := by rw [q,r]
    _ = l := Nat.div_add_mod l L

def placeMembraneChain (j : SlabDirection) : TwoChain L →ₗ[ZMod 2] PauliClass L :=
  match j with
  | .inl _ => (LinearMap.inl (ZMod 2) (SectorClass L) (SectorClass L)).comp (cubeBoundaries L).mkQ
  | .inr _ => (LinearMap.inr (ZMod 2) (SectorClass L) (SectorClass L)).comp (cubeBoundaries L).mkQ

theorem membraneLabel_class (hL : 5 ≤ L) (j : SlabDirection) (n : ℕ) :
    labelClass hL (membraneLabel hL j n) =
      placeMembraneChain j
        ⟨atom (framedSheetFaceWord j n),framed_sheet_face_atom_grade j n⟩ := by
  have eq : faceChain hL (membranePhysicalFace hL j n) =
      (⟨atom (framedSheetFaceWord j n),framed_sheet_face_atom_grade j n⟩ : TwoChain L) :=
    Subtype.ext (congrArg atom (membranePhysicalFace_key hL j n))
  rw [← eq]
  cases j with
  | inl I => rfl
  | inr I =>
    let p := membranePhysicalFace hL (.inr I) n
    change (0,sectorClass (faceChain hL ((dualToPhysicalFace hL).symm (dualToPhysicalFace hL p)))) =
      (0,sectorClass (faceChain hL p))
    rw [(dualToPhysicalFace hL).symm_apply_apply]

def membranePrefixChain (j : SlabDirection) (n : ℕ) : TwoChain L := by
  refine ⟨recode (axisWordEquiv (slabAxisFrame j)) (sheetPrefix membraneRoot n),?_⟩
  rw [sheetPrefix_eq_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [recode_atom]
  exact framed_sheet_face_atom_grade j i

theorem membrane_word_prefix (hL : 5 ≤ L) (j : SlabDirection) (n : ℕ) :
    faceWordPrefix hL (membraneLabel hL j) n = placeMembraneChain j (membranePrefixChain j n) := by
  induction n with
  | zero =>
    have z : membranePrefixChain (L := L) j 0 = 0 := by
      apply Subtype.ext
      change recode (axisWordEquiv (slabAxisFrame j)) (sheetPrefix membraneRoot 0) = 0
      rw [sheetPrefix_zero,map_zero]
    simp [faceWordPrefix,z]
  | succ n ih =>
    let step : TwoChain L := ⟨atom (framedSheetFaceWord j n),framed_sheet_face_atom_grade j n⟩
    have eqStep : membranePrefixChain j (n+1) = membranePrefixChain j n + step := by
      apply Subtype.ext
      change recode (axisWordEquiv (slabAxisFrame j)) (sheetPrefix membraneRoot (n+1)) = _
      rw [sheetPrefix_succ,map_add,recode_atom]
      rfl
    have eqPrefix : faceWordPrefix hL (membraneLabel hL j) (n+1) =
        faceWordPrefix hL (membraneLabel hL j) n + labelClass hL (membraneLabel hL j n) := by
      rw [faceWordPrefix,Finset.sum_range_succ]
      rfl
    rw [eqPrefix,ih,membraneLabel_class hL j n,eqStep,map_add]

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureSheetLabels

-- P1 SOURCE PaperA.R1BGroupSize block
/-
module

public import PaperA.R1BMinimumGrouping

/-! A least-cardinality nonempty zero-sum subcollection in the four-bit
winding space has at most five components. -/

@[expose] public section
namespace PaperA.ThermalFrameBridge
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical

variable {I : Type*} [Fintype I] [LinearOrder I]

private theorem bestZeroGroup_no_proper_cycle (wind : I → Axis → ZMod 2) (T : Finset I)
    (hT : T.Nonempty) (h0 : groupWinding wind T = 0)
    (U : Finset I) (sub : U ⊆ bestZeroGroup wind T hT h0) (hne : U ≠ bestZeroGroup wind T hT h0)
    (hU : U.Nonempty) (hSum : groupWinding wind U = 0) : False := by
  let G := bestZeroGroup wind T hT h0
  have gSpec := bestZeroGroup_spec wind T hT h0
  have hcard : U.card < G.card := Finset.card_lt_card (lt_of_le_of_ne sub hne)
  have hMin : groupPreference G ≤ groupPreference U := gSpec.2 U ⟨sub.trans gSpec.1.1,hU,hSum⟩
  have hLt : groupPreference U < groupPreference G := by
    change Prod.Lex (· < ·) (· < ·) (U.card,U.sort) (G.card,G.sort)
    exact Prod.Lex.left _ _ hcard
  exact (not_lt_of_ge hMin) hLt

theorem bestZeroGroup_card_le_five (wind : I → Axis → ZMod 2) (T : Finset I)
    (hT : T.Nonempty) (h0 : groupWinding wind T = 0) :
    (bestZeroGroup wind T hT h0).card ≤ 5 := by
  let G := bestZeroGroup wind T hT h0
  have gSpec := bestZeroGroup_spec wind T hT h0
  obtain ⟨pivot,hp⟩ := gSpec.1.2.1
  let H := G.erase pivot
  let F (A : ↥H.powerset) := groupWinding wind A.val
  have inj : Function.Injective F := by
    intro A B h
    let U := A.val
    let V := B.val
    let S := (U \ V) ∪ (V \ U)
    have hU : U ⊆ H := Finset.mem_powerset.mp A.property
    have hV : V ⊆ H := Finset.mem_powerset.mp B.property
    have hsub : S ⊆ H := Finset.union_subset
      (Finset.sdiff_subset.trans hU) (Finset.sdiff_subset.trans hV)
    have hne : S ≠ G := by
      intro he
      have hh := hsub (show pivot ∈ S from he.symm ▸ hp)
      exact (Finset.notMem_erase pivot G) hh
    have cutU : U \ (U ∩ V) = U \ V := by
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      tauto
    have cutV : V \ (U ∩ V) = V \ U := by
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      tauto
    have hSumU := Finset.sum_sdiff (f := wind) (Finset.inter_subset_left : U ∩ V ⊆ U)
    have hSumV := Finset.sum_sdiff (f := wind) (Finset.inter_subset_right : U ∩ V ⊆ V)
    rw [cutU] at hSumU
    rw [cutV] at hSumV
    have hEq : groupWinding wind (U \ V) = groupWinding wind (V \ U) := by
      apply add_right_cancel (b := groupWinding wind (U ∩ V))
      exact hSumU.trans (h.trans hSumV.symm)
    have hDisj : Disjoint (U \ V) (V \ U) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
    have hZero : groupWinding wind S = 0 := by
      unfold groupWinding S
      rw [Finset.sum_union hDisj,show (∑ i ∈ U \ V, wind i) = ∑ i ∈ V \ U, wind i from hEq]
      exact ZModModule.add_self _
    have hEmpty : S = ∅ := by
      by_contra hn
      exact bestZeroGroup_no_proper_cycle wind T hT h0 S (hsub.trans (Finset.erase_subset _ _))
        hne (Finset.nonempty_iff_ne_empty.mpr hn) hZero
    apply Subtype.ext
    ext i
    change i ∈ U ↔ i ∈ V
    have hN : i ∉ S := by rw [hEmpty]; simp
    simp only [S,Finset.mem_union,Finset.mem_sdiff] at hN
    tauto
  have hm := Fintype.card_le_of_injective F inj
  have hcard : 2^H.card ≤ 16 := by
    rw [Fintype.card_coe,Finset.card_powerset] at hm
    simpa [Fintype.card_fun,Axis] using hm
  have hH : H.card ≤ 4 := by
    by_contra! h
    have hpw := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ H.card by omega)
    omega
  have hG : H.card = G.card - 1 := Finset.card_erase_of_mem hp
  change G.card ≤ 5
  omega

theorem minimumZeroGroups_card_le_five (wind : I → Axis → ZMod 2) (T : Finset I)
    (h0 : groupWinding wind T = 0) {U : Finset I} (hU : U ∈ minimumZeroGroups wind T h0) :
    U.card ≤ 5 := by
  by_cases hT : T.Nonempty
  · rw [minimumZeroGroups_step _ _ _ hT] at hU
    let G := bestZeroGroup wind T hT h0
    have hG := (bestZeroGroup_spec wind T hT h0).1
    rcases List.mem_cons.mp hU with he | hmem
    · exact he.symm ▸ bestZeroGroup_card_le_five wind T hT h0
    · exact minimumZeroGroups_card_le_five wind (T \ G) (remainder_zero _ _ _ h0 hG) hmem
  · rw [minimumZeroGroups,dite_eq_right hT] at hU
    exact (List.not_mem_nil hU).elim
termination_by T.card
decreasing_by
  have hpos := Finset.card_pos.mpr hG.2.1
  have hsub := Finset.card_le_card hG.1
  rw [Finset.card_sdiff_of_subset hG.1]
  omega

end
end PaperA.ThermalFrameBridge
-/
-- P1 END PaperA.R1BGroupSize

-- P1 SOURCE PaperA.RelayAlignedFillingBoxes block
/-
module

public import PaperA.RelayFillingBoxTransport
public import PaperA.RelayEndpointFillingClass

/-! Compare two projected box fillings using translated embeddings that
agree on their boundary cells and preserve the original torus projection. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry
open PaperA.PauliQuotient PaperA.Relay.Scan

variable {L P Q R : ℕ} [NeZero L] [NeZero P] [NeZero Q]

/-- A translated copy of the source box, represented by coordinates in the
larger period before modular reduction. -/
def translatedFillingBox {P R : ℕ} [NeZero R] (B : Axis → Arc P) (o : Axis → ℕ)
    (room : ∀ i, o i + (B i).width < R) : Axis → Arc R :=
  fun i => ⟨(o i : Fin R),(B i).width,by have := room i; omega⟩

private theorem translatedBox_inside [NeZero R] (hR : 5 ≤ R)
    (B : Axis → Arc P) (o : Axis → ℕ) (room : ∀ i, o i + (B i).width ≤ R-2)
    (i : Axis) (x : Fin R)
    (hx : (translatedFillingBox (R := R) B o (fun j => by have := room j; omega) i).contains x) :
    (integerLiftBox hR i).contains x := by
  let A := translatedFillingBox (R := R) B o (fun j => by have := room j; omega)
  change (x-(A i).start).val ≤ (B i).width at hx
  have hx' : x = (A i).start + ((x-(A i).start).val : Fin R) := by
    rw [Fin.cast_val_eq_self,add_sub_cancel]
  have hsum : (o i + (x-(A i).start).val) < R := by have := room i; omega
  change (x-0).val ≤ R-2
  rw [sub_zero]
  conv_lhs => rw [hx']
  change (((o i : Fin R) + ((x-(A i).start).val : Fin R)).val) ≤ R-2
  rw [← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt hsum]
  have hm := room i
  omega

/-- Boundary words with the same directions and the same translated
integer anchors agree in the common chart. -/
theorem projected_box_fillings_eq_of_bond_offsets (hL : 5 ≤ L)
    (p : L ∣ P) (q : L ∣ Q)
    (B : Axis → Arc P) (C : Axis → Arc Q)
    (F : TwoChain P) (H : TwoChain Q)
    (hF : F.val ∈ localChains B 2) (hH : H.val ∈ localChains C 2)
    (A : Finset (Bond L)) (v : Vertex L → Vertex P) (u : Vertex L → Vertex Q)
    (dF : d 4 F.val = ∑ e ∈ A, atom (native {(bondAnchor e).1} (v (bondAnchor e).2)))
    (dH : d 4 H.val = ∑ e ∈ A, atom (native {(bondAnchor e).1} (u (bondAnchor e).2)))
    (oP oQ : Axis → ℕ)
    (hBaseP : ∀ i, (oP i : Fin L) = reduceCoordinate (B i).start)
    (hBaseQ : ∀ i, (oQ i : Fin L) = reduceCoordinate (C i).start)
    (hAlign : ∀ e ∈ A, ∀ i, oP i + (v (bondAnchor e).2 i-(B i).start).val =
        oQ i + (u (bondAnchor e).2 i-(C i).start).val) :
    sectorClass (reduceTwoChain (L := L) F) = sectorClass (reduceTwoChain H) := by
  let M := (∑ i : Axis, ((oP i+(B i).width)+(oQ i+(C i).width))) + 2
  let R := L*M
  have hM : 2 ≤ M := by unfold M; omega
  have hR : 5 ≤ R := by unfold R; nlinarith
  have hR' : M ≤ R := by unfold R; nlinarith
  let : NeZero R := ⟨by omega⟩
  have mult : L ∣ R := ⟨M,rfl⟩
  have bounds (i : Axis) : (oP i+(B i).width)+(oQ i+(C i).width) ≤ R-2 := by
    have hsum := Finset.single_le_sum
      (f := fun j : Axis => (oP j+(B j).width)+(oQ j+(C j).width))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold M at hR'
    omega
  have roomP (i : Axis) : oP i + (B i).width ≤ R-2 := by have := bounds i; omega
  have roomQ (i : Axis) : oQ i + (C i).width ≤ R-2 := by have := bounds i; omega
  let BP := translatedFillingBox (R := R) B oP (fun i => by have := roomP i; omega)
  let CQ := translatedFillingBox (R := R) C oQ (fun i => by have := roomQ i; omega)
  let FP := boxTransferTwoChain B BP F
  let HQ := boxTransferTwoChain C CQ H
  have inF : FP.val ∈ localChains (integerLiftBox hR) 2 :=
    localChains_mono_of_vertex_arcs BP _ (fun i => by change R-2+1<R; omega)
      (translatedBox_inside hR B oP roomP) (boxTransfer_local (B := B) (C := BP) (fun i => show (B i).width ≤ (BP i).width from le_rfl) hF)
  have inH : HQ.val ∈ localChains (integerLiftBox hR) 2 :=
    localChains_mono_of_vertex_arcs CQ _ (fun i => by change R-2+1<R; omega)
      (translatedBox_inside hR C oQ roomQ) (boxTransfer_local (B := C) (C := CQ) (fun i => show (C i).width ≤ (CQ i).width from le_rfl) hH)
  have dEq : d 4 FP.val = d 4 HQ.val := by
    change d 4 (recode (boxTransferWord B BP) F.val) = d 4 (recode (boxTransferWord C CQ) H.val)
    rw [← boxTransfer_d BP hF,← boxTransfer_d CQ hH,dF,dH,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro e he
    simp only [recode_atom,boxTransferWord_native]
    congr 2
    funext j
    change (oP j : Fin R) + ((v (bondAnchor e).2 j-(B j).start).val : Fin R) =
      (oQ j : Fin R) + ((u (bondAnchor e).2 j-(C j).start).val : Fin R)
    exact_mod_cast congrArg (fun n : ℕ => (n : Fin R)) (hAlign e he j)
  have hClass := reduced_local_fillings_class_eq (L := L) mult _ FP HQ inF inH dEq
  have baseP (i : Axis) : reduceCoordinate (L := L) (BP i).start = reduceCoordinate (B i).start := by
    change reduceCoordinate (L := L) (oP i : Fin R) = _
    rw [reduceCoordinate_natCast mult,hBaseP]
  have baseQ (i : Axis) : reduceCoordinate (L := L) (CQ i).start = reduceCoordinate (C i).start := by
    change reduceCoordinate (L := L) (oQ i : Fin R) = _
    rw [reduceCoordinate_natCast mult,hBaseQ]
  rw [show reduceTwoChain FP = reduceTwoChain (L := L) F from boxTransfer_reduces_twoChain p mult baseP F,
    show reduceTwoChain HQ = reduceTwoChain (L := L) H from boxTransfer_reduces_twoChain q mult baseQ H] at hClass
  exact hClass

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayAlignedFillingBoxes

-- P1 SOURCE PaperA.RelayEndpointComponentFilling block
/-
module

public import PaperA.RelayPhysicalCylinderGeometry
public import PaperA.RelayGoodEndpoints
public import PaperA.RelayScanSlotTransport

/-! Small occupied components at the two good endpoints admit cubical
fillings in a coordinate box around any one of their vertices. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Relay.Tube PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def endpointBox (a : Vertex L) (τ : ℕ) (short : 2*τ < L) : Axis → Arc L :=
  fun i => ⟨a i - (τ : Fin L),2*τ,short⟩

theorem endpointBox_contains (a v : Vertex L) {τ : ℕ} (short : 2*τ < L) (i : Axis) :
    (endpointBox a τ short i).contains (v i) ↔ coordDistance (a i) (v i) ≤ τ :=
  (coordDistance_le_iff_offset _ _ short).symm

theorem whole_component_inside_ball {S C : Finset (Bond L)} (whole : Whole (graph L) S C)
    {a : Vertex L} {e : Bond L} (he : e ∈ C) (root : Hits (graph L) {a} e) {τ : ℕ}
    (small : ¬Large (graph L) supDistance (τ+1) S) :
    ∀ f ∈ C, Inside (graph L) {v | supDistance a v ≤ τ} f := by
  intro f hf
  have hit : f ∈ touching (graph L) S {a} := touching_mono whole.subset
    (Finset.mem_filter.mpr ⟨hf,e,he,root,whole.connected e he f hf⟩)
  have absent := touching_endpoints (U := {a}) (W := {v | τ < supDistance a v}) (by
    intro u hu v reach hdist
    have eq : u = a := hu
    exact small ⟨a,v,hdist,eq ▸ reach⟩) hit
  exact ⟨Nat.le_of_not_gt (fun h => absent (.inl h)),Nat.le_of_not_gt (fun h => absent (.inr h))⟩

omit [NeZero L] in
theorem insideWord_fin4_iff_tiles (B : Axis → Arc L) (w : Grid.Word L 4) :
    insideWord B w ↔ ∀ i, insideTile (B i) (tiles w i) := by
  obtain ⟨a,b,c,e,⟨⟩⟩ := w
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
  · intro h
    exact ⟨h 0,h 1,h 2,h 3,trivial⟩

theorem bondMaskChain_local_of_endpoints (hL : 5 ≤ L) (B : Axis → Arc L)
    (gap : ∀ i, (B i).width + 1 < L) (C : Finset (Bond L))
    (inside : ∀ e ∈ C, Inside (graph L) {v | ∀ i, (B i).contains (v i)} e) :
    bondMaskChain C ∈ localChains B 1 := by
  intro w hw
  rw [bondMaskChain_support hL] at hw
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨a,b⟩ := physical_anchor_endpoints hL e (inside e he)
  change insideWord B (edgeKey e.val) ∧ degree (edgeKey e.val) = 1
  rw [edgeKey_bond_anchor hL]
  refine ⟨(insideWord_fin4_iff_tiles _ _).mpr ?_,by rw [degree_dirs,dirs_native,Finset.card_singleton]⟩
  intro i
  simp only [native,tiles_four,Finset.mem_singleton]
  by_cases axis : i = (bondAnchor e).1
  · rw [ite_eq_left axis]
    apply inside_arc_edge_of_ends _ (gap i) _ (a i)
    have h := b i
    simpa only [← axis,forwardVertex,Function.update_self] using h
  · exact ite_eq_right axis ▸ a i

theorem whole_component_box_local (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) {a : Vertex L} {e : Bond L} (he : e ∈ C)
    (root : Hits (graph L) {a} e) {τ : ℕ} (room : 2*τ+1 < L)
    (small : ¬Large (graph L) supDistance (τ+1) S) :
    bondMaskChain C ∈ localChains (endpointBox a τ (by omega)) 1 := by
  apply bondMaskChain_local_of_endpoints hL _ (fun _ => room)
  intro f hf
  apply (whole_component_inside_ball whole he root small f hf).mono
  intro v hv i
  exact (endpointBox_contains a v _ i).mpr
    ((Finset.le_sup (f := fun j : Axis => coordDistance (a j) (v j)) (Finset.mem_univ i)).trans hv)

def endpointComponentCentre (C : Finset (Bond L)) : Vertex L :=
  if h : C.Nonempty then (graph L).src h.choose else 0

theorem endpointComponentCentre_hits {C : Finset (Bond L)} (h : C.Nonempty) :
    ∃ e ∈ C, Hits (graph L) {endpointComponentCentre C} e := by
  refine ⟨h.choose,h.choose_spec,.inl ?_⟩
  rw [endpointComponentCentre,dite_eq_left h]
  rfl

def endpointComponentFilling (C : Finset (Bond L)) (τ : ℕ) (short : 2*τ < L) :
    Chain (Grid.Word L 4) := cone (endpointBox (endpointComponentCentre C) τ short) (bondMaskChain C)

theorem endpointComponentFilling_spec (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) (evenS : even (graph L) (edgeBits S)) {τ : ℕ}
    (room : 2*τ+1 < L) (small : ¬Large (graph L) supDistance (τ+1) S) :
    let a := endpointComponentCentre C
    let F := endpointComponentFilling C τ (by omega)
    F ∈ localChains (endpointBox a τ (by omega)) 2 ∧ d 4 F = bondMaskChain C := by
  obtain ⟨e,he,root⟩ := endpointComponentCentre_hits whole.nonempty
  exact box_exact _ (by decide : 0 < 1) _ (whole_component_box_local hL whole he root room small)
    (bondMaskChain_closed _ (boundary_of_closed_subset whole.subset whole.closed evenS))

theorem good_endpoints_small_even (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4*τ+2 < L) (gap : τ+2 < 3*lane.b) {u : LaneTuple lane}
    (dom : lane.densityDomain τ u) :
    let last := (lane.run (lane.M+2) u).1
    (even (graph L) (edgeBits u.1) ∧ ¬Large (graph L) supDistance (τ+1) u.1) ∧
      (even (graph L) (edgeBits last) ∧ ¬Large (graph L) supDistance (τ+1) last) := by
  let first : Fin (lane.M+2) := ⟨0,by omega⟩
  have atZero : lane.goodPairAt τ 0 (u.1,u.2 first) := dom.2.2.1 first
  simp only [Lane.goodPairAt,ite_true] at atZero
  obtain ⟨_,_,test⟩ := atZero
  have quiet := test.left
  change ¬Large (graph L) supDistance (τ+1) (u.1 \ ∅) at quiet
  have last := lane_run_has_types lane hL cut gap u ⟨dom.1,dom.2.1⟩ (lane.M+2) le_rfl
    (fun i _ => dom.2.2.1 i)
  exact ⟨⟨((physical_iff hL _).mp dom.1.1).1,by simpa only [Finset.sdiff_empty] using quiet⟩,
    ⟨((physical_iff hL _).mp last.1.1).1,dom.2.2.2⟩⟩

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayEndpointComponentFilling

-- P1 SOURCE PaperA.RelayEndpointFillingClass block
/-
module

public import PaperA.RelayEndpointComponentFilling
public import PaperA.IsingStaticLiftConsistency

/-! The endpoint boxes lift the actual seam-inclusive bonds to integer
coordinates. The filling class is independent of the vertex used as origin. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.StaticWinding PaperA.PauliQuotient
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

def boxLiftSheets (B : Axis → Arc L) (v : Vertex L) (i : Axis) : ℤ :=
  if (v i).val < (B i).start.val then 1 else 0

omit [NeZero L] in
theorem boxLift_coordinate (B : Axis → Arc L) (v : Vertex L) (i : Axis) :
    liftCoordinate (boxLiftSheets B) v i = ((B i).start.val : ℤ) + ((v i - (B i).start).val : ℤ) := by
  by_cases order : (B i).start ≤ v i
  · have leVal : (B i).start.val ≤ (v i).val := order
    rw [liftCoordinate,boxLiftSheets,ite_eq_right (not_lt_of_ge leVal),Fin.sub_val_of_le order]
    omega
  · have ltVal : (v i).val < (B i).start.val := Nat.lt_of_not_ge order
    rw [liftCoordinate,boxLiftSheets,ite_eq_left ltVal,Fin.val_sub,Nat.mod_eq_of_lt (by
      have := (B i).start.isLt
      omega)]
    omega

theorem arc_offset_succ_of_inside_edge (A : Arc L) (x : Fin L) (h : insideTile A (edge x)) :
    (x+1-A.start).val = (x-A.start).val + 1 := by
  change (x-A.start).val+1 ≤ A.width at h
  rw [show x+1-A.start = (x-A.start)+1 by abel]
  exact Fin.val_add_one_of_lt' (by have := A.width_lt; omega)

theorem boxLift_consistent (hL : 5 ≤ L) (B : Axis → Arc L) (C : Finset (Bond L))
    (contained : bondMaskChain C ∈ localChains B 1) : ConsistentBondLift C (boxLiftSheets B) := by
  intro e he i
  let d := (bondAnchor e).1
  let v := (bondAnchor e).2
  have hw : edgeKey e.val ∈ (bondMaskChain C).support := by
    rw [bondMaskChain_support hL]
    exact Finset.mem_map.mpr ⟨e,he,rfl⟩
  have sides := (insideWord_fin4_iff_tiles B (edgeKey e.val)).mp (contained hw).1
  have moving : insideTile (B d) (edge (v d)) := by
    have same : d = (bondAnchor e).1 := rfl
    simpa only [edgeKey_bond_anchor hL, native, tiles_four, Finset.mem_singleton, ite_eq_left same] using sides d
  change liftCoordinate (boxLiftSheets B) (forwardVertex d v) i -
    liftCoordinate (boxLiftSheets B) v i = if i = d then 1 else 0
  by_cases eq : i = d
  · subst i
    simp only [boxLift_coordinate,forwardVertex,Function.update_self,ite_true]
    rw [arc_offset_succ_of_inside_edge _ _ moving]
    push_cast
    ring
  · simp only [boxLift_coordinate,forwardVertex,Function.update_of_ne eq,ite_eq_right eq,sub_self]

theorem whole_component_consistent_lift (hL : 5 ≤ L) {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) {τ : ℕ} (room : 2*τ+1 < L)
    (small : ¬Large (graph L) supDistance (τ+1) S) :
    ConsistentBondLift C (boxLiftSheets (endpointBox (endpointComponentCentre C) τ (by omega))) := by
  obtain ⟨e,he,root⟩ := endpointComponentCentre_hits whole.nonempty
  exact boxLift_consistent hL _ C (whole_component_box_local hL whole he root room small)

theorem localChains_mono_of_vertex_arcs (A B : Axis → Arc L) {q : ℕ}
    (room : ∀ i, (B i).width + 1 < L)
    (incl : ∀ i x, (A i).contains x → (B i).contains x) : localChains A q ≤ localChains B q := by
  intro C hc w hw
  have all := (insideWord_fin4_iff_tiles A w).mp (hc hw).1
  refine ⟨(insideWord_fin4_iff_tiles B w).mpr (fun i => ?_), (hc hw).2⟩
  have atI := all i
  cases h : tiles w i with
  | vertex x =>
    have hvLocal : insideTile (A i) (vertex x) := h ▸ atI
    exact incl i x hvLocal
  | edge x =>
    have a : insideTile (A i) (edge x) := h ▸ atI
    have lower : (A i).contains x := by
      change (x-(A i).start).val+1 ≤ (A i).width at a
      change (x-(A i).start).val ≤ (A i).width
      omega
    have upper : (A i).contains (x+1) := by
      change (x+1-(A i).start).val ≤ (A i).width
      rw [arc_offset_succ_of_inside_edge _ _ a]
      exact a
    exact inside_arc_edge_of_ends _ (room i) _ (incl i x lower) (incl i (x+1) upper)

theorem sectorClass_eq_of_common_box (B : Axis → Arc L) (F G : TwoChain L)
    (hF : F.val ∈ localChains B 2) (hG : G.val ∈ localChains B 2)
    (same : d 4 F.val = d 4 G.val) : sectorClass F = sectorClass G := by
  have localSum : (F+G : TwoChain L).val ∈ localChains B 2 := Submodule.add_mem _ hF hG
  have cycle : d 4 (F+G : TwoChain L).val = 0 := by
    change d 4 (F.val+G.val) = 0
    rw [map_add,same,ZModModule.add_self]
  obtain ⟨support,bound⟩ := box_exact B (by decide : 0 < 2) _ localSum cycle
  let H : ↥(grade (L := L) (n := 4) 3) := ⟨cone B (F+G : TwoChain L).val,fun _ h => (support h).2⟩
  have eq : F + G = (⟨d 4 H.val,d_grade H.property⟩ : TwoChain L) := Subtype.ext bound.symm
  have zero : sectorClass F + sectorClass G = 0 := by
    change (cubeBoundaries L).mkQ F + (cubeBoundaries L).mkQ G = 0
    rw [← map_add,eq]
    exact sectorClass_cube_boundary H
  exact (add_eq_zero_iff_eq_neg.mp zero).trans (ZModModule.neg_eq_self _)

theorem endpointBox_filling_class_unique {S C : Finset (Bond L)}
    (whole : Whole (graph L) S C) {a b : Vertex L} {e f : Bond L} (he : e ∈ C) (hf : f ∈ C)
    (ha : Hits (graph L) {a} e) (hb : Hits (graph L) {b} f) {τ : ℕ}
    (room : 4*τ+2 < L) (small : ¬Large (graph L) supDistance (τ+1) S) (F G : TwoChain L)
    (hF : F.val ∈ localChains (endpointBox a τ (by omega)) 2)
    (hG : G.val ∈ localChains (endpointBox b τ (by omega)) 2)
    (same : d 4 F.val = d 4 G.val) : sectorClass F = sectorClass G := by
  let B := endpointBox a (2*τ) (by omega)
  have near := whole_component_inside_ball whole he ha small f hf
  have close : supDistance a b ≤ τ := by
    rcases hb with atS | atD
    · exact (Set.mem_singleton_iff.mp atS) ▸ near.1
    · exact (Set.mem_singleton_iff.mp atD) ▸ near.2
  have localF : F.val ∈ localChains B 2 := localChains_mono_of_vertex_arcs _ _ (fun _ => by
    change 2*(2*τ)+1 < L; omega) (fun i x contained => by
      have hx := (coordDistance_le_iff_offset (a i) x (by omega : 2*τ < L)).mpr contained
      exact (coordDistance_le_iff_offset (a i) x (by omega : 2*(2*τ) < L)).mp (hx.trans (by omega))) hF
  have localG : G.val ∈ localChains B 2 := localChains_mono_of_vertex_arcs _ _ (fun _ => by
    change 2*(2*τ)+1 < L; omega) (fun i x contained => by
      have hx := (coordDistance_le_iff_offset (b i) x (by omega : 2*τ < L)).mpr contained
      have hc : coordDistance (a i) (b i) ≤ τ :=
        (Finset.le_sup (f := fun j : Axis => coordDistance (a j) (b j)) (Finset.mem_univ i)).trans close
      exact (coordDistance_le_iff_offset (a i) x (by omega : 2*(2*τ) < L)).mp
        ((coordDistance_triangle (a i) (b i) x).trans (by omega))) hG
  exact sectorClass_eq_of_common_box _ F G localF localG same

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayEndpointFillingClass

-- P1 SOURCE PaperA.RelayParallelCutLift block
/-
module

public import PaperA.RelayTubeCutConnector

/-! Lift a transverse cut of two forward-shifted parallel tubes into
one rectangle, with true periodic coordinates at the cut. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Cubical
open PaperA.FK.Torus.IsingGeometry
open PaperA.Relay.Tube PaperA.Relay.Current PaperA.Relay.Marked PaperA.NativeCellGap

variable {L : ℕ} [NeZero L]

theorem cutEndpointSet_layer (i : Axis) (k : Fin L) (upper : Bool) (A : Finset (Bond L)) :
    ∀ v ∈ cutEndpointSet i k upper A, v i = if upper then k + 1 else k := by
  intro v hv
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
  have level : (bondAnchor e).2 i = k := (Finset.mem_filter.mp he).2.2
  cases upper <;> simp [cutEndpoint,forwardVertex,level]

theorem neighbourhood_tube_in_expanded {i : Axis} {a : Vertex L} {r h : ℕ} :
    neighbourhood (tube i r a) h ⊆ tube i (r + h) a := by
  rintro v ⟨u,hu,dist⟩ d hd
  have projection : coordDistance (u d) (v d) ≤ supDistance u v :=
    Finset.le_sup (f := fun j : Axis => coordDistance (u j) (v j)) (Finset.mem_univ _)
  exact (coordDistance_triangle (a d) (u d) (v d)).trans (Nat.add_le_add (hu d hd) (projection.trans dist))

def cutLiftBase (f : Directions) (layer : Fin L) (a : Vertex L) (r : ℕ) (j : Axis) : Fin L :=
  if j = 0 then layer else a (f.axes j) - (r : Fin L)

def cutLiftLow (f : Directions) (layer : Fin L) (a : Vertex L) (r : ℕ) : LiftedVertex :=
  fun j => (cutLiftBase f layer a r j).val

def cutLift (f : Directions) (layer : Fin L) (a : Vertex L) (r : ℕ) (v : Vertex L) :
    OrderedLiftedVertex :=
  toLex fun j => cutLiftLow f layer a r j + (v (f.axes j) - cutLiftBase f layer a r j).val

theorem cutLift_projects (f : Directions) (layer : Fin L) (a : Vertex L) (r : ℕ) (v : Vertex L) :
    projectOrderedVertex f.axes (cutLift f layer a r v) = v := by
  funext d
  obtain ⟨j,rfl⟩ := f.axes.surjective d
  rw [projectOrderedVertex,projectLiftedVertex_frame]
  change (((cutLiftBase f layer a r j).val + (v (f.axes j) - cutLiftBase f layer a r j).val : ℕ) : Fin L) = _
  simp only [Nat.cast_add,Fin.cast_val_eq_self,add_sub_cancel]

def cutLiftWidth (f : Directions) (r g : ℕ) (dir : Axis) (j : Axis) : ℕ :=
  if j = 0 then 0 else (if f.axes j = dir then g else 0) + 2 * r

theorem shifted_parallel_cut_lifts (f : Directions) (layer : Fin L) (a : Vertex L)
    {dir : Axis} (transverse : dir ≠ f.long) {r g : ℕ} (room : g + 2 * r < L) :
    let M := cutLift f layer a r
    let lo := cutLiftLow f layer a r
    let hi := fun j => lo j + cutLiftWidth f r g dir j
    (∀ j, hi j - lo j < L) ∧
      (∀ v ∈ tube f.long r a, v f.long = layer → LiftedInBox lo hi (M v)) ∧
      (∀ v ∈ tube f.long r (shift dir g a), v f.long = layer → LiftedInBox lo hi (M v)) ∧
      (∀ u ∈ tube f.long r a, u f.long = layer → ∀ v ∈ tube f.long r a, v f.long = layer →
        liftedManhattan (ofLex (M u)) (ofLex (M v)) ≤ 8 * r) ∧
      (∀ u ∈ tube f.long r (shift dir g a), u f.long = layer →
        ∀ v ∈ tube f.long r (shift dir g a), v f.long = layer →
          liftedManhattan (ofLex (M u)) (ofLex (M v)) ≤ 8 * r) ∧
      (∀ u ∈ tube f.long r a, u f.long = layer →
        ∀ v ∈ tube f.long r (shift dir g a), v f.long = layer →
          liftedManhattan (ofLex (M u)) (ofLex (M v)) ≤ g + 8 * r) := by
  intro M lo hi
  let step (j : Axis) : ℕ := if f.axes j = dir then g else 0
  have step_le (j : Axis) : step j ≤ g := by dsimp [step]; split <;> omega
  have relative (q : ℕ) (qfit : q ≤ g) (v : Vertex L)
      (tubeV : v ∈ tube f.long r (shift dir q a)) (level : v f.long = layer) (j : Axis) :
      let off := if f.axes j = dir then q else 0
      let pos := (ofLex (M v)) j
      lo j + off ≤ pos ∧ pos ≤ lo j + off + 2 * r := by
    intro off pos
    by_cases atLong : j = 0
    · subst j
      have no : f.axes 0 ≠ dir := Ne.symm transverse
      have lv : v (f.axes 0) = layer := level
      simp [off,pos,M,cutLift,cutLiftBase,lo,cutLiftLow,no,lv]
    · have neLong : f.axes j ≠ f.long := fun eq => atLong (f.axes.injective eq)
      have loc := (coordDistance_le_iff_offset _ _ (by omega : 2 * r < L)).mp (tubeV _ neLong)
      let base := cutLiftBase f layer a r j
      let moved := v (f.axes j) - ((shift dir q a) (f.axes j) - (r : Fin L))
      have moved_le : moved.val ≤ 2 * r := loc
      have off_le : off ≤ q := by dsimp [off]; split <;> omega
      have eq : v (f.axes j) - base = moved + (off : Fin L) := by
        dsimp only [base,moved,off]
        simp only [cutLiftBase,atLong,ite_false,shift]
        by_cases hit : f.axes j = dir
        · simp only [hit,ite_true]
          abel
        · simp [hit]
      have sum : (v (f.axes j) - base).val = moved.val + off := by
        rw [eq,Fin.val_add_eq_of_add_lt]
        · rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : off < L)]
        · rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : off < L)]
          omega
      change lo j + off ≤ lo j + (v (f.axes j) - base).val ∧
        lo j + (v (f.axes j) - base).val ≤ lo j + off + 2 * r
      omega
  have long (v : Vertex L) (level : v f.long = layer) : (ofLex (M v)) 0 = lo 0 := by
    have lv : v (f.axes 0) = layer := level
    simp [M,cutLift,cutLiftBase,lo,lv]
  have base (v : Vertex L) (hv : v ∈ tube f.long r a) (level : v f.long = layer) (j : Axis) :
      lo j ≤ (ofLex (M v)) j ∧ (ofLex (M v)) j ≤ lo j + 2 * r := by
    simpa [shift_zero] using relative 0 (Nat.zero_le g) v (by simpa only [shift_zero] using hv) level j
  have moved (v : Vertex L) (hv : v ∈ tube f.long r (shift dir g a)) (level : v f.long = layer) (j : Axis) :
      lo j + step j ≤ (ofLex (M v)) j ∧ (ofLex (M v)) j ≤ lo j + step j + 2 * r :=
    relative g le_rfl v hv level j
  have localBox {v : Vertex L} (level : v f.long = layer)
      (range : ∀ j, lo j ≤ (ofLex (M v)) j ∧ (ofLex (M v)) j ≤ lo j + step j + 2 * r) :
      LiftedInBox lo hi (M v) := by
    intro j
    by_cases atLong : j = 0
    · subst j
      simp [hi,cutLiftWidth,long v level]
    · exact ⟨(range j).1,by
        change (ofLex (M v)) j ≤ lo j + cutLiftWidth f r g dir j
        simpa [cutLiftWidth,atLong,step,Nat.add_assoc] using (range j).2⟩
  have diam {u v : Vertex L} (lower : Axis → ℕ)
      (uFit : ∀ j, lower j ≤ (ofLex (M u)) j ∧ (ofLex (M u)) j ≤ lower j + 2 * r)
      (vFit : ∀ j, lower j ≤ (ofLex (M v)) j ∧ (ofLex (M v)) j ≤ lower j + 2 * r) :
      liftedManhattan (ofLex (M u)) (ofLex (M v)) ≤ 8 * r := by
    unfold liftedManhattan
    calc
      _ ≤ ∑ _j : Axis, 2 * r := by
        apply Finset.sum_le_sum
        intro j _
        have high := max_le (uFit j).2 (vFit j).2
        have low := le_min (uFit j).1 (vFit j).1
        omega
      _ = _ := by simp; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j
    change (lo j + cutLiftWidth f r g dir j) - lo j < L
    rw [Nat.add_sub_cancel_left]
    simp only [cutLiftWidth]
    split
    · omega
    · have s := step_le j
      dsimp only [step] at s
      omega
  · intro v hv lv
    exact localBox lv (fun j => ⟨(base v hv lv j).1,by have := (base v hv lv j).2; omega⟩)
  · intro v hv lv
    exact localBox lv (fun j => ⟨by have := (moved v hv lv j).1; omega,(moved v hv lv j).2⟩)
  · intro u hu lu v hv lv
    exact diam lo (base u hu lu) (base v hv lv)
  · intro u hu lu v hv lv
    exact diam (fun j => lo j + step j) (moved u hu lu) (moved v hv lv)
  · intro u hu lu v hv lv
    have totalStep : ∑ j : Axis, step j = g := by
      rw [Finset.sum_eq_single (f.axes.symm dir)]
      · simp [step]
      · intro j _ hj
        have neq : f.axes j ≠ dir := fun he => hj (f.axes.injective (he.trans (f.axes.apply_symm_apply _).symm))
        simp [step,neq]
      · simp
    unfold liftedManhattan
    calc
      _ ≤ ∑ j : Axis, (step j + 2 * r) := by
        apply Finset.sum_le_sum
        intro j _
        have U := base u hu lu j
        have V := moved v hv lv j
        have lo2 : lo j ≤ (ofLex (M v)) j := by omega
        have hi1 : (ofLex (M u)) j ≤ lo j + step j + 2 * r := by omega
        have hi' := max_le hi1 V.2
        have lo' := le_min U.1 lo2
        omega
      _ = _ := by rw [Finset.sum_add_distrib,totalStep]; simp; omega

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayParallelCutLift

-- P1 SOURCE PaperA.RelayPhysicalCylinderGeometry block
/-
module

public import PaperA.RelayPhysicalLayerSections
public import PaperA.RelayCylinderSweepPlan
public import PaperA.ProductChainRetraction

/-! Support and size transfer from physical bonds in a cylinder to its
transverse word sections. The extra endpoint gap excludes the omitted edge
of a full-width periodic vertex arc. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay.Tube PaperA.Relay.Marked

variable {L : ℕ} [NeZero L]

theorem inside_arc_edge_of_ends (A : Arc L) (gap : A.width + 1 < L) (x : Fin L)
    (start : A.contains x) (finish : A.contains (x+1)) :
    insideTile A (edge x) := by
  have hx : (x-A.start).val ≤ A.width := start
  have hy : (x+1-A.start).val ≤ A.width := finish
  have next : (x+1-A.start).val = (x-A.start).val + 1 := by
    rw [show x+1-A.start = (x-A.start)+1 by abel]
    exact Fin.val_add_one_of_lt' (by omega)
  rw [next] at hy
  exact hy

theorem physical_anchor_endpoints (hL : 5 ≤ L) (e : Bond L) {U : Set (Vertex L)}
    (h : Inside (graph L) U e) :
    (bondAnchor e).2 ∈ U ∧ forwardVertex (bondAnchor e).1 (bondAnchor e).2 ∈ U := by
  have eq := graph_endpoints_bondOfAnchor hL (bondAnchor e).1 (bondAnchor e).2
  have inv : bondOfAnchor hL (bondAnchor e).1 (bondAnchor e).2 = e :=
    bondOfAnchor_bondAnchor hL e
  rw [inv, ← forwardVertex_eq] at eq
  rcases ordered_or_swapped_of_pair_eq eq with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨a ▸ h.1,b ▸ h.2⟩
  · exact ⟨b ▸ h.2,a ▸ h.1⟩

def cylinderVertexRegion (f : Equiv.Perm Axis) (B : Fin 3 → Arc L) : Set (Vertex L) :=
  {v | ∀ q : Fin 3, (B q).contains (v (f q.succ))}

theorem frameBondWord_transverseInside (hL : 5 ≤ L) (f : Equiv.Perm Axis) (B : Fin 3 → Arc L)
    (gap : ∀ i, (B i).width + 1 < L) (e : Bond L)
    (inside : Inside (graph L) (cylinderVertexRegion f B) e) :
    insideWord B (frameBondWord f e).2 := by
  obtain ⟨a,b⟩ := physical_anchor_endpoints hL e inside
  have every (q : Fin 3) : insideTile (B q) (tiles (frameBondWord f e) q.succ) := by
    rw [frameBondWord_tiles hL]
    by_cases active : f q.succ = (bondAnchor e).1
    · rw [ite_eq_left active]
      apply inside_arc_edge_of_ends _ (gap q) _ (a q)
      have h := b q
      simpa only [← active, forwardVertex, Function.update_self] using h
    · exact (ite_eq_right active ▸ (a q))
  generalize he : frameBondWord f e = word at every ⊢
  obtain ⟨u,v,w,z,⟨⟩⟩ := word
  exact ⟨every 0,every 1,every 2,trivial⟩

theorem frameBondWord_degree_one (hL : 5 ≤ L) (f : Equiv.Perm Axis) (e : Bond L) :
    degree (frameBondWord f e) = 1 := by
  rw [frameBondWord,axisWordEquiv_degree,edgeKey_bond_anchor hL,degree_dirs,dirs_native,Finset.card_singleton]

theorem framedMaskChain_in_cylinder (hL : 5 ≤ L) (f : Equiv.Perm Axis) (B : Fin 3 → Arc L)
    (gap : ∀ i, (B i).width + 1 < L) (E : Finset (Bond L))
    (inside : ∀ e ∈ E, Inside (graph L) (cylinderVertexRegion f B) e) :
    ∀ w ∈ (framedMaskChain f E).support, insideWord B w.2 ∧ degree w = 1 := by
  intro w hw
  rw [framedMaskChain_support hL f] at hw
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hw
  exact ⟨frameBondWord_transverseInside hL f B gap e (inside e he),frameBondWord_degree_one hL f e⟩

theorem section_local_of_cylinder (f : Equiv.Perm Axis) (B : Fin 3 → Arc L) (E : Finset (Bond L))
    (inside : ∀ w ∈ (framedMaskChain f E).support, insideWord B w.2 ∧ degree w = 1)
    (x : Fin L) :
    transverseSection (framedMaskChain f E) x ∈ localChains B 1 := by
  intro w hw
  change w ∈ (sectionAt (vertex x) (framedMaskChain f E)).support at hw
  have present : (vertex x,w) ∈ (framedMaskChain f E).support := by
    apply Finsupp.mem_support_iff.mpr
    rw [← sectionAt_apply (n := 3)]
    exact Finsupp.mem_support_iff.mp hw
  exact inside _ present

theorem frameBondWord_transverse_at_level (hL : 5 ≤ L) (f : Equiv.Perm Axis) (e : Bond L) (x : Fin L)
    (h : Inside (graph L) {v | v (f 0) = x} e) :
    (frameBondWord f e).1 = vertex x := by
  obtain ⟨a,b⟩ := physical_anchor_endpoints hL e h
  change (bondAnchor e).2 (f 0) = x at a
  change forwardVertex (bondAnchor e).1 (bondAnchor e).2 (f 0) = x at b
  have no : f 0 ≠ (bondAnchor e).1 := by
    intro eq
    have impossible : x + 1 = x := by simpa [← eq,forwardVertex,a] using b
    have bad : (1 : Fin L) = 0 := by
      apply add_left_cancel (a := x)
      simpa using impossible
    have value := congrArg Fin.val bad
    simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at value
  rw [frameBondWord_first hL,ite_eq_right no,a]

theorem matching_on_layer_of_endpoints (hL : 5 ≤ L) (f : Equiv.Perm Axis) (K : Finset (Bond L)) (x : Fin L)
    (onLayer : ∀ e ∈ K, Inside (graph L) {v | v (f 0) = x} e) :
    ∀ w ∈ (framedMaskChain f K).support, w.1 = vertex x := by
  intro w hw
  rw [framedMaskChain_support hL f] at hw
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hw
  exact frameBondWord_transverse_at_level hL f e x (onLayer e he)

theorem framed_connector_card (hL : 5 ≤ L) (f : Equiv.Perm Axis) (K : Finset (Bond L)) (x : Fin L)
    (onLayer : ∀ e ∈ K, Inside (graph L) {v | v (f 0) = x} e) :
    (transverseSection (framedMaskChain f K) x).support.card = K.card := by
  have form := supported_on_vertex_section (framedMaskChain f K) (matching_on_layer_of_endpoints hL f K x onLayer)
  have eq := (congrArg (fun c : Chain (Grid.Word L 4) => c.support.card) form).symm
  change (cons (vertex x) (sectionAt (vertex x) (framedMaskChain f K))).support.card =
    (framedMaskChain f K).support.card at eq
  rw [cons_support_card,framedMaskChain_support hL f,Finset.card_map] at eq
  exact eq

theorem transverseSection_count_bound (hL : 5 ≤ L) (f : Equiv.Perm Axis) (E : Finset (Bond L))
    (x : Fin L) (V : Finset (Vertex L))
    (cover : ∀ e ∈ E, (bondAnchor e).2 (f 0) = x → (bondAnchor e).2 ∈ V) :
    (transverseSection (framedMaskChain f E) x).support.card ≤ 4 * V.card := by
  let candidates := E.filter (fun e => (bondAnchor e).2 (f 0) = x)
  have inject : (candidates.image (fun e => (frameBondWord f e).2)).card ≤ candidates.card := Finset.card_image_le
  have subset : (transverseSection (framedMaskChain f E) x).support ⊆
      candidates.image (fun e => (frameBondWord f e).2) := by
    intro u hu
    have present : (vertex x,u) ∈ (framedMaskChain f E).support := by
      apply Finsupp.mem_support_iff.mpr
      rw [← sectionAt_apply (n := 3)]
      exact Finsupp.mem_support_iff.mp hu
    rw [framedMaskChain_support hL f] at present
    obtain ⟨e,he,eq⟩ := Finset.mem_map.mp present
    have atHead : (frameBondWord f e).1 = vertex x := congrArg Prod.fst eq
    rw [frameBondWord_first hL] at atHead
    have hx : (bondAnchor e).2 (f 0) = x := by
      split at atHead
      · contradiction
      · exact Tile.vertex.inj atHead
    exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hx⟩,congrArg Prod.snd eq⟩
  have cap : candidates.card ≤ (Finset.univ.product V : Finset (Axis × Vertex L)).card := by
    apply Finset.card_le_card_of_injOn bondAnchor
    · intro e he
      obtain ⟨mem,hx⟩ := Finset.mem_filter.mp he
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,cover e mem hx⟩
    · exact fun _ _ _ _ eq => (bondAnchorEquiv hL).injective eq
  have card : (Finset.univ.product V : Finset (Axis × Vertex L)).card = 4*V.card := by
    exact (Finset.card_product (Finset.univ : Finset Axis) V).trans (by
      rw [Finset.card_univ,Fintype.card_fin])
  rw [card] at cap
  exact (Finset.card_le_card subset).trans (inject.trans cap)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayPhysicalCylinderGeometry

-- P1 SOURCE PaperA.RelaySlicePrefixes block
/-
module

public import PaperA.RelaySlicePlan

/-! Every partial face prefix in a sequence of slices obeys the same
factor-three bound relative to the starting transverse cycle. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L n : ℕ} [NeZero L]

private theorem subchain_prism {x : Fin L} {C F : Chain (Word L (n + 1))}
    (sub : F.support ⊆ (slicePrism x C).support) :
    ∃ Q : Chain (Word L n), F = cons (edge x) Q ∧
      Q.support ⊆ (sectionAt (vertex (x + 1)) C).support := by
  let Q := sectionAt (edge x) F
  refine ⟨Q,?_,?_⟩
  · ext w
    rcases w with ⟨a,u⟩
    rw [cons_coefficient (n := n)]
    by_cases h : a = edge x
    · subst a
      rw [ite_eq_left rfl]
      exact (sectionAt_apply (n := n) _ _ _).symm
    · rw [ite_eq_right (Ne.symm h)]
      exact Finsupp.notMem_support_iff.mp (by
        intro hf
        obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (sub hf))
        exact h (congrArg Prod.fst eq.symm))
  · intro u hu
    have present : (edge x,u) ∈ F.support := by
      have key := Finsupp.mem_support_iff.mp hu
      rw [show Q = sectionAt (edge x) F from rfl, sectionAt_apply (n := n)] at key
      exact Finsupp.mem_support_iff.mpr key
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (sub present))
    have e : v = u := congrArg Prod.snd eq
    exact e ▸ hv

set_option maxHeartbeats 850000 in
theorem collapseAxis_prefix_support (o : Fin L) (j : ℕ) (fits : j < L) (tail : Fin n → Arc L)
    (C : Chain (Word L (n + 1))) (inside : C ∈ localChains (leadingArc o j fits tail) 1)
    (closed : d (n + 1) C = 0) :
    let plan := (collapseAxis o j C).1
    ∀ k (bound : k < plan.length) (F : Chain (Word L (n + 1))),
      F.support ⊆ plan[k].support →
        (C + d (n + 1) ((plan.take k).sum + F)).support.card ≤ 3 * C.support.card := by
  induction j generalizing C with
  | zero =>
    intro plan k h
    have absent : k < 0 := h
    omega
  | succ j ih =>
    let x := o + (j : Fin L)
    let C' := afterSlice x C
    let below := (collapseAxis o j C').1
    have hj : j < L := by omega
    obtain ⟨localF,localC',closedC',cardC',prefixes⟩ := collapse_leading_slice o j fits tail C inside closed
    intro plan k
    cases k with
    | zero =>
      intro bound F sub
      have sub' : F.support ⊆ (slicePrism x C).support := sub
      obtain ⟨Q,eq,rest⟩ := subchain_prism sub'
      change (C + d (n + 1) (0 + F)).support.card ≤ _
      rw [zero_add,eq]
      exact prefixes Q rest
    | succ k =>
      intro bound F sub
      have left : k < below.length := by
        change k + 1 < (slicePrism x C :: below).length at bound
        simp only [List.length_cons] at bound
        omega
      have inner : F.support ⊆ below[k].support := sub
      have cap := ih hj C' localC' closedC' k left F inner
      change (C + d (n + 1) (((slicePrism x C :: below).take (k + 1)).sum + F)).support.card ≤ _
      rw [List.take_succ_cons,List.sum_cons,add_assoc,map_add,← add_assoc]
      exact cap.trans (Nat.mul_le_mul_left 3 cardC')

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelaySlicePrefixes
