module

public import PaperA.NativeLowTemperaturePaperTail

/-!
# M.1 · An explicit low-temperature tail

Paper label: quant:thm:low-tail.

Checked Lean declarations:
- `PaperA.LowTemperature.native_explicit_low_temperature_tail`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.IsingStaticCoverSection block
/-
module

public import PaperA.IsingStaticCoverWalks
public import PaperA.IsingStaticTorusWalkDistance
public import PaperA.IsingStaticProtectionComparison

/-! When there is no supported nonzero binary homology, each connected
component admits a section in the doubled torus. The binary sheet is
computed from the seam parity of a path from a component representative. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def DoubleSection (A : Finset (Bond L)) (s : Vertex L → Bits Axis) : Prop :=
  ∀ e ∈ A, s (forwardVertex (bondAnchor e).1 (bondAnchor e).2) =
    s (bondAnchor e).2 + seamCharge e

theorem walkBits_reverse (l : List E) : walkBits l.reverse = walkBits l := by
  simp [walkBits,List.map_reverse]

theorem closed_bondWalk_homology_zero (A : Finset (Bond L))
    (hA : ¬ hasNonzeroChargedSubchain A) {v : Vertex L} {l : List (Bond L)}
    (p : BondWalk (graph L) v v l) (hIn : ∀ e ∈ l, e ∈ A) :
    h (walkBits l) = 0 := by
  by_contra hn
  apply hA
  have he : even (graph L) (walkBits l) := by
    unfold even
    rw [p.boundary]
    simp [twoSource,ZModModule.add_self]
  refine ⟨_,hn,⟨⟨edgeSupport (walkBits l),?_⟩,?_⟩⟩
  · simp only [edgeBits_edgeSupport,he,and_true]
  · intro e he
    apply hIn e
    by_contra hl
    exact (mem_edgeSupport.mp he) (walkBits_eq_zero_of_notMem hl)

theorem exists_doubleSection (hL : 5 ≤ L) (A : Finset (Bond L))
    (hA : ¬ hasNonzeroChargedSubchain A) : ∃ s, DoubleSection A s := by
  let root (v : Vertex L) := Quot.out (componentOf (graph L) A v)
  have hc (v : Vertex L) : componentOf (graph L) A (root v) = componentOf (graph L) A v :=
    Quot.out_eq _
  have hex (v : Vertex L) :
      ∃ l, BondWalk (graph L) (root v) v l ∧ ∀ e ∈ l, e ∈ A :=
    reach_exists_bondWalk ((componentOf_eq_iff_reach (graph L) A _ _).mp (hc v))
  let path (v : Vertex L) := (hex v).choose
  have hPath (v : Vertex L) : BondWalk (graph L) (root v) v (path v) :=
    (hex v).choose_spec.1
  have hIn (v : Vertex L) (e : Bond L) (he : e ∈ path v) : e ∈ A :=
    (hex v).choose_spec.2 e he
  let s (v : Vertex L) := h (walkBits (path v))
  refine ⟨s,?_⟩
  intro e he
  let d := (bondAnchor e).1
  let a := (bondAnchor e).2
  let b := forwardVertex d a
  have hs : OrientedEnds (graph L) e a b := by
    have hh := anchoredBond_ends hL d a
    rwa [show bondOfAnchor hL d a = e from bondOfAnchor_bondAnchor hL e] at hh
  have hRoots : root a = root b := by
    apply congrArg Quot.out
    apply (componentOf_eq_iff_reach (graph L) A _ _).mpr
    exact .single ⟨e,he,hs⟩
  let l := path a ++ [e] ++ (path b).reverse
  have hb : BondWalk (graph L) b (root a) (path b).reverse := hRoots.symm ▸ (hPath b).reverse
  have hw : BondWalk (graph L) (root a) (root a) l :=
    ((hPath a).append (.cons hs (.nil b))).append hb
  have hm : ∀ f ∈ l, f ∈ A := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · rcases List.mem_append.mp h with ha | hb
      · exact hIn a _ ha
      · exact (List.mem_singleton.mp hb).symm ▸ he
    · exact hIn b _ (List.mem_reverse.mp h)
  have hz := closed_bondWalk_homology_zero A hA hw hm
  dsimp only [l] at hz
  rw [walkBits_append,walkBits_append,walkBits_reverse,walkBits_cons,map_add,map_add,map_add,
    homology_singleton] at hz
  change (s a + (seamCharge e + h (walkBits ([] : List (Bond L))))) + s b = 0 at hz
  have hZero : h (walkBits ([] : List (Bond L))) = 0 := h.map_zero
  rw [hZero,add_zero] at hz
  have hh := congrArg (fun z : Bits Axis => z+s b) hz
  simp only [add_assoc,ZModModule.add_self,add_zero,zero_add] at hh
  exact hh.symm

section Cover
variable [NeZero (2*L)]

def coverSectionVertex (s : Vertex L → Bits Axis) (t : Bits Axis) (v : Vertex L) : Vertex (2*L) :=
  coverVertex v (s v + t)

def coverSectionBond (hL : 5 ≤ L) (s : Vertex L → Bits Axis) (t : Bits Axis)
    (e : Bond L) : Bond (2*L) :=
  coverBond hL e (s (bondAnchor e).2 + t)

theorem coverBase_section (s : Vertex L → Bits Axis) (t : Bits Axis) (v : Vertex L) :
    coverBase (coverSectionVertex s t v) = v := coverBase_vertex _ _

theorem coverSection_forward (hL : 5 ≤ L) {A : Finset (Bond L)}
    {s : Vertex L → Bits Axis} (hS : DoubleSection A s) (t : Bits Axis)
    (e : Bond L) (he : e ∈ A) :
    forwardVertex (bondAnchor e).1 (coverSectionVertex s t (bondAnchor e).2) =
      coverSectionVertex s t (forwardVertex (bondAnchor e).1 (bondAnchor e).2) := by
  unfold coverSectionVertex
  rw [coverBond_anchor_target hL, hS e he]
  congr 1
  abel

theorem coverSectionBond_ends (hL : 5 ≤ L) {A : Finset (Bond L)}
    {s : Vertex L → Bits Axis} (hS : DoubleSection A s)
    (t : Bits Axis) (e : Bond L) (he : e ∈ A) {u v : Vertex L}
    (hEnds : OrientedEnds (graph L) e u v) :
    OrientedEnds (graph (2*L)) (coverSectionBond hL s t e)
      (coverSectionVertex s t u) (coverSectionVertex s t v) := by
  let d := (bondAnchor e).1
  let a := (bondAnchor e).2
  let b := forwardVertex d a
  have hcanon : OrientedEnds (graph L) e a b := by
    have hh := anchoredBond_ends hL d a
    rwa [show bondOfAnchor hL d a = e from bondOfAnchor_bondAnchor hL e] at hh
  have hp : ({u,v} : Finset (Vertex L)) = {a,b} := by
    rcases hEnds with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> rcases hcanon with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [← hu,← hv,ha,hb]
    · rw [← hu,← hv,ha,hb,Finset.pair_comm]
    · rw [← hu,← hv,ha,hb,Finset.pair_comm]
    · rw [← hu,← hv,ha,hb]
  have hStep := coverSection_forward hL hS t e he
  have hq : OrientedEnds (graph (2*L)) (coverSectionBond hL s t e)
      (coverSectionVertex s t a) (coverSectionVertex s t b) := by
    have hh := anchoredBond_ends (L := 2*L) (by omega) d (coverSectionVertex s t a)
    rw [hStep] at hh
    exact hh
  rcases ordered_or_swapped_of_pair_eq hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ha.symm ▸ hb.symm ▸ hq
  · exact ha.symm ▸ hb.symm ▸ hq.symm

theorem coverSection_walk (hL : 5 ≤ L) {A : Finset (Bond L)}
    {s : Vertex L → Bits Axis} (hS : DoubleSection A s) (t : Bits Axis)
    {u v : Vertex L} {l : List (Bond L)} (p : BondWalk (graph L) u v l) (hIn : ∀ e ∈ l, e ∈ A) :
    BondWalk (graph (2*L)) (coverSectionVertex s t u) (coverSectionVertex s t v)
      (l.map (coverSectionBond hL s t)) := by
  induction p with
  | nil u => exact .nil _
  | cons he _ ih =>
    exact .cons (coverSectionBond_ends hL hS t _ (hIn _ (by simp)) he)
      (ih fun e he => hIn e (List.mem_cons_of_mem _ he))

theorem coverSection_deck_disjoint (s : Vertex L → Bits Axis) {t t' : Bits Axis}
    (h : t ≠ t') (u v : Vertex L) : coverSectionVertex s t u ≠ coverSectionVertex s t' v := by
  intro hv
  have he : u = v := by
    have hp := congrArg (coverBase (L := L)) hv
    simpa only [coverBase_section] using hp
  subst v
  have hs := congrArg (coverSheet (L := L)) hv
  change coverSheet (coverVertex u (s u+t)) = coverSheet (coverVertex u (s u+t')) at hs
  rw [coverSheet_vertex,coverSheet_vertex] at hs
  exact h (add_left_cancel hs)

end Cover
end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCoverSection

-- P1 SOURCE PaperA.IsingStaticCoverWalks block
/-
module

public import PaperA.IsingStaticDoubleCover
public import PaperA.IsingStaticBondWalks
public import PaperA.IsingStaticMarkedNear
public import PaperA.RelayCavityNullLaw

/-! Cover walks project with their actual bond labels. A path between deck
copies, closed by an occupied path in a copy, supplies the near-event bridge. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus PaperA.Relay.Current

variable {L : ℕ} [NeZero L] [NeZero (2*L)]

theorem homology_singleton (e : Bond L) :
    h (edgeBits {e}) = seamCharge e := by
  funext j
  change winding j (edgeEncoding (edgeBits {e})) = cutValue j e.val
  simp [edgeEncoding,Fintype.linearCombination_apply,winding,atom,edgeBits,Finsupp.single_apply]

theorem coverBond_oriented_projection (hL : 5 ≤ L) (e : Bond (2*L)) (u v : Vertex (2*L))
    (hEnds : OrientedEnds (graph (2*L)) e u v) :
    OrientedEnds (graph L) (coverBondBase hL e) (coverBase u) (coverBase v) := by
  have hp := coverBondBase_ends hL e
  apply ordered_or_swapped_of_pair_eq
  rcases hEnds with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · simpa only [hu,hv] using hp
  · simpa only [hu,hv,Finset.pair_comm (coverBase v) (coverBase u)] using hp

theorem coverBond_sheet_change (hL : 5 ≤ L) (e : Bond (2*L)) (u v : Vertex (2*L))
    (hEnds : OrientedEnds (graph (2*L)) e u v) :
    coverSheet v = coverSheet u + seamCharge (coverBondBase hL e) := by
  obtain ⟨⟨d,a⟩,rfl⟩ := (bondAnchorEquiv (L := 2*L) (by omega)).symm.surjective e
  let e₂ := bondOfAnchor (L := 2*L) (by omega) d a
  change OrientedEnds (graph (2*L)) e₂ u v at hEnds
  change coverSheet v = coverSheet u + seamCharge (coverBondBase hL e₂)
  have he : coverBondBase hL e₂ = bondOfAnchor hL d (coverBase a) := by
    simp only [coverBondBase,e₂,bondAnchor_bondOfAnchor]
  have hs : coverSheet (forwardVertex d a) =
      coverSheet a + seamCharge (coverBondBase hL e₂) := by
    rw [he]
    conv_lhs =>
      rw [← coverVertex_base_sheet a, coverVertex_forward hL, coverSheet_vertex]
  have hp := graph_endpoints_bondOfAnchor (L := 2*L) (by omega) d a
  change ({(graph (2*L)).src e₂,(graph (2*L)).dst e₂} : Finset (Vertex (2*L))) =
    {a,forwardVertex d a} at hp
  have hq : ({u,v} : Finset (Vertex (2*L))) = {a,forwardVertex d a} := by
    rcases hEnds with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · simpa only [hu,hv] using hp
    · simpa only [hu,hv,Finset.pair_comm v u] using hp
  rcases ordered_or_swapped_of_pair_eq hq with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb]
    exact hs
  · rw [ha,hb,hs,add_assoc,ZModModule.add_self,add_zero]

theorem coverWalk_projection (hL : 5 ≤ L) {u v : Vertex (2*L)} {l : List (Bond (2*L))}
    (p : BondWalk (graph (2*L)) u v l) :
    BondWalk (graph L) (coverBase u) (coverBase v) (l.map (coverBondBase hL)) :=
  p.map coverBase (coverBondBase hL) (coverBond_oriented_projection hL)

theorem coverWalk_sheet_change (hL : 5 ≤ L) {u v : Vertex (2*L)} {l : List (Bond (2*L))}
    (p : BondWalk (graph (2*L)) u v l) :
    coverSheet v = coverSheet u + h (walkBits (l.map (coverBondBase hL))) := by
  induction p with
  | nil u =>
    change coverSheet u = coverSheet u + h 0
    simp
  | cons he _ ih =>
    rw [List.map_cons,walkBits_cons,map_add,homology_singleton,← add_assoc,
      ← coverBond_sheet_change hL _ _ _ he]
    exact ih

theorem cover_near_walk_supplies_charged_bridge (hL : 5 ≤ L)
    (A : Finset (Bond L)) (r : ℕ) {u v z : Vertex (2*L)} {bridge occupied : List (Bond (2*L))}
    (hBridge : BondWalk (graph (2*L)) u v bridge) (hShort : bridge.length ≤ r)
    (hOccupied : BondWalk (graph (2*L)) v z occupied)
    (hIn : ∀ e ∈ occupied, coverBondBase hL e ∈ A)
    (hClose : coverBase z = coverBase u) (hDistinct : z ≠ u) :
    ∃ b : Bits Axis, b ≠ 0 ∧
      ∃ B : Finset (Bond L), B.card ≤ r ∧ chargedSubchain (graph L) h b (A ∪ B) := by
  let l := (bridge ++ occupied).map (coverBondBase hL)
  let s := walkBits l
  let B := (bridge.map (coverBondBase hL)).toFinset
  have hB : B.card ≤ r := (List.toFinset_card_le _).trans (by simpa using hShort)
  have hp := coverWalk_projection hL (hBridge.append hOccupied)
  have hc : even (graph L) s := by
    unfold even
    rw [show (incident (graph L)).mulVecLin s = twoSource (coverBase u) (coverBase z) from hp.boundary,
      hClose]
    simp [twoSource,ZModModule.add_self]
  have hb : h s ≠ 0 := by
    intro hz
    have hh := coverWalk_sheet_change hL (hBridge.append hOccupied)
    change coverSheet z = coverSheet u + h s at hh
    rw [hz,add_zero] at hh
    apply hDistinct
    calc
      z = coverVertex (coverBase z) (coverSheet z) := (coverVertex_base_sheet z).symm
      _ = coverVertex (coverBase u) (coverSheet u) := by rw [hClose,hh]
      _ = u := coverVertex_base_sheet u
  refine ⟨h s,hb,B,hB,⟨⟨edgeSupport s,?_⟩,?_⟩⟩
  · simp only [edgeBits_edgeSupport,hc,and_true]
  · intro e he
    have hmem : e ∈ l := by
      by_contra hn
      exact (mem_edgeSupport.mp he) (walkBits_eq_zero_of_notMem hn)
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hmem
    rcases List.mem_append.mp hf with h | h
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem h))
    · exact Finset.mem_union_left _ (hIn _ h)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCoverWalks

-- P1 SOURCE PaperA.IsingStaticDoubleCover block
/-
module

public import PaperA.IsingStaticLiftConsistency

/-! The doubled periodic graph, with each vertex described by its base residue
and four binary sheet coordinates. An anchored edge advances the sheet by
its physical seam charge. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus

variable {L : ℕ} [NeZero L] [NeZero (2*L)]

def coverBase (v : Vertex (2*L)) : Vertex L :=
  fun i => ⟨(v i).val % L, Nat.mod_lt _ (NeZero.pos L)⟩

def coverSheet (v : Vertex (2*L)) : Bits Axis :=
  fun i => if (v i).val < L then 0 else 1

def coverVertex (v : Vertex L) (sheet : Bits Axis) : Vertex (2*L) :=
  fun i => ⟨(v i).val + (if sheet i = 0 then 0 else L), by
    have := (v i).isLt
    split <;> omega⟩

theorem coverBase_vertex (v : Vertex L) (s : Bits Axis) : coverBase (coverVertex v s) = v := by
  funext i
  apply Fin.ext
  change ((v i).val + (if s i = 0 then 0 else L)) % L = (v i).val
  split <;> simp [Nat.mod_eq_of_lt (v i).isLt]

theorem bit_eq_zero_or_one (b : Bit) : b = 0 ∨ b = 1 := by
  by_cases hb : b = 0
  · exact Or.inl hb
  · have hh : b.val < 2 := ZMod.val_lt b
    have hz : b.val ≠ 0 := fun h => hb ((ZMod.val_eq_zero b).mp h)
    exact Or.inr ((ZMod.val_eq_one (by decide) b).mp (by omega))

theorem coverSheet_vertex (v : Vertex L) (s : Bits Axis) : coverSheet (coverVertex v s) = s := by
  funext i
  change (if (v i).val + (if s i = 0 then 0 else L) < L then 0 else 1) = s i
  rcases bit_eq_zero_or_one (s i) with h | h
  · simp [h,(v i).isLt]
  · have hn : ¬ (v i).val + L < L := by omega
    simp [h,hn]

theorem coverVertex_base_sheet (v : Vertex (2*L)) : coverVertex (coverBase v) (coverSheet v) = v := by
  funext i
  apply Fin.ext
  change (v i).val % L + (if (if (v i).val < L then (0 : Bit) else 1) = 0 then 0 else L) = (v i).val
  by_cases hi : (v i).val < L
  · simp [hi,Nat.mod_eq_of_lt hi]
  · have hv := (v i).isLt
    have hr : (v i).val - L < L := by omega
    have he : (v i).val = (v i).val - L + L := by omega
    have hm : (v i).val % L = (v i).val - L := by
      conv_lhs => rw [he]
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt hr]
    simp only [hi,ite_false,one_ne_zero,hm]
    omega

def coverVertexEquiv : (Vertex L × Bits Axis) ≃ Vertex (2*L) where
  toFun p := coverVertex p.1 p.2
  invFun v := (coverBase v,coverSheet v)
  left_inv p := Prod.ext (coverBase_vertex _ _) (coverSheet_vertex _ _)
  right_inv := coverVertex_base_sheet

def seamCharge (f : Bond L) : Bits Axis := fun j => cutValue j f.val

theorem seamCharge_anchor (hL : 5 ≤ L) (d : Axis) (v : Vertex L) (j : Axis) :
    seamCharge (bondOfAnchor hL d v) j =
      if j = d ∧ ¬ (v d).val + 1 < L then 1 else 0 := by
  by_cases hj : j = d
  · subst j
    by_cases hw : (v d).val + 1 < L
    · simpa [seamCharge,hw] using
        (anchor_bond_cut_zero_iff_nonwrap hL d v).mpr hw
    · have hnot : cutValue d (bondOfAnchor hL d v).val ≠ 0 := fun h =>
        hw ((anchor_bond_cut_zero_iff_nonwrap hL d v).mp h)
      have h := (bit_eq_zero_or_one _).resolve_left hnot
      simpa [seamCharge,hw] using h
  · simp [seamCharge, cutValue, bondOfAnchor, hj, Ne.symm hj]

theorem coverVertex_forward (hL : 5 ≤ L) (d : Axis) (v : Vertex L) (s : Bits Axis) :
    forwardVertex d (coverVertex v s) =
      coverVertex (forwardVertex d v) (s + seamCharge (bondOfAnchor hL d v)) := by
  funext j
  apply Fin.ext
  by_cases hj : j = d
  · subst j
    have hOne : (1 : Fin L).val = 1 := by
      rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    have hOne₂ : (1 : Fin (2*L)).val = 1 := by
      rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    have hVal := (v d).isLt
    simp only [forwardVertex,Function.update_self,coverVertex,Pi.add_apply,Fin.val_add,
      hOne,hOne₂,seamCharge_anchor, true_and]
    by_cases hw : (v d).val + 1 < L
    · simp only [hw,not_true_eq_false,ite_false,add_zero,Nat.mod_eq_of_lt hw]
      rcases bit_eq_zero_or_one (s d) with h | h
      · simp only [h, ite_true,add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      · simp only [h,one_ne_zero,ite_false]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · have he : (v d).val + 1 = L := by omega
      simp only [he,lt_irrefl,not_false_eq_true,ite_true,Nat.mod_self]
      rcases bit_eq_zero_or_one (s d) with h | h
      · simp only [h,add_zero,zero_add,ite_true,one_ne_zero,ite_false]
        rw [he,Nat.mod_eq_of_lt (by omega)]
      · have hb : (1 : Bit) + 1 = 0 := by decide
        simp only [h,one_ne_zero,ite_false,hb,ite_true,add_zero]
        rw [show (v d).val + L + 1 = 2*L by omega,Nat.mod_self]
  · simp only [forwardVertex,Function.update_of_ne hj,coverVertex,Pi.add_apply,
      seamCharge_anchor,hj,false_and,ite_false,add_zero]

def coverBondBase (hL : 5 ≤ L) (f : Bond (2*L)) : Bond L :=
  bondOfAnchor hL (bondAnchor f).1 (coverBase (bondAnchor f).2)

def coverBond (hL : 5 ≤ L) (f : Bond L) (s : Bits Axis) : Bond (2*L) :=
  bondOfAnchor (by omega) (bondAnchor f).1 (coverVertex (bondAnchor f).2 s)

theorem coverBondBase_coverBond (hL : 5 ≤ L) (f : Bond L) (s : Bits Axis) :
    coverBondBase hL (coverBond hL f s) = f := by
  rw [coverBondBase,coverBond,bondAnchor_bondOfAnchor,coverBase_vertex]
  exact bondOfAnchor_bondAnchor hL f

theorem coverBond_anchor_target (hL : 5 ≤ L) (f : Bond L) (s : Bits Axis) :
    forwardVertex (bondAnchor f).1 (coverVertex (bondAnchor f).2 s) =
      coverVertex (forwardVertex (bondAnchor f).1 (bondAnchor f).2) (s+seamCharge f) := by
  rw [coverVertex_forward hL, show bondOfAnchor hL (bondAnchor f).1 (bondAnchor f).2 = f from
    bondOfAnchor_bondAnchor hL f]

theorem coverBondBase_ends (hL : 5 ≤ L) (f : Bond (2*L)) :
    ({(graph L).src (coverBondBase hL f),(graph L).dst (coverBondBase hL f)} : Finset (Vertex L)) =
      {coverBase ((graph (2*L)).src f), coverBase ((graph (2*L)).dst f)} := by
  obtain ⟨⟨d,a⟩,rfl⟩ := (bondAnchorEquiv (L := 2*L) (by omega)).symm.surjective f
  let f₂ := bondOfAnchor (L := 2*L) (by omega) d a
  change ({(graph L).src (coverBondBase hL f₂),(graph L).dst (coverBondBase hL f₂)} :
    Finset (Vertex L)) = _
  have hb : coverBondBase hL f₂ = bondOfAnchor hL d (coverBase a) := by
    simp only [coverBondBase, f₂,bondAnchor_bondOfAnchor]
  have hforward : coverBase (forwardVertex d a) = forwardVertex d (coverBase a) := by
    conv_lhs => rw [← coverVertex_base_sheet a, coverVertex_forward hL,coverBase_vertex]
  rw [hb,graph_endpoints_bondOfAnchor]
  have hends := graph_endpoints_bondOfAnchor (L := 2*L) (by omega) d a
  change ({(graph (2*L)).src f₂,(graph (2*L)).dst f₂} : Finset (Vertex (2*L))) =
    {a,forwardVertex d a} at hends
  rcases ordered_or_swapped_of_pair_eq hends with h | h
  · rw [show ((graph (2*L)).src ((bondAnchorEquiv (L := 2*L) (by omega)).symm (d,a))) = a from h.1,
      show ((graph (2*L)).dst ((bondAnchorEquiv (L := 2*L) (by omega)).symm (d,a))) =
        forwardVertex d a from h.2, hforward]
    rfl
  · rw [show ((graph (2*L)).src ((bondAnchorEquiv (L := 2*L) (by omega)).symm (d,a))) =
        forwardVertex d a from h.1,
      show ((graph (2*L)).dst ((bondAnchorEquiv (L := 2*L) (by omega)).symm (d,a))) = a from h.2,
      hforward,Finset.pair_comm]
    rfl

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticDoubleCover

-- P1 SOURCE PaperA.IsingStaticNearFarGeometry block
/-
module

public import PaperA.IsingStaticCoverSection

/-! The actual near and far events are cut by the distances of the deck
copies of an essential occupied component. The near event supplies the
bridge required by the marked-union inequality. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

def componentBondSet (A : Finset (Bond L)) (a : Vertex L) : Finset (Bond L) :=
  A.filter fun e => componentOf (graph L) A ((graph L).src e) = componentOf (graph L) A a

theorem componentBondSet_subset (A : Finset (Bond L)) (a : Vertex L) :
    componentBondSet A a ⊆ A := Finset.filter_subset _ _

theorem exists_nonliftable_component (hL : 5 ≤ L) (A : Finset (Bond L))
    (hA : NonliftableSupport A) : ∃ a : Vertex L, NonliftableSupport (componentBondSet A a) := by
  by_contra hn
  have hex (a : Vertex L) : ∃ sheets, ConsistentBondLift (componentBondSet A a) sheets := by
    by_contra h
    exact hn ⟨a,h⟩
  let c (v : Vertex L) := componentOf (graph L) A v
  let lift (q : Component (graph L) A) := (hex (Quot.out q)).choose
  let sheet (v : Vertex L) := lift (c v) v
  apply hA
  refine ⟨sheet,?_⟩
  intro e he j
  let d := (bondAnchor e).1
  let a := (bondAnchor e).2
  let b := forwardVertex d a
  have hends : OrientedEnds (graph L) e a b := by
    have hh := anchoredBond_ends hL d a
    rwa [show bondOfAnchor hL d a = e from bondOfAnchor_bondAnchor hL e] at hh
  have hComp : c a = c b := (componentOf_eq_iff_reach (graph L) A _ _).mpr (.single ⟨e,he,hends⟩)
  have hc : c ((graph L).src e) = c a := by
    rcases hends with h | h
    · rw [h.1]
    · rw [h.1,← hComp]
  have hRep : c (Quot.out (c a)) = c a := Quot.out_eq _
  have he' : e ∈ componentBondSet A (Quot.out (c a)) :=
    Finset.mem_filter.mpr ⟨he,hc.trans hRep.symm⟩
  have hh := (hex (Quot.out (c a))).choose_spec e he' j
  change liftCoordinate (lift (c a)) b j - liftCoordinate (lift (c a)) a j =
    if j = d then 1 else 0 at hh
  change ((b j).val : ℤ) + (L : ℤ)*lift (c b) b j -
      (((a j).val : ℤ) + (L : ℤ)*lift (c a) a j) = if j = d then 1 else 0
  rw [← hComp]
  exact hh

section Cover
variable [NeZero (2*L)]

def sameSupportComponent (A : Finset (Bond L)) (a v : Vertex L) : Prop :=
  componentOf (graph L) A v = componentOf (graph L) A a

def deckCopiesNear (A : Finset (Bond L)) (a : Vertex L)
    (s : Vertex L → Bits Axis) (r : ℕ) : Prop :=
  ∃ (u v : Vertex L), sameSupportComponent A a u ∧ sameSupportComponent A a v ∧
    ∃ t : Bits Axis, t ≠ 0 ∧ distance (coverSectionVertex s 0 u) (coverSectionVertex s t v) ≤ r

def protectionNearEvent (r : ℕ) (A : Finset (Bond L)) : Prop :=
  ¬ hasNonzeroChargedSubchain A ∧ ∃ (a : Vertex L) (s : Vertex L → Bits Axis),
    NonliftableSupport (componentBondSet A a) ∧ DoubleSection A s ∧ deckCopiesNear A a s r

def protectionFarEvent (r : ℕ) (A : Finset (Bond L)) : Prop :=
  ¬ hasNonzeroChargedSubchain A ∧ ∃ (a : Vertex L) (s : Vertex L → Bits Axis),
    NonliftableSupport (componentBondSet A a) ∧ DoubleSection A s ∧ ¬ deckCopiesNear A a s r

theorem protection_near_far_cover (hL : 5 ≤ L) (r : ℕ) {A : Finset (Bond L)}
    (hA : NonliftableSupport A) :
    hasNonzeroChargedSubchain A ∨ protectionNearEvent r A ∨ protectionFarEvent r A := by
  by_cases hh : hasNonzeroChargedSubchain A
  · exact Or.inl hh
  · obtain ⟨a,ha⟩ := exists_nonliftable_component hL A hA
    obtain ⟨s,hs⟩ := exists_doubleSection hL A hh
    by_cases hn : deckCopiesNear A a s r
    · exact Or.inr (Or.inl ⟨hh,a,s,ha,hs,hn⟩)
    · exact Or.inr (Or.inr ⟨hh,a,s,ha,hs,hn⟩)

theorem deckCopiesNear_supplies_bridge (hL : 5 ≤ L) {A : Finset (Bond L)} {a : Vertex L}
    {s : Vertex L → Bits Axis} (hS : DoubleSection A s) {r : ℕ} (hNear : deckCopiesNear A a s r) :
    ∃ b : Bits Axis, b ≠ 0 ∧
      ∃ B : Finset (Bond L), B.card ≤ r ∧ chargedSubchain (graph L) h b (A ∪ B) := by
  obtain ⟨u,v,hu,hv,t,ht,hd⟩ := hNear
  obtain ⟨bridge,hBridge,hLength⟩ := torus_shortest_walk (L := 2*L) (by omega)
    (coverSectionVertex s 0 u) (coverSectionVertex s t v)
  have hreach : Reach (graph L) A v u :=
    (componentOf_eq_iff_reach (graph L) A _ _).mp (hv.trans hu.symm)
  obtain ⟨l,hWalk,hIn⟩ := reach_exists_bondWalk hreach
  have hOccupied := coverSection_walk hL hS t hWalk hIn
  refine cover_near_walk_supplies_charged_bridge hL A r hBridge (hLength.trans_le hd)
    hOccupied ?_ ?_ (coverSection_deck_disjoint s ht u u)
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    rw [coverSectionBond,coverBondBase_coverBond]
    exact hIn f hf
  · rw [coverBase_section,coverBase_section]

theorem protection_near_supplies_bridge (hL : 5 ≤ L) {A : Finset (Bond L)} {r : ℕ}
    (hNear : protectionNearEvent r A) :
    ∃ b : Bits Axis, b ≠ 0 ∧
      ∃ B : Finset (Bond L), B.card ≤ r ∧ chargedSubchain (graph L) h b (A ∪ B) := by
  obtain ⟨_, a,s,_,hs,hn⟩ := hNear
  exact deckCopiesNear_supplies_bridge hL hs hn

theorem native_protection_residual_of_far_cavity (hL : 5 ≤ L) {w C c : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hFar : zeroClassSupportProbability L w (protectionFarEvent (protectionRadius L)) ≤
      16*(L : ℝ)^4*Real.exp (protectionCavityCost C c L)*nonliftableEvenProbability (2*L) w) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    zeroClassSupportProbability L w NonliftableSupport ≤ staticProtectionEnvelope w m C c L := by
  exact native_protection_residual_of_geometric_comparisons hL hw hDecay
    (protectionNearEvent (protectionRadius L)) (protectionFarEvent (protectionRadius L))
    (fun _ => protection_near_far_cover hL _) (fun _ => protection_near_supplies_bridge hL) hFar

end Cover
end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticNearFarGeometry

-- P1 SOURCE PaperA.IsingStaticWholeComponents block
/-
module

public import PaperA.IsingStaticNearFarGeometry
public import PaperA.RelayWholeDecomposition

/-! The vertex component in the near/far definition has exactly the edge
support of a whole occupied component. Restricting an even configuration
to this component preserves evenness. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Relay.Exchange PaperA.Relay.Marked PaperA.Components

variable {V E : Type*}

theorem componentOf_eq_of_hit {G : Graph V E} {S : Finset E}
    {v : V} {e : E} (he : e ∈ S) (hv : Hits G {v} e) :
    componentOf G S (G.src e) = componentOf G S v := by
  rcases hv with h | h
  · rw [show G.src e = v from h]
  · rw [← show G.dst e = v from h]
    exact componentOf_edge G he

theorem componentOf_src_eq_of_adjacent {G : Graph V E} {S : Finset E} {a b : E}
    (ha : a ∈ S) (hb : b ∈ S) (ht : Adjacent G a b) :
    componentOf G S (G.src a) = componentOf G S (G.src b) := by
  obtain ⟨v,hv,hw⟩ := ht
  exact (componentOf_eq_of_hit ha hv).trans (componentOf_eq_of_hit hb hw).symm

theorem connected_bonds_of_reach {G : Graph V E} {S : Finset E} {u v : V}
    (path : Reach G S u v) {a b : E} (ha : a ∈ S) (hb : b ∈ S)
    (hu : Hits G {u} a) (hv : Hits G {v} b) : Connected (Adjacent G) S a b := by
  induction path generalizing b with
  | refl => exact .rel _ _ ⟨ha,hb,_,hu,hv⟩
  | @tail x y pref step ih =>
    obtain ⟨e,he,hEnds⟩ := step
    have hh : Hits G {x} e ∧ Hits G {y} e := by
      rcases hEnds with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · exact ⟨Or.inl hs,Or.inr hd⟩
      · exact ⟨Or.inr hd,Or.inl hs⟩
    exact .trans _ _ _ (ih he hh.1) (.rel _ _ ⟨he,hb,_,hh.2,hv⟩)

theorem incident_edgeBits_apply_eq_sum [Fintype E] (G : Graph V E) (A : Finset E) (v : V) :
    (incident G).mulVecLin (edgeBits A) v = ∑ e ∈ A, incident G v e := by
  change (∑ e, incident G v e * edgeBits A e) = _
  rw [← Finset.sum_subset (Finset.subset_univ A)
    (fun e _ h => show incident G v e * edgeBits A e = 0 by simp [edgeBits,h])]
  exact Finset.sum_congr rfl fun e he => by simp [edgeBits,he]

section Torus
variable {L : ℕ} [NeZero L]

theorem componentBondSet_reach (A : Finset (Bond L)) (a : Vertex L)
    {u v : Vertex L} (h : Reach (graph L) A u v)
    (hu : sameSupportComponent A a u) : Reach (graph L) (componentBondSet A a) u v := by
  induction h with
  | refl => exact .refl
  | @tail x y p hr ih =>
    obtain ⟨e,he,hEnds⟩ := hr
    have hx : componentOf (graph L) A x = componentOf (graph L) A a :=
      ((componentOf_eq_iff_reach (graph L) A _ _).mpr p).symm.trans hu
    have hHit : Hits (graph L) {x} e := hEnds.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have he' : e ∈ componentBondSet A a :=
      Finset.mem_filter.mpr ⟨he,(componentOf_eq_of_hit he hHit).trans hx⟩
    exact ih.tail ⟨e,he',hEnds⟩

theorem componentBondSet_whole (A : Finset (Bond L)) (a : Vertex L)
    (hn : (componentBondSet A a).Nonempty) : Whole (graph L) A (componentBondSet A a) := by
  refine ⟨hn,componentBondSet_subset A a,?_,?_⟩
  · intro e he f hf
    have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hf).2
    have p := (componentOf_eq_iff_reach (graph L) A _ _).mp (he'.trans hf'.symm)
    exact connected_bonds_of_reach (componentBondSet_reach A a p he') he hf (.inl rfl) (.inl rfl)
  · intro e he f hf ha
    have h := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hf,(componentOf_src_eq_of_adjacent h.1 hf ha).symm.trans h.2⟩

theorem nonliftable_component_nonempty {A : Finset (Bond L)} (hn : NonliftableSupport A) :
    A.Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  exact hn ⟨fun _ _ => 0,by simp [he,ConsistentBondLift]⟩

theorem componentBondSet_markedVertices (A : Finset (Bond L)) (a : Vertex L)
    (hn : (componentBondSet A a).Nonempty) (v : Vertex L) :
    v ∈ markedVertices (graph L) (componentBondSet A a) ↔ sameSupportComponent A a v := by
  constructor
  · rintro ⟨e,he,hh⟩
    have hm := Finset.mem_filter.mp he
    exact (componentOf_eq_of_hit hm.1 hh).symm.trans hm.2
  · intro hv
    obtain ⟨e,he⟩ := hn
    have hcomp := (Finset.mem_filter.mp he).2
    have p := componentBondSet_reach A a
      ((componentOf_eq_iff_reach (graph L) A _ _).mp (hcomp.trans hv.symm)) hcomp
    cases p with
    | refl => exact ⟨e,he,.inl rfl⟩
    | tail _ step =>
      obtain ⟨f,hf,hEnds⟩ := step
      exact ⟨f,hf,hEnds.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩

theorem componentBondSet_even (A : Finset (Bond L)) (a : Vertex L)
    (hA : even (graph L) (edgeBits A)) : even (graph L) (edgeBits (componentBondSet A a)) := by
  let C := componentBondSet A a
  change (incident (graph L)).mulVecLin (edgeBits C) = 0
  funext v
  rw [incident_edgeBits_apply_eq_sum]
  change (∑ e ∈ C, incident (graph L) v e) = 0
  have hz (e : Bond L) (hv : ¬ Hits (graph L) {v} e) : incident (graph L) v e = 0 := by
    have hs : v ≠ (graph L).src e := fun h => hv (.inl h.symm)
    have ht : v ≠ (graph L).dst e := fun h => hv (.inr h.symm)
    simp [incident,hs,ht]
  by_cases hv : sameSupportComponent A a v
  · have hs : ∑ e ∈ C, incident (graph L) v e = ∑ e ∈ A, incident (graph L) v e := by
      apply Finset.sum_subset (componentBondSet_subset A a)
      intro e he hn
      apply hz
      intro hh
      exact hn (Finset.mem_filter.mpr ⟨he,(componentOf_eq_of_hit he hh).trans hv⟩)
    rw [hs,← incident_edgeBits_apply_eq_sum]
    exact congrFun hA v
  · apply Finset.sum_eq_zero
    intro e he
    apply hz
    intro hh
    have hm := Finset.mem_filter.mp he
    exact hv ((componentOf_eq_of_hit hm.1 hh).symm.trans hm.2)

end Torus
end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticWholeComponents

-- P1 SOURCE PaperA.NativeLowTemperatureAreaCases block
/-
module

public import PaperA.NativeLowTemperatureSmallFaceConnect
public import PaperA.NativeLowTemperatureWindingPair
public import PaperA.NativeLowTemperaturePairMinimum

/-! The small-null filling estimate implies one-sided safety for the
prescribed decoder. Both the single-component and winding-pair updates
can compare the prescribed minimum with the old filling plus the flip. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift PaperA.NativePauli PaperA.PauliQuotient
open PaperA.Relay PaperA.LogicalFiber PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.DiamondNorm

variable {L : ℕ} [NeZero L]

def SmallNullR1BArea (L : ℕ) [NeZero L] : Prop :=
  ∀ (ord : LinearOrder (Face (Fin L))) (b : EC L) (hb : FillableSector b),
    b.support.card ≤ 2*L →
    (∀ C ∈ allParts meet b.support, componentZeroWinding C) →
      32 * (r1bFullSectorCorrection physicalEdgeOrder ord b hb).support.card ≤ 3*b.support.card^2

private theorem incident_null_of_sector_good {s : EC L} (good : ¬ lowTemperatureSectorBad s)
    (f : PhysicalFace (L := L)) :
    ∀ C ∈ allParts meet (incidentSectorChain s f.val).support, componentZeroWinding C := by
  have parts : allParts meet (incidentSectorChain s f.val).support = faceIncidentRawComponents s f.val :=
    componentGroupChain_parts (Finset.filter_subset _ _)
  rw [parts]
  intro C hc
  by_contra hn
  exact good (Or.inl ⟨C,(Finset.mem_filter.mp hc).1,hn⟩)

private theorem incident_length_of_sector_good {s : EC L} (good : ¬ lowTemperatureSectorBad s)
    (f : PhysicalFace (L := L)) : (incidentSectorChain s f.val).support.card ≤ 2*L := by
  rw [incidentSectorChain_card]
  by_contra! h
  exact good (Or.inr ⟨f,h⟩)

private theorem normalized_area_bound {u k : ℕ} (h : 32*u ≤ 3*k^2) (hk : k ≤ 2*L) :
    32*u ≤ 12*L^2 := by
  calc
    _ ≤ _ := h
    _ ≤ 3*(2*L)^2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hk 2)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem native_incident_area_of_small_null_fill (hL : 5 ≤ L)
    (nullArea : SmallNullR1BArea L) :
    NativeLowTemperatureIncidentArea hL := by
  intro kind s f hs good old new
  let ord := r1bSectorFaceOrder hL kind
  let b := incidentSectorChain s f.val
  let t := incidentSectorChain (s+boundaryFace f.val) f.val
  let F := r1bFullSectorCorrection physicalEdgeOrder ord b old
  let G := r1bFullSectorCorrection physicalEdgeOrder ord t new
  have n₀ : b.support.card ≤ 2*L := incident_length_of_sector_good good f
  have z₀ : ∀ C ∈ allParts meet b.support, componentZeroWinding C := incident_null_of_sector_good good f
  have a₀ : 32*F.support.card ≤ 12*L^2 := normalized_area_bound (nullArea ord b old n₀ z₀) n₀
  have hLsq : 25 ≤ L^2 := Nat.pow_le_pow_left hL 2
  have flip : t = b + boundaryFace f.val := incidentSectorChain_update s f.val
  have pad : fills t (F + atom f.val) := by
    rw [flip]
    exact fills_add_face (r1bFullSectorCorrection_fills hL physicalEdgeOrder ord b old) f.val f.property
  have unit : (atom f.val : FC L).support.card ≤ 1 :=
    (Finset.card_le_card Finsupp.support_single_subset).trans_eq (Finset.card_singleton _)
  have added : (F+atom f.val).support.card ≤ F.support.card + (atom f.val : FC L).support.card :=
    (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)
  change F.support.card + G.support.card + 1 < L^2
  by_cases few : (b.support ∩ (boundaryFace f.val).support).card ≤ 1
  · have single : allParts meet t.support = {t.support} :=
      updated_incident_singleton_of_at_most_one_occupied_face_edge hL s hs f few
    have a₁ : G.support.card ≤ (F+atom f.val).support.card :=
      r1b_full_correction_single_component_card_le hL physicalEdgeOrder ord new single _ pad
    omega
  · have enough : 2 ≤ (b.support ∩ (boundaryFace f.val).support).card := by omega
    have length : t.support.card + 2 * (b.support ∩ (boundaryFace f.val).support).card =
        b.support.card+4 := incidentSectorChain_card_update hL s f
    have n₁ : t.support.card ≤ 2*L := by omega
    by_cases zero : ∀ C ∈ allParts meet t.support, componentZeroWinding C
    · have a₁ : 32*G.support.card ≤ 12*L^2 := normalized_area_bound (nullArea ord t new n₁ zero) n₁
      omega
    · have wind : ∃ C ∈ allParts meet t.support, ¬ componentZeroWinding C := by
        simpa only [not_forall,exists_prop] using zero
      have a₁ : G.support.card ≤ (F+atom f.val).support.card :=
        r1b_full_correction_short_winding_card_le hL physicalEdgeOrder ord t new n₁ wind
          (F + atom f.val) pad
      omega

theorem native_explicit_low_temperature_tail_of_small_null_fill (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) {w : ℝ} (hw : Real.log 7 < w)
    (hX : ∀ e, w ≤ wX e) (hZ : ∀ e, w ≤ wZ e)
    (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (nullArea : SmallNullR1BArea L) (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ rates.rate HLS R V t) - LinearMap.id) ≤
      min 2 (explicitLowTemperatureConstant w * rates.gamma0 * t * (L : ℝ)^28 *
        Real.exp (-2*(w - Real.log 7)*(L : ℝ))) :=
  native_explicit_low_temperature_tail_of_incident_area hL wX wZ hw hX hZ rates HLS ha hs
    V hV hCode (native_incident_area_of_small_null_fill hL nullArea) t ht

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureAreaCases

-- P1 SOURCE PaperA.NativeLowTemperatureEmptyCuts block
/-
module

public import PaperA.NativeLowTemperatureStraightCycles

/-! A connected null support of length at most twice the period has
an unoccupied coordinate cut in every direction. This gives a seam-free
chart without requiring a simple-cycle decomposition. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Ising
open PaperA.Ising.StaticWinding PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def parallelBonds (A : Finset (Bond L)) (i : Axis) : Finset (Bond L) :=
  A.filter fun e => (bondAnchor e).1 = i

def layerBonds (A : Finset (Bond L)) (i : Axis) (k : Fin L) : Finset (Bond L) :=
  A.filter fun e => crossesLayer i k e

theorem layer_bonds_even_of_null (hL : 5 ≤ L) (A : Finset (Bond L)) (i : Axis)
    (evenA : even (graph L) (edgeBits A)) (null : h (edgeBits A) i = 0) (k : Fin L) :
    Even (layerBonds A i k).card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  have eq : ((layerBonds A i k).card : ZMod 2) = layerFlux i k A := by
    simp [layerBonds,layerFlux,← Finset.sum_filter]
  rw [eq,layerFlux_constant hL i A evenA k (-1),← winding_eq_layerFlux hL]
  exact null

theorem sum_layer_bonds_cards (A : Finset (Bond L)) (i : Axis) :
    (∑ k : Fin L, (layerBonds A i k).card) = (parallelBonds A i).card := by
  have fiber (k : Fin L) : layerBonds A i k =
      (parallelBonds A i).filter fun e => (bondAnchor e).2 i = k := by
    ext e
    unfold layerBonds parallelBonds
    exact ⟨fun h => let ⟨hA,hd,hk⟩ := Finset.mem_filter.mp h
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA,hd⟩,hk⟩,
      fun h => let ⟨ha,hk⟩ := Finset.mem_filter.mp h
        let ⟨hA,hd⟩ := Finset.mem_filter.mp ha
        Finset.mem_filter.mpr ⟨hA,hd,hk⟩⟩
  simp only [fiber]
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]

theorem short_connected_null_has_empty_cut (hL : 5 ≤ L) (A : Finset (Bond L)) (i : Axis)
    (evenA : even (graph L) (edgeBits A)) (null : h (edgeBits A) i = 0) (short : A.card ≤ 2*L)
    (root : Vertex L) (reach : ∀ e ∈ A, Reach (graph L) A root ((graph L).src e)) :
    ∃ k : Fin L, ∀ e ∈ A, ¬ crossesLayer i k e := by
  by_contra all
  push Not at all
  have two (k : Fin L) : 2 ≤ (layerBonds A i k).card := by
    obtain ⟨e,he,hcross⟩ := all k
    have pos : 0 < (layerBonds A i k).card :=
      Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hcross⟩⟩
    obtain ⟨m,hm⟩ := layer_bonds_even_of_null hL A i evenA null k
    omega
  have lower : 2*L ≤ (parallelBonds A i).card := by
    rw [← sum_layer_bonds_cards]
    calc
      _ = ∑ _k : Fin L, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun k _ => two k
  have sub : parallelBonds A i ⊆ A := Finset.filter_subset _ _
  have bound : 2*L ≤ A.card := lower.trans (Finset.card_le_card sub)
  have eq : parallelBonds A i = A :=
    Finset.eq_of_subset_of_card_le sub (short.trans lower)
  have parallel : ∀ e ∈ A, (bondAnchor e).1 = i := fun e he =>
    (Finset.mem_filter.mp (eq.symm ▸ he : e ∈ parallelBonds A i)).2
  have upper := Finset.card_le_card (support_subset_straight_of_parallel hL A i parallel root reach)
  rw [straightBondSet_card] at upper
  omega

theorem raw_small_null_component_has_empty_cuts (hL : 5 ≤ L) {s : EC L}
    (hs : FillableSector s) {C : Finset (Edge (Fin L))} (hC : C ∈ allParts meet s.support)
    (short : C.card ≤ 2*L) (null : componentZeroWinding C) :
    ∀ i : Axis, ∃ k : Fin L, ∀ e ∈ readBondSupport C, ¬ crossesLayer i k e := by
  intro i
  have legal := rawComponent_legal hs hC
  have size := congrArg Finset.card (readBondSupport_projects C legal)
  have size' : (readBondSupport C).card ≤ 2*L := by
    rw [Finset.card_map] at size
    exact size.le.trans short
  have zero : h (edgeBits (readBondSupport C)) i = 0 := by
    change winding i (edgeEncoding (edgeBits (readBondSupport C))) = 0
    rw [readBondSupport_eq_encoding C legal]
    exact null i
  obtain ⟨r,reach⟩ := raw_component_has_bond_root s hs C hC
  exact short_connected_null_has_empty_cut hL _ i (rawComponent_bondEven hs hC) zero size' r reach

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureEmptyCuts

-- P1 SOURCE PaperA.NativeLowTemperatureEndpointCone block
/-
module

public import PaperA.NativeLowTemperatureEndpointSweep
public import PaperA.TorusHomotopy

/-! Any choice of an endpoint in each coordinate yields a filling of
closed positive-degree chains in the arc box. Its support is bounded
atomwise by the corresponding sum of coordinate sweep lengths. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L : ℕ} [NeZero L]

def endpointCone : {n : ℕ} → (Fin n → Arc L) → (Fin n → Bool) → Map (Word L n) (Word L n)
  | 0, _, _ => 0
  | _+1, B, upper => extend fun a => match a with
    | vertex x => arcSweep (B 0) (upper 0) x +
      (cons (vertex (arcSweepEndpoint (B 0) (upper 0)))).comp (endpointCone (Fin.tail B) (Fin.tail upper))
    | edge _ => 0

def endpointRoot : {n : ℕ} → (Fin n → Arc L) → (Fin n → Bool) → Word L n
  | 0, _, _ => ()
  | _+1, B, upper =>
      (vertex (arcSweepEndpoint (B 0) (upper 0)),endpointRoot (Fin.tail B) (Fin.tail upper))

def endpointConeCost : {n : ℕ} → (Fin n → Arc L) → (Fin n → Bool) → Word L n → ℕ
  | 0, _, _, _ => 0
  | _+1, B, upper, (a,w) => match a with
    | vertex x => arcSweepLength (B 0) (upper 0) x + endpointConeCost (Fin.tail B) (Fin.tail upper) w
    | edge _ => 0

@[simp] theorem endpointCone_vertex {n} (B : Fin (n+1) → Arc L) (upper : Fin (n+1) → Bool)
    (x : Fin L) (c : Chain (Word L n)) :
    endpointCone B upper (cons (vertex x) c) = arcSweep (B 0) (upper 0) x c +
      cons (vertex (arcSweepEndpoint (B 0) (upper 0))) (endpointCone (Fin.tail B) (Fin.tail upper) c) := by
  rw [endpointCone,extend_cons]
  rfl

@[simp] theorem endpointCone_edge {n} (B : Fin (n+1) → Arc L) (upper : Fin (n+1) → Bool)
    (x : Fin L) (c : Chain (Word L n)) :
    endpointCone B upper (cons (edge x) c) = 0 := by
  rw [endpointCone,extend_cons]
  rfl

private theorem regroup {M : Type*} (p a b v w : Chain M) :
    (p+a+b+v)+(p+w) = b+(a+(v+w)) := by
  calc
    _ = (b+(a+(v+w)))+(p+p) := by ac_rfl
    _ = _ := by rw [ZModModule.add_self,add_zero]

theorem endpoint_cone_homotopy_atom {n : ℕ} (B : Fin n → Arc L) (upper : Fin n → Bool)
    (w : Word L n) (inside : insideWord B w) :
    d n (endpointCone B upper (atom w)) + endpointCone B upper (d n (atom w)) =
      atom w + (if degree w = 0 then atom (endpointRoot B upper) else 0) := by
  induction n with
  | zero => cases w; simp [d,endpointCone,degree,endpointRoot,ZModModule.add_self]
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    obtain ⟨ha,hw⟩ := inside
    rw [← cons_atom a w]
    cases a with
    | vertex x =>
      rw [endpointCone_vertex,map_add,d_arcSweep (B 0) (upper 0) x ha,
        d_vertex,d_vertex,endpointCone_vertex]
      have tail := congrArg (cons (vertex (arcSweepEndpoint (B 0) (upper 0))))
        (ih (Fin.tail B) (Fin.tail upper) w hw)
      rw [map_add,map_add] at tail
      simp only [degree]
      rw [regroup,tail,← add_assoc (cons (vertex (arcSweepEndpoint (B 0) (upper 0))) (atom w)),
        ZModModule.add_self,zero_add]
      by_cases hz : degree w = 0 <;> simp [hz,endpointRoot]
      exact cons_atom (n := n) _ _
    | edge x =>
      rw [endpointCone_edge,map_zero,zero_add,d_edge,map_add,map_add,endpointCone_edge,zero_add,
        endpointCone_vertex,endpointCone_vertex]
      simp only [degree,Nat.succ_ne_zero,ite_false,add_zero]
      have step := arcSweep_step (B 0) (upper 0) x ha (atom w)
      generalize arcSweep (B 0) (upper 0) x (atom w) = a at step ⊢
      generalize arcSweep (B 0) (upper 0) (x+1) (atom w) = b at step ⊢
      let t := cons (vertex (arcSweepEndpoint (B 0) (upper 0)))
        (endpointCone (Fin.tail B) (Fin.tail upper) (atom w))
      change a+t+(b+t) = cons (edge x) (atom w)
      calc
        _ = (a+b)+(t+t) := by ac_rfl
        _ = _ := by rw [ZModModule.add_self,add_zero,step]

theorem endpoint_cone_boundary {n q : ℕ} (B : Fin n → Arc L) (upper : Fin n → Bool)
    (hq : 0 < q) (c : Chain (Word L n)) (hc : c ∈ localChains B q) (closed : d n c = 0) :
    d n (endpointCone B upper c) = c := by
  have term (w) (hw : w ∈ c.support) :
      d n (endpointCone B upper (atom w)) + endpointCone B upper (d n (atom w)) = atom w := by
    obtain ⟨inside,deg⟩ := hc hw
    simpa [deg,Nat.ne_of_gt hq] using endpoint_cone_homotopy_atom B upper w inside
  have combined : d n (endpointCone B upper c) + endpointCone B upper (d n c) = c := by
    conv_lhs => rw [← expand_atoms c]
    simp only [map_sum,map_smul,← Finset.sum_add_distrib,← smul_add]
    exact (Finset.sum_congr rfl fun w hw => congrArg (c w • ·) (term w hw)).trans (expand_atoms c)
  simpa [closed] using combined

private theorem cons_card_le {n : ℕ} (a : Tile L) (c : Chain (Word L n)) :
    (cons a c).support.card ≤ c.support.card := by
  exact (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le

theorem endpoint_cone_atom_card_le {n : ℕ} (B : Fin n → Arc L) (upper : Fin n → Bool) (w : Word L n) :
    (endpointCone B upper (atom w)).support.card ≤ endpointConeCost B upper w := by
  induction n with
  | zero => simp [endpointCone,endpointConeCost]
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    rw [← cons_atom a w]
    cases a with
    | edge x => rw [endpointCone_edge,endpointConeCost]; simp
    | vertex x =>
      rw [endpointCone_vertex,endpointConeCost]
      exact ((Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add (arcSweep_atom_card_le (B 0) (upper 0) x w)
          ((cons_card_le _ _).trans (ih _ _ w)))

omit [NeZero L] in
private theorem cons_mem_grade {n q : ℕ} (a : Tile L) {c : Chain (Word L n)}
    (hc : c ∈ grade q) : cons a c ∈ grade (match a with | vertex _ => q | edge _ => q+1) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  cases a <;> simp [degree,show degree v = q from hc hv]

private theorem arcSweep_mem_grade {n q : ℕ} (A : Arc L) (upper : Bool) (x : Fin L)
    {c : Chain (Word L n)} (hc : c ∈ grade q) :
    arcSweep A upper x c ∈ grade (q+1) := by
  rw [arcSweep,sweep,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun _ _ => cons_mem_grade (edge _) hc

private theorem endpoint_cone_atom_mem_grade {n : ℕ} (B : Fin n → Arc L)
    (upper : Fin n → Bool) (w : Word L n) :
    endpointCone B upper (atom w) ∈ grade (degree w+1) := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    rw [← cons_atom a w]
    cases a with
    | edge x => rw [endpointCone_edge]; exact Submodule.zero_mem _
    | vertex x =>
      rw [endpointCone_vertex]
      exact Submodule.add_mem _ (arcSweep_mem_grade _ _ _ (grade_atom w))
        (cons_mem_grade (vertex _) (ih _ _ w))

theorem endpoint_cone_mem_grade {n q : ℕ} (B : Fin n → Arc L)
    (upper : Fin n → Bool) (c : Chain (Word L n)) (hc : c ∈ grade q) :
    endpointCone B upper c ∈ grade (q+1) := by
  rw [← expand_atoms c,map_sum]
  apply Submodule.sum_mem
  intro w hw
  rw [map_smul,← show degree w = q from hc hw]
  exact Submodule.smul_mem _ _ (endpoint_cone_atom_mem_grade B upper w)

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureEndpointCone

-- P1 SOURCE PaperA.NativeLowTemperatureEuler block
/-
module

public import PaperA.NativeLowTemperatureTrailCount
public import PaperA.IsingSourcePaths

/-! A connected even occupied set has a closed edge trail using exactly its
bonds. The trail is admitted by the same enumeration used in the tail bound. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

/-- An edge trail records its exact support and may revisit vertices. -/
inductive OccupiedTrail (G : Graph V E) : V → V → Finset E → Prop
  | nil (u) : OccupiedTrail G u u ∅
  | cons {u x v e A}
      (ends : (G.src e = u ∧ G.dst e = x) ∨ (G.src e = x ∧ G.dst e = u))
      (fresh : e ∉ A) (tail : OccupiedTrail G x v A) :
      OccupiedTrail G u v (insert e A)

private theorem destination_eq_of_ends {G : Graph V E} {u x : V} {e : E}
    (ends : (G.src e = u ∧ G.dst e = x) ∨ (G.src e = x ∧ G.dst e = u)) :
    trailDestination G u e = x := by
  rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [trailDestination,h₁,h₂]
  · unfold trailDestination
    split
    · rename_i h
      exact h₂.trans (h.symm.trans h₁)
    · exact h₁

theorem OccupiedTrail.mem_trailSupports {G : Graph V E} {u v : V} {A : Finset E}
    (trail : OccupiedTrail G u v A) {allowed : Finset E} (sub : A ⊆ allowed) :
    A ∈ trailSupports G allowed u A.card := by
  induction trail generalizing allowed with
  | nil u => simp [trailSupports]
  | @cons u x v e T ends fresh tail ih =>
    rw [Finset.card_insert_of_notMem fresh,trailSupports]
    have he : e ∈ allowed := sub (Finset.mem_insert_self _ _)
    have incident : e ∈ incidentEdges G u := by
      simpa [incidentEdges] using ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have hsub : T ⊆ allowed.erase e := by
      intro f hf
      exact Finset.mem_erase.mpr ⟨fun h => fresh (h ▸ hf),sub (Finset.mem_insert_of_mem hf)⟩
    refine Finset.mem_biUnion.mpr ⟨e,Finset.mem_inter.mpr ⟨he,incident⟩,?_⟩
    rw [destination_eq_of_ends ends]
    exact Finset.mem_image_of_mem _ (ih hsub)

private theorem trail_of_simplePath {G : Graph V E} {u v : V} {A : Finset E} {S : Finset V}
    (path : SimplePath G u v A S) : OccupiedTrail G u v A := by
  induction path with
  | nil u => exact .nil u
  | cons ends _ fresh tail ih => exact .cons ends fresh ih

private theorem trailBits_insert {e : E} {A : Finset E} (fresh : e ∉ A) :
    edgeBits (insert e A) = edgeBits {e} + edgeBits A := by
  funext f
  by_cases h : f = e
  · subst f
    simp [edgeBits,fresh]
  · simp [edgeBits,h]

private theorem boundary_of_trail {G : Graph V E} {u v : V} {A : Finset E}
    (trail : OccupiedTrail G u v A) :
    (incident G).mulVecLin (edgeBits A) = twoSource u v := by
  induction trail with
  | nil u =>
    have zero : edgeBits (∅ : Finset E) = 0 := by funext f; simp [edgeBits]
    rw [zero,map_zero]
    simp [twoSource,ZModModule.add_self]
  | @cons u x v e T ends fresh tail ih =>
    rw [trailBits_insert fresh,map_add,boundary_singleton,ih]
    have he : twoSource (G.src e) (G.dst e) = twoSource u x := by
      rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,twoSource,add_comm]
    rw [he]
    unfold twoSource
    calc
      _ = (Pi.single u 1 + Pi.single v 1) + (Pi.single x 1 + Pi.single x 1) := by abel
      _ = _ := by rw [ZModModule.add_self,add_zero]

private theorem boundary_sdiff_of_closed {G : Graph V E} {A P : Finset E}
    (sub : P ⊆ A) (closed : even G (edgeBits P)) :
    (incident G).mulVecLin (edgeBits (A \ P)) = (incident G).mulVecLin (edgeBits A) := by
  have split : edgeBits (A \ P) + edgeBits P = edgeBits A := by
    funext e
    by_cases h : e ∈ P
    · simp [edgeBits,h,sub h]
    · simp [edgeBits,h]
  have h := congrArg (incident G).mulVecLin split
  change (incident G).mulVecLin (edgeBits P) = 0 at closed
  simpa only [map_add,closed,add_zero] using h

private theorem closed_trail_through_edge {G : Graph V E} {A : Finset E}
    (closed : even G (edgeBits A)) {u : V} {e : E} (he : e ∈ A)
    (hu : G.src e = u ∨ G.dst e = u) :
    ∃ B, B ⊆ A ∧ e ∈ B ∧ OccupiedTrail G u u B := by
  let v := trailDestination G u e
  have ends : (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) := by
    by_cases h : G.src e = u
    · exact Or.inl ⟨h,by simp [v,trailDestination,h]⟩
    · exact Or.inr ⟨by simp [v,trailDestination,h],hu.resolve_left h⟩
  have split : insert e (A.erase e) = A := Finset.insert_erase he
  have hbulk : (incident G).mulVecLin (edgeBits A) = 0 := closed
  have hEdge : twoSource (G.src e) (G.dst e) = twoSource v u := by
    rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,twoSource,add_comm]
  rw [← split,trailBits_insert (Finset.notMem_erase _ _),map_add,boundary_singleton,hEdge] at hbulk
  have rem : (incident G).mulVecLin (edgeBits (A.erase e)) = twoSource v u := by
    have hh := ZModModule.add_self (twoSource v u)
    exact add_left_cancel (hbulk.trans hh.symm)
  obtain ⟨P,S,hP,path⟩ := (reach_of_boundary rem).exists_simplePath
  have fresh : e ∉ P := fun h => (Finset.notMem_erase e A) (hP h)
  exact ⟨insert e P,Finset.insert_subset he (hP.trans (Finset.erase_subset _ _)),
    Finset.mem_insert_self _ _,.cons ends fresh (trail_of_simplePath path)⟩

private theorem append_trails {G : Graph V E} {u v w : V} {A B : Finset E}
    (p : OccupiedTrail G u v A) (q : OccupiedTrail G v w B) (hd : Disjoint A B) :
    OccupiedTrail G u w (A ∪ B) := by
  induction p with
  | nil u => simpa only [Finset.empty_union] using q
  | @cons u x v e T ends fresh tail ih =>
    rw [Finset.insert_union]
    apply OccupiedTrail.cons ends
    · simp only [Finset.mem_union,not_or]
      exact ⟨fresh,fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) h⟩
    · exact ih q (hd.mono_left (Finset.subset_insert _ _))

/-- The visited vertices consist of the starting point and the endpoints
of the edges used by the trail. -/
def Visits (G : Graph V E) (u : V) (A : Finset E) (x : V) : Prop :=
  x = u ∨ ∃ e ∈ A, G.src e = x ∨ G.dst e = x

private theorem splice_closed_trail {G : Graph V E} {u v x : V} {A B : Finset E}
    (p : OccupiedTrail G u v A) (visits : Visits G u A x)
    (q : OccupiedTrail G x x B) (hd : Disjoint A B) :
    OccupiedTrail G u v (A ∪ B) := by
  induction p with
  | nil u =>
    have h : x = u := by simpa [Visits] using visits
    subst x
    simpa only [Finset.empty_union] using q
  | @cons u y v e T ends fresh tail ih =>
    by_cases hux : x = u
    · subst x
      rw [Finset.union_comm]
      exact append_trails q (.cons ends fresh tail) hd.symm
    · have htail : Visits G y T x := by
        obtain ⟨f,hf,hx⟩ := visits.resolve_left hux
        rcases Finset.mem_insert.mp hf with rfl | hf
        · rcases ends with ⟨ha,hb⟩ | ⟨ha,hb⟩
          · exact Or.inl (hx.elim (fun he => (hux (he.symm.trans ha)).elim) (fun he => he.symm.trans hb))
          · exact Or.inl (hx.elim (fun he => he.symm.trans ha) (fun he => (hux (he.symm.trans hb)).elim))
        · exact Or.inr ⟨f,hf,hx⟩
      rw [Finset.insert_union]
      apply OccupiedTrail.cons ends
      · simp only [Finset.mem_union,not_or]
        exact ⟨fresh,fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) h⟩
      · exact ih htail (hd.mono_left (Finset.subset_insert _ _))

/-- Finite Euler construction by maximal closed trail and splicing. The
root hypothesis covers every edge of the occupied support. -/
theorem occupiedTrail_of_even_rooted (G : Graph V E) {A : Finset E} (root : V)
    (closed : even G (edgeBits A)) (reach : ∀ e ∈ A, Reach G A root (G.src e)) :
    OccupiedTrail G root root A := by
  let family : Set (Finset E) := {P | P ⊆ A ∧ OccupiedTrail G root root P}
  have exists_empty : family.Nonempty := ⟨∅,Finset.empty_subset _, .nil root⟩
  obtain ⟨P,hP,hmax⟩ := Set.exists_max_image family Finset.card (Set.toFinite _) exists_empty
  obtain ⟨sub,trail⟩ := hP
  have hclosed : even G (edgeBits P) := by
    change (incident G).mulVecLin (edgeBits P) = 0
    rw [boundary_of_trail trail]
    simp [twoSource,ZModModule.add_self]
  have hrem : even G (edgeBits (A \ P)) := by
    change (incident G).mulVecLin (edgeBits (A \ P)) = 0
    rw [boundary_sdiff_of_closed sub hclosed]
    exact closed
  have no_unused_at_visited (x : V) (visited : Visits G root P x)
      (e : E) (he : e ∈ A) (incident : G.src e = x ∨ G.dst e = x) : e ∈ P := by
    by_contra unused
    obtain ⟨B,hB,heB,q⟩ := closed_trail_through_edge hrem (Finset.mem_sdiff.mpr ⟨he,unused⟩) incident
    have hd : Disjoint P B := Finset.disjoint_left.mpr fun f hf hfB => (Finset.mem_sdiff.mp (hB hfB)).2 hf
    have choice : P ∪ B ∈ family :=
      ⟨Finset.union_subset sub (hB.trans Finset.sdiff_subset),splice_closed_trail trail visited q hd⟩
    have larger := hmax (P ∪ B) choice
    rw [Finset.card_union_of_disjoint hd] at larger
    have hpos : 0 < B.card := Finset.card_pos.mpr ⟨e,heB⟩
    omega
  have visited_of_reach {x : V} (path : Reach G A root x) : Visits G root P x := by
    induction path with
    | refl => exact Or.inl rfl
    | tail _ step ih =>
      rcases step with ⟨e,he,⟨hs,hd⟩ | ⟨hs,hd⟩⟩
      · exact Or.inr ⟨e,no_unused_at_visited _ ih e he (Or.inl hs),Or.inr hd⟩
      · exact Or.inr ⟨e,no_unused_at_visited _ ih e he (Or.inr hd),Or.inl hs⟩
  have eq : P = A := Finset.Subset.antisymm sub fun e he =>
    no_unused_at_visited _ (visited_of_reach (reach e he)) e he (Or.inl rfl)
  exact eq ▸ trail

theorem mem_trailSupports_of_even_rooted (G : Graph V E) {A : Finset E} (root : V)
    (closed : even G (edgeBits A)) (reach : ∀ e ∈ A, Reach G A root (G.src e)) :
    A ∈ trailSupports G Finset.univ root A.card :=
  (occupiedTrail_of_even_rooted G root closed reach).mem_trailSupports (Finset.subset_univ _)

/-- An occupied edge in an even support has a route joining its ends
that avoids that edge. -/
theorem reach_between_ends_after_erasing_even_edge (G : Graph V E) {A : Finset E}
    (closed : even G (edgeBits A)) {e : E} (he : e ∈ A) :
    Reach G (A.erase e) (G.src e) (G.dst e) := by
  have bulk : (incident G).mulVecLin (edgeBits A) = 0 := closed
  conv_lhs at bulk => rw [← Finset.insert_erase he,trailBits_insert (Finset.notMem_erase _ _),
    map_add,boundary_singleton]
  apply reach_of_boundary
  exact add_left_cancel (bulk.trans (ZModModule.add_self (twoSource (G.src e) (G.dst e))).symm)

theorem reach_after_erasing_even_edge (G : Graph V E) {A : Finset E}
    (closed : even G (edgeBits A)) {e : E} (he : e ∈ A) {u v : V}
    (path : Reach G A u v) : Reach G (A.erase e) u v := by
  have detour := reach_between_ends_after_erasing_even_edge G closed he
  have reverse := (componentOf_eq_iff_reach G (A.erase e) _ _).mp
    ((componentOf_eq_iff_reach G (A.erase e) _ _).mpr detour).symm
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨f,hf,ends⟩ := step
    by_cases same : f = e
    · subst f
      apply ih.trans
      rcases ends with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact h₁ ▸ h₂ ▸ detour
      · exact h₁ ▸ h₂ ▸ reverse
    · exact ih.tail ⟨f,Finset.mem_erase.mpr ⟨same,hf⟩,ends⟩

theorem reach_after_discarding_at_most_one_even_edge (G : Graph V E) {A D : Finset E}
    (closed : even G (edgeBits A)) (one : (A ∩ D).card ≤ 1) {u v : V}
    (path : Reach G A u v) : Reach G (A \ D) u v := by
  by_cases hn : (A ∩ D).Nonempty
  · have eq : (A ∩ D).card = 1 := le_antisymm one (Finset.card_pos.mpr hn)
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp eq
    have mem : e ∈ A ∩ D := he.symm ▸ Finset.mem_singleton_self e
    have diff : A \ D = A.erase e := by
      ext f
      simp only [Finset.mem_sdiff,Finset.mem_erase]
      constructor
      · rintro ⟨hf,notD⟩
        exact ⟨fun h => notD (h.symm ▸ (Finset.mem_inter.mp mem).2),hf⟩
      · rintro ⟨hne,hf⟩
        refine ⟨hf,?_⟩
        intro hD
        have hI : f ∈ A ∩ D := Finset.mem_inter.mpr ⟨hf,hD⟩
        exact hne (Finset.mem_singleton.mp (he ▸ hI))
    rw [diff]
    exact reach_after_erasing_even_edge G closed (Finset.mem_inter.mp mem).1 path
  · have sub : A ⊆ A \ D := by
      intro e he
      refine Finset.mem_sdiff.mpr ⟨he,?_⟩
      exact fun hf => hn ⟨e,Finset.mem_inter.mpr ⟨he,hf⟩⟩
    exact reach_mono G sub path


end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureEuler

-- P1 SOURCE PaperA.NativeLowTemperaturePaperTail block
/-
module

public import PaperA.NativeLowTemperatureSweepBudget
public import PaperA.RelayLiftedComponentChain
public import PaperA.ProjectionSafety

/-! The quantitative null-component filling, and the explicit
low-temperature tail for the prescribed R1-B decoder. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift PaperA.NativePauli PaperA.PauliQuotient
open PaperA.Relay PaperA.LogicalFiber PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.DiamondNorm
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

theorem endpoint_cone_bond_chain_card_le (B : Axis → Arc L) (upper : Axis → Bool) (A : Finset (Bond L)) :
    (endpointCone B upper (bondMaskChain A)).support.card ≤
      ∑ e ∈ A, endpointConeCost B upper (edgeKey e.val) := by
  rw [bondMaskChain_sum,map_sum]
  exact (card_support_finset_sum_le A _).trans
    (Finset.sum_le_sum fun e _ => endpoint_cone_atom_card_le B upper (edgeKey e.val))

theorem faceCoordinates_fills_with_card (hL : 5 ≤ L) (b : EC L)
    (legalB : ∀ e ∈ b.support, legalEdge e) (q : Chain (Word L 4)) (degreeQ : q ∈ grade 2)
    (boundary : d 4 q = recode edgeKey b) :
    fills b (faceCoordinates q) ∧ (faceCoordinates q).support.card = q.support.card := by
  let F := faceCoordinates q
  have legal : ∀ f ∈ F.support, legalFace f := faceCoordinates_legal q
  have eq : recode faceKey F = q := face_roundtrip hL q degreeQ
  have witness : fills b F := by
    refine ⟨legal,?_⟩
    have same : recode edgeKey (boundary₂ F) = recode edgeKey b := by
      rw [← d_faces F legal,eq,boundary]
    have legalBoundary : ∀ e ∈ (boundary₂ F).support, legalEdge e :=
      boundary₂_valid_of_faces legal
    exact Finsupp.mapDomain_injOn {e | legalEdge e}
      (fun _ he _ hg h => key_injective hL he hg h) (fun {_} he => legalBoundary _ he)
      (fun {_} he => legalB _ he) same
  refine ⟨witness,?_⟩
  have inj : Set.InjOn (faceKey (L := L)) ↑F.support :=
    fun p hp q hq h => faceKey_injective hL (legal p hp) (legal q hq) h
  change F.support.card = q.support.card
  conv_rhs => rw [← eq]
  change F.support.card = (F.mapDomain faceKey).support.card
  rw [Finsupp.mapDomain_support_of_injOn _ inj,Finset.card_image_of_injOn inj]

theorem small_null_component_fill (hL : 5 ≤ L) : SmallNullComponentFill L := by
  intro s hs C hC short null
  let A := readBondSupport C
  have legal := rawComponent_legal hs hC
  have encode : edgeEncoding (edgeBits A) = edgeChain C := readBondSupport_eq_encoding C legal
  have size : A.card = C.card := by
    have h := congrArg Finset.card (readBondSupport_projects C legal)
    simpa only [Finset.card_map] using h
  have evenA : even (graph L) (edgeBits A) := rawComponent_bondEven hs hC
  have nullA (i : Axis) : h (edgeBits A) i = 0 := by
    change winding i (edgeEncoding (edgeBits A)) = 0
    rw [encode]
    exact null i
  obtain ⟨r,reach⟩ := raw_component_has_bond_root s hs C hC
  obtain ⟨B,hB,inside⟩ := short_connected_null_has_bounded_arcs hL A evenA nullA
    (size.le.trans short) r reach
  obtain ⟨upper,budget⟩ := exists_endpoint_choice_with_bond_cost hL A B hB inside
  let chain := bondMaskChain A
  have inChain : chain ∈ localChains B 1 := by
    intro w hw
    change w ∈ (bondMaskChain A).support at hw
    rw [bondMaskChain_support hL A] at hw
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hw
    change insideWord B (edgeKey e.val) ∧ degree (edgeKey e.val) = 1
    refine ⟨(insideWord_fin4_iff_tiles B _).mpr (inside e he),?_⟩
    rw [edgeKey_bond_anchor hL,degree_dirs,dirs_native,Finset.card_singleton]
  let q := endpointCone B upper chain
  have deg : q ∈ grade 2 := endpoint_cone_mem_grade B upper chain fun _ hw => (inChain hw).2
  have bd : d 4 q = recode edgeKey (edgeChain C) := by
    rw [show d 4 q = chain from endpoint_cone_boundary B upper (by decide : 0 < 1)
      chain inChain (bondMaskChain_closed A evenA)]
    change recode edgeKey (edgeEncoding (edgeBits A)) = _
    rw [encode]
  have legal' : ∀ e ∈ (edgeChain C).support, legalEdge e := by
    rwa [raw_edgeChain_support]
  obtain ⟨hF,cards⟩ := faceCoordinates_fills_with_card hL (edgeChain C) legal' q deg bd
  refine ⟨faceCoordinates q,hF,?_⟩
  rw [cards,← size]
  exact (Nat.mul_le_mul_left 32 (endpoint_cone_bond_chain_card_le B upper A)).trans budget

theorem native_explicit_low_temperature_tail (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) {w : ℝ} (hw : Real.log 7 < w)
    (hX : ∀ e, w ≤ wX e) (hZ : ∀ e, w ≤ wZ e)
    (rates : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (ht : 0 ≤ t) :
    let R := canonicalR1BFullData hL
    diamondNorm ((nativePrescribedRecovery hL R V hV hCode).val.comp
        (encodedEvolution hL wX wZ rates.rate HLS R V t) - LinearMap.id) ≤
      min 2 (explicitLowTemperatureConstant w * rates.gamma0 * t * (L : ℝ)^28 *
        Real.exp (-2*(w - Real.log 7)*(L : ℝ))) :=
  native_explicit_low_temperature_tail_of_component_fill hL wX wZ hw hX hZ rates HLS ha hs
    V hV hCode (small_null_component_fill hL) t ht

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperaturePaperTail

-- P1 SOURCE PaperA.NativeLowTemperatureSmallFaceConnect block
/-
module

public import PaperA.NativeLowTemperatureFillingMinima
public import PaperA.RelayNativeFaceCycle
public import PaperA.IsingStaticWholeComponents

/-! When at most one face edge was already occupied, all new incident
edges belong to a single connected component of the original torus. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.StaticWinding PaperA.NativePauli
open PaperA.CompletePauliLift PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

private theorem reach_reverse {V E : Type*} {G : Graph V E} {A : Finset E} {u v : V}
    (path : Reach G A u v) : Reach G A v u :=
  (componentOf_eq_iff_reach G A _ _).mp ((componentOf_eq_iff_reach G A _ _).mpr path).symm

private theorem native_cycle_indices_cover_corners (hL : 5 ≤ L) (f : PhysicalFace (L := L))
    (v : Vertex L) (hv : corner f.val.shape v) :
    ∃ i : Fin 4, (nativeFaceCycle hL f).vertex i = v := by
  let c := nativeFaceCycle hL f
  let Q := (Finset.univ : Finset (Bool × Bool)).image (physicalCorner f.val)
  let R := (Finset.univ : Finset (Fin 4)).image c.vertex
  have included : R ⊆ Q := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    apply mem_four_physical_corners f
    have bondIn : (c.bond i).val ∈ (boundaryFace f.val).support := by
      apply (mem_readBondSupport _ _).mp
      rw [← c.boundary]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    apply boundary_corners f.val bondIn
    apply (bond_corner_iff _ _).mpr
    rcases c.ends i with ⟨h₁,_⟩ | ⟨_,h₂⟩
    · exact Or.inl h₁
    · exact Or.inr h₂
  have rc : R.card = 4 := by
    unfold R
    rw [Finset.card_image_of_injective _ c.vertex_injective,Finset.card_univ,Fintype.card_fin]
  have qc : Q.card ≤ 4 := Finset.card_image_le.trans (by simp [Fintype.card_prod,Fintype.card_bool])
  have eq : R = Q := Finset.eq_of_subset_of_card_le included (rc.symm ▸ qc)
  have mem : v ∈ R := eq.symm ▸ mem_four_physical_corners f v hv
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
  exact ⟨i,hi⟩

private theorem remaining_face_connected (hL : 5 ≤ L) (f : PhysicalFace (L := L))
    (B : Finset (Bond L))
    (few : (B ∩ readBondSupport (boundaryFace f.val).support).card ≤ 1) :
    let D := readBondSupport (boundaryFace f.val).support
    (D \ B).Nonempty ∧ ∃ root : Vertex L, ∀ v, corner f.val.shape v → Reach (graph L) (D \ B) root v := by
  let c := nativeFaceCycle hL f
  let D := readBondSupport (boundaryFace f.val).support
  intro D'
  have boundary (i : Fin 4) : c.bond i ∈ D := by
    change c.bond i ∈ readBondSupport (boundaryFace f.val).support
    rw [← c.boundary]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have avoid : ∃ k : Fin 4, ∀ i ≠ k, c.bond i ∉ B := by
    by_cases has : ∃ k, c.bond k ∈ B
    · obtain ⟨k,hk⟩ := has
      refine ⟨k,?_⟩
      intro i ne hi
      have eq := Finset.card_le_one.mp few (c.bond i) (Finset.mem_inter.mpr ⟨hi,boundary i⟩)
        (c.bond k) (Finset.mem_inter.mpr ⟨hk,boundary k⟩)
      exact ne (c.bond_injective eq)
    · exact ⟨0,fun i _ hi => has ⟨i,hi⟩⟩
  obtain ⟨k,hk⟩ := avoid
  have h₁ : k+1 ≠ k := by fin_cases k <;> decide
  have h₂ : k+2 ≠ k := by fin_cases k <;> decide
  have h₃ : k+3 ≠ k := by fin_cases k <;> decide
  have step (i : Fin 4) (ne : i ≠ k) : Step (graph L) (D \ B) (c.vertex i) (c.vertex (i+1)) :=
    ⟨c.bond i,Finset.mem_sdiff.mpr ⟨boundary i,hk i ne⟩,c.ends i⟩
  refine ⟨⟨c.bond (k+1),Finset.mem_sdiff.mpr ⟨boundary _,hk _ h₁⟩⟩,c.vertex (k+1),?_⟩
  intro v hv
  obtain ⟨i,rfl⟩ := native_cycle_indices_cover_corners hL f v hv
  have one : Reach (graph L) (D \ B) (c.vertex (k+1)) (c.vertex (k+2)) := by
    simpa [add_assoc] using (Relation.ReflTransGen.single (step (k+1) h₁))
  have two : Reach (graph L) (D \ B) (c.vertex (k+1)) (c.vertex (k+3)) := by
    simpa [add_assoc] using one.tail (step (k+2) h₂)
  have three : Reach (graph L) (D \ B) (c.vertex (k+1)) (c.vertex k) := by
    have eq : k+3+1 = k := by fin_cases k <;> decide
    simpa only [eq] using two.tail (step (k+3) h₃)
  have positions : i = k+1 ∨ i = k+2 ∨ i = k+3 ∨ i = k := by
    fin_cases k <;> fin_cases i <;> decide
  rcases positions with rfl | rfl | rfl | rfl
  · exact .refl
  · exact one
  · exact two
  · exact three

private theorem raw_single_component_of_bond_root {S : Finset (Edge (Fin L))}
    (legal : ∀ e ∈ S, legalEdge e) (hne : (readBondSupport S).Nonempty)
    (root : Vertex L) (reach : ∀ e ∈ readBondSupport S, Reach (graph L) (readBondSupport S) root ((graph L).src e)) :
    allParts meet S = {S} := by
  have full : ∀ (a : Bond L), a ∈ readBondSupport S → part meet S a.val = S := by
    intro a ha
    ext f
    constructor
    · exact fun h => (Finset.mem_filter.mp h).1
    · intro hf
      let b : Bond L := ⟨f,legal f hf⟩
      have hb : b ∈ readBondSupport S := (mem_readBondSupport _ _).mpr hf
      have path := (reach_reverse (reach a ha)).trans (reach b hb)
      have hConn := connected_bonds_of_reach path ha hb (Or.inl rfl) (Or.inl rfl)
      have inPart : b ∈ part (PaperA.Relay.Exchange.Adjacent (graph L)) (readBondSupport S) a :=
        Finset.mem_filter.mpr ⟨hb,hConn⟩
      rw [← readBondSupport_part S legal a] at inPart
      exact (mem_readBondSupport _ _).mp inPart
  ext C
  constructor
  · intro hm
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
    let a : Bond L := ⟨e,legal e he⟩
    exact Finset.mem_singleton.mpr (full a ((mem_readBondSupport _ _).mpr he))
  · intro hm
    obtain rfl := Finset.mem_singleton.mp hm
    obtain ⟨a,ha⟩ := hne
    exact Finset.mem_image.mpr ⟨a.val,(mem_readBondSupport _ _).mp ha,full a ha⟩

theorem updated_incident_singleton_of_at_most_one_occupied_face_edge (hL : 5 ≤ L)
    (s : EC L) (hs : FillableSector s) (f : PhysicalFace (L := L))
    (few : ((incidentSectorChain s f.val).support ∩ (boundaryFace f.val).support).card ≤ 1) :
    let t := incidentSectorChain (s + boundaryFace f.val) f.val
    allParts meet t.support = {t.support} := by
  let b := incidentSectorChain s f.val
  let t := incidentSectorChain (s+boundaryFace f.val) f.val
  let B := readBondSupport b.support
  let D := readBondSupport (boundaryFace f.val).support
  let A := readBondSupport t.support
  let Gr := faceIncidentRawComponents s f.val
  have old : b.support = Gr.biUnion id := by
    change (componentGroupChain Gr).support = _
    have sub : Gr ⊆ allParts meet s.support := Finset.filter_subset _ _
    rw [componentGroupChain_eq_union sub,raw_edgeChain_support]
  have hAct : A = B ∆ D := by
    have raw : t.support = b.support ∆ (boundaryFace f.val).support := by
      change (incidentSectorChain (s+boundaryFace f.val) f.val).support = _
      rw [incidentSectorChain_update,PaperA.LocalAgreement.support_add_symmDiff]
    ext e
    simp [A,B,D,raw,Finset.mem_symmDiff,mem_readBondSupport]
  have few_bonds : (B ∩ D).card ≤ 1 := by
    have enc : B ∩ D = readBondSupport (b.support ∩ (boundaryFace f.val).support) := by
      ext e
      simp [B,D]
    rw [enc]
    have proj := congrArg Finset.card (readBondSupport_projects
      (b.support ∩ (boundaryFace f.val).support)
      (fun z hz => boundary_legal f.property z (Finset.mem_inter.mp hz).2))
    rw [Finset.card_map] at proj
    exact proj.trans_le few
  obtain ⟨faceNonempty,root,faceReach⟩ := remaining_face_connected hL f B few_bonds
  have newFace : D \ B ⊆ A := by
    rw [hAct]
    intro e he
    exact Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp he))
  have hne : A.Nonempty := faceNonempty.mono newFace
  have reach (e : Bond L) (he : e ∈ A) : Reach (graph L) A root ((graph L).src e) := by
    rw [hAct,Finset.mem_symmDiff] at he
    rcases he with ⟨hB,hnD⟩ | ⟨hD,hnB⟩
    · have heRaw : e.val ∈ Gr.biUnion id := old ▸ (mem_readBondSupport _ _).mp hB
      obtain ⟨C,hC,heC⟩ := Finset.mem_biUnion.mp heRaw
      have rawPart := (Finset.mem_filter.mp hC).1
      obtain ⟨g,hg,v,hv,gv⟩ := (Finset.mem_filter.mp hC).2
      let bond : Bond L := ⟨g,rawComponent_legal hs rawPart g hg⟩
      have hgB : bond ∈ readBondSupport C := (mem_readBondSupport _ _).mpr hg
      obtain ⟨r,reachC⟩ := raw_component_has_bond_root s hs C rawPart
      have visit : Reach (graph L) (readBondSupport C) r v := by
        have atVertex := (bond_corner_iff bond v).mp gv
        rcases atVertex with hsrc | hdst
        · exact (show (graph L).src bond = v from hsrc) ▸ reachC bond hgB
        · exact (reachC bond hgB).tail ⟨bond,hgB,Or.inl ⟨rfl,hdst⟩⟩
      have walk : Reach (graph L) (readBondSupport C) v ((graph L).src e) :=
        (reach_reverse visit).trans (reachC e ((mem_readBondSupport _ _).mpr heC))
      have subOld : readBondSupport C ⊆ B := by
        intro z hz
        apply (mem_readBondSupport _ _).mpr
        rw [old]
        exact Finset.mem_biUnion.mpr ⟨C,hC,(mem_readBondSupport _ _).mp hz⟩
      have subCross : readBondSupport C ∩ D ⊆ B ∩ D := by
        intro z hz
        obtain ⟨hc,hd⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨subOld hc,hd⟩
      have cap : (readBondSupport C ∩ D).card ≤ 1 :=
        (Finset.card_le_card subCross).trans few_bonds
      let dec : DecidableEq (Bond L) := fun a b => Classical.propDecidable (a = b)
      let nativeDec : DecidableEq (Bond L) := fun a b => Subtype.instDecidableEq a b
      have eqDec : dec = nativeDec := Subsingleton.elim _ _
      have cap' : ((@Finset.instMin (Bond L) dec).min (readBondSupport C) D).card ≤ 1 := by
        rw [eqDec]
        exact cap
      have stay : Reach (graph L) (readBondSupport C \ D) v ((graph L).src e) := by
        have path := reach_after_discarding_at_most_one_even_edge (graph L) (D := D)
          (rawComponent_bondEven hs rawPart) cap' walk
        have same : @SDiff.sdiff _ (@Finset.instSDiff (Bond L) dec) (readBondSupport C) D =
            readBondSupport C \ D := by rw [eqDec]
        exact same ▸ path
      have staySub : readBondSupport C \ D ⊆ A := by
        rw [hAct]
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hz,hn⟩
        exact Finset.mem_symmDiff.mpr (.inl ⟨subOld hz,hn⟩)
      exact (reach_mono _ newFace (faceReach v hv)).trans (reach_mono _ staySub stay)
    · have hv : corner f.val.shape ((graph L).src e) :=
        boundary_corners f.val ((mem_readBondSupport _ _).mp hD) _ ((bond_corner_iff _ _).mpr (Or.inl rfl))
      exact reach_mono _ newFace (faceReach _ hv)
  have valid (z : Edge (Fin L)) (hz : z ∈ t.support) : legalEdge z := by
    have raw : t.support = b.support ∆ (boundaryFace f.val).support := by
      change (incidentSectorChain (s+boundaryFace f.val) f.val).support = _
      rw [incidentSectorChain_update,PaperA.LocalAgreement.support_add_symmDiff]
    rw [raw] at hz
    rcases Finset.mem_symmDiff.mp hz with ⟨hb,_⟩ | ⟨hd,_⟩
    · rw [old] at hb
      obtain ⟨C,hC,hm⟩ := Finset.mem_biUnion.mp hb
      exact rawComponent_legal hs (Finset.mem_filter.mp hC).1 z hm
    · exact boundary_legal f.property z hd
  exact raw_single_component_of_bond_root valid hne root reach

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureSmallFaceConnect

-- P1 SOURCE PaperA.NativeLowTemperatureStraightCycles block
/-
module

public import PaperA.NativeLowTemperatureWindingPair
public import PaperA.RelayFluxTranslation
public import PaperA.IsingStaticTorusWalkDistance

/-! A winding even component attaining the period length is exactly
one straight coordinate circle. Both members of the extremal pair
have the same winding direction. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Ising
open PaperA.Ising.StaticWinding PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def straightBondAt (hL : 5 ≤ L) (i : Axis) (x : Vertex L) (k : Fin L) : Bond L :=
  bondOfAnchor hL i (Function.update x i k)

def straightBondSet (hL : 5 ≤ L) (i : Axis) (x : Vertex L) : Finset (Bond L) :=
  Finset.univ.image (straightBondAt hL i x)

theorem transverse_endpoints_of_bond (hL : 5 ≤ L) (e : Bond L) {i : Axis}
    (hi : i ≠ (bondAnchor e).1) :
    (graph L).src e i = (bondAnchor e).2 i ∧ (graph L).dst e i = (bondAnchor e).2 i := by
  let j := (bondAnchor e).1
  let x := (bondAnchor e).2
  have ends := anchoredBond_ends hL j x
  rw [show bondOfAnchor hL j x = e from bondOfAnchor_bondAnchor hL e] at ends
  rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;> simp [hs,hd,PaperA.Ising.Torus.forwardVertex,hi,j,x]

/-- Every layer is met once at the extremal length. Hence all occupied
bonds have the specified direction. -/
theorem parallel_of_shortest_even_winding (hL : 5 ≤ L) (A : Finset (Bond L)) (i : Axis)
    (evenA : even (graph L) (edgeBits A)) (size : A.card = L)
    (wind : h (edgeBits A) i ≠ 0) :
    ∀ e ∈ A, (bondAnchor e).1 = i := by
  have crossing (k : Fin L) : ∃ e ∈ A, crossesLayer i k e := by
    have nonzero : layerFlux i k A ≠ 0 := by
      rw [layerFlux_constant hL i A evenA k (-1),← winding_eq_layerFlux hL]
      exact wind
    by_contra miss
    push Not at miss
    exact nonzero (Finset.sum_eq_zero fun e he => ite_eq_right (miss e he))
  choose pick inA on using crossing
  have inj : Function.Injective pick := by
    intro k j eq
    exact (on k).2.symm.trans (eq.symm ▸ (on j).2)
  have complete : (Finset.univ : Finset (Fin L)).image pick = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
      exact inA k
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,size]
  intro e he
  rw [← complete] at he
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
  exact (on k).1

theorem support_subset_straight_of_parallel (hL : 5 ≤ L) (A : Finset (Bond L)) (i : Axis)
    (parallel : ∀ e ∈ A, (bondAnchor e).1 = i)
    (root : Vertex L) (reach : ∀ e ∈ A, Reach (graph L) A root ((graph L).src e)) :
    A ⊆ straightBondSet hL i root := by
  have along {v : Vertex L} (p : Reach (graph L) A root v) {j : Axis} (ne : j ≠ i) :
      v j = root j := by
    induction p with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨e,he,ends⟩ := step
      have ht := transverse_endpoints_of_bond hL e (show j ≠ (bondAnchor e).1 by rwa [parallel e he])
      rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · rw [← hs] at ih
        rw [← hd,ht.2,← ht.1,ih]
      · rw [← hd] at ih
        rw [← hs,ht.1,← ht.2,ih]
  intro e he
  let x := (bondAnchor e).2
  let k := x i
  have hx : Function.update root i k = x := by
    funext j
    by_cases ji : j = i
    · simp [ji,k]
    · have ht := transverse_endpoints_of_bond hL e (show j ≠ (bondAnchor e).1 by rwa [parallel e he])
      have hf := along (reach e he) ji
      simp only [Function.update_of_ne ji,x]
      exact hf.symm.trans ht.1
  have close : straightBondAt hL i root k = e := by
    unfold straightBondAt
    rw [hx,← parallel e he]
    exact bondOfAnchor_bondAnchor hL e
  exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,close⟩
theorem straightBondSet_card (hL : 5 ≤ L) (i : Axis) (root : Vertex L) :
    (straightBondSet hL i root).card = L := by
  have inj : Function.Injective (straightBondAt hL i root) := by
    intro k j eq
    have h := congrArg (fun e : Bond L => (bondAnchor e).2 i) eq
    simpa [straightBondAt,bondAnchor_bondOfAnchor] using h
  rw [straightBondSet,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

theorem shortest_even_winding_is_straight (hL : 5 ≤ L) (A : Finset (Bond L)) (i : Axis)
    (evenA : even (graph L) (edgeBits A)) (size : A.card = L)
    (wind : h (edgeBits A) i ≠ 0)
    (root : Vertex L) (reach : ∀ e ∈ A, Reach (graph L) A root ((graph L).src e)) :
    A = straightBondSet hL i root := by
  have parallel := parallel_of_shortest_even_winding hL A i evenA size wind
  exact Finset.eq_of_subset_of_card_le (support_subset_straight_of_parallel hL A i parallel root reach)
    ((straightBondSet_card hL i root).trans size.symm).le

theorem winding_pair_straight_same_direction (hL : 5 ≤ L) {s : EC L} (hs : FillableSector s)
    {C D : Finset (Edge (Fin L))} (ne : C ≠ D) (pair : allParts meet s.support = {C,D})
    (wind : ¬ componentZeroWinding C) (hC : C.card = L) (hD : D.card = L) :
    ∃ (i : Axis) (x y : Vertex L),
      readBondSupport C = straightBondSet hL i x ∧ readBondSupport D = straightBondSet hL i y := by
  have memC : C ∈ allParts meet s.support := pair.symm ▸ Finset.mem_insert_self _ _
  have memD : D ∈ allParts meet s.support := pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have chain : edgeChain C + edgeChain D = s := by
    have eq : componentGroupChain (allParts meet s.support) = s :=
      (sum_parts meet s.support atom).trans (support_edgeChain s)
    rwa [pair,componentGroupChain,Finset.sum_pair ne] at eq
  obtain ⟨i,hi⟩ : ∃ i : Axis, winding i (edgeChain C) ≠ 0 := by
    simpa only [componentZeroWinding,not_forall] using wind
  have hz : winding i s = 0 := by
    obtain ⟨F,_,rfl⟩ := hs
    exact winding_boundary i F
  have same : winding i (edgeChain C) = winding i (edgeChain D) := by
    rw [← chain,map_add] at hz
    exact (add_eq_zero_iff_eq_neg.mp hz).trans (ZModModule.neg_eq_self _)
  have card (P : Finset (Edge (Fin L))) (m : P ∈ allParts meet s.support) (pL : P.card = L) :
      (readBondSupport P).card = L := by
    have eq := congrArg Finset.card (readBondSupport_projects P (rawComponent_legal hs m))
    simpa only [Finset.card_map,pL] using eq
  have wind_eq (P : Finset (Edge (Fin L))) (m : P ∈ allParts meet s.support) :
      h (edgeBits (readBondSupport P)) i = winding i (edgeChain P) := by
    change winding i (edgeEncoding (edgeBits (readBondSupport P))) = _
    rw [readBondSupport_eq_encoding P (rawComponent_legal hs m)]
  obtain ⟨x,rx⟩ := raw_component_has_bond_root s hs C memC
  obtain ⟨y,ry⟩ := raw_component_has_bond_root s hs D memD
  have hWC : h (edgeBits (readBondSupport C)) i ≠ 0 := (wind_eq C memC).trans_ne hi
  have hWD : h (edgeBits (readBondSupport D)) i ≠ 0 := by rw [wind_eq D memD,← same]; exact hi
  exact ⟨i,x,y,
    shortest_even_winding_is_straight hL _ i (rawComponent_bondEven hs memC) (card C memC hC) hWC x rx,
    shortest_even_winding_is_straight hL _ i (rawComponent_bondEven hs memD) (card D memD hD) hWD y ry⟩

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureStraightCycles

-- P1 SOURCE PaperA.NativeLowTemperatureWindingPair block
/-
module

public import PaperA.NativeLowTemperatureFillingMinima

/-! If the updated incident block winds under the length cap, it has
exactly two winding components of length L and exactly two face edges
were occupied before the update. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift PaperA.NativePauli

variable {L : ℕ} [NeZero L]

theorem sum_raw_component_cards (s : EC L) :
    (∑ C ∈ allParts meet s.support, C.card) = s.support.card := by
  simpa [nsmul_eq_mul] using (sum_parts meet s.support (fun _ : Edge (Fin L) => (1 : ℕ)))

theorem winding_components_within_twice_period (hL : 5 ≤ L) (s : EC L) (hs : FillableSector s)
    (short : s.support.card ≤ 2*L)
    (wind : ∃ C ∈ allParts meet s.support, ¬ componentZeroWinding C) :
    ∃ C D : Finset (Edge (Fin L)),
      C ≠ D ∧ allParts meet s.support = {C,D} ∧
        ¬ componentZeroWinding C ∧ ¬ componentZeroWinding D ∧
        C.card = L ∧ D.card = L ∧ s.support.card = 2*L := by
  let T := allParts meet s.support
  let W := r1bRemainingComponents s
  have sub : W ⊆ T := Finset.filter_subset _ _
  have bad (C) (hC : C ∈ W) : ¬ componentZeroWinding C := (Finset.mem_filter.mp hC).2
  have positive : W.Nonempty := by
    obtain ⟨C,hC,hW⟩ := wind
    exact ⟨C,Finset.mem_filter.mpr ⟨hC,hW⟩⟩
  have zero : groupWinding componentWindingVector W = 0 := remainingComponentWinding_zero s hs
  have two : 2 ≤ W.card := by
    have pos := Finset.card_pos.mpr positive
    by_contra hn
    obtain ⟨C,eq⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
    have mem : C ∈ W := eq.symm ▸ Finset.mem_singleton_self C
    have z : componentWindingVector C = 0 := by
      simpa only [eq,groupWinding,Finset.sum_singleton] using zero
    exact bad C mem ((componentWindingVector_eq_zero_iff C).mp z)
  have length (C) (hc : C ∈ W) : L ≤ C.card :=
    winding_raw_component_card_ge hL hs (sub hc) (bad C hc)
  have lower : W.card * L ≤ ∑ C ∈ W, C.card := by
    calc
      _ = ∑ _C ∈ W, L := by simp
      _ ≤ _ := Finset.sum_le_sum length
  have total : (∑ C ∈ T, C.card) = s.support.card := sum_raw_component_cards s
  have fits : (∑ C ∈ W, C.card) ≤ s.support.card := by
    rw [← total]
    exact Finset.sum_le_sum_of_subset sub
  have exact_two : W.card = 2 := by
    by_contra ne
    have ge : 3 ≤ W.card := by omega
    have tooMuch := (Nat.mul_le_mul_right L ge).trans (lower.trans (fits.trans short))
    omega
  have lengthW : (∑ C ∈ W, C.card) = 2*L := by
    rw [exact_two] at lower
    exact le_antisymm (fits.trans short) lower
  have lengthS : s.support.card = 2*L := by
    rw [lengthW] at fits
    exact le_antisymm short fits
  have eq : T = W := by
    apply Finset.Subset.antisymm _ sub
    intro C hc
    by_contra notW
    have subPlus : insert C W ⊆ T := Finset.insert_subset hc sub
    have hlen : (∑ D ∈ insert C W, D.card) ≤ ∑ D ∈ T, D.card := Finset.sum_le_sum_of_subset subPlus
    rw [Finset.sum_insert notW,lengthW,total,lengthS] at hlen
    have cPos := Finset.card_pos.mpr (raw_part_nonempty hc)
    omega
  obtain ⟨C,D,ne,pair⟩ := Finset.card_eq_two.mp exact_two
  have hC : C ∈ W := pair.symm ▸ Finset.mem_insert_self _ _
  have hD : D ∈ W := pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hc := length C hC
  have hd := length D hD
  have sizes : C.card + D.card = 2*L := by
    simpa only [pair, Finset.sum_pair ne] using lengthW
  exact ⟨C,D,ne,eq.trans pair,bad C hC,bad D hD,by omega,by omega,lengthS⟩

/-- The nonzero-winding branch of the paper's one-face argument is
restricted to the extremal pair and overlap exactly two. -/
theorem updated_incident_winding_pair_extremal (hL : 5 ≤ L)
    (s : EC L) (f : PhysicalFace (L := L))
    (hNew : FillableSector (incidentSectorChain (s+boundaryFace f.val) f.val))
    (short : (incidentSectorChain s f.val).support.card ≤ 2*L)
    (enough : 2 ≤ ((incidentSectorChain s f.val).support ∩ (boundaryFace f.val).support).card)
    (wind : ∃ C ∈ allParts meet (incidentSectorChain (s+boundaryFace f.val) f.val).support,
      ¬ componentZeroWinding C) :
    let b := incidentSectorChain s f.val
    let t := incidentSectorChain (s+boundaryFace f.val) f.val
    ∃ C D : Finset (Edge (Fin L)),
      C ≠ D ∧ allParts meet t.support = {C,D} ∧
        ¬ componentZeroWinding C ∧ ¬ componentZeroWinding D ∧
        C.card = L ∧ D.card = L ∧ b.support.card = 2*L ∧ t.support.card = 2*L ∧
        (b.support ∩ (boundaryFace f.val).support).card = 2 := by
  let b := incidentSectorChain s f.val
  let t := incidentSectorChain (s+boundaryFace f.val) f.val
  have changeLength : t.support.card + 2 * (b.support ∩ (boundaryFace f.val).support).card =
      b.support.card+4 := incidentSectorChain_card_update hL s f
  have hb : b.support.card ≤ 2*L := short
  have hi : 2 ≤ (b.support ∩ (boundaryFace f.val).support).card := enough
  have ht : t.support.card ≤ 2*L := by omega
  obtain ⟨C,D,ne,pair,wC,wD,hC,hD,size⟩ := winding_components_within_twice_period hL t hNew ht wind
  have lenB : b.support.card = 2*L := by omega
  have overlap : (b.support ∩ (boundaryFace f.val).support).card = 2 := by omega
  exact ⟨C,D,ne,pair,wC,wD,hC,hD,lenB,size,overlap⟩

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureWindingPair

-- P1 SOURCE PaperA.NativeLowTemperatureWitnessGroups block
/-
module

public import PaperA.NativeLowTemperatureEuler
public import PaperA.NativeProtectionIntegerIncident
public import PaperA.R1BGroupSize
public import PaperA.RelayMarkSizes

/-! The two sources of badness from the explicit low-temperature bound:
a nonzero winding component or a face with too many incident edges.
Each supplies a legal union of at most five whole components. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Relay.Marked
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift PaperA.NativePauli

variable {L : ℕ} [NeZero L]

/-- A bad sector is exactly a sector with nonzero component winding or
a physical face whose incident components exceed the length threshold. -/
def lowTemperatureSectorBad (s : EC L) : Prop :=
  (∃ C ∈ allParts meet s.support, ¬ componentZeroWinding C) ∨
    ∃ f : PhysicalFace (L := L), 2*L < ∑ C ∈ faceIncidentRawComponents s f.val, C.card

def nativeLowTemperatureBad (s : Syndrome (L := L)) : Prop :=
  lowTemperatureSectorBad s.val.1 ∨ lowTemperatureSectorBad s.val.2

theorem raw_part_subset {S : Finset (Edge (Fin L))} {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet S) : C ⊆ S := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hC
  exact Finset.filter_subset _ _

theorem raw_part_nonempty {S : Finset (Edge (Fin L))} {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet S) : C.Nonempty := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hC
  exact ⟨e,Finset.mem_filter.mpr ⟨he,.refl _⟩⟩

private theorem eq_of_adjacent_parts {S : Finset (Edge (Fin L))}
    {C D : Finset (Edge (Fin L))} (hC : C ∈ allParts meet S) (hD : D ∈ allParts meet S)
    {e f : Edge (Fin L)} (he : e ∈ C) (hf : f ∈ D) (h : meet e f) : C = D := by
  have heS := raw_part_subset hC he
  have hfS := raw_part_subset hD hf
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hD
  have path : Connected meet S e f := .rel _ _ ⟨heS,hfS,h⟩
  exact (same_part meet (Finset.mem_filter.mp he).2).trans
    ((same_part meet path).trans (same_part meet (Finset.mem_filter.mp hf).2).symm)

theorem raw_parts_disjoint {S : Finset (Edge (Fin L))}
    {C D : Finset (Edge (Fin L))} (hC : C ∈ allParts meet S) (hD : D ∈ allParts meet S)
    (hne : C ≠ D) : Disjoint C D := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  let v : Vertex L := fun i => (e.shape i).1
  have corner_e : corner e.shape v := fun _ => Or.inl rfl
  exact hne (eq_of_adjacent_parts hC hD he hf ⟨v,corner_e,corner_e⟩)

def physicalCorner (f : Face (Fin L)) (b : Bool × Bool) : Vertex L :=
  fun i => if i = f.first then (if b.1 then (f.shape i).2 else (f.shape i).1)
    else if i = f.second then (if b.2 then (f.shape i).2 else (f.shape i).1) else (f.shape i).1

theorem mem_four_physical_corners (f : PhysicalFace (L := L)) (v : Vertex L)
    (hv : corner f.val.shape v) :
    v ∈ (Finset.univ : Finset (Bool × Bool)).image (physicalCorner f.val) := by
  let b₁ := decide (v f.val.first = (f.val.shape f.val.first).2)
  let b₂ := decide (v f.val.second = (f.val.shape f.val.second).2)
  have pick (i : Axis) :
      (if decide (v i = (f.val.shape i).2) then (f.val.shape i).2 else (f.val.shape i).1) = v i := by
    by_cases h : v i = (f.val.shape i).2
    · simp [h]
    · simpa only [decide_eq_false h,Bool.false_eq_true,ite_false] using ((hv i).resolve_right h).symm
  refine Finset.mem_image.mpr ⟨(b₁,b₂),Finset.mem_univ _,?_⟩
  funext i
  by_cases first : i = f.val.first
  · subst i
    simpa [physicalCorner,b₁] using pick f.val.first
  by_cases second : i = f.val.second
  · subst i
    simpa [physicalCorner,first,b₂] using pick f.val.second
  · simp only [physicalCorner,ite_eq_right first,ite_eq_right second]
    have ordered := (f.property i).2.2 (by simp [first,second])
    exact (hv i).elim Eq.symm (fun h => ordered.trans h.symm)

theorem card_faceIncidentRawComponents_le_four (s : EC L) (f : PhysicalFace (L := L)) :
    (faceIncidentRawComponents s f.val).card ≤ 4 := by
  let I := faceIncidentRawComponents s f.val
  let Q := (Finset.univ : Finset (Bool × Bool)).image (physicalCorner f.val)
  have touches (C : ↥I) :
      ∃ (e : Edge (Fin L)) (v : Vertex L), e ∈ C.val ∧ corner f.val.shape v ∧ corner e.shape v := by
    obtain ⟨e,he,v,hf,hv⟩ := (Finset.mem_filter.mp C.property).2
    exact ⟨e,v,he,hf,hv⟩
  choose edge vertex hEdge hFace hVertex using touches
  let assign (C : ↥I) : ↥Q := ⟨vertex C,mem_four_physical_corners f _ (hFace C)⟩
  have inj : Function.Injective assign := by
    intro C D h
    apply Subtype.ext
    have eq : vertex C = vertex D := congrArg Subtype.val h
    exact eq_of_adjacent_parts (Finset.mem_filter.mp C.property).1 (Finset.mem_filter.mp D.property).1
      (hEdge C) (hEdge D) ⟨vertex C,hVertex C,eq.symm ▸ hVertex D⟩
  have card : I.card ≤ Q.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective assign inj
  exact card.trans (by
    unfold Q
    exact Finset.card_image_le.trans (by simp [Fintype.card_prod,Fintype.card_bool]))

theorem winding_raw_component_card_ge (hL : 5 ≤ L) {s : EC L} (hs : FillableSector s)
    {C : Finset (Edge (Fin L))} (mem : C ∈ allParts meet s.support)
    (wind : ¬ componentZeroWinding C) : L ≤ C.card := by
  obtain ⟨i,hi⟩ : ∃ i : Axis, winding i (edgeChain C) ≠ 0 := by
    simpa only [componentZeroWinding,not_forall] using wind
  have enc := readBondSupport_eq_encoding C (rawComponent_legal hs mem)
  have hw : h (edgeBits (readBondSupport C)) i ≠ 0 := by
    change winding i (edgeEncoding (edgeBits (readBondSupport C))) ≠ 0
    rwa [enc]
  have hc := winding_support_ge_period hL i (rawComponent_bondEven hs mem) hw
  have project := congrArg Finset.card (readBondSupport_projects C (rawComponent_legal hs mem))
  rw [Finset.card_map] at project
  exact hc.trans_eq project

theorem lowTemperature_sector_has_witness_group (hL : 5 ≤ L) (s : EC L)
    (hs : FillableSector s) (bad : lowTemperatureSectorBad s) :
    ∃ G : Finset (Finset (Edge (Fin L))),
      G ⊆ allParts meet s.support ∧ G.Nonempty ∧ G.card ≤ 5 ∧
        groupWinding componentWindingVector G = 0 ∧ 2*L ≤ ∑ C ∈ G, C.card := by
  by_cases winds : ∃ C ∈ allParts meet s.support, ¬ componentZeroWinding C
  · let T := r1bRemainingComponents s
    have hn : T.Nonempty := by
      obtain ⟨C,hC,hW⟩ := winds
      exact ⟨C,Finset.mem_filter.mpr ⟨hC,hW⟩⟩
    letI : LinearOrder (Finset (Edge (Fin L))) := componentOrder physicalEdgeOrder
    letI : Fintype (Finset (Edge (Fin L))) := Fintype.ofFinite _
    let G := bestZeroGroup componentWindingVector T hn (remainingComponentWinding_zero s hs)
    have details : G ⊆ T ∧ G.Nonempty ∧ groupWinding componentWindingVector G = 0 :=
      (bestZeroGroup_spec componentWindingVector T hn (remainingComponentWinding_zero s hs)).1
    obtain ⟨hsub,hne,hzero⟩ := details
    have hGsub : G ⊆ allParts meet s.support := hsub.trans (Finset.filter_subset _ _)
    have hcard : G.card ≤ 5 :=
      bestZeroGroup_card_le_five componentWindingVector T hn (remainingComponentWinding_zero s hs)
    have two : 2 ≤ G.card := by
      have positive := Finset.card_pos.mpr hne
      by_contra hn
      have single : G.card = 1 := by omega
      obtain ⟨C,eq⟩ := Finset.card_eq_one.mp single
      have hc : C ∈ G := eq.symm ▸ Finset.mem_singleton_self C
      have hw : ¬ componentZeroWinding C := (Finset.mem_filter.mp (hsub hc)).2
      have hCe : componentWindingVector C = 0 := by
        simpa only [eq,groupWinding,Finset.sum_singleton] using hzero
      exact hw ((componentWindingVector_eq_zero_iff C).mp hCe)
    have sum : G.card * L ≤ ∑ C ∈ G, C.card := by
      calc
        _ = ∑ _C ∈ G, L := by simp
        _ ≤ _ := Finset.sum_le_sum fun C hc =>
          winding_raw_component_card_ge hL hs (hGsub hc) (Finset.mem_filter.mp (hsub hc)).2
    exact ⟨G,hGsub,hne,hcard,hzero,(Nat.mul_le_mul_right L two).trans sum⟩
  · obtain ⟨f,hbig⟩ := bad.resolve_left winds
    let G := faceIncidentRawComponents s f.val
    have hsub : G ⊆ allParts meet s.support := Finset.filter_subset _ _
    have hne : G.Nonempty := by
      by_contra no
      have emp := Finset.not_nonempty_iff_eq_empty.mp no
      change 2*L < ∑ C ∈ G, C.card at hbig
      simp [emp] at hbig
    have hzero : groupWinding componentWindingVector G = 0 := by
      apply Finset.sum_eq_zero
      intro C hc
      apply (componentWindingVector_eq_zero_iff C).mpr
      by_contra hw
      exact winds ⟨C,hsub hc,hw⟩
    exact ⟨G,hsub,hne,(card_faceIncidentRawComponents_le_four s f).trans (by decide),hzero,hbig.le⟩

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureWitnessGroups

-- P1 SOURCE PaperA.RelayIntegerLiftFaceStep block
/-
module

public import PaperA.RelayIntegerLiftFilling

/-! A common integer lift of the boundary step sends a physical face to
the native unit face in the chart, with the correct projected boundary. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.PauliQuotient PaperA.Relay.Scan

variable {L P : ℕ} [NeZero L]

theorem d_nativeCell (I : Finset Axis) (v : Vertex L) :
    d 4 (atom (native I v)) = ∑ i ∈ I,
      (atom (native (I.erase i) v) + atom (native (I.erase i) (forwardVertex i v))) := by
  let t (j : Axis) := if j ∈ I then edge (v j) else vertex (v j)
  change d 4 (atom (four t)) = _
  rw [d_four,← Finset.sum_subset (Finset.subset_univ I) (f := fun i => endTerms t i)
    (fun i _ h => by simp [endTerms,t,h])]
  apply Finset.sum_congr rfl
  intro i hi
  have slice (x : Fin L) :
      four (Function.update t i (vertex x)) = native (I.erase i) (Function.update v i x) := by
    unfold native
    apply congrArg four
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [t,hj,Function.update_of_ne,Finset.mem_erase]
  simp only [endTerms,t,ite_eq_left hi]
  rw [slice,slice,Function.update_eq_self]
  rfl

/-- Move a cubical word to the lifted anchor while retaining its set of directions. -/
def integerChartWord {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (w : Word L 4) : Word P 4 :=
  native (dirs w) (integerLiftVertex chart (baseOf w))

theorem integerChartWord_native {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (I : Finset Axis) (v : Vertex L) :
    integerChartWord chart (native I v) = native I (integerLiftVertex chart v) := by
  simp [integerChartWord]

theorem integerLiftedChain_eq_recode (hL : 5 ≤ L)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (A : Finset (Bond L)) :
    integerLiftedChain chart A = recode (integerChartWord chart) (bondMaskChain A) := by
  rw [integerLiftedChain,bondMaskChain_eq_sum,map_sum]
  simp only [recode_atom,edgeKey_bond_anchor hL,integerChartWord_native]

variable [NeZero P]

theorem d_integerChartWord_atom {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (w : Word L 4)
    (step : ∀ i ∈ dirs w, integerLiftVertex chart (forwardVertex i (baseOf w)) =
      forwardVertex i (integerLiftVertex chart (baseOf w))) :
    d 4 (atom (integerChartWord chart w)) = recode (integerChartWord chart) (d 4 (atom w)) := by
  have hd := d_nativeCell (dirs w) (baseOf w)
  rw [native_word] at hd
  rw [integerChartWord,d_nativeCell,hd,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_add,recode_atom,recode_atom,integerChartWord_native,integerChartWord_native,step i hi]

theorem integerChartWord_inside (hP : 5 ≤ P)
    {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P) (w : Word L 4) :
    insideWord (integerLiftBox hP) (integerChartWord chart w) := by
  apply (insideWord_fin4_iff_tiles _ _).mpr
  intro i
  have hu := chart.room (baseOf w) i
  rw [← integerLiftVertex_value chart (baseOf w) i] at hu
  by_cases hi : i ∈ dirs w
  · simp [integerChartWord,native,hi,insideTile,integerLiftBox]
    omega
  · simp [integerChartWord,native,hi,insideTile,integerLiftBox,Arc.contains]
    omega

theorem integerChartWord_reduce {sheets : Vertex L → Axis → ℤ} (chart : IntegerLiftChart sheets P)
    (w : Word L 4) : reduceWord (L := L) (integerChartWord chart w) = w := by
  have h (v : Vertex L) : (fun i => reduceCoordinate (integerLiftVertex chart v i)) = v := by
    funext i
    exact integerLiftVertex_reduces chart v i
  rw [integerChartWord,reduceWord_native,h,native_word]

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayIntegerLiftFaceStep

-- P1 SOURCE PaperA.RelayLayerConnector block
/-
module

public import PaperA.RelayLayerMatching
public import PaperA.RelayFourSourceTransport
public import PaperA.SlabCoordinatePaths

/-! Realize the chosen matching by mod-two sums of physical coordinate
paths. The supports stay inside the lifted transverse rectangle. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical symmDiff BigOperators
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.NativeCellGap

variable {V E : Type*}

def matchingMask (paths : V → V → Finset E) : List V → Finset E
  | a :: b :: rest => paths a b ∆ matchingMask paths rest
  | _ => ∅

theorem matchingMask_card_le (paths : V → V → Finset E) (dist : V → V → ℕ)
    (cost : ∀ a b, (paths a b).card ≤ dist a b) (vertices : List V) :
    (matchingMask paths vertices).card ≤ pairCost dist vertices := by
  induction vertices using adjacentPairs.induct with
  | case1 a b rest ih =>
    change (paths a b ∆ matchingMask paths rest).card ≤ dist a b + pairCost dist rest
    exact ((Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add (cost a b) ih)
  | case2 vertices unusable =>
    cases vertices with
    | nil => simp [matchingMask]
    | cons a rest =>
      cases rest with
      | nil => simp [matchingMask]
      | cons b rest => exact (unusable a b rest rfl).elim

theorem matchingMask_supported (paths : V → V → Finset E) (vertices : List V) (P : E → Prop)
    (support : ∀ a ∈ vertices, ∀ b ∈ vertices, ∀ e ∈ paths a b, P e) :
    ∀ e ∈ matchingMask paths vertices, P e := by
  induction vertices using adjacentPairs.induct with
  | case1 a b rest ih =>
    intro e he
    change e ∈ paths a b ∆ matchingMask paths rest at he
    rcases Finset.mem_union.mp (Finset.symmDiff_subset_union he) with h | h
    · exact support a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self) e h
    · exact ih (fun u hu v hv e he =>
        support u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
          v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)) e he) e h
  | case2 vertices unusable =>
    cases vertices with
    | nil => simp [matchingMask]
    | cons a rest =>
      cases rest with
      | nil => simp [matchingMask]
      | cons b rest => exact (unusable a b rest rfl).elim

private theorem edgeBits_two_cons (f : V → E) (a b : V) (rest : List V)
    (unique : ((a :: b :: rest).map f).Nodup) :
    edgeBits (((a :: b :: rest).map f).toFinset) =
      twoSource (f a) (f b) + edgeBits ((rest.map f).toFinset) := by
  simp only [List.map_cons,List.nodup_cons] at unique ⊢
  funext u
  by_cases ha : u = f a
  · subst u
    have neq : f a ≠ f b := fun h => unique.1 (List.mem_cons.mpr (Or.inl h))
    have out : f a ∉ rest.map f := fun hm => unique.1 (List.mem_cons_of_mem _ hm)
    simp [edgeBits,twoSource,neq,out]
  · by_cases hb : u = f b
    · subst u
      simp [edgeBits,twoSource,ha,unique.2.1]
    · simp [edgeBits,twoSource,ha,hb]

theorem matchingMask_boundary_of_nodup [Fintype E] {W : Type*}
    (G : Graph W E) (f : V → W) (paths : V → V → Finset E)
    (boundary : ∀ a b, (incident G).mulVecLin (edgeBits (paths a b)) = twoSource (f a) (f b))
    (vertices : List V) (parity : Even vertices.length) (unique : (vertices.map f).Nodup) :
    (incident G).mulVecLin (edgeBits (matchingMask paths vertices)) =
      edgeBits ((vertices.map f).toFinset) := by
  classical
  induction vertices using adjacentPairs.induct with
  | case1 a b rest ih =>
    have evenRest : Even rest.length := by
      rw [Nat.even_iff] at parity ⊢
      simp only [List.length_cons] at parity
      omega
    have uniqueRest := (List.nodup_cons.mp (List.nodup_cons.mp unique).2).2
    change (incident G).mulVecLin (edgeBits (paths a b ∆ matchingMask paths rest)) = _
    rw [edgeBits_xor,map_add,boundary,ih evenRest uniqueRest]
    exact (edgeBits_two_cons f a b rest unique).symm
  | case2 vertices unusable =>
    cases vertices with
    | nil =>
      funext v
      simp [matchingMask,edgeBits,Matrix.mulVec,dotProduct]
    | cons a rest =>
      cases rest with
      | nil => simp at parity
      | cons b rest => exact (unusable a b rest rfl).elim

variable {L : ℕ} [NeZero L]

def liftedManhattan (a b : LiftedVertex) : ℕ := ∑ i, (max (a i) (b i) - min (a i) (b i))

def layerCoordinatePath (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (a b : LiftedVertex) : Finset (Bond L) :=
  pathSwitchMask (graph L) (projectLiftedVertex frame a) (projectLiftedVertex frame b)
    (coordinatePathBonds hL frame a b)

theorem layerCoordinatePath_boundary (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (a b : LiftedVertex) :
    (incident (graph L)).mulVecLin (edgeBits (layerCoordinatePath hL frame a b)) =
      twoSource (projectLiftedVertex frame a) (projectLiftedVertex frame b) :=
  pathSwitchMask_boundary (coordinatePathBonds_reach hL frame a b)

theorem layerCoordinatePath_card_le (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (a b : LiftedVertex) :
    (layerCoordinatePath hL frame a b).card ≤ liftedManhattan a b :=
  (Finset.card_le_card (pathSwitchMask_subset _ _ _ _)).trans (coordinatePathBonds_card_le hL frame a b)

theorem layerCoordinatePath_inside (hL : 5 ≤ L) (frame : Equiv.Perm Axis)
    (low high a b : LiftedVertex) (ha : ∀ j, low j ≤ a j ∧ a j ≤ high j)
    (hb : ∀ j, low j ≤ b j ∧ b j ≤ high j) :
    ∀ e ∈ layerCoordinatePath hL frame a b,
      Inside (graph L) {v | ∃ p : LiftedVertex, projectLiftedVertex frame p = v ∧
        ∀ j, low j ≤ p j ∧ p j ≤ high j} e := by
  intro e he
  obtain ⟨p,q,hp,hq,h₁,h₂⟩ :=
    coordinatePathBonds_lifted_endpoints hL frame a b (pathSwitchMask_subset _ _ _ _ he)
  have fits (u : LiftedVertex) (hu : ∀ j, min (a j) (b j) ≤ u j ∧ u j ≤ max (a j) (b j)) (j : Axis) :
      low j ≤ u j ∧ u j ≤ high j :=
    ⟨(le_min (ha j).1 (hb j).1).trans (hu j).1, (hu j).2.trans (max_le (ha j).2 (hb j).2)⟩
  exact ⟨⟨p,hp,fits p h₁⟩,⟨q,hq,fits q h₂⟩⟩

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLayerConnector

-- P1 SOURCE PaperA.RelayLongitudinalSections block
/-
module

public import PaperA.RelaySliceDecomposition
public import PaperA.RelayStageSweep

/-! Longitudinal sections of the exchange chain, including the periodic
incoming section, and their exact reconstruction by the sweep. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L n : ℕ} [NeZero L]

def transverseSection (E : Chain (Grid.Word L (n+1))) (x : Fin L) :
    Chain (Grid.Word L n) := sectionAt (vertex x) E

def outgoingSection (E : Chain (Grid.Word L (n+1))) (x : Fin L) :
    Chain (Grid.Word L n) := sectionAt (edge x) E

omit [NeZero L] in
theorem sections_reconstruct (E : Chain (Grid.Word L (n+1))) :
    (∑ x : Fin L, outgoingLayerEdges x (transverseSection E x) (outgoingSection E x)) = E := by
  ext ⟨t,w⟩
  simp only [outgoingLayerEdges,Finsupp.finsetSum_apply,Finsupp.add_apply,Finset.sum_add_distrib]
  cases t with
  | vertex y => simp [cons_coefficient (n := n), transverseSection, sectionAt_apply (n := n)]
  | edge y => simp [cons_coefficient (n := n), outgoingSection, sectionAt_apply (n := n)]

theorem longitudinal_layer_reconstruct (E : Chain (Grid.Word L (n+1))) (o : Fin L) :
    (∑ j ∈ Finset.range L,
      relaySweepEdge (n := n) o (fun j => transverseSection E (o + (j : Fin L)))
        (fun j => outgoingSection E (o + (j : Fin L))) j) = E := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [relaySweepEdge, Fin.cast_val_eq_self]
  change (∑ j : Fin L, outgoingLayerEdges (o + j) (transverseSection E (o + j))
    (outgoingSection E (o + j))) = E
  exact (Equiv.sum_comp (Equiv.addLeft o)
    (fun x : Fin L => outgoingLayerEdges x (transverseSection E x) (outgoingSection E x))).trans
      (sections_reconstruct E)

omit [NeZero L] in
theorem one_layer_sub_exchange (E : Chain (Grid.Word L (n+1))) (x : Fin L) :
    (outgoingLayerEdges x (transverseSection E x) (outgoingSection E x)).support ⊆ E.support := by
  rintro ⟨t,w⟩ hw
  apply Finsupp.mem_support_iff.mpr
  have hit := Finsupp.mem_support_iff.mp hw
  cases t with
  | vertex y =>
    by_cases h : x = y
    · subst y
      simpa [outgoingLayerEdges, cons_coefficient (n := n), transverseSection, sectionAt_apply (n := n)] using hit
    · simp [outgoingLayerEdges, cons_coefficient (n := n), h] at hit
  | edge y =>
    by_cases h : x = y
    · subst y
      simpa [outgoingLayerEdges, cons_coefficient (n := n), outgoingSection, sectionAt_apply (n := n)] using hit
    · simp [outgoingLayerEdges, cons_coefficient (n := n), h] at hit

theorem completed_layers_sub_exchange (E : Chain (Grid.Word L (n+1))) (o : Fin L) (t : ℕ) :
    (∑ j ∈ Finset.range t,
      relaySweepEdge (n := n) o (fun j => transverseSection E (o + (j : Fin L)))
        (fun j => outgoingSection E (o + (j : Fin L))) j).support ⊆ E.support := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    intro w hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
    · exact ih h
    · exact one_layer_sub_exchange E _ h

theorem closed_exchange_matching_equation (E : Chain (Grid.Word L (n+1)))
    (closed : d (n+1) E = 0) (x : Fin L) (matching : Chain (Grid.Word L n))
    (incoming : d n matching = outgoingSection E (x - 1)) :
    d n (transverseSection E x + matching) = outgoingSection E x := by
  have h := vertex_section_boundary x E
  change sectionAt (vertex x) (d (n+1) E) =
    d n (transverseSection E x) + outgoingSection E x + outgoingSection E (x - 1) at h
  rw [closed,map_zero, ← incoming] at h
  rw [map_add]
  calc
    _ = (d n (transverseSection E x) + outgoingSection E x + d n matching) + outgoingSection E x := by
      rw [show (d n (transverseSection E x) + outgoingSection E x + d n matching) + outgoingSection E x =
          (d n (transverseSection E x) + d n matching) + (outgoingSection E x + outgoingSection E x) by ac_rfl,
        ZModModule.add_self, add_zero]
    _ = _ := by rw [← h, zero_add]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayLongitudinalSections

-- P1 SOURCE PaperA.RelayNativeFaceCycle block
/-
module

public import PaperA.RelayOddRemainderCancellation
public import PaperA.RelaySheetContactGluing

/-! The boundary of a legal primal or shifted-dual face is a cyclic
four-edge graph, including when a coordinate wraps through the seam. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.Incidence
open PaperA.NativePauli PaperA.Relay PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

structure NativeFaceCycle (f : PhysicalFace (L := L)) where
  vertex : Fin 4 → Vertex L
  bond : Fin 4 → Bond L
  vertex_injective : Function.Injective vertex
  bond_injective : Function.Injective bond
  boundary : Finset.univ.image bond = readBondSupport (boundaryFace f.val).support
  ends : ∀ i, OrientedEnds (graph L) (bond i) (vertex i) (vertex (i+1))
  sheets : Vertex L → Axis → ℤ
  consistent : ConsistentBondLift (readBondSupport (boundaryFace f.val).support) sheets

private def cycleVertex (x : Vertex L) (i j : Axis) : Fin 4 → Vertex L :=
  ![x,forwardVertex i x,forwardVertex j (forwardVertex i x),forwardVertex j x]

private def cycleBond (hL : 5 ≤ L) (x : Vertex L) (i j : Axis) : Fin 4 → Bond L :=
  ![bondOfAnchor hL i x,bondOfAnchor hL j (forwardVertex i x),
    bondOfAnchor hL i (forwardVertex j x),bondOfAnchor hL j x]

theorem forwardVertex_comm_of_axes_ne (x : Vertex L) {i j : Axis} (ne : i ≠ j) :
    forwardVertex i (forwardVertex j x) = forwardVertex j (forwardVertex i x) := by
  funext k
  by_cases ki : k = i
  · subst k
    simp [forwardVertex,ne]
  · by_cases kj : k = j
    · subst k
      simp [forwardVertex,ne.symm]
    · simp [forwardVertex,ki,kj]

private theorem coordinate_step_ne_same (hL : 5 ≤ L) (x : Fin L) : x+1 ≠ x := by
  intro h
  have eq : (1 : Fin L) = 0 := add_left_cancel (h.trans (add_zero _).symm)
  have he := congrArg Fin.val eq
  change 1 % L = 0 at he
  rw [Nat.mod_eq_of_lt (by omega)] at he
  omega

private theorem cycleVertex_inj (hL : 5 ≤ L) (x : Vertex L) {i j : Axis} (ne : i ≠ j) :
    Function.Injective (cycleVertex x i j) := by
  intro a b eq
  have hI := congrFun eq i
  have hJ := congrFun eq j
  have ni := coordinate_step_ne_same hL (x i)
  have nj := coordinate_step_ne_same hL (x j)
  fin_cases a <;> fin_cases b <;>
    simp [cycleVertex,forwardVertex,ne,ne.symm,ni,nj,Ne.symm ni,Ne.symm nj] at hI hJ ⊢

private theorem cycleBond_inj (hL : 5 ≤ L) (x : Vertex L) {i j : Axis} (ne : i ≠ j) :
    Function.Injective (cycleBond hL x i j) := by
  intro a b eq
  have dir := congrArg (fun e : Bond L => (bondAnchor e).1) eq
  have hI := congrFun (congrArg (fun e : Bond L => (bondAnchor e).2) eq) i
  have hJ := congrFun (congrArg (fun e : Bond L => (bondAnchor e).2) eq) j
  have ni := coordinate_step_ne_same hL (x i)
  have nj := coordinate_step_ne_same hL (x j)
  fin_cases a <;> fin_cases b <;>
    simp [cycleBond,bondAnchor_bondOfAnchor,forwardVertex,ne,ne.symm,ni,nj,Ne.symm ni,Ne.symm nj] at dir hI hJ ⊢

private theorem cycleBond_ends (hL : 5 ≤ L) (x : Vertex L) {i j : Axis} (ne : i ≠ j)
    (k : Fin 4) :
    OrientedEnds (graph L) (cycleBond hL x i j k) (cycleVertex x i j k) (cycleVertex x i j (k+1)) := by
  fin_cases k
  · exact anchoredBond_ends hL i x
  · exact anchoredBond_ends hL j (forwardVertex i x)
  · change OrientedEnds _ (bondOfAnchor hL i (forwardVertex j x))
      (forwardVertex j (forwardVertex i x)) (forwardVertex j x)
    rw [← forwardVertex_comm_of_axes_ne x ne]
    exact (anchoredBond_ends hL i (forwardVertex j x)).symm
  · exact (anchoredBond_ends hL j x).symm

private theorem cycleBond_boundary (hL : 5 ≤ L) (f : PhysicalFace (L := L)) :
    Finset.univ.image (cycleBond hL (faceCoordinatesOf f.val).2 f.val.first f.val.second) =
      readBondSupport (boundaryFace f.val).support := by
  let i := f.val.first
  let j := f.val.second
  let x := (faceCoordinatesOf f.val).2
  have ne : i ≠ j := f.val.ordered.ne
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
    have memFirst (v : Vertex L) (hv : v ∈ anchors x j) :
        bondOfAnchor hL i v ∈ readBondSupport (boundaryFace f.val).support := by
      rw [mem_readBondSupport,← faceBoundary_map_edgeEmbedding hL f.val f.property]
      exact Finset.mem_map.mpr ⟨(i,v),(mem_faceBoundary_iff _ _).mpr ⟨j,ne.symm,rfl,hv⟩,rfl⟩
    have memSecond (v : Vertex L) (hv : v ∈ anchors x i) :
        bondOfAnchor hL j v ∈ readBondSupport (boundaryFace f.val).support := by
      rw [mem_readBondSupport,← faceBoundary_map_edgeEmbedding hL f.val f.property]
      exact Finset.mem_map.mpr ⟨(j,v),(mem_faceBoundary_iff _ _).mpr ⟨i,ne,Finset.pair_comm _ _,hv⟩,rfl⟩
    fin_cases k
    · exact memFirst x (Finset.mem_insert_self _ _)
    · exact memSecond (forwardVertex i x) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact memFirst (forwardVertex j x) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact memSecond x (Finset.mem_insert_self _ _)
  · have cardD : (readBondSupport (boundaryFace f.val).support).card = 4 := by
      have proj := congrArg Finset.card (readBondSupport_projects _ (boundary_legal f.property))
      rw [Finset.card_map] at proj
      rw [proj,← faceBoundary_map_edgeEmbedding hL f.val f.property,
        Finset.card_map,faceBoundary_card (by omega : 3 ≤ L)]
    rw [cardD,Finset.card_image_of_injective _ (cycleBond_inj hL x ne)]
    decide

private def faceAnchorBox (hL : 5 ≤ L) (x : Vertex L) : Axis → Arc L :=
  fun i => ⟨x i,1,by omega⟩

private theorem faceAnchorBox_bond (hL : 5 ≤ L) (x : Vertex L) (i j : Axis) (ne : i ≠ j)
    (v : Vertex L) (hv : v = x ∨ v = forwardVertex j x) :
    atom (native {i} v) ∈ localChains (faceAnchorBox hL x) 1 := by
  have inside : insideWord (faceAnchorBox hL x) (native {i} v) := by
    apply (insideWord_fin4_iff_tiles _ _).mpr
    intro k
    have one : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
    rcases hv with rfl | rfl
    · by_cases eq : k = i
      · simp [native,eq,insideTile,faceAnchorBox]
      · simp [native,eq,insideTile,faceAnchorBox,Arc.contains]
    · by_cases eq : k = i
      · subst k
        simp [native,forwardVertex,insideTile,faceAnchorBox,ne]
      · by_cases same : k = j
        · subst k
          simp [native,forwardVertex,insideTile,faceAnchorBox,ne.symm,Arc.contains,one]
        · simp [native,forwardVertex,insideTile,faceAnchorBox,eq,same,Arc.contains]
  have loc := atom_mem inside
  rwa [degree_dirs,dirs_native,Finset.card_singleton] at loc

opaque nativeFaceCycle (hL : 5 ≤ L) (f : PhysicalFace (L := L)) : NativeFaceCycle f := by
  let x := (faceCoordinatesOf f.val).2
  let i := f.val.first
  let j := f.val.second
  have ne : i ≠ j := f.val.ordered.ne
  have enum := cycleBond_boundary hL f
  refine ⟨cycleVertex x i j,cycleBond hL x i j,cycleVertex_inj hL x ne,cycleBond_inj hL x ne,
    enum,cycleBond_ends hL x ne,boxLiftSheets (faceAnchorBox hL x),?_⟩
  apply boxLift_consistent hL
  rw [← enum,bondMaskChain_eq_sum]
  apply Submodule.sum_mem
  intro e he
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
  fin_cases k
  · change atom (edgeKey (bondOfAnchor hL i x).val) ∈ _
    rw [edgeKey_bond_anchor hL,bondAnchor_bondOfAnchor]
    exact faceAnchorBox_bond hL x i j ne x (.inl rfl)
  · change atom (edgeKey (bondOfAnchor hL j (forwardVertex i x)).val) ∈ _
    rw [edgeKey_bond_anchor hL,bondAnchor_bondOfAnchor]
    exact faceAnchorBox_bond hL x j i ne.symm _ (.inr rfl)
  · change atom (edgeKey (bondOfAnchor hL i (forwardVertex j x)).val) ∈ _
    rw [edgeKey_bond_anchor hL,bondAnchor_bondOfAnchor]
    exact faceAnchorBox_bond hL x i j ne _ (.inr rfl)
  · change atom (edgeKey (bondOfAnchor hL j x).val) ∈ _
    rw [edgeKey_bond_anchor hL,bondAnchor_bondOfAnchor]
    exact faceAnchorBox_bond hL x j i ne.symm x (.inl rfl)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.RelayNativeFaceCycle

-- P1 SOURCE PaperA.RelayPrismBoundary block
/-
module

public import PaperA.TorusHomology

/-! Support estimates for a prism move and a partial slice collapse
in the cubical words underlying the native torus. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L n : ℕ} [NeZero L]

private theorem support_card_add_le {E : Type*} (P Q : Chain E) :
    (P + Q).support.card ≤ P.support.card + Q.support.card :=
  (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

private theorem support_card_add_eq {E : Type*} (P Q : Chain E)
    (disj : Disjoint P.support Q.support) :
    (P + Q).support.card = P.support.card + Q.support.card := by
  have support : (P + Q).support = P.support ∪ Q.support := by
    apply Finset.Subset.antisymm Finsupp.support_add
    intro e he
    rcases Finset.mem_union.mp he with hp | hq
    · have hq : Q e = 0 := Finsupp.notMem_support_iff.mp
        (fun h => Finset.disjoint_left.mp disj hp h)
      exact Finsupp.mem_support_iff.mpr (by simpa only [Finsupp.add_apply,hq,add_zero] using Finsupp.mem_support_iff.mp hp)
    · have hp : P e = 0 := Finsupp.notMem_support_iff.mp
        (fun h => Finset.disjoint_left.mp disj h hq)
      exact Finsupp.mem_support_iff.mpr (by simpa only [Finsupp.add_apply,hp,zero_add] using Finsupp.mem_support_iff.mp hq)
  rw [support]
  exact Finset.card_union_of_disjoint disj

omit [NeZero L] in
private theorem support_card_cons (a : Tile L) (P : Chain (Word L n)) :
    (cons a P).support.card = P.support.card := by
  change (P.mapDomain (Prod.mk a)).support.card = P.support.card
  rw [Finsupp.mapDomain_support_of_injective (Prod.mk_right_injective a)]
  exact Finset.card_image_of_injective _ (Prod.mk_right_injective a)

omit [NeZero L] in
private theorem support_cons_disjoint {a b : Tile L} (ne : a ≠ b) (P Q : Chain (Word L n)) :
    Disjoint (cons a P).support (cons b Q).support := by
  apply Finset.disjoint_left.mpr
  intro w hp hq
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
  obtain ⟨q,_,h⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
  exact ne (congrArg Prod.fst h.symm)

private theorem support_add_card_cancel {E : Type*} (P Q : Chain E) (sub : Q.support ⊆ P.support) :
    (P + Q).support.card + Q.support.card = P.support.card := by
  have bits : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have diff : (P + Q).support = P.support \ Q.support := by
    ext e
    by_cases hq : e ∈ Q.support
    · have h₁ := bits (P e) (Finsupp.mem_support_iff.mp (sub hq))
      have h₂ := bits (Q e) (Finsupp.mem_support_iff.mp hq)
      simp [Finsupp.mem_support_iff,Finsupp.add_apply,h₁,h₂,show (1 : ZMod 2) + 1 = 0 by decide]
    · have zero := Finsupp.notMem_support_iff.mp hq
      rw [Finset.mem_sdiff]
      simp only [hq,not_false_eq_true,and_true,Finsupp.mem_support_iff,Finsupp.add_apply,zero,add_zero]
  rw [diff]
  exact Finset.card_sdiff_add_card_eq_card sub

private theorem d_one_atom_support_le_two {q : ℕ} (a : Word L q) (degreeOne : degree a = 1) :
    (d q (atom a)).support.card ≤ 2 := by
  induction q with
  | zero => simp [degree] at degreeOne
  | succ q ih =>
    obtain ⟨t,a⟩ := a
    cases t with
    | vertex x =>
      rw [← cons_atom (n := q),d_vertex,support_card_cons]
      exact ih a degreeOne
    | edge x =>
      have degreeZero : degree a = 0 := by
        change degree a + 1 = 1 at degreeOne
        omega
      rw [← cons_atom (n := q), d_edge, d_vertex_atom _ degreeZero, map_zero, zero_add]
      have aSize : (atom a).support.card ≤ 1 :=
        (Finset.card_le_card Finsupp.support_single_subset).trans_eq (Finset.card_singleton a)
      refine (support_card_add_le _ _).trans ?_
      rw [support_card_cons,support_card_cons]
      omega

theorem d_one_support_le_twice (P : Chain (Word L n)) (degreeOne : ∀ a ∈ P.support, degree a = 1) :
    (d n P).support.card ≤ 2 * P.support.card := by
  conv_lhs => rw [← expand_atoms P,map_sum]
  have sumBound (S : Finset (Word L n)) (sub : S ⊆ P.support) :
      (∑ a ∈ S, d n (P a • atom a)).support.card ≤ 2 * S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S fresh ih =>
      rw [Finset.sum_insert fresh, Finset.card_insert_of_notMem fresh]
      have aSize : (d n (P a • atom a)).support.card ≤ 2 := by
        rw [map_smul]
        exact (Finset.card_le_card Finsupp.support_smul).trans
          (d_one_atom_support_le_two _ (degreeOne a (sub (Finset.mem_insert_self _ _))))
      have rest := ih (fun b hb => sub (Finset.mem_insert_of_mem hb))
      exact (support_card_add_le _ _).trans (by omega)
  exact sumBound P.support Finset.Subset.rfl

/-- A prefix over q transverse edges adds at most 4q boundary edges. -/
theorem prism_boundary_support_le (x : Fin L) (P : Chain (Word L n))
    (degreeOne : ∀ a ∈ P.support, degree a = 1) :
    (d (n + 1) (cons (edge x) P)).support.card ≤ 4 * P.support.card := by
  rw [d_edge]
  have one := support_card_add_le
    (cons (edge x) (d n P) + cons (vertex x) P) (cons (vertex (x + 1)) P)
  have two := support_card_add_le (cons (edge x) (d n P)) (cons (vertex x) P)
  rw [support_card_cons] at one
  rw [support_card_cons,support_card_cons] at two
  have three := d_one_support_le_twice P degreeOne
  omega

/-- The residual cycle routed into the next transverse layer is closed
because the two adjacent matching equations have the same endpoints. -/
theorem relay_layer_residual_closed (P next U : Chain (Word L n))
    (outgoing : d n P = U) (incoming : d n next = U) :
    d n (P + next) = 0 := by
  rw [map_add,outgoing,incoming,ZModModule.add_self]

def sliceCollapseStart (x : Fin L) (R : Chain (Word L (n + 1))) (P : Chain (Word L n)) :
    Chain (Word L (n + 1)) :=
  R + (cons (vertex (x + 1)) P + cons (edge x) (d n P))

/-- After a complete slice, the upper transverse edges have moved down
and the longitudinal endpoint edges have canceled. -/
theorem slice_collapse_complete (x : Fin L) (R : Chain (Word L (n + 1))) (P : Chain (Word L n)) :
    sliceCollapseStart x R P + d (n + 1) (cons (edge x) P) = R + cons (vertex x) P := by
  rw [sliceCollapseStart,d_edge]
  calc
    _ = R + cons (vertex x) P +
        ((cons (vertex (x + 1)) P + cons (vertex (x + 1)) P) +
          (cons (edge x) (d n P) + cons (edge x) (d n P))) := by ac_rfl
    _ = _ := by simp only [ZModModule.add_self,add_zero]

theorem slice_collapse_complete_support_nonincreasing (x : Fin L)
    (R : Chain (Word L (n + 1))) (P : Chain (Word L n))
    (rest : Disjoint R.support (cons (vertex (x + 1)) P + cons (edge x) (d n P)).support) :
    (sliceCollapseStart x R P + d (n + 1) (cons (edge x) P)).support.card ≤
      (sliceCollapseStart x R P).support.card := by
  rw [slice_collapse_complete,sliceCollapseStart,support_card_add_eq _ _ rest,
    support_card_add_eq _ _ (support_cons_disjoint (by intro h; cases h) _ _),
    support_card_cons,support_card_cons]
  calc
    _ ≤ R.support.card + (cons (vertex x) P).support.card := support_card_add_le _ _
    _ ≤ _ := by rw [support_card_cons]; omega

/-- Along a partial slice move the number of transverse edges is preserved
before cancellations, and at most twice the moved edges are added vertically. -/
theorem slice_collapse_prefix_support (x : Fin L)
    (R : Chain (Word L (n + 1))) (P Q : Chain (Word L n))
    (rest : Disjoint R.support (cons (vertex (x + 1)) P + cons (edge x) (d n P)).support)
    (sub : Q.support ⊆ P.support) (degreeOne : ∀ a ∈ Q.support, degree a = 1) :
    let before := sliceCollapseStart x R P
    let after := before + d (n + 1) (cons (edge x) Q)
    after.support.card ≤ before.support.card + 2 * Q.support.card ∧
      after.support.card ≤ 3 * before.support.card := by
  intro before after
  have rearrange : after = R + ((cons (vertex (x + 1)) (P + Q) + cons (vertex x) Q) +
      cons (edge x) (d n P + d n Q)) := by
    change sliceCollapseStart x R P + d (n + 1) (cons (edge x) Q) = _
    rw [sliceCollapseStart,d_edge (n := n)]
    simp only [map_add]
    ac_rfl
  have Rbound := support_card_add_le R ((cons (vertex (x + 1)) (P + Q) + cons (vertex x) Q) +
    cons (edge x) (d n P + d n Q))
  rw [← rearrange] at Rbound
  have parts := support_card_add_le (cons (vertex (x + 1)) (P + Q) + cons (vertex x) Q)
    (cons (edge x) (d n P + d n Q))
  rw [support_card_cons] at parts
  have transverse := support_card_add_le (cons (vertex (x + 1)) (P + Q)) (cons (vertex x) Q)
  rw [support_card_cons,support_card_cons,support_add_card_cancel P Q sub] at transverse
  have vertical := (support_card_add_le (d n P) (d n Q))
  have endCount := d_one_support_le_twice Q degreeOne
  have total : before.support.card = R.support.card + (P.support.card + (d n P).support.card) := by
    change (sliceCollapseStart x R P).support.card = _
    rw [sliceCollapseStart,support_card_add_eq _ _ rest,
      support_card_add_eq _ _ (support_cons_disjoint (by intro h; cases h) _ _),
      support_card_cons,support_card_cons]
  have qSize := Finset.card_le_card sub
  constructor <;> omega

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayPrismBoundary

-- P1 SOURCE PaperA.RelayScanSlotTransport block
/-
module

public import PaperA.RelaySpectatorScan
public import PaperA.RelayGoodPositive

/-! Fixed-slot bookkeeping for the actual exchange itinerary. The scan
prefix is a function of the invariant symmetric difference. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Cubical PaperA.FiniteBadEvents
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Exchange PaperA.Relay.Density

variable {L : ℕ} [NeZero L]

def Lane.densityDomain (lane : Lane L) (τ : ℕ) (t : LaneTuple lane) : Prop :=
  physicalTuple t ∧ lane.typeAt 0 t ∧ (∀ i, lane.goodAt τ i (lane.run i.val t)) ∧
    ¬Large (graph L) supDistance (τ + 1) (lane.run (lane.M + 2) t).1

theorem Lane.density_prefix (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) (x : ℝ)
    {t : LaneTuple lane} (d : lane.densityDomain τ t) (n : ℕ) (bound : n ≤ lane.M + 2) :
    physicalTuple (lane.run n t) ∧ lane.typeAt n (lane.run n t) ∧ tupleLaw x (lane.run n t) = tupleLaw x t := by
  have types := lane_run_has_types lane hL cut gap t ⟨d.1,d.2.1⟩ n bound (fun i _ => d.2.2.1 i)
  have weight := runExchanges_physical_weight (I := Fin (lane.M + 2)) hL x lane.partner lane.activeTubes
    (lane.goodAt τ) (fun i u hu good => by
      rw [lane.partner_at i]
      have step := lane_pair_step lane hL cut gap i (P := (u.1,u.2 i)) hu.1 (hu.2 i) good
      exact tubeSlot_physical i (lane.activeTubes i.val) u hu step.1)
    t d.1 n bound (fun i _ => d.2.2.1 i)
  exact ⟨types.1,types.2,weight.2⟩

def Lane.scanAt (lane : Lane L) (i : Fin (lane.M + 2))
    (mask : Finset (Bond L) → Finset (Bond L)) (t : LaneTuple lane) : LaneTuple lane :=
  slot i mask (lane.run i.val t)

theorem Lane.scanAt_injective (lane : Lane L) (i : Fin (lane.M + 2))
    (mask : Finset (Bond L) → Finset (Bond L)) : Function.Injective (lane.scanAt i mask) :=
  (slot_involutive i mask).injective.comp (runExchanges_injective lane.partner lane.activeTubes i.val)

private theorem slot_inactive_coordinate {E I : Type*} {i j : I} (different : j ≠ i)
    (mask : Finset E → Finset E) (t : Tuple E I) :
    (slot i mask t).2 j = t.2 j := by
  simp [slot,Function.update_of_ne different]

theorem Lane.scanAt_other (lane : Lane L) (i j : Fin (lane.M + 2)) (different : j ≠ i)
    (mask : Finset (Bond L) → Finset (Bond L)) (t : LaneTuple lane) :
    (lane.scanAt i mask t).2 j = (lane.run i.val t).2 j :=
  slot_inactive_coordinate different mask (lane.run i.val t)

theorem Lane.scanAt_active (lane : Lane L) (i : Fin (lane.M + 2))
    (mask : Finset (Bond L) → Finset (Bond L)) (t : LaneTuple lane) :
    let s := lane.run i.val t
    let D := mask (scanDifference s.1 (s.2 i))
    ((lane.scanAt i mask t).1,(lane.scanAt i mask t).2 i) =
      (scanDifference s.1 D,scanDifference (s.2 i) D) := by
  simp [Lane.scanAt,slot,toggle,scanDifference]

structure ScanPrefix (lane : Lane L) (τ : ℕ) (i : Fin (lane.M + 2))
    (budget : ℕ) (mask : Finset (Bond L) → Finset (Bond L)) : Prop where
  boundary : ∀ t, lane.densityDomain τ t →
    physical (edgeBits (mask (scanDifference (lane.run i.val t).1 ((lane.run i.val t).2 i))))
  excess : ∀ t, lane.densityDomain τ t →
    let s := lane.run i.val t
    let D := mask (scanDifference s.1 (s.2 i))
    (unexchanged D (selected (graph L) (s.1,s.2 i) (lane.activeTubes i.val))).card ≤ budget
  band : ∀ t, lane.densityDomain τ t → i.val ≠ 0 → i.val ≠ lane.M + 1 →
    ∀ e ∈ mask (scanDifference (lane.run i.val t).1 ((lane.run i.val t).2 i)),
      Inside (graph L) lane.scanBand e

theorem physicalPairLaw_eq_sector_product {w : ℝ} (hw : 0 < w) (P : Finset (Bond L) × Finset (Bond L)) :
    physicalPairLaw w P = sectorLaw L (Real.exp (-w)) P.1 * sectorLaw L (Real.exp (-w)) P.2 := by
  have act : maskedTanh (Finset.univ : Finset (Bond L)) (fun _ => currentCoupling w) = fun _ => Real.exp (-w) := by
    funext e
    simp only [maskedTanh,Finset.mem_univ,ite_true,tanh_currentCoupling hw]
  unfold physicalPairLaw nullPairLaw
  rw [act]
  rfl

theorem tupleLaw_le_of_active_pair {I : Type*} [Fintype I] {x R : ℝ} (hx : 0 ≤ x)
    (s q : Tuple (Bond L) I) (i : I) (inactive : ∀ j, j ≠ i → s.2 j = q.2 j)
    (pair : sectorLaw L x s.1 * sectorLaw L x (s.2 i) ≤ R * (sectorLaw L x q.1 * sectorLaw L x (q.2 i))) :
    tupleLaw x s ≤ R * tupleLaw x q := by
  have equal :
      (∏ j ∈ Finset.univ.erase i, sectorLaw L x (s.2 j)) =
        ∏ j ∈ Finset.univ.erase i, sectorLaw L x (q.2 j) :=
    Finset.prod_congr rfl fun j hj => congrArg (sectorLaw L x) (inactive j (Finset.mem_erase.mp hj).1)
  rw [tupleLaw_active x s i,tupleLaw_active x q i,equal,← mul_assoc]
  exact mul_le_mul_of_nonneg_right pair (Finset.prod_nonneg fun j _ => sectorLaw_nonneg _ hx _)

set_option maxHeartbeats 900000 in
theorem Lane.scanAt_weight (lane : Lane L) (hL : 5 ≤ L) {τ : ℕ}
    (cut : 4 * τ + 2 < L) (gap : τ + 2 < 3 * lane.b) {w : ℝ} (hw : 0 < w)
    (i : Fin (lane.M + 2)) {budget : ℕ} {mask : Finset (Bond L) → Finset (Bond L)}
    (scan : ScanPrefix lane τ i budget mask) {t : LaneTuple lane} (d : lane.densityDomain τ t) :
    tupleLaw (Real.exp (-w)) t ≤
      Real.exp (2 * w * budget) * tupleLaw (Real.exp (-w)) (lane.scanAt i mask t) := by
  let x := Real.exp (-w)
  let s := lane.run i.val t
  let q := lane.scanAt i mask t
  let D := mask (scanDifference s.1 (s.2 i))
  let E := selected (graph L) (s.1,s.2 i) (lane.activeTubes i.val)
  let R := Real.exp (2 * w * budget)
  have pre := lane.density_prefix hL cut gap x d i.val i.isLt.le
  have sub : E ⊆ scanDifference s.1 (s.2 i) := touching_subset _ _ _
  have localWeight := physical_pair_scan_lower hL w hw s.1 (s.2 i) D E
    pre.1.1 (pre.1.2 i) (scan.boundary t d) sub
  have expOrder : Real.exp (-2 * w * budget) ≤ Real.exp (-2 * w * (unexchanged D E).card) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (scan.excess t d)) (by linarith)
  have nonneg : 0 ≤ physicalPairLaw w (s.1,s.2 i) := by
    rw [physicalPairLaw_eq_sector_product hw]
    exact mul_nonneg (sectorLaw_nonneg _ (Real.exp_pos _).le _) (sectorLaw_nonneg _ (Real.exp_pos _).le _)
  have localBound : physicalPairLaw w (s.1,s.2 i) ≤ R * physicalPairLaw w (q.1,q.2 i) := by
    have image := lane.scanAt_active i mask t
    change (q.1,q.2 i) = (scanDifference s.1 D,scanDifference (s.2 i) D) at image
    rw [image]
    calc
      _ = R * (Real.exp (-2 * w * budget) * physicalPairLaw w (s.1,s.2 i)) := by
        unfold R
        rw [← mul_assoc,← Real.exp_add,show 2 * w * budget + -2 * w * budget = 0 by ring,Real.exp_zero,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right expOrder nonneg).trans localWeight)
        (Real.exp_pos _).le
  simp only [physicalPairLaw_eq_sector_product hw] at localBound
  change tupleLaw x t ≤ R * tupleLaw x q
  rw [← pre.2.2]
  exact tupleLaw_le_of_active_pair (Real.exp_pos _).le s q i
    (fun j ne => (lane.scanAt_other i j ne mask t).symm) localBound

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayScanSlotTransport

-- P1 SOURCE PaperA.RelayShortIntervalCycle block
/-
module

public import PaperA.TorusHomology
public import Mathlib.Algebra.BigOperators.Fin

/-! After two transverse collapses, a closed chain in the remaining
short coordinate interval has no edges. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L n : ℕ} [NeZero L]

def nontrivialBoxAxes (B : Fin n → Arc L) : ℕ :=
  ∑ j, if (B j).width = 0 then 0 else 1

omit [NeZero L] in
theorem degree_le_nontrivialBoxAxes (B : Fin n → Arc L) (w : Word L n) (inside : insideWord B w) :
    degree w ≤ nontrivialBoxAxes B := by
  induction n with
  | zero => simp [degree,nontrivialBoxAxes]
  | succ n ih =>
    obtain ⟨t,w⟩ := w
    obtain ⟨atHead,atTail⟩ := inside
    have old := ih (Fin.tail B) w atTail
    unfold nontrivialBoxAxes at old ⊢
    rw [Fin.sum_univ_succ]
    have tailSum :
        (∑ j : Fin n, if (Fin.tail B j).width = 0 then (0 : ℕ) else 1) =
          ∑ j : Fin n, if (B j.succ).width = 0 then (0 : ℕ) else 1 := rfl
    rw [tailSum] at old
    cases t with
    | vertex x =>
      change degree w ≤ _
      omega
    | edge x =>
      change (x - (B 0).start).val + 1 ≤ (B 0).width at atHead
      rw [ite_eq_right (by omega : (B 0).width ≠ 0)]
      change degree w + 1 ≤ _
      omega

theorem short_interval_cycle_zero (B : Fin n → Arc L) (axes : nontrivialBoxAxes B ≤ 1)
    (C : Chain (Word L n)) (localC : C ∈ localChains B 1) (closed : d n C = 0) : C = 0 := by
  obtain ⟨inBox,eq⟩ := box_exact B (by decide : 0 < 1) C localC closed
  have zero : cone B C = 0 := by
    ext w
    change (cone B C) w = 0
    by_contra active
    obtain ⟨inside,deg⟩ := inBox (Finsupp.mem_support_iff.mpr active)
    have bound := degree_le_nontrivialBoxAxes B w inside
    omega
  rw [← eq,zero,map_zero]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayShortIntervalCycle

-- P1 SOURCE PaperA.RelayTransverseCleanup block
/-
module

public import PaperA.RelaySlicePrefixes
public import PaperA.RelayShortIntervalCycle

/-! Ordered prism batches that eliminate a transverse residual cycle.
The first two coordinates collapse; the last coordinate is an open arc. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L n : ℕ} [NeZero L]

omit [NeZero L] in
theorem cons_support_image (a : Tile L) (C : Chain (Word L n)) :
    (cons a C).support = C.support.image (Prod.mk a) :=
  Finsupp.mapDomain_support_of_injective (Prod.mk_right_injective a) C

omit [NeZero L] in
theorem cons_support_card (a : Tile L) (C : Chain (Word L n)) :
    (cons a C).support.card = C.support.card := by
  rw [cons_support_image, Finset.card_image_of_injective _ (Prod.mk_right_injective a)]

omit [NeZero L] in
theorem supported_on_vertex_section {a : Tile L} (C : Chain (Word L (n+1)))
    (layer : ∀ w ∈ C.support, w.1 = a) :
    C = cons a (sectionAt a C) := by
  ext ⟨b,w⟩
  rw [cons_coefficient]
  by_cases eq : a = b
  · subst b
    rw [ite_eq_left rfl, sectionAt_apply]
  · rw [ite_eq_right eq]
    exact Finsupp.notMem_support_iff.mp (fun h => eq (layer (b,w) h).symm)

theorem flat_section {o : Fin L} {tail : Fin n → Arc L}
    {C : Chain (Word L (n+1))} {q : ℕ}
    (inside : C ∈ localChains (leadingArc o 0 (Nat.pos_of_ne_zero (NeZero.ne L)) tail) q) :
    C = cons (vertex o) (sectionAt (vertex o) C) ∧
      sectionAt (vertex o) C ∈ localChains tail q := by
  constructor
  · apply supported_on_vertex_section
    rintro ⟨t,w⟩ hw
    have key := (inside hw).1.1
    cases t with
    | vertex y =>
      change (y - o).val ≤ 0 at key
      have h : y - o = 0 := Fin.ext (by simpa using key)
      exact congrArg vertex (sub_eq_zero.mp h)
    | edge y =>
      change (y - o).val + 1 ≤ 0 at key
      omega
  · intro w hw
    have h : (vertex o,w) ∈ C.support := by
      change w ∈ (sectionAt (vertex o) C).support at hw
      apply Finsupp.mem_support_iff.mpr
      rw [← sectionAt_apply (n := n)]
      exact Finsupp.mem_support_iff.mp hw
    exact ⟨(inside h).1.2, (inside h).2⟩

omit [NeZero L] in
theorem subchain_vertex_section {a : Tile L} {C : Chain (Word L n)}
    {F : Chain (Word L (n+1))} (sub : F.support ⊆ (cons a C).support) :
    F = cons a (sectionAt a F) ∧ (sectionAt a F).support ⊆ C.support := by
  constructor
  · apply supported_on_vertex_section
    intro w hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (cons_support_image a C ▸ sub hw)
    rfl
  · intro w hw
    have h : (a,w) ∈ F.support := by
      apply Finsupp.mem_support_iff.mpr
      rw [← sectionAt_apply (n := n)]
      exact Finsupp.mem_support_iff.mp hw
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (cons_support_image a C ▸ sub h)
    have he : v = w := congrArg Prod.snd eq
    exact he ▸ hv

omit [NeZero L] in
theorem sum_map_vertex (o : Fin L) (bs : List (Chain (Word L n))) :
    (bs.map (cons (vertex o))).sum = cons (vertex o) bs.sum := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [ih]

def transverseCleanup (o p : Fin L) (j k : ℕ) (C : Chain (Word L 3)) :
    List (Chain (Word L 3)) :=
  let first := collapseAxis o j C
  let slice := sectionAt (vertex o) first.2
  first.1 ++ (collapseAxis p k slice).1.map (cons (vertex o))

set_option maxHeartbeats 1100000 in
theorem transverseCleanup_spec (o p : Fin L) (j k : ℕ) (hj : j < L) (hk : k < L)
    (tail : Fin 1 → Arc L) (C : Chain (Word L 3))
    (localC : C ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 1)
    (closed : d 3 C = 0) :
    let bs := transverseCleanup o p j k C
    bs.length = j + k ∧ d 3 bs.sum = C ∧
      (∀ B ∈ bs, B ∈ localChains (leadingArc o j hj (leadingArc p k hk tail)) 2 ∧
        B.support.card ≤ C.support.card) ∧
      (∀ i (hi : i < bs.length) F, F.support ⊆ bs[i].support →
        (C + d 3 ((bs.take i).sum + F)).support.card ≤ 3 * C.support.card) := by
  let first := collapseAxis o j C
  let S := sectionAt (vertex o) first.2
  let second := collapseAxis p k S
  let up := cons (n := 2) (vertex o)
  let bs := first.1 ++ second.1.map up
  change bs.length = j + k ∧ _
  obtain ⟨len₁,flat₁,closed₁,card₁,eq₁,local₁⟩ :=
    collapseAxis_spec o j hj (leadingArc p k hk tail) C localC closed
  obtain ⟨form₁,localS⟩ := flat_section flat₁
  have form : first.2 = up S := form₁
  have closedS : d 2 S = 0 := by
    change d 3 first.2 = 0 at closed₁
    rw [form, show up = cons (vertex o) from rfl, d_vertex] at closed₁
    have eq := congrArg (sectionAt (n := 2) (vertex o)) closed₁
    change sectionAt (vertex o) (cons (vertex o) (d 2 S)) = sectionAt (vertex o) (0 : Chain (Word L 3)) at eq
    rw [sectionAt_cons, ite_eq_left rfl, map_zero] at eq
    exact eq
  have cardS : S.support.card ≤ C.support.card := by
    rw [form, show up = cons (vertex o) from rfl, cons_support_card] at card₁
    exact card₁
  obtain ⟨len₂,flat₂,closed₂,_,eq₂,local₂⟩ := collapseAxis_spec p k hk tail S localS closedS
  have zero : second.2 = 0 := by
    apply short_interval_cycle_zero _ _ _ flat₂ closed₂
    rw [nontrivialBoxAxes, Fin.sum_univ_succ]
    change 0 + (∑ i : Fin 1, if (tail i).width = 0 then 0 else 1) ≤ 1
    rw [Fin.sum_univ_one]
    split <;> omega
  have boundary : d 3 bs.sum = C := by
    have step : C + d 3 bs.sum = 0 := by
      change C + d 3 (first.1 ++ second.1.map up).sum = 0
      rw [List.sum_append, sum_map_vertex, map_add, d_vertex, ← add_assoc, eq₁, form, ← map_add, eq₂, zero, map_zero]
    exact (add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm] using step)).trans (ZModModule.neg_eq_self _)
  have len : bs.length = j + k := by
    change (first.1 ++ second.1.map up).length = j + k
    rw [List.length_append, List.length_map, show first.1.length = j from len₁,
      show second.1.length = k from len₂]
  refine ⟨len, boundary, ?_, ?_⟩
  · intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · exact local₁ _ hB
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hB
      obtain ⟨loc,cap⟩ := local₂ b hb
      refine ⟨?_, ?_⟩
      · exact cons_mem (a := vertex o) (by change (o - o).val ≤ j; simp) loc
      · rw [cons_support_card]
        exact cap.trans cardS
  · intro i hi F sub
    change i < (first.1 ++ second.1.map up).length at hi
    change F.support ⊆ ((first.1 ++ second.1.map up)[i]'hi).support at sub
    by_cases inFirst : i < first.1.length
    · rw [List.getElem_append_left inFirst] at sub
      have cap := collapseAxis_prefix_support o j hj (leadingArc p k hk tail) C localC closed i inFirst F sub
      change (C + d 3 (((first.1 ++ second.1.map up).take i).sum + F)).support.card ≤ _
      rw [List.take_append_of_le_length inFirst.le]
      exact cap
    · have hleft := Nat.le_of_not_gt inFirst
      have index : i - first.1.length < second.1.length := by
        simp only [List.length_append,List.length_map] at hi
        omega
      have sub' : F.support ⊆ (up second.1[i - first.1.length]).support := by
        simpa only [List.getElem_append_right hleft,List.getElem_map] using sub
      obtain ⟨FF,subS⟩ := subchain_vertex_section sub'
      have cap := collapseAxis_prefix_support p k hk tail S localS closedS _ index _ subS
      change (C + d 3 (((first.1 ++ second.1.map up).take i).sum + F)).support.card ≤ _
      rw [List.take_append, List.take_of_length_le hleft, ← List.map_take, List.sum_append, sum_map_vertex, FF]
      rw [add_assoc, ← map_add, map_add, d_vertex, ← add_assoc, eq₁, form, ← map_add]
      rw [show up = cons (vertex o) from rfl, cons_support_card]
      exact cap.trans (Nat.mul_le_mul_left 3 cardS)

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayTransverseCleanup

-- P1 SOURCE PaperA.SlabCoordinatePaths block
/-
module

public import PaperA.IsingTorusBondAnchors
public import PaperA.IsingSourcePaths
public import Mathlib.Order.Interval.Finset.Nat

/-! Coordinate-ordered paths in local lifted coordinates, made of the actual
periodic physical bonds. The support bound holds through a periodic cut. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising

variable {L : ℕ} [NeZero L]

abbrev LiftedVertex := Axis → ℕ

/-- Read lifted coordinates modulo the period in the chosen physical frame. -/
def projectLiftedVertex (frame : Equiv.Perm Axis) (x : LiftedVertex) : Vertex L :=
  fun i => (x (frame.symm i) : Fin L)

@[simp] theorem projectLiftedVertex_frame (frame : Equiv.Perm Axis) (x : LiftedVertex) (i : Axis) :
    projectLiftedVertex (L := L) frame x (frame i) = (x i : Fin L) := by
  simp [projectLiftedVertex]

theorem projectLiftedVertex_update (frame : Equiv.Perm Axis) (x : LiftedVertex) (a : Axis) (t : ℕ) :
    projectLiftedVertex (L := L) frame (Function.update x a t) =
      Function.update (projectLiftedVertex frame x) (frame a) (t : Fin L) := by
  funext i
  by_cases h : i = frame a
  · subst i
    simp
  · have hi : frame.symm i ≠ a := fun e => h (by rw [← e, frame.apply_symm_apply])
    simp [projectLiftedVertex, Function.update_of_ne h, Function.update_of_ne hi]

/-- The positive bond at lifted coordinate `t` along axis `i`. -/
def liftedAxisBond (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (x : LiftedVertex) (i : Axis) (t : ℕ) : Bond L :=
  bondOfAnchor hL (frame i) (projectLiftedVertex frame (Function.update x i t))

private theorem liftedAxisBond_ends (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (x : LiftedVertex)
    (i : Axis) (t : ℕ) :
    let b := liftedAxisBond hL frame x i t
    let p := projectLiftedVertex (L := L) frame (Function.update x i t)
    let q := projectLiftedVertex (L := L) frame (Function.update x i (t + 1))
    ((graph L).src b = p ∧ (graph L).dst b = q) ∨ ((graph L).src b = q ∧ (graph L).dst b = p) := by
  let p := projectLiftedVertex (L := L) frame (Function.update x i t)
  let q := projectLiftedVertex (L := L) frame (Function.update x i (t + 1))
  have hq : Function.update p (frame i) (p (frame i) + 1) = q := by
    simp [p, q, projectLiftedVertex_update, Function.update_idem, Nat.cast_add]
  change ((graph L).src (bondOfAnchor hL (frame i) p) = p ∧ (graph L).dst (bondOfAnchor hL (frame i) p) = q) ∨
    ((graph L).src (bondOfAnchor hL (frame i) p) = q ∧ (graph L).dst (bondOfAnchor hL (frame i) p) = p)
  rw [graph_src_bondOfAnchor, graph_dst_bondOfAnchor]
  rcases le_total (p (frame i)) (p (frame i) + 1) with h | h
  · exact Or.inl ⟨by simp [min_eq_left h], by rw [max_eq_right h, hq]⟩
  · exact Or.inr ⟨by rw [min_eq_right h, hq], by simp [max_eq_left h]⟩

/-- The positive bonds from lifted coordinate `a` up to `b`. -/
def segmentBonds (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (x : LiftedVertex) (i : Axis) (a b : ℕ) :
    Finset (Bond L) := (Finset.Ico a b).image (liftedAxisBond hL frame x i)

private theorem increasingSegment_reach (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (x : LiftedVertex)
    (i : Axis) (a b : ℕ) (hab : a ≤ b) :
    Reach (graph L) (segmentBonds hL frame x i a b)
      (projectLiftedVertex frame (Function.update x i a)) (projectLiftedVertex frame (Function.update x i b)) := by
  induction b, hab using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ b hab ih =>
    have hsub : segmentBonds hL frame x i a b ⊆ segmentBonds hL frame x i a (b + 1) := by
      apply Finset.image_subset_image
      intro t ht
      obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp ht
      exact Finset.mem_Ico.mpr ⟨ha, hb.trans (Nat.lt_succ_self _)⟩
    exact (reach_mono _ hsub ih).tail
      ⟨liftedAxisBond hL frame x i b, Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨hab, Nat.lt_succ_self _⟩),
        liftedAxisBond_ends hL frame x i b⟩

private theorem torusReach_reverse (A : Finset (Bond L)) {u v : Vertex L}
    (h : Reach (graph L) A u v) : Reach (graph L) A v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.head (step_symm _ _ hs)

private theorem axisSegment_reach (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (x : LiftedVertex) (i : Axis) (t : ℕ) :
    Reach (graph L) (segmentBonds hL frame x i (min (x i) t) (max (x i) t))
      (projectLiftedVertex frame x) (projectLiftedVertex frame (Function.update x i t)) := by
  rcases le_total (x i) t with h | h
  · simpa only [min_eq_left h, max_eq_right h, Function.update_eq_self] using
      increasingSegment_reach hL frame x i (x i) t h
  · simpa only [min_eq_right h, max_eq_left h, Function.update_eq_self] using
      torusReach_reverse _ (increasingSegment_reach hL frame x i t (x i) h)

/-- Use the target coordinates on the first `n` axes. -/
def coordinatePrefix (x y : LiftedVertex) (n : ℕ) : LiftedVertex :=
  fun i => if i.val < n then y i else x i

private theorem coordinatePrefix_succ (x y : LiftedVertex) (i : Axis) :
    coordinatePrefix x y (i.val + 1) = Function.update (coordinatePrefix x y i.val) i (y i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [coordinatePrefix]
  · have hval : j.val ≠ i.val := Fin.val_injective.ne h
    have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [coordinatePrefix, Function.update_of_ne h, he]

/-- The actual bonds of the path in the order of the four supplied axes. -/
def coordinatePathBonds (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (x y : LiftedVertex) : Finset (Bond L) :=
  Finset.univ.biUnion fun i : Axis =>
    segmentBonds hL frame (coordinatePrefix x y i.val) i (min (x i) (y i)) (max (x i) (y i))

theorem coordinatePathBonds_reach (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (x y : LiftedVertex) :
    Reach (graph L) (coordinatePathBonds hL frame x y) (projectLiftedVertex frame x) (projectLiftedVertex frame y) := by
  have hreach (n : ℕ) (hn : n ≤ 4) : Reach (graph L) (coordinatePathBonds hL frame x y)
      (projectLiftedVertex frame x) (projectLiftedVertex frame (coordinatePrefix x y n)) := by
    induction n with
    | zero =>
      have he : coordinatePrefix x y 0 = x := by funext i; simp [coordinatePrefix]
      rw [he]
    | succ n ih =>
      let i : Axis := ⟨n, by omega⟩
      have hi : coordinatePrefix x y n i = x i := by simp [coordinatePrefix, i]
      have hs := axisSegment_reach hL frame (coordinatePrefix x y n) i (y i)
      rw [hi, ← coordinatePrefix_succ x y i] at hs
      apply (ih (by omega)).trans
      apply reach_mono _ _ hs
      intro e he
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩
  have hend : coordinatePrefix x y 4 = y := by
    funext i
    exact ite_eq_left i.isLt
  simpa only [hend] using hreach 4 le_rfl

theorem coordinatePathBonds_card_le (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (x y : LiftedVertex) :
    (coordinatePathBonds hL frame x y).card ≤ ∑ i, (max (x i) (y i) - min (x i) (y i)) := by
  unfold coordinatePathBonds
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro i _
  unfold segmentBonds
  exact Finset.card_image_le.trans_eq (Nat.card_Ico _ _)

/-- Every bond used by the path has lifted endpoints in the rectangle
spanned by the input endpoints. The physical representatives may be reduced modulo `L`. -/
theorem coordinatePathBonds_lifted_endpoints (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (x y : LiftedVertex)
    {e : Bond L} (he : e ∈ coordinatePathBonds hL frame x y) :
    ∃ p q : LiftedVertex,
      projectLiftedVertex frame p = (graph L).src e ∧ projectLiftedVertex frame q = (graph L).dst e ∧
      (∀ a, min (x a) (y a) ≤ p a ∧ p a ≤ max (x a) (y a)) ∧
      (∀ a, min (x a) (y a) ≤ q a ∧ q a ≤ max (x a) (y a)) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
  let v := coordinatePrefix x y i.val
  have hbox (z : ℕ) (h₁ : min (x i) (y i) ≤ z) (h₂ : z ≤ max (x i) (y i)) (a : Axis) :
      min (x a) (y a) ≤ Function.update v i z a ∧ Function.update v i z a ≤ max (x a) (y a) := by
    by_cases h : a = i
    · subst a
      simpa only [Function.update_self] using And.intro h₁ h₂
    · rw [Function.update_of_ne h]
      unfold v coordinatePrefix
      split
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
  rcases liftedAxisBond_ends hL frame v i t with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨_, _, h₁.symm, h₂.symm, hbox t hlo hhi.le, hbox (t + 1) (hlo.trans (Nat.le_succ _)) (Nat.succ_le_of_lt hhi)⟩
  · exact ⟨_, _, h₁.symm, h₂.symm, hbox (t + 1) (hlo.trans (Nat.le_succ _)) (Nat.succ_le_of_lt hhi), hbox t hlo hhi.le⟩

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCoordinatePaths
