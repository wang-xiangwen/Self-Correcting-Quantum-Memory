module

public import PaperA.ContractibleCellGeometry
public import PaperA.NativeCellFKTransfer

/-!
# F.4 · Contractible-cell transfer

Paper label: ae:lem:cell.

Checked Lean declarations:
- `PaperA.ContractibleCell.boxLabels_eq_cellLabels`
- `PaperA.ContractibleCell.boxChecks_eq_cellChecks`
- `PaperA.ContractibleCell.boxBoundary_range_eq_cycles`
- `PaperA.ContractibleCell.boxCharge_cellSyndrome`
- `PaperA.ContractibleCell.boxBits_cellSyndrome_existsUnique_iff`
- `PaperA.ContractibleCell.nativeCellGibbs_eq_affineGibbs`
- `PaperA.ContractibleCell.boxAuxiliaryEdgeMarginal_eq_fk_given_charges`
- `PaperA.ContractibleCell.boxAdmissible_pos`
- `PaperA.ContractibleCell.boxAdmissible_mono`
- `PaperA.ContractibleCell.boxAuxiliaryGraphEvent_decreasing_le`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.ContractibleCellGeometry block
/-
module

public import PaperA.SlabCellGap
public import PaperA.ProductChainRetraction
public import PaperA.FKTorus
public import PaperA.CubicalTranslation

/-! Cubical box geometry for Appendix U. Arcs are lifted intervals: a
width-`L - 1` interval omits its closing edge even though it meets every vertex. -/

@[expose] public section
namespace PaperA.ContractibleCell
noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.NativeCellGap
open PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.PauliSlabFilling
open PaperA.NativeCSSChains

variable {L : ℕ} [NeZero L]

def boxProduct (C : Axis → Arc L) : Axis → Option (Arc L) := fun i => some (C i)

def boxLabels (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L) :
    Finset (SingleFaceLabel L) :=
  Finset.univ.filter fun a =>
    a.kind = kind ∧ insideProduct (boxProduct C) (faceKey (labelSectorFace hL a))

def boxChecks (kind : PauliKind) (C : Axis → Arc L) : Finset (Check (L := L)) :=
  Finset.univ.filter fun c => match c with
    | .inl e => kind = .z ∧ legalEdge e ∧ insideProduct (boxProduct C) (edgeKey e)
    | .inr e => kind = .x ∧ legalEdge e ∧ insideProduct (boxProduct C) (edgeKey e)

abbrev BoxVertex (C : Axis → Arc L) := {v : Vertex L // ∀ i, (C i).contains (v i)}
abbrev BoxEdge (kind : PauliKind) (C : Axis → Arc L) := ↥(boxChecks kind C)

private theorem inside_edge_endpoints (A : Arc L) (x : Fin L)
    (h : insideTile A (edge x)) : A.contains x ∧ A.contains (x + 1) := by
  change (x - A.start).val + 1 ≤ A.width at h
  have hw := A.width_lt
  have hnext : (x + 1 - A.start).val = (x - A.start).val + 1 := by
    rw [show x + 1 - A.start = (x - A.start) + 1 by abel]
    exact Fin.val_add_one_of_lt' (by omega)
  unfold Arc.contains
  rw [hnext]
  omega

private theorem inside_edge_of_endpoints (A : Arc L) (hproper : A.width + 1 < L)
    (x : Fin L) (h : A.contains x ∧ A.contains (x + 1)) : insideTile A (edge x) := by
  have hx : (x - A.start).val ≤ A.width := h.1
  have hnext : (x + 1 - A.start).val = (x - A.start).val + 1 := by
    rw [show x + 1 - A.start = (x - A.start) + 1 by abel]
    exact Fin.val_add_one_of_lt' (by omega)
  have hy : (x + 1 - A.start).val ≤ A.width := h.2
  rwa [hnext] at hy

private theorem native_tile_shape (C : Axis → Arc L) (I : Finset Axis)
    (x : Vertex L) (i : Axis) :
    (C i).contains (cellShape (· ∈ I) x i).1 ∧
      (C i).contains (cellShape (· ∈ I) x i).2 ↔
      if i ∈ I then (C i).contains (x i) ∧ (C i).contains (x i + 1)
      else (C i).contains (x i) := by
  by_cases hi : i ∈ I
  · rcases le_total (x i) (x i + 1) with h | h
    · simp [cellShape, hi, min_eq_left h, max_eq_right h]
    · simp [cellShape, hi, min_eq_right h, max_eq_left h, and_comm]
  · simp [cellShape, hi]

theorem shapeInCell_of_inside_word (hL : 5 ≤ L) (C : Axis → Arc L)
    (I : Finset Axis) (s : Shape (Fin L)) (hs : legal (· ∈ I) s)
    (hw : insideProduct (boxProduct C) (word I s)) : shapeInCell C s := by
  obtain ⟨x, hx, _⟩ := (legal_iff_unique_anchor hL _ _).mp hs
  rw [← hx, word_realize hL, native, insideProduct_four_iff] at hw
  intro i
  rw [← hx, native_tile_shape]
  have hi := hw i
  by_cases h : i ∈ I
  · rw [ite_eq_left h]
    exact inside_edge_endpoints (C i) (x i)
      (by simpa only [ite_eq_left h, boxProduct, insideAxis] using hi)
  · simpa only [ite_eq_right h, boxProduct, insideAxis, insideTile] using hi

theorem inside_word_of_shapeInCell (hL : 5 ≤ L) (C : Axis → Arc L)
    (hC : ∀ i, (C i).width + 1 < L)
    (I : Finset Axis) (s : Shape (Fin L)) (hs : legal (· ∈ I) s)
    (hw : shapeInCell C s) : insideProduct (boxProduct C) (word I s) := by
  obtain ⟨x, hx, _⟩ := (legal_iff_unique_anchor hL _ _).mp hs
  rw [← hx, word_realize hL, native, insideProduct_four_iff]
  intro i
  have hi := hw i
  rw [← hx, native_tile_shape] at hi
  by_cases h : i ∈ I
  · rw [ite_eq_left h] at hi ⊢
    exact inside_edge_of_endpoints (C i) (hC i) (x i) hi
  · simpa only [ite_eq_right h, boxProduct, insideAxis, insideTile] using hi

/-- Compatibility with the endpoint-based sets used for the short slab cells. -/
theorem boxLabels_eq_cellLabels (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (hC : ∀ i, (C i).width + 1 < L) :
    boxLabels hL kind C = cellLabels hL kind C := by
  apply Finset.ext
  intro a
  let I : Finset Axis := {(labelSectorFace hL a).first, (labelSectorFace hL a).second}
  have hl : legal (· ∈ I)
      (labelSectorFace hL a).shape := by simpa [I, legalFace] using labelSectorFace_legal hL a
  constructor
  · intro ha
    obtain ⟨hk, hi⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, shapeInCell_of_inside_word hL C I _ hl hi⟩
  · intro ha
    obtain ⟨hk, hi⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, inside_word_of_shapeInCell hL C hC I _ hl hi⟩

theorem boxChecks_eq_cellChecks (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (hC : ∀ i, (C i).width + 1 < L) :
    boxChecks kind C = cellChecks kind C := by
  ext e
  simp only [boxChecks, cellChecks, Finset.mem_filter, Finset.mem_univ, true_and]
  cases e <;> apply and_congr_right' <;> apply and_congr_right <;> intro he
  all_goals
    rename_i e
    have hl : legal (· ∈ ({e.axis} : Finset Axis)) e.shape := by simpa [legalEdge] using he
    exact ⟨shapeInCell_of_inside_word hL C _ _ hl,
      inside_word_of_shapeInCell hL C hC _ _ hl⟩

def boxEdgeBond {kind : PauliKind} {C : Axis → Arc L} (e : BoxEdge kind C) : FK.Torus.Bond L :=
  ⟨Sum.elim id id e.val, by
    have h := (Finset.mem_filter.mp e.property).2
    cases he : e.val <;> rw [he] at h <;> exact h.2.1⟩

def sectorCheck (kind : PauliKind) (e : Edge (Fin L)) : Check (L := L) :=
  match kind with
  | .z => Sum.inl e
  | .x => Sum.inr e

theorem sectorCheck_boxEdge {kind : PauliKind} {C : Axis → Arc L} (e : BoxEdge kind C) :
    sectorCheck kind (boxEdgeBond e).val = e.val := by
  have h := (Finset.mem_filter.mp e.property).2
  cases he : e.val <;> rw [he] at h <;> simp [boxEdgeBond, he, sectorCheck, h.1]

theorem sectorCheck_mem_boxChecks {kind : PauliKind} {C : Axis → Arc L} {e : Edge (Fin L)}
    (he : legalEdge e) (hi : insideProduct (boxProduct C) (edgeKey e)) :
    sectorCheck kind e ∈ boxChecks kind C := by
  cases kind <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, he, hi⟩

theorem boxEdge_inside {kind : PauliKind} {C : Axis → Arc L} (e : BoxEdge kind C) :
    insideProduct (boxProduct C) (edgeKey (boxEdgeBond e).val) := by
  have h := (Finset.mem_filter.mp e.property).2
  cases he : e.val <;> rw [he] at h <;>
    simpa only [boxEdgeBond, he, Sum.elim_inl, Sum.elim_inr, id_eq] using h.2.2

theorem boxBond_shape (hL : 5 ≤ L) {kind : PauliKind} {C : Axis → Arc L}
    (e : BoxEdge kind C) : shapeInCell C (boxEdgeBond e).val.shape :=
  shapeInCell_of_inside_word hL C {(boxEdgeBond e).val.axis} (boxEdgeBond e).val.shape
    (by simpa [legalEdge] using (boxEdgeBond e).property) (boxEdge_inside e)

/-- The graph of the physical box, retaining the original check labels. -/
def boxGraph (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L) :
    Graph (BoxVertex C) (BoxEdge kind C) where
  src e := ⟨(FK.Torus.graph L).src (boxEdgeBond e), fun i => (boxBond_shape hL e i).1⟩
  dst e := ⟨(FK.Torus.graph L).dst (boxEdgeBond e), fun i => (boxBond_shape hL e i).2⟩

def edgeWord {kind : PauliKind} {C : Axis → Arc L} (e : BoxEdge kind C) : Word L 4 :=
  edgeKey (boxEdgeBond e).val

def vertexWord {C : Axis → Arc L} (v : BoxVertex C) : Word L 4 :=
  vertexKey (FK.Torus.diagonal v.val)

def edgeEncoding (kind : PauliKind) (C : Axis → Arc L) :
    Bits (BoxEdge kind C) →ₗ[Bit] Chain (Word L 4) :=
  Fintype.linearCombination _ (fun e => atom (edgeWord e))

def vertexEncoding (C : Axis → Arc L) :
    Bits (BoxVertex C) →ₗ[Bit] Chain (Word L 4) :=
  Fintype.linearCombination _ (fun v => atom (vertexWord v))

private theorem combination_read {X Y : Type*} [Fintype X] {f : X → Y}
    (hf : Function.Injective f) (s : Bits X) (x : X) :
    (Fintype.linearCombination Bit (fun a => atom (f a)) s) (f x) = s x := by
  simp [Fintype.linearCombination_apply, Finset.sum_apply', atom, Finsupp.single_apply, hf.eq_iff]

theorem edgeEncoding_read (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (s : Bits (BoxEdge kind C)) (e : BoxEdge kind C) : edgeEncoding kind C s (edgeWord e) = s e := by
  apply combination_read
  intro a b hab
  apply Subtype.ext
  rw [← sectorCheck_boxEdge a, ← sectorCheck_boxEdge b]
  exact congrArg (sectorCheck kind) (key_injective hL (boxEdgeBond a).property (boxEdgeBond b).property hab)

theorem edgeEncoding_injective (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L) :
    Function.Injective (edgeEncoding kind C) := by
  intro s t h
  funext e
  rw [← edgeEncoding_read hL kind C s e, h, edgeEncoding_read hL kind C t e]

private theorem vertexWord_eq_native (hL : 5 ≤ L) {C : Axis → Arc L} (v : BoxVertex C) :
    vertexWord v = native ∅ v.val := by
  have h : FK.Torus.diagonal v.val = cellShape (· ∈ (∅ : Finset Axis)) v.val := by
    funext i
    simp [FK.Torus.diagonal, cellShape]
  rw [vertexWord, vertexKey, h, word_realize hL]

private theorem vertexEncoding_injective (hL : 5 ≤ L) (C : Axis → Arc L) :
    Function.Injective (vertexEncoding C) := by
  have hv : Function.Injective (vertexWord (C := C)) := by
    intro a b hab
    apply Subtype.ext
    simpa only [vertexWord_eq_native hL, base_native] using congrArg baseOf hab
  intro s t h
  funext v
  rw [← combination_read hv s v]
  change vertexEncoding C s (vertexWord v) = t v
  rw [h]
  exact combination_read hv t v

theorem boundary_encoding (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (s : Bits (BoxEdge kind C)) :
    d 4 (edgeEncoding kind C s) =
      vertexEncoding C ((incident (boxGraph hL kind C)).mulVecLin s) := by
  let G := boxGraph hL kind C
  have hd (e : BoxEdge kind C) :
      d 4 (atom (edgeWord e)) = atom (vertexWord (G.src e)) + atom (vertexWord (G.dst e)) := by
    rw [edgeWord, d_edgeKey (boxEdgeBond e).property, FK.Torus.boundary_single,
      map_add, recode_atom, recode_atom]
    rfl
  simp only [edgeEncoding, Fintype.linearCombination_apply, map_sum, map_smul,
    vertexEncoding, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [hd, smul_add]
  simp [G, incident, add_mul, add_smul, ite_mul, ite_smul, Finset.sum_add_distrib]

theorem even_iff (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (s : Bits (BoxEdge kind C)) :
    FK.even (boxGraph hL kind C) s ↔ d 4 (edgeEncoding kind C s) = 0 := by
  rw [boundary_encoding, ← (vertexEncoding C).map_zero]
  exact (vertexEncoding_injective hL C).eq_iff.symm

omit [NeZero L] in
theorem atom_mem_product {P : Axis → Option (Arc L)} {q : ℕ} {w : Word L 4}
    (hP : insideProduct P w) (hq : degree w = q) : atom w ∈ productChains P q := by
  intro x hx
  exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)) ▸ ⟨hP, hq⟩

theorem product_boundary_mem (P : Axis → Option (Arc L)) {q : ℕ} {c : Chain (Word L 4)}
    (hc : c ∈ productChains P (q + 1)) : d 4 c ∈ productChains P q := by
  have h := productRetraction_mem P (d_grade (fun _ hw => (hc hw).2))
  rw [← d_productRetraction, productRetraction_eq_of_mem P hc] at h
  exact h

theorem edgeEncoding_mem (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (s : Bits (BoxEdge kind C)) : edgeEncoding kind C s ∈ productChains (boxProduct C) 1 := by
  rw [edgeEncoding, Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro e _
  apply Submodule.smul_mem
  refine atom_mem_product (boxEdge_inside e) ?_
  let a := (boxEdgeBond e).val
  have h : dirs (edgeWord e) = {a.axis} := (word_shape hL {a.axis} a.shape
    (by simpa [legalEdge] using (boxEdgeBond e).property)).1
  rw [degree_dirs, h, Finset.card_singleton]

private theorem exists_edgeWord (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    {x : Word L 4} (hx : insideProduct (boxProduct C) x) (hdeg : degree x = 1) :
    ∃ e : BoxEdge kind C, edgeWord e = x := by
  obtain ⟨b, hb, rfl⟩ := exists_legal_edgeKey hL x hdeg
  refine ⟨⟨sectorCheck kind b, sectorCheck_mem_boxChecks hb hx⟩, ?_⟩
  cases kind <;> rfl

def readEdge (kind : PauliKind) (C : Axis → Arc L) :
    Chain (Word L 4) →ₗ[Bit] Bits (BoxEdge kind C) :=
  LinearMap.pi fun e => Finsupp.lapply (edgeWord e)

theorem edgeEncoding_readEdge (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    {c : Chain (Word L 4)} (hc : c ∈ productChains (boxProduct C) 1) :
    edgeEncoding kind C (readEdge kind C c) = c := by
  ext x
  by_cases hx : ∃ e : BoxEdge kind C, edgeWord e = x
  · obtain ⟨e, rfl⟩ := hx
    exact edgeEncoding_read hL kind C (readEdge kind C c) e
  · have hz : ∀ {g : Chain (Word L 4)}, g ∈ productChains (boxProduct C) 1 → g x = 0 := by
      intro g hg
      apply Finsupp.notMem_support_iff.mp
      intro h
      exact hx (exists_edgeWord hL kind C (hg h).1 (hg h).2)
    rw [hz (edgeEncoding_mem hL kind C (readEdge kind C c)), hz hc]

/-- Every closed one-chain inside a box of lifted intervals has a filling
supported on its own two-cells. -/
theorem exists_box_filling (C : Axis → Arc L) {c : Chain (Word L 4)}
    (hc : c ∈ productChains (boxProduct C) 1) (hz : d 4 c = 0) :
    ∃ f ∈ productChains (boxProduct C) 2, d 4 f = c := by
  let s : Vertex L := fun i => -(C i).start
  let R : Map (Word L 4) (Word L 4) := recode (shiftWordEquiv s)
  have hR : Function.Injective R :=
    Finsupp.mapDomain_injective (shiftWordEquiv s).injective
  have hl : R c ∈ productChains (shiftProduct s (boxProduct C)) 1 :=
    (productChains_shift_iff s (boxProduct C) 1 c).2 hc
  have hz' : d 4 (R c) = 0 := by
    rw [← shiftWordEquiv_d s c, hz, map_zero]
  have hp : torusP 4 (R c) = 0 := by
    apply on_support (torusP 4) 0 (R c)
    intro a ha
    rw [LinearMap.zero_apply, torusP_atom_eq_representative]
    apply ite_eq_right
    intro hcl
    have hdir : (dirs a).card = 1 := (degree_dirs a).symm.trans (hl ha).2
    have hn : (dirs a).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hn
    have hactive := (Finset.mem_filter.mp hi).2
    have ht := (insideProduct_four_iff (shiftProduct s (boxProduct C)) (tiles a)).1
      (by rw [four_tiles]; exact (hl ha).1) i
    cases he : tiles a i with
    | vertex x => rw [he] at hactive; cases hactive
    | edge x =>
      have hlast := edge_closes_of_usesClosingEdges hcl he
      have hh : x.val + 1 ≤ (C i).width := by
        simpa [shiftProduct, boxProduct, shiftArc, s, insideAxis, insideTile, he] using ht
      have hw := (C i).width_lt
      omega
  have hfill : d 4 (torusH 4 (R c)) = R c := by
    simpa only [hz', hp, map_zero, add_zero] using torus_homotopy 4 (R c)
  obtain ⟨f, hf, he⟩ := exists_product_filling _ hl
    (torusH_grade (fun _ hw => (hl hw).2)) hfill
  let Rinv : Map (Word L 4) (Word L 4) := recode (shiftWordEquiv s).symm
  have hre (z : Chain (Word L 4)) : R (Rinv z) = z := by
    change (R.comp Rinv) z = (LinearMap.id : Map (Word L 4) (Word L 4)) z
    apply on_support
    intro a _
    simp only [LinearMap.comp_apply, LinearMap.id_apply, R, Rinv, recode_atom,
      Equiv.apply_symm_apply]
  refine ⟨Rinv f, (productChains_shift_iff s (boxProduct C) 2 (Rinv f)).mp ?_, ?_⟩
  · change R (Rinv f) ∈ _
    rwa [hre]
  · apply hR
    rw [shiftWordEquiv_d, show recode (shiftWordEquiv s) (Rinv f) = f from hre f, he]

end
end PaperA.ContractibleCell
-/
-- P1 END PaperA.ContractibleCellGeometry

-- P1 SOURCE PaperA.CubicalTranslation block
/-
module

public import PaperA.CubicalAxisChange
public import PaperA.PauliSlabFilling

/-! Changing the origin of the physical torus is a chain equivalence.
The proof preserves the word degrees and the exact local product support. -/

@[expose] public section
namespace PaperA.Cubical.Grid

noncomputable section
open scoped BigOperators Classical
open Tile PaperA.PauliSlabFilling

variable {L : ℕ} [NeZero L]

def shiftTile (s : Fin L) : Tile L → Tile L
  | vertex x => vertex (x + s)
  | edge x => edge (x + s)

private theorem shiftTile_cancel (s : Fin L) (a : Tile L) :
    shiftTile (-s) (shiftTile s a) = a := by
  cases a <;> simp [shiftTile, add_assoc]

/-- Shift all four coordinates by the indicated torus vertex. -/
def shiftWordEquiv (s : Vertex L) : Equiv.Perm (Word L 4) where
  toFun w := four (fun i => shiftTile (s i) (tiles w i))
  invFun w := four (fun i => shiftTile (-(s i)) (tiles w i))
  left_inv w := by simp only [tiles_four, shiftTile_cancel, four_tiles]
  right_inv w := by
    have h (i : Axis) : shiftTile (s i) (shiftTile (-(s i)) (tiles w i)) = tiles w i := by
      simpa only [neg_neg] using shiftTile_cancel (-(s i)) (tiles w i)
    simp only [tiles_four, h, four_tiles]

theorem shiftWordEquiv_tiles (s : Vertex L) (w : Word L 4) (i : Axis) :
    tiles (shiftWordEquiv s w) i = shiftTile (s i) (tiles w i) := by
  simp only [shiftWordEquiv, Equiv.coe_fn_mk, tiles_four]

theorem shiftWordEquiv_degree (s : Vertex L) (w : Word L 4) :
    degree (shiftWordEquiv s w) = degree w := by
  have h : dirs (shiftWordEquiv s w) = dirs w := by
    ext i
    simp only [dirs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [shiftWordEquiv_tiles s w i]
    cases tiles w i <;> rfl
  rw [degree_dirs, h, ← degree_dirs]

omit [NeZero L] in
private theorem update_shiftTile (s : Vertex L) (t : Axis → Tile L) (i : Axis) (a : Tile L) :
    (fun j => shiftTile (s j) (Function.update t i a j)) =
      Function.update (fun j => shiftTile (s j) (t j)) i (shiftTile (s i) a) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hj]

private theorem shiftWordEquiv_endTerms (s : Vertex L) (t : Axis → Tile L) (i : Axis) :
    recode (shiftWordEquiv s) (endTerms t i) = endTerms (fun j => shiftTile (s j) (t j)) i := by
  have hupdate (a : Tile L) :
      shiftWordEquiv s (four (Function.update t i a)) =
        four (Function.update (fun j => shiftTile (s j) (t j)) i (shiftTile (s i) a)) := by
    change four (fun j => shiftTile (s j) (tiles (four (Function.update t i a)) j)) = _
    rw [tiles_four, update_shiftTile]
  cases h : t i with
  | vertex x => simp only [endTerms, h, shiftTile, map_zero]
  | edge x =>
    simp only [endTerms, h, shiftTile, map_add, recode_atom, hupdate]
    rw [add_right_comm x 1 (s i)]

/-- Translation commutes with the physical cubical boundary. -/
theorem shiftWordEquiv_d (s : Vertex L) (c : Chain (Word L 4)) :
    recode (shiftWordEquiv s) (d 4 c) = d 4 (recode (shiftWordEquiv s) c) := by
  let R : Map (Word L 4) (Word L 4) := recode (shiftWordEquiv s)
  suffices h : R.comp (d 4) = (d 4).comp R from LinearMap.congr_fun h c
  apply Finsupp.lhom_ext
  intro w x
  have hx : Finsupp.single w x = x • atom w := by simp [atom]
  rw [hx]
  simp only [LinearMap.comp_apply, map_smul]
  apply congrArg (x • ·)
  obtain ⟨t, rfl⟩ : ∃ t, four t = w := ⟨tiles w, four_tiles w⟩
  rw [d_four, map_sum, recode_atom]
  change (∑ i, R (endTerms t i)) = d 4 (atom (four (fun j => shiftTile (s j) (tiles (four t) j))))
  rw [tiles_four, d_four]
  exact Finset.sum_congr rfl fun i _ => shiftWordEquiv_endTerms s t i

def shiftArc (s : Fin L) (A : Arc L) : Arc L :=
  ⟨A.start + s, A.width, A.width_lt⟩

def shiftProduct (s : Vertex L) (C : Axis → Option (Arc L)) : Axis → Option (Arc L) :=
  fun i => (C i).map (shiftArc (s i))

theorem insideTile_shift_iff (s : Fin L) (A : Arc L) (a : Tile L) :
    insideTile (shiftArc s A) (shiftTile s a) ↔ insideTile A a := by
  cases a with
  | vertex x =>
    change (x + s - (A.start + s)).val ≤ A.width ↔ (x - A.start).val ≤ A.width
    rw [add_sub_add_right_eq_sub]
  | edge x =>
    change (x + s - (A.start + s)).val + 1 ≤ A.width ↔ (x - A.start).val + 1 ≤ A.width
    rw [add_sub_add_right_eq_sub]

theorem insideProduct_shift_iff (s : Vertex L) (C : Axis → Option (Arc L)) (w : Word L 4) :
    insideProduct (shiftProduct s C) (shiftWordEquiv s w) ↔ insideProduct C w := by
  have hw (P : Axis → Option (Arc L)) (v : Word L 4) :
      insideProduct P v ↔ ∀ i, insideAxis (P i) (tiles v i) := by
    simpa only [four_tiles] using insideProduct_four_iff P (tiles v)
  rw [hw, hw]
  apply forall_congr'
  intro i
  rw [shiftWordEquiv_tiles]
  cases h : C i with
  | none => simp [shiftProduct, insideAxis, h]
  | some A => simpa only [shiftProduct, h, Option.map, insideAxis] using
      insideTile_shift_iff (s i) A (tiles w i)

theorem productChains_shift_iff (s : Vertex L) (C : Axis → Option (Arc L)) (q : ℕ)
    (c : Chain (Word L 4)) :
    recode (shiftWordEquiv s) c ∈ productChains (shiftProduct s C) q ↔ c ∈ productChains C q := by
  have hS : (recode (shiftWordEquiv s) c).support = c.support.image (shiftWordEquiv s) :=
    Finsupp.mapDomain_support_of_injective (shiftWordEquiv s).injective c
  constructor
  · intro hc w hw
    have hz := hc (hS.symm ▸ Finset.mem_image_of_mem (shiftWordEquiv s) hw)
    exact ⟨(insideProduct_shift_iff s C w).mp hz.1, (shiftWordEquiv_degree _ _).symm.trans hz.2⟩
  · intro hc z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hS ▸ hz)
    exact ⟨(insideProduct_shift_iff s C w).mpr (hc hw).1, (shiftWordEquiv_degree _ _).trans (hc hw).2⟩

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.CubicalTranslation

-- P1 SOURCE PaperA.FKClusterCharge block
/-
module

public import PaperA.FKAffineMarginal
public import PaperA.FKDecreasingTilt

/-! The zero-homology affine FK transfer, with admissibility expressed
as even charge in each open component, including isolated vertices. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped BigOperators Classical

variable {V E A : Type*} [Fintype V] [Fintype E]
variable [Fintype A] [AddCommGroup A] [Module Bit A]

/-- The component containing a vertex in the open-edge graph. -/
def componentOf (G : Graph V E) (ω : Finset E) (v : V) : Component G ω :=
  Quot.mk _ v

omit [Fintype V] [Fintype E] in
theorem componentOf_edge (G : Graph V E) {ω : Finset E} {e : E} (he : e ∈ ω) :
    componentOf G ω (G.src e) = componentOf G ω (G.dst e) :=
  Quot.sound ⟨e, he, rfl, rfl⟩

/-- Sum a binary vertex charge over each open component. -/
def clusterCharge (G : Graph V E) (ω : Finset E) : Bits V →ₗ[Bit] Bits (Component G ω) :=
  LinearMap.pi fun c => ∑ v ∈ Finset.univ.filter (fun v => componentOf G ω v = c),
    LinearMap.proj v

/-- Each open cluster meets the set of charged vertices in even cardinality. -/
def evenClusterCharges (G : Graph V E) (ξ : Bits V) (ω : Finset E) : Prop :=
  ∀ c : Component G ω,
    Even (Finset.univ.filter fun v => componentOf G ω v = c ∧ ξ v ≠ 0).card

omit [Fintype E] in
theorem evenClusterCharges_iff (G : Graph V E) (ξ : Bits V) (ω : Finset E) :
    evenClusterCharges G ξ ω ↔ clusterCharge G ω ξ = 0 := by
  have h (c : Component G ω) :
      clusterCharge G ω ξ c =
        ((Finset.univ.filter fun v => componentOf G ω v = c ∧ ξ v ≠ 0).card : Bit) := by
    simp only [clusterCharge, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hz : ξ v = 0
    · simp [hz]
    · have h1 : ξ v = 1 := by
        have hval := (ξ v).val_lt
        have hzval : (ξ v).val ≠ 0 := fun h => hz ((ZMod.val_eq_zero _).mp h)
        apply ZMod.val_injective 2
        rw [ZMod.val_one'']
        · omega
        · decide
      simp [h1]
  simp only [evenClusterCharges, ← ZMod.natCast_eq_zero_iff_even, ← h, funext_iff, Pi.zero_apply]

omit [Fintype E] in
theorem clusterCharge_surjective (G : Graph V E) (ω : Finset E) :
    Function.Surjective (clusterCharge G ω) := by
  intro y
  have hrep : Function.Surjective (componentOf G ω) := Quot.mk_surjective
  let rep := Function.surjInv hrep
  have hr := Function.rightInverse_surjInv hrep
  let x (v : V) : Bit := if rep (componentOf G ω v) = v then y (componentOf G ω v) else 0
  refine ⟨x, funext fun c => ?_⟩
  have hrc : componentOf G ω (rep c) = c := hr c
  simp only [clusterCharge, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single (rep c)]
  · simp [x, hrc]
  · intro v hv hne
    have hc := (Finset.mem_filter.mp hv).2
    simp [x, hc, Ne.symm hne]
  · simp [hrc]

omit [Fintype E] in
private theorem clusterCharge_column (G : Graph V E) (ω : Finset E) (e : ω) :
    clusterCharge G ω (fun v => columns G ω v e) = 0 := by
  funext c
  simp only [clusterCharge, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    columns, incident, Finset.sum_add_distrib, Pi.zero_apply]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, componentOf_edge G e.property]
  split <;> decide

omit [Fintype E] in
/-- An edge field supported on the open graph can realize exactly the
vertex charges whose sum vanishes in every open component. -/
theorem range_columns_eq_ker_clusterCharge (G : Graph V E) (ω : Finset E) :
    LinearMap.range (columns G ω).mulVecLin = LinearMap.ker (clusterCharge G ω) := by
  have hle : LinearMap.range (columns G ω).mulVecLin ≤ LinearMap.ker (clusterCharge G ω) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, show (columns G ω).mulVecLin x =
      ∑ e : ω, x e • (fun v => columns G ω v e) by
        funext v
        simp [Matrix.mulVec, dotProduct, mul_comm]]
    simp only [map_sum, map_smul, clusterCharge_column, smul_zero, Finset.sum_const_zero]
  apply Submodule.eq_of_le_of_finrank_le hle
  let := Fintype.ofFinite (Component G ω)
  have hd := (clusterCharge G ω).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (clusterCharge_surjective G ω),
    finrank_top, Module.finrank_pi, Module.finrank_pi, ← Nat.card_eq_fintype_card] at hd
  have ht := (columns G ω).transpose.mulVecLin.finrank_range_add_finrank_ker
  change (columns G ω).transpose.rank + _ = _ at ht
  rw [Matrix.rank_transpose, transpose_ker, spin_dimension, Module.finrank_pi] at ht
  change Module.finrank Bit (LinearMap.ker (clusterCharge G ω)) ≤ (columns G ω).rank
  change clusters G ω + _ = _ at hd
  omega

omit [Fintype A] in
theorem affineAdmissible_iff_evenClusterCharges (G : Graph V E)
    (D : A →ₗ[Bit] Bits E) (hD : LinearMap.range D = cycles G Finset.univ)
    (b : Bits E) (ω : Finset E) :
    affineAdmissible D b ω ↔ evenClusterCharges G ((incident G).mulVecLin b) ω := by
  let B := (incident G).mulVecLin
  have hcycle (s : Bits E) : s ∈ LinearMap.range D ↔ B s = 0 := by
    rw [hD]
    exact ⟨fun h => h.1, fun h => ⟨h, fun e he => (he (Finset.mem_univ e)).elim⟩⟩
  rw [evenClusterCharges_iff, ← LinearMap.mem_ker, ← range_columns_eq_ker_clusterCharge]
  constructor
  · rintro ⟨a, ha⟩
    have hB : B (b + D a) = B b := by
      rw [map_add, (hcycle _).1 (LinearMap.mem_range_self D a), add_zero]
    refine ⟨fun e : ω => (b + D a) e, ?_⟩
    rw [← extend_boundary]
    convert hB using 2
    funext e
    by_cases he : e ∈ ω
    · simp [extendBits, he]
    · simp [extendBits, he, ha e he]
  · rintro ⟨x, hx⟩
    have hS : B (extendBits ω x - b) = 0 := by
      rw [map_sub, extend_boundary, hx, sub_self]
    obtain ⟨a, ha⟩ := (hcycle _).2 hS
    refine ⟨a, ?_⟩
    rw [ha, add_sub_cancel]
    exact fun e he => by simp [extendBits, he]

/-- Free FK point mass after conditioning on a graph event. -/
def graphLawGiven (G : Graph V E) (p : E → ℝ) (P : Finset E → Prop) (ω : Finset E) : ℝ :=
  (if P ω then graphLaw G p ω else 0) / graphEvent G p P

theorem affineEdgeMarginal_eq_fk_given_charges (G : Graph V E)
    (D : A →ₗ[Bit] Bits E) (hD : LinearMap.range D = cycles G Finset.univ)
    (b : Bits E) (w : ℝ) (hw : 0 ≤ w) (ω : Finset E) :
    affineEdgeMarginal (Real.exp (-w)) D b ω =
      graphLawGiven G (parameter (fun _ => w))
        (evenClusterCharges G ((incident G).mulVecLin b)) ω := by
  let H : cycles G Finset.univ →ₗ[Bit] Bit := 0
  have hk (s : cycles G Finset.univ) : H s = 0 ↔ s.val ∈ LinearMap.range D := by
    simp [H, hD, s.property]
  have ht (η : Finset E) :
      graphLaw G (parameter (fun _ => w)) η * affineTilt G H D b η =
        if evenClusterCharges G ((incident G).mulVecLin b) η
        then graphLaw G (parameter (fun _ => w)) η else 0 := by
    have hr : affineWindRank G H η = 0 := by
      unfold affineWindRank H
      rw [LinearMap.zero_comp, LinearMap.range_zero, finrank_bot]
    have hAdm := affineAdmissible_iff_evenClusterCharges G D hD b η
    by_cases h : evenClusterCharges G ((incident G).mulVecLin b) η
    · rw [ite_eq_left h, affineTilt, ite_eq_left (hAdm.mpr h), hr, pow_zero, inv_one, mul_one]
    · rw [ite_eq_right h, affineTilt, ite_eq_right (fun ha => h (hAdm.mp ha)), mul_zero]
  rw [affineEdgeMarginal_eq_normalized_fk_tilt G H D hD.le hk b w hw]
  simp only [ht, graphLawGiven, graphEvent]

omit [Fintype A] in
theorem graphEvent_evenClusterCharges_pos (G : Graph V E)
    (D : A →ₗ[Bit] Bits E) (hD : LinearMap.range D = cycles G Finset.univ)
    (b : Bits E) (w : ℝ) (hw : 0 ≤ w) :
    0 < graphEvent G (parameter (fun _ => w)) (evenClusterCharges G ((incident G).mulVecLin b)) := by
  apply graphEvent_pos_of_univ G (parameter_mem (fun _ => hw))
  · intro e
    unfold parameter
    positivity
  · exact (affineAdmissible_iff_evenClusterCharges G D hD b _).mp
      ⟨0, fun e he => (he (Finset.mem_univ e)).elim⟩

theorem affineEdgeMarginal_decreasing_le (G : Graph V E)
    (D : A →ₗ[Bit] Bits E) (hD : LinearMap.range D = cycles G Finset.univ)
    (b : Bits E) (w : ℝ) (hw : 0 ≤ w) (P : Finset E → Prop)
    (hP : ∀ a c, a ⊆ c → P c → P a) :
    (∑ ω, if P ω then affineEdgeMarginal (Real.exp (-w)) D b ω else 0) ≤
      graphEvent G (parameter (fun _ => w)) P := by
  let p : E → ℝ := parameter (fun _ => w)
  let Q := evenClusterCharges G ((incident G).mulVecLin b)
  have hQ : ∀ a c, a ⊆ c → Q a → Q c := by
    intro a c h
    simp only [Q, ← affineAdmissible_iff_evenClusterCharges G D hD b]
    exact affineAdmissible_mono D b h
  have hpos : 0 < graphEvent G p Q := graphEvent_evenClusterCharges_pos G D hD b w hw
  have hmass :
      (∑ ω, if P ω then affineEdgeMarginal (Real.exp (-w)) D b ω else 0) =
        graphEvent G p (fun ω => Q ω ∧ P ω) / graphEvent G p Q := by
    rw [graphEvent, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    rw [affineEdgeMarginal_eq_fk_given_charges G D hD b w hw]
    change (if P ω then graphLawGiven G p Q ω else 0) = _
    by_cases hq : Q ω <;> by_cases hp : P ω <;> simp [graphLawGiven, hq, hp]
  rw [hmass, div_le_iff₀ hpos]
  exact graphEvent_inter_le_mul G (parameter_mem (fun _ => hw)) Q P hQ hP

end
end PaperA.FK
-/
-- P1 END PaperA.FKClusterCharge

-- P1 SOURCE PaperA.FKDecreasingTilt block
/-
module

public import PaperA.FKClusters

/-! Opposite monotonicity for ordinary FK and a bound on a decreasing
event after restricting to an increasing event and applying a bounded tilt. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped BigOperators Classical

variable {V E : Type*} [Fintype V] [Fintype E]

/-- A decreasing event and an increasing event have nonpositive
covariance under the ordinary FK law. -/
theorem graphEvent_inter_le_mul (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (A B : Finset E → Prop)
    (hA : ∀ a b, a ⊆ b → A a → A b) (hB : ∀ a b, a ⊆ b → B b → B a) :
    graphEvent G p (fun a => A a ∧ B a) ≤ graphEvent G p B * graphEvent G p A := by
  let μ := graphLaw G p
  let mass (P : Finset E → Prop) (a : Finset E) := if P a then μ a else 0
  have hμ : 0 ≤ μ := graphLaw_nonneg G hp
  have hmass (P : Finset E → Prop) : 0 ≤ mass P := by
    intro a
    unfold mass
    split
    · exact hμ a
    · exact le_rfl
  have hcross (a b : Finset E) : μ a * μ b ≤ μ (a ⊓ b) * μ (a ⊔ b) := by
    simp only [μ, graphLaw, div_mul_div_comm]
    exact div_le_div_of_nonneg_right (weight_cross G hp hp (fun _ => le_rfl) a b)
      (mul_nonneg (partition_pos G hp).le (partition_pos G hp).le)
  have h := four_functions_theorem_univ
    (mass (fun a => A a ∧ B a)) μ (mass B) (mass A)
    (hmass _) hμ (hmass B) (hmass A) (fun a b => by
      by_cases ha : A a ∧ B a
      · have hb : B (a ⊓ b) := hB _ _ inf_le_left ha.2
        have hc : A (a ⊔ b) := hA _ _ le_sup_left ha.1
        simpa only [mass, ite_eq_left ha, ite_eq_left hb, ite_eq_left hc] using hcross a b
      · simp only [mass, ite_eq_right ha, zero_mul]
        exact mul_nonneg (hmass B _) (hmass A _))
  simpa only [mass, μ, graphLaw_sum G hp, mul_one, graphEvent] using h

omit [Fintype V] in
private theorem graphEvent_bounds (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (B : Finset E → Prop) : 0 ≤ graphEvent G p B ∧ graphEvent G p B ≤ 1 := by
  unfold graphEvent
  refine ⟨Finset.sum_nonneg fun a _ => ?_, ?_⟩
  · split
    · exact graphLaw_nonneg G hp a
    · exact le_rfl
  · rw [← graphLaw_sum G hp]
    apply Finset.sum_le_sum
    intro a _
    split
    · exact le_rfl
    · exact graphLaw_nonneg G hp a

omit [Fintype V] in
/-- A strictly positive bond parameter gives positive mass to any event
containing the all-open edge configuration. -/
theorem graphEvent_pos_of_univ (G : Graph V E) {p : E → ℝ}
    (hp : admissible p) (hpos : ∀ e, 0 < p e) (A : Finset E → Prop)
    (hA : A Finset.univ) : 0 < graphEvent G p A := by
  have hΩ : 0 < graphLaw G p Finset.univ := by
    unfold graphLaw weight
    apply div_pos _ (partition_pos G hp)
    apply mul_pos (by positivity)
    exact Finset.prod_pos fun e _ => by simpa [bondFactor] using hpos e
  unfold graphEvent
  apply Finset.sum_pos'
  · intro a _
    split
    · exact graphLaw_nonneg G hp a
    · exact le_rfl
  · exact ⟨Finset.univ, Finset.mem_univ _, by simpa only [ite_eq_left hA] using hΩ⟩

/-- Restriction to an increasing event followed by a tilt in [1/4,1]
amplifies a decreasing event of FK mass δ by at most 4/(1+3δ). -/
theorem graphTilt_decreasing_le (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (A B : Finset E → Prop) (hA : ∀ a b, a ⊆ b → A a → A b)
    (hB : ∀ a b, a ⊆ b → B b → B a) (hA_pos : 0 < graphEvent G p A)
    (t : Finset E → ℝ) (ht : ∀ ω, A ω → (1 / 4 : ℝ) ≤ t ω ∧ t ω ≤ 1) :
    let δ := graphEvent G p B
    let Z := ∑ ω, if A ω then graphLaw G p ω * t ω else 0
    0 < Z ∧
      ((∑ ω, if A ω ∧ B ω then graphLaw G p ω * t ω else 0) / Z ≤ 4 * δ / (1 + 3 * δ)) ∧
      4 * δ / (1 + 3 * δ) ≤ 4 * δ := by
  let μ := graphLaw G p
  let δ := graphEvent G p B
  let a := graphEvent G p (fun ω => A ω ∧ B ω)
  let b := graphEvent G p (fun ω => A ω ∧ ¬ B ω)
  let a' := ∑ ω, if A ω ∧ B ω then μ ω * t ω else 0
  let b' := ∑ ω, if A ω ∧ ¬ B ω then μ ω * t ω else 0
  let Z := ∑ ω, if A ω then μ ω * t ω else 0
  change 0 < Z ∧ a' / Z ≤ 4 * δ / (1 + 3 * δ) ∧ 4 * δ / (1 + 3 * δ) ≤ 4 * δ
  have hδ : 0 ≤ δ ∧ δ ≤ 1 := graphEvent_bounds G hp B
  have hsplit : graphEvent G p A = a + b := by
    unfold a b graphEvent
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hA' : A ω <;> by_cases hB' : B ω <;> simp [hA', hB']
  have hZ : Z = a' + b' := by
    unfold Z a' b'
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hA' : A ω <;> by_cases hB' : B ω <;> simp [hA', hB']
  have hapos : a' ≤ a := by
    unfold a' a graphEvent
    apply Finset.sum_le_sum
    intro ω _
    by_cases h : A ω ∧ B ω
    · rw [ite_eq_left h, ite_eq_left h]
      exact mul_le_of_le_one_right (graphLaw_nonneg G hp ω) (ht ω h.1).2
    · simp [h]
  have hlower (ω : Finset E) (h : A ω) : μ ω / 4 ≤ μ ω * t ω := by
    rw [div_eq_mul_inv]
    have ht' : (4 : ℝ)⁻¹ ≤ t ω := by simpa only [one_div] using (ht ω h).1
    exact mul_le_mul_of_nonneg_left ht' (graphLaw_nonneg G hp ω)
  have hAlow : graphEvent G p A / 4 ≤ Z := by
    unfold graphEvent Z
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro ω _
    by_cases h : A ω
    · simpa only [ite_eq_left h] using hlower ω h
    · simp [h]
  have hzpos : 0 < Z := (div_pos hA_pos (by norm_num)).trans_le hAlow
  have hbpos : b / 4 ≤ b' := by
    unfold b b' graphEvent
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro ω _
    by_cases h : A ω ∧ ¬ B ω
    · simpa only [ite_eq_left h] using hlower ω h.1
    · simp [h]
  have hcov : a ≤ δ * (a + b) := (graphEvent_inter_le_mul G hp A B hA hB).trans_eq (congrArg (δ * ·) hsplit)
  have hh : a' * (1 - δ) ≤ 4 * δ * b' := by
    calc
      _ ≤ a * (1 - δ) := mul_le_mul_of_nonneg_right hapos (sub_nonneg.mpr hδ.2)
      _ ≤ δ * b := by linarith only [hcov]
      _ ≤ δ * (4 * b') := mul_le_mul_of_nonneg_left (by linarith only [hbpos]) hδ.1
      _ = _ := by ring
  have hden : 0 < 1 + 3 * δ := by linarith [hδ.1]
  refine ⟨hzpos, (div_le_div_iff₀ hzpos hden).2 ?_, ?_⟩
  · rw [hZ]
    linarith only [hh]
  · exact div_le_self (mul_nonneg (by norm_num) hδ.1) (by linarith [hδ.1])

end
end PaperA.FK
-/
-- P1 END PaperA.FKDecreasingTilt

-- P1 SOURCE PaperA.NativeCellFKTransfer block
/-
module

public import PaperA.ContractibleCellGeometry
public import PaperA.FKClusterCharge

/-! Appendix U, Contractible-cell transfer (`ae:lem:cell`). The joint
syndrome is sampled from its conditional Gibbs law on the actual orbit. -/

@[expose] public section
namespace PaperA.ContractibleCell
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LocalAgreement PaperA.NativeCellGap
open PaperA.NativeCheckAlgebra PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.FiniteCayleyGap

variable {L : ℕ} [NeZero L]

private theorem recode_boundaryFace_coeff (hL : 5 ≤ L) {p : Face (Fin L)} (hp : legalFace p)
    {e : Edge (Fin L)} (he : legalEdge e) :
    d 4 (atom (faceKey p)) (edgeKey e) = boundaryFace p e := by
  rw [d_faceKey hp]
  exact Finsupp.mapDomain_apply' {x | legalEdge x} _
    (fun _ hx => boundary_legal hp _ hx)
    (fun _ h₁ _ h₂ hw => key_injective hL h₁ h₂ hw) he

private theorem faceBoundary_mem (hL : 5 ≤ L) {C : Axis → Arc L} {p : Face (Fin L)}
    (hp : legalFace p) (hC : insideProduct (boxProduct C) (faceKey p)) :
    d 4 (atom (faceKey p)) ∈ productChains (boxProduct C) 1 := by
  apply product_boundary_mem (q := 1)
  apply atom_mem_product hC
  have hd := (word_shape hL {p.first, p.second} p.shape (by simpa [legalFace] using hp)).1
  rw [degree_dirs, faceKey, hd]
  simp [p.ordered.ne]

private theorem boundaryFace_inside (hL : 5 ≤ L) {C : Axis → Arc L} {p : Face (Fin L)}
    (hp : legalFace p) (hC : insideProduct (boxProduct C) (faceKey p))
    {e : Edge (Fin L)} (he : e ∈ (boundaryFace p).support) :
    insideProduct (boxProduct C) (edgeKey e) := by
  apply (faceBoundary_mem hL hp hC _).1
  change edgeKey e ∈ (d 4 (atom (faceKey p))).support
  rw [Finsupp.mem_support_iff, recode_boundaryFace_coeff hL hp (boundary_legal hp _ he)]
  exact Finsupp.mem_support_iff.mp he

theorem couplingChecks_subset_boxChecks (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    {a : SingleFaceLabel L} (ha : a ∈ boxLabels hL kind C) :
    couplingChecks hL a ⊆ boxChecks kind C := by
  obtain ⟨hk, hC⟩ := (Finset.mem_filter.mp ha).2
  have hl := labelSectorFace_legal hL a
  intro χ hχ
  have hh := (Finset.mem_filter.mp hχ).2
  rw [nativeCheckCouplingFlip_eq_singleFaceDeltaBit] at hh
  cases hj : a.kind <;> cases χ <;>
    simp [singleFaceDeltaBit, singleFaceSyndromeDelta, hj, decide_coeff_one_iff_mem_support] at hh
  all_goals
    rename_i e
    have he : e ∈ (boundaryFace (labelSectorFace hL a)).support := by
      simpa [labelSectorFace, hj] using hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm.trans hj, boundary_legal hl _ he,
      boundaryFace_inside hL hl hC he⟩

/-- Read the actual check coefficients on the physical edges of the box. -/
def boxCoefficients (kind : PauliKind) (C : Axis → Arc L) :
    (EC L × EC L) →ₗ[Bit] Bits (BoxEdge kind C) :=
  LinearMap.pi fun e => checkCoefficient e.val

instance boxShiftAddCommGroup (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L) :
    AddCommGroup (cellShiftSpace hL (boxLabels hL kind C)) :=
  (cellShiftSpace hL (boxLabels hL kind C)).addCommGroup

def boxBoundary (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L) :
    cellShiftSpace hL (boxLabels hL kind C) →ₗ[Bit] Bits (BoxEdge kind C) :=
  (boxCoefficients kind C).comp (cellShiftSpace hL (boxLabels hL kind C)).subtype

private theorem boxBoundary_move (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (a : ↥(boxLabels hL kind C)) :
    edgeEncoding kind C (boxBoundary hL kind C (cellMove hL _ a)) =
      d 4 (atom (faceKey (labelSectorFace hL a.val))) := by
  have ha := (Finset.mem_filter.mp a.property).2
  have hC := faceBoundary_mem hL (labelSectorFace_legal hL a.val) ha.2
  rw [← edgeEncoding_readEdge hL kind C hC]
  apply congrArg (edgeEncoding kind C)
  funext e
  change checkCoefficient e.val (singleFaceSyndromeDelta hL a.val) =
    d 4 (atom (faceKey (labelSectorFace hL a.val))) (edgeKey (boxEdgeBond e).val)
  rw [recode_boundaryFace_coeff hL (labelSectorFace_legal hL a.val) (boxEdgeBond e).property]
  rw [← sectorCheck_boxEdge e]
  have aux (b : SingleFaceLabel L) (k : PauliKind) (aEdge : Edge (Fin L)) (hb : b.kind = k) :
      checkCoefficient (sectorCheck k aEdge) (singleFaceSyndromeDelta hL b) =
        boundaryFace (labelSectorFace hL b) aEdge := by
    cases k <;> simp [hb, sectorCheck, checkCoefficient, singleFaceSyndromeDelta, labelSectorFace]
  exact aux a.val kind (boxEdgeBond e).val ha.1

private theorem exists_boxLabel (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    {w : Word L 4} (hi : insideProduct (boxProduct C) w) (hd : degree w = 2) :
    ∃ a : ↥(boxLabels hL kind C), faceKey (labelSectorFace hL a.val) = w := by
  obtain ⟨p, hp, rfl⟩ := every_face hL w hd
  cases kind with
  | z =>
    let a : SingleFaceLabel L := ⟨.z, p, hp⟩
    exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hi⟩⟩, rfl⟩
  | x =>
    let f := dualToPhysicalFace hL ⟨p, hp⟩
    let a : SingleFaceLabel L := ⟨.x, f.val, f.property⟩
    have he : faceKey (labelSectorFace hL a) = faceKey p := by
      change faceKey ((dualToPhysicalFace hL).symm f).val = _
      rw [(dualToPhysicalFace hL).symm_apply_apply]
    exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, he.symm ▸ hi⟩⟩, he⟩

/-- The native syndrome increments in a box are exactly all its binary cycles. -/
theorem boxBoundary_range_eq_cycles (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L) :
    LinearMap.range (boxBoundary hL kind C) = cycles (boxGraph hL kind C) Finset.univ := by
  let R := boxLabels hL kind C
  let D := boxBoundary hL kind C
  let G := boxGraph hL kind C
  apply le_antisymm
  · apply LinearMap.range_le_iff_comap.mpr
    apply top_le_iff.mp
    rw [← cellMove_spans hL R]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change D (cellMove hL R a) ∈ cycles G Finset.univ
    refine ⟨(even_iff hL kind C _).mpr ?_, fun e he => (he (Finset.mem_univ e)).elim⟩
    rw [boxBoundary_move]
    exact LinearMap.congr_fun (d_squared 4) _
  · intro x hx
    have hz : d 4 (edgeEncoding kind C x) = 0 := (even_iff hL kind C x).mp hx.1
    obtain ⟨f, hf, he⟩ := exists_box_filling C (edgeEncoding_mem hL kind C x) hz
    let M := (edgeEncoding kind C).comp D
    have hdf : d 4 f ∈ LinearMap.range M := by
      rw [← expand_atoms f, map_sum]
      apply Submodule.sum_mem
      intro a ha
      obtain ⟨j, hj⟩ := exists_boxLabel hL kind C (hf ha).1 (hf ha).2
      rw [map_smul]
      apply Submodule.smul_mem
      exact ⟨cellMove hL R j, (boxBoundary_move hL kind C j).trans (congrArg (d 4 ∘ atom) hj)⟩
    obtain ⟨g, hg⟩ := hdf
    exact ⟨g, edgeEncoding_injective hL kind C (hg.trans he)⟩

theorem boxBoundary_injective (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L) :
    Function.Injective (boxBoundary hL kind C) := by
  intro g h hgh
  have eqCheck (χ : Check (L := L)) : checkCoefficient χ g.val = checkCoefficient χ h.val := by
    by_cases hχ : χ ∈ boxChecks kind C
    · exact congrFun hgh ⟨χ, hχ⟩
    · rw [cellShift_checkCoefficient_zero hL _ _ (fun _ ha => couplingChecks_subset_boxChecks hL kind C ha) g χ hχ,
        cellShift_checkCoefficient_zero hL _ _ (fun _ ha => couplingChecks_subset_boxChecks hL kind C ha) h χ hχ]
  apply Subtype.ext
  exact Prod.ext (Finsupp.ext fun e => eqCheck (Sum.inl e)) (Finsupp.ext fun e => eqCheck (Sum.inr e))

def boxBits (kind : PauliKind) (C : Axis → Arc L) (s : Syndrome (L := L)) :
    Bits (BoxEdge kind C) := boxCoefficients kind C s.val

def boxDefects (kind : PauliKind) (C : Axis → Arc L) (s : Syndrome (L := L)) :
    Finset (BoxEdge kind C) := affineSyndromeSupport (boxBits kind C s)

theorem boxBits_cellSyndrome (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (base : Syndrome (L := L)) (g : cellShiftSpace hL (boxLabels hL kind C)) :
    boxBits kind C (cellSyndrome hL _ base g) = boxBits kind C base + boxBoundary hL kind C g :=
  (boxCoefficients kind C).map_add _ _

theorem boxDefects_map (kind : PauliKind) (C : Axis → Arc L) (s : Syndrome (L := L)) :
    (boxDefects kind C s).map (Function.Embedding.subtype (· ∈ boxChecks kind C)) =
      syndromeChecks s ∩ boxChecks kind C := by
  have hcoe (x : BoxEdge kind C) : x ∈ boxDefects kind C s ↔ checkCoefficient x.val s.val ≠ 0 := by
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  apply Finset.ext
  intro e
  simp only [Finset.mem_map, Finset.mem_inter, hcoe, Function.Embedding.subtype_apply,
    mem_syndromeChecks_iff_coefficient]
  exact ⟨fun ⟨x, hx, he⟩ => ⟨he ▸ hx, he ▸ x.property⟩,
    fun ⟨hs, he⟩ => ⟨⟨e, he⟩, hs, rfl⟩⟩

theorem boxDefects_card (kind : PauliKind) (C : Axis → Arc L) (s : Syndrome (L := L)) :
    (boxDefects kind C s).card = (syndromeChecks s ∩ boxChecks kind C).card := by
  rw [← boxDefects_map, Finset.card_map]

/-- The charge is the odd-degree indicator of the restriction of the base
syndrome. It is constant across the whole physical orbit. -/
def boxCharge (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L) (base : Syndrome (L := L)) :
    Bits (BoxVertex C) := (incident (boxGraph hL kind C)).mulVecLin (boxBits kind C base)

theorem boxCharge_cellSyndrome (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (base : Syndrome (L := L)) (g : cellShiftSpace hL (boxLabels hL kind C)) :
    boxCharge hL kind C (cellSyndrome hL _ base g) = boxCharge hL kind C base := by
  have h := LinearMap.mem_range_self (boxBoundary hL kind C) g
  rw [boxBoundary_range_eq_cycles] at h
  have hz : (incident (boxGraph hL kind C)).mulVecLin (boxBoundary hL kind C g) = 0 := h.1
  simp only [boxCharge, boxBits_cellSyndrome, map_add, hz, add_zero]

/-- Every binary edge field with the base charge is the restriction of
exactly one legal syndrome on the given physical orbit. -/
theorem boxBits_cellSyndrome_existsUnique_iff (hL : 5 ≤ L) (kind : PauliKind)
    (C : Axis → Arc L) (base : Syndrome (L := L)) (x : Bits (BoxEdge kind C)) :
    (∃! g : cellShiftSpace hL (boxLabels hL kind C),
      boxBits kind C (cellSyndrome hL _ base g) = x) ↔
      (incident (boxGraph hL kind C)).mulVecLin x = boxCharge hL kind C base := by
  constructor
  · rintro ⟨g, hg, _⟩
    rw [← hg]
    exact boxCharge_cellSyndrome hL kind C base g
  · intro hx
    let b := boxBits kind C base
    have hc : x - b ∈ cycles (boxGraph hL kind C) Finset.univ := by
      refine ⟨?_, fun e he => (he (Finset.mem_univ e)).elim⟩
      change (incident (boxGraph hL kind C)).mulVecLin (x - b) = 0
      rw [map_sub, hx]
      exact sub_self _
    rw [← boxBoundary_range_eq_cycles] at hc
    obtain ⟨g, hg⟩ := hc
    refine ⟨g, ?_, ?_⟩
    · change boxBits kind C (cellSyndrome hL _ base g) = x
      rw [boxBits_cellSyndrome, hg, add_sub_cancel]
    · intro z hz
      change boxBits kind C (cellSyndrome hL _ base z) = x at hz
      rw [boxBits_cellSyndrome] at hz
      apply boxBoundary_injective hL kind C
      rw [hg, ← hz]
      abel

theorem nativeCellGibbs_eq_affineGibbs (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (base : Syndrome (L := L)) (w : ℝ) (g : cellShiftSpace hL (boxLabels hL kind C)) :
    nativeCellGibbs hL (boxLabels hL kind C) base w g =
      affineGibbs (Real.exp (-w)) (fun z =>
        affineSyndromeSupport (boxBits kind C base + boxBoundary hL kind C z)) g := by
  rw [nativeCellGibbs_eq_boltzmann hL _ _
    (fun _ h => couplingChecks_subset_boxChecks hL kind C h) base w]
  have h (z : cellShiftSpace hL (boxLabels hL kind C)) :
      (syndromeChecks (cellSyndrome hL _ base z) ∩ boxChecks kind C).card =
        (affineSyndromeSupport (boxBits kind C base + boxBoundary hL kind C z)).card := by
    rw [← boxBits_cellSyndrome]
    exact (boxDefects_card kind C (cellSyndrome hL _ base z)).symm
  have hex (n : ℕ) : Real.exp (-(w * (n : ℝ))) = Real.exp (-w) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [cellGibbs, cellPartition, affineGibbs, affinePartition, h, hex]

/-- The actual orbit edge marginal after independently adding Bernoulli
edges with parameter `exp (-w)`. -/
def boxAuxiliaryEdgeMarginal (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (w : ℝ) (base : Syndrome (L := L)) (ω : Finset (BoxEdge kind C)) : ℝ :=
  ∑ g : cellShiftSpace hL (boxLabels hL kind C),
    nativeCellGibbs hL (boxLabels hL kind C) base w g *
      bernoulliUnionMass (Real.exp (-w)) (boxDefects kind C (cellSyndrome hL _ base g)) ω

theorem boxAuxiliaryEdgeMarginal_eq_affine (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (w : ℝ) (base : Syndrome (L := L)) (ω : Finset (BoxEdge kind C)) :
    boxAuxiliaryEdgeMarginal hL kind C w base ω =
      affineEdgeMarginal (Real.exp (-w)) (boxBoundary hL kind C) (boxBits kind C base) ω := by
  simp only [boxAuxiliaryEdgeMarginal, affineEdgeMarginal, affineJoint_eq_gibbs_mul_unionMass,
    nativeCellGibbs_eq_affineGibbs, boxDefects, boxBits_cellSyndrome]

/-- The first conclusion of `ae:lem:cell`, as equality of every point mass. -/
theorem boxAuxiliaryEdgeMarginal_eq_fk_given_charges (hL : 5 ≤ L) (kind : PauliKind)
    (C : Axis → Arc L) (w : ℝ) (hw : 0 < w)
    (base : Syndrome (L := L)) (ω : Finset (BoxEdge kind C)) :
    boxAuxiliaryEdgeMarginal hL kind C w base ω =
      graphLawGiven (boxGraph hL kind C) (parameter (fun _ => w))
        (evenClusterCharges (boxGraph hL kind C) (boxCharge hL kind C base)) ω := by
  rw [boxAuxiliaryEdgeMarginal_eq_affine]
  exact affineEdgeMarginal_eq_fk_given_charges _ _ (boxBoundary_range_eq_cycles hL kind C)
    (boxBits kind C base) w hw.le ω

theorem boxAdmissible_pos (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (w : ℝ) (hw : 0 < w) (base : Syndrome (L := L)) :
    0 < graphEvent (boxGraph hL kind C) (parameter (fun _ => w))
      (evenClusterCharges (boxGraph hL kind C) (boxCharge hL kind C base)) :=
  graphEvent_evenClusterCharges_pos _ _ (boxBoundary_range_eq_cycles hL kind C)
    (boxBits kind C base) w hw.le

theorem boxAdmissible_mono (hL : 5 ≤ L) (kind : PauliKind) (C : Axis → Arc L)
    (base : Syndrome (L := L)) {ω η : Finset (BoxEdge kind C)} (h : ω ⊆ η) :
    evenClusterCharges (boxGraph hL kind C) (boxCharge hL kind C base) ω →
      evenClusterCharges (boxGraph hL kind C) (boxCharge hL kind C base) η := by
  simp only [boxCharge, ← affineAdmissible_iff_evenClusterCharges
    (boxGraph hL kind C) (boxBoundary hL kind C) (boxBoundary_range_eq_cycles hL kind C)]
  exact affineAdmissible_mono _ _ h

/-- The decreasing-event bound of `ae:lem:cell` has constant one. -/
theorem boxAuxiliaryGraphEvent_decreasing_le (hL : 5 ≤ L) (kind : PauliKind)
    (C : Axis → Arc L) (w : ℝ) (hw : 0 < w) (base : Syndrome (L := L))
    (P : Finset (BoxEdge kind C) → Prop) (hP : ∀ a b, a ⊆ b → P b → P a) :
    (∑ ω, if P ω then boxAuxiliaryEdgeMarginal hL kind C w base ω else 0) ≤
      graphEvent (boxGraph hL kind C) (parameter (fun _ => w)) P := by
  simp only [boxAuxiliaryEdgeMarginal_eq_affine]
  exact affineEdgeMarginal_decreasing_le _ _ (boxBoundary_range_eq_cycles hL kind C)
    (boxBits kind C base) w hw.le P hP

end
end PaperA.ContractibleCell
-/
-- P1 END PaperA.NativeCellFKTransfer

-- P1 SOURCE PaperA.PauliSlabFilling block
/-
module

public import PaperA.PauliSlabOrbit
public import PaperA.ProductChainRetraction

/-! The kernel of the physical slab quotient consists of cube boundaries
already fillable inside the same slab. -/

@[expose] public section
namespace PaperA.PauliSlabFilling
noncomputable section

open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile
open PaperA.ThermalDynamics PaperA.NativePauli PaperA.PauliQuotient
open PaperA.PauliSlabPotential PaperA.PauliSlabGibbs PaperA.PauliSlabOrbit

variable {L k : ℕ} [NeZero L]

omit [NeZero L] in
private theorem block_end_le (b : Fin (L / k)) : (b.val + 1) * k ≤ L :=
  (Nat.mul_le_mul_right k (Nat.succ_le_of_lt b.isLt)).trans (Nat.div_mul_le_self L k)

/-- The arc of k consecutive vertices used by one transverse block. -/
def blockArc (b : Fin (L / k)) (hk : 0 < k) (hsize : k < L) : Arc L :=
  ⟨⟨b.val * k, by have h := block_end_le b; rw [Nat.add_mul, one_mul] at h; omega⟩,
    k - 1, by omega⟩

private theorem blockArc_contains_iff (b : Fin (L / k)) (hk : 0 < k) (hsize : k < L)
    (x : Fin L) : (blockArc b hk hsize).contains x ↔ inBlock k b x := by
  let o := (blockArc b hk hsize).start
  let m := (x - o).val
  have ho : o.val = b.val * k := rfl
  have hbound : o.val + k ≤ L := by
    have h := block_end_le b
    rw [Nat.add_mul, one_mul] at h
    simpa only [ho] using h
  have hend : (b.val + 1) * k = o.val + k := by rw [Nat.add_mul, one_mul, ho]
  change m ≤ k - 1 ↔ b.val * k ≤ x.val ∧ x.val < (b.val + 1) * k
  rw [← ho, hend]
  constructor
  · intro hm
    have hml : m < L := by omega
    have hmval : ((m : ℕ) : Fin L).val = m := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hml]
    have he : o + (m : Fin L) = x := by simp [m]
    have hval : x.val = o.val + m := by
      rw [← he, Fin.val_add_eq_of_add_lt (by rw [hmval]; omega), hmval]
    omega
  · intro hx
    have hsum : (L - o.val) + x.val = L + (x.val - o.val) := by omega
    change (x - o).val ≤ k - 1
    rw [Fin.val_sub, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : x.val - o.val < L)]
    omega

private theorem transverseAxis_injective (I : MembraneDirection) :
    Function.Injective (transverseAxis I) := by
  intro i l h
  unfold transverseAxis at h
  exact ((I.valᶜ : Finset Axis).orderIsoOfFin (by
    rw [Finset.card_compl, I.property]
    decide)).injective (Subtype.ext h)

/-- The same slab in the word chain model. Only its transverse axes are restricted. -/
def slabProduct (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    Axis → Option (Arc L) := fun i =>
  if h : ∃ t, transverseAxis (tangentDirection j) t = i then
    some (blockArc (B (Classical.choose h)) hk hsize)
  else none

omit [NeZero L] in
/-- Product membership can be checked on the four individual tiles. -/
theorem insideProduct_four_iff (C : Axis → Option (Arc L)) (t : Axis → Tile L) :
    insideProduct C (four t) ↔ ∀ i, insideAxis (C i) (t i) := by
  constructor
  · rintro ⟨h0, h1, h2, h3, _⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, trivial⟩

private theorem insideTile_edge_iff (A : Arc L) (hproper : A.width + 1 < L) (x : Fin L) :
    insideTile A (edge x) ↔ A.contains x ∧ A.contains (x + 1) := by
  have hn (hx : (x - A.start).val ≤ A.width) :
      (x + 1 - A.start).val = (x - A.start).val + 1 := by
    have hb : (x - A.start).val + 1 < L := by omega
    rw [show x + 1 - A.start = (x - A.start) + 1 by abel]
    exact Fin.val_add_one_of_lt' hb
  change (x - A.start).val + 1 ≤ A.width ↔
    (x - A.start).val ≤ A.width ∧ (x + 1 - A.start).val ≤ A.width
  constructor
  · intro h
    have hx : (x - A.start).val ≤ A.width := by omega
    exact ⟨hx, (hn hx).symm ▸ h⟩
  · rintro ⟨hx, hy⟩
    rwa [hn hx] at hy

private theorem insideTile_cellShape (A : Arc L) (hproper : A.width + 1 < L)
    (I : Finset Axis) (x : Vertex L) (i : Axis) :
    insideTile A (if i ∈ I then edge (x i) else vertex (x i)) ↔
      A.contains (cellShape (· ∈ I) x i).1 ∧ A.contains (cellShape (· ∈ I) x i).2 := by
  by_cases hi : i ∈ I
  · rcases le_total (x i) (x i + 1) with h | h
    · simp [cellShape, hi, insideTile_edge_iff A hproper, min_eq_left h, max_eq_right h]
    · simp [cellShape, hi, insideTile_edge_iff A hproper, min_eq_right h, max_eq_left h, and_comm]
  · simp [cellShape, hi, insideTile]

/-- Legal physical cells satisfy the endpoint condition exactly when their
cubical word is in the corresponding product slab. -/
theorem insideProduct_word_iff (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (I : Finset Axis) (s : Shape (Fin L)) (hs : legal (· ∈ I) s) :
    insideProduct (slabProduct j B hk hsize) (word I s) ↔ shapeInSlab k j B s := by
  obtain ⟨x, hx, _⟩ := (legal_iff_unique_anchor hL _ _).mp hs
  have ha (t : Fin 2) : (blockArc (B t) hk hsize).width + 1 < L := by
    change k - 1 + 1 < L
    omega
  rw [← hx, word_realize hL, native, insideProduct_four_iff]
  constructor
  · intro h t
    let i := transverseAxis (tangentDirection j) t
    have hi : ∃ q, transverseAxis (tangentDirection j) q = i := ⟨t, rfl⟩
    have ht : Classical.choose hi = t :=
      transverseAxis_injective (tangentDirection j) (Classical.choose_spec hi)
    specialize h i
    rw [slabProduct, dite_eq_left hi, ht] at h
    have hh := (insideTile_cellShape _ (ha t) I x i).1 h
    exact ⟨(blockArc_contains_iff (B t) hk hsize _).1 hh.1,
      (blockArc_contains_iff (B t) hk hsize _).1 hh.2⟩
  · intro h i
    by_cases hi : ∃ t, transverseAxis (tangentDirection j) t = i
    · rw [slabProduct, dite_eq_left hi]
      have hs := h (Classical.choose hi)
      simp only [Classical.choose_spec hi] at hs
      simpa only [insideAxis, insideTile_cellShape _ (ha _), blockArc_contains_iff] using hs
    · simp [slabProduct, hi, insideAxis]

theorem insideProduct_faceKey_iff (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) {p : Face (Fin L)}
    (hp : legalFace p) :
    insideProduct (slabProduct j B hk hsize) (faceKey p) ↔ shapeInSlab k j B p.shape :=
  insideProduct_word_iff hL j B hk hsize {p.first, p.second} p.shape (by simpa [legalFace] using hp)

theorem insideProduct_edgeKey_iff (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) {e : Edge (Fin L)}
    (he : legalEdge e) :
    insideProduct (slabProduct j B hk hsize) (edgeKey e) ↔ shapeInSlab k j B e.shape :=
  insideProduct_word_iff hL j B hk hsize {e.axis} e.shape (by simpa [legalEdge] using he)

private theorem slabFaceChainSpace_local (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (c : slabFaceChainSpace hL k j B) :
    c.val.1.val ∈ productChains (slabProduct j B hk hsize) 2 ∧
      c.val.2.val ∈ productChains (slabProduct j B hk hsize) 2 := by
  let S := (productChains (slabProduct j B hk hsize) 2).comap
    (grade (L := L) (n := 4) 2).subtype
  change c.val ∈ S.prod S
  have hsub : slabFaceChainSpace hL k j B ≤ S.prod S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    have hf : shapeInSlab k j B (labelSectorFace hL a).shape := (Finset.mem_filter.mp ha).2.2
    have hmem (p : PhysicalFace (L := L)) (hp : shapeInSlab k j B p.val.shape) :
        faceChain hL p ∈ S := by
      change (faceChain hL p).val ∈ productChains (slabProduct j B hk hsize) 2
      intro w hw
      refine ⟨?_, (faceChain hL p).property hw⟩
      change w ∈ (atom (faceKey p.val)).support at hw
      have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
      simpa only [he] using (insideProduct_faceKey_iff hL j B hk hsize p.property).2 hp
    cases hkind : a.kind with
    | z =>
      have hz := hmem ⟨a.face, a.legal⟩ (by simpa [labelSectorFace, hkind] using hf)
      simpa [labelChain, hkind] using hz
    | x =>
      let p := (dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩
      have hx := hmem p (by simpa [labelSectorFace, hkind, p] using hf)
      simpa [labelChain, hkind, p] using hx
  exact hsub c.property

/-- Every ambient cube filling of a slab face chain can be replaced by a
filling with cubes of that very slab. This identifies the physical kernel. -/
theorem mem_slabChainQuotientMap_ker_iff_local_filling (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (c : slabFaceChainSpace hL k j B) :
    c ∈ LinearMap.ker (slabChainQuotientMap hL k j B) ↔
      ∃ g₁ ∈ productChains (slabProduct j B hk hsize) 3,
      ∃ g₂ ∈ productChains (slabProduct j B hk hsize) 3,
        d 4 g₁ = c.val.1.val ∧ d 4 g₂ = c.val.2.val := by
  rw [mem_slabChainQuotientMap_ker]
  constructor
  · rintro ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩
    obtain ⟨hc₁, hc₂⟩ := slabFaceChainSpace_local hL j B hk hsize c
    obtain ⟨f₁, hf₁, he₁⟩ := exists_product_filling _ hc₁ g₁.property h₁
    obtain ⟨f₂, hf₂, he₂⟩ := exists_product_filling _ hc₂ g₂.property h₂
    exact ⟨f₁, hf₁, f₂, hf₂, he₁, he₂⟩
  · rintro ⟨g₁, hg₁, g₂, hg₂, h₁, h₂⟩
    exact ⟨⟨⟨g₁, fun _ hw => (hg₁ hw).2⟩, h₁⟩, ⟨⟨g₂, fun _ hw => (hg₂ hw).2⟩, h₂⟩⟩

end
end PaperA.PauliSlabFilling
-/
-- P1 END PaperA.PauliSlabFilling

-- P1 SOURCE PaperA.ProductChainRetraction block
/-
module

public import PaperA.TorusHomotopy

/-! Retract cubical chains onto a product of arcs and unrestricted
periodic axes, preserving the boundary and the cell degree. -/

@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section

open scoped BigOperators Classical Fin.NatCast
open Tile

variable {L : ℕ} [NeZero L]

def insideAxis (A : Option (Arc L)) (a : Tile L) : Prop :=
  match A with
  | none => True
  | some A => insideTile A a

def insideProduct : {n : ℕ} → (Fin n → Option (Arc L)) → Word L n → Prop
  | 0, _, _ => True
  | _ + 1, B, (a, w) => insideAxis (B 0) a ∧ insideProduct (Fin.tail B) w

/-- Chains in a fixed degree supported inside the product. -/
def productChains {n : ℕ} (B : Fin n → Option (Arc L)) (q : ℕ) :
    Submodule (ZMod 2) (Chain (Word L n)) :=
  Finsupp.supported _ _ {w | insideProduct B w ∧ degree w = q}

/-- Retain an internal vertex, and send any other vertex to the arc start. -/
def arcVertex (A : Arc L) (x : Fin L) : Fin L :=
  if A.contains x then x else A.start

private theorem arcVertex_mem (A : Arc L) (x : Fin L) : A.contains (arcVertex A x) := by
  unfold arcVertex
  split
  · assumption
  · simp [Arc.contains]

/-- On a restricted axis, replace an edge by the sum of the two paths from
the arc start to its projected endpoints. -/
def axisRetraction {n : ℕ} (A : Option (Arc L)) (a : Tile L) :
    Map (Word L n) (Word L (n + 1)) :=
  match A, a with
  | none, a => cons a
  | some A, vertex x => cons (vertex (arcVertex A x))
  | some A, edge x =>
    sweep A.start (arcVertex A x - A.start).val +
      sweep A.start (arcVertex A (x + 1) - A.start).val

private theorem d_axisRetraction_vertex {n : ℕ} (A : Option (Arc L))
    (x : Fin L) (c : Chain (Word L n)) :
    d (n + 1) (axisRetraction A (vertex x) c) = axisRetraction A (vertex x) (d n c) := by
  cases A with
  | none => exact d_vertex (n := n) x c
  | some A => exact d_vertex (n := n) (arcVertex A x) c

private theorem d_axisRetraction_edge {n : ℕ} (A : Option (Arc L))
    (x : Fin L) (c : Chain (Word L n)) :
    d (n + 1) (axisRetraction A (edge x) c) =
      axisRetraction A (edge x) (d n c) +
        axisRetraction A (vertex x) c + axisRetraction A (vertex (x + 1)) c := by
  cases A with
  | none => exact d_edge _ _
  | some A =>
    simp only [axisRetraction, LinearMap.add_apply, map_add]
    rw [d_sweep (n := n), d_sweep (n := n)]
    simp only [Fin.cast_val_eq_self, add_sub_cancel]
    let a := sweep A.start (arcVertex A x - A.start).val (d n c)
    let b := sweep A.start (arcVertex A (x + 1) - A.start).val (d n c)
    let u := cons (vertex (arcVertex A x)) c
    let v := cons (vertex (arcVertex A (x + 1))) c
    let r := cons (vertex A.start) c
    change (a + r + u) + (b + r + v) = a + b + u + v
    calc
      _ = (a + b + u + v) + (r + r) := by ac_rfl
      _ = _ := by rw [ZModModule.add_self, add_zero]

private theorem axisRetraction_eq_cons_of_inside {n : ℕ} (A : Option (Arc L))
    (a : Tile L) (ha : insideAxis A a) (c : Chain (Word L n)) :
    axisRetraction A a c = cons a c := by
  cases A with
  | none => rfl
  | some A =>
    cases a with
    | vertex x =>
      change A.contains x at ha
      simp [axisRetraction, arcVertex, ha]
    | edge x =>
      change (x - A.start).val + 1 ≤ A.width at ha
      have hnext : (x + 1 - A.start).val = (x - A.start).val + 1 := by
        have hshort := A.width_lt
        rw [show x + 1 - A.start = (x - A.start) + 1 by abel]
        exact Fin.val_add_one_of_lt' (by omega)
      have hx : A.contains x := by unfold Arc.contains; omega
      have hy : A.contains (x + 1) := by unfold Arc.contains; omega
      simp only [axisRetraction, LinearMap.add_apply, arcVertex, ite_eq_left hx, ite_eq_left hy]
      rw [hnext, sweep_succ, Fin.cast_val_eq_self, add_sub_cancel, ← add_assoc,
        ZModModule.add_self, zero_add]

/-- Tensor the one-axis chain maps, keeping unrestricted axes periodic. -/
def productRetraction : {n : ℕ} → (Fin n → Option (Arc L)) → Map (Word L n) (Word L n)
  | 0, _ => LinearMap.id
  | _ + 1, B => extend fun a => (axisRetraction (B 0) a).comp (productRetraction (Fin.tail B))

theorem productRetraction_cons {n : ℕ} (B : Fin (n + 1) → Option (Arc L))
    (a : Tile L) (c : Chain (Word L n)) :
    productRetraction B (cons a c) = axisRetraction (B 0) a (productRetraction (Fin.tail B) c) := by
  rw [productRetraction, extend_cons]
  rfl

/-- The product retraction commutes with the ambient cubical boundary. -/
theorem d_productRetraction {n : ℕ} (B : Fin n → Option (Arc L))
    (c : Chain (Word L n)) :
    d n (productRetraction B c) = productRetraction B (d n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply on_support ((d (n + 1)).comp (productRetraction B))
      ((productRetraction B).comp (d (n + 1))) c
    rintro ⟨a, w⟩ _
    simp only [LinearMap.comp_apply, ← cons_atom a w]
    cases a with
    | vertex x =>
      rw [productRetraction_cons, d_axisRetraction_vertex, ih, d_vertex, productRetraction_cons]
    | edge x =>
      rw [productRetraction_cons, d_axisRetraction_edge, ih, d_edge]
      simp only [map_add, productRetraction_cons (n := n)]

omit [NeZero L] in
private theorem cons_mem_productChains {n q : ℕ} {B : Fin (n + 1) → Option (Arc L)}
    {a : Tile L} {c : Chain (Word L n)} (ha : insideAxis (B 0) a)
    (hc : c ∈ productChains (Fin.tail B) q) :
    cons a c ∈ productChains B (match a with | vertex _ => q | edge _ => q + 1) := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  obtain ⟨h, hq⟩ := hc hv
  exact ⟨⟨ha, h⟩, by cases a <;> simp [degree, hq]⟩

private theorem sweep_mem_productChains {n q : ℕ} {B : Fin (n + 1) → Option (Arc L)}
    {A : Arc L} (hA : B 0 = some A) {m : ℕ} (hm : m ≤ A.width)
    {c : Chain (Word L n)} (hc : c ∈ productChains (Fin.tail B) q) :
    sweep A.start m c ∈ productChains B (q + 1) := by
  rw [sweep, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro t ht
  apply cons_mem_productChains (a := edge _) _ hc
  rw [hA]
  change ((A.start + (t : Fin L)) - A.start).val + 1 ≤ A.width
  rw [add_sub_cancel_left, Fin.val_natCast]
  exact Nat.le_trans (Nat.succ_le_succ (Nat.mod_le t L)) ((Finset.mem_range.mp ht).trans_le hm)

private theorem axisRetraction_mem {n q : ℕ} (B : Fin (n + 1) → Option (Arc L))
    (a : Tile L) {c : Chain (Word L n)} (hc : c ∈ productChains (Fin.tail B) q) :
    axisRetraction (B 0) a c ∈ productChains B (match a with | vertex _ => q | edge _ => q + 1) := by
  cases hA : B 0 with
  | none =>
    rw [axisRetraction]
    cases a <;> apply cons_mem_productChains _ hc <;> simp [hA, insideAxis]
  | some A =>
    cases a with
    | vertex x =>
      rw [axisRetraction]
      apply cons_mem_productChains _ hc
      rw [hA]
      exact arcVertex_mem A x
    | edge x =>
      rw [axisRetraction, LinearMap.add_apply]
      exact Submodule.add_mem _ (sweep_mem_productChains hA (arcVertex_mem A x) hc)
        (sweep_mem_productChains hA (arcVertex_mem A (x + 1)) hc)

private theorem productRetraction_atom_mem {n : ℕ} (B : Fin n → Option (Arc L))
    (w : Word L n) :
    productRetraction B (atom w) ∈ productChains B (degree w) := by
  induction n with
  | zero =>
    intro v hv
    exact ⟨trivial, rfl⟩
  | succ n ih =>
    obtain ⟨a, w⟩ := w
    rw [← cons_atom a w, productRetraction_cons]
    cases a <;> exact axisRetraction_mem B _ (ih _ w)

/-- Retraction preserves degree and puts every basis cell in the product. -/
theorem productRetraction_mem {n q : ℕ} (B : Fin n → Option (Arc L))
    {c : Chain (Word L n)} (hc : c ∈ grade q) :
    productRetraction B c ∈ productChains B q := by
  rw [← expand_atoms c, map_sum]
  apply Submodule.sum_mem
  intro w hw
  rw [map_smul, ← show degree w = q from hc hw]
  exact Submodule.smul_mem _ _ (productRetraction_atom_mem B w)

private theorem productRetraction_atom_eq {n : ℕ} (B : Fin n → Option (Arc L))
    (w : Word L n) (hw : insideProduct B w) :
    productRetraction B (atom w) = atom w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, w⟩ := w
    obtain ⟨ha, hw⟩ := hw
    rw [← cons_atom a w, productRetraction_cons, ih _ _ hw, axisRetraction_eq_cons_of_inside _ _ ha]

theorem productRetraction_eq_of_mem {n q : ℕ} (B : Fin n → Option (Arc L))
    {c : Chain (Word L n)} (hc : c ∈ productChains B q) :
    productRetraction B c = c :=
  on_support (productRetraction B) LinearMap.id c
    fun w hw => productRetraction_atom_eq B w (hc hw).1

/-- An ambient filling of a chain in the product can be taken inside the product. -/
theorem exists_product_filling {n q : ℕ} (B : Fin n → Option (Arc L))
    {c g : Chain (Word L n)} (hc : c ∈ productChains B q) (hg : g ∈ grade (q + 1))
    (hd : d n g = c) : ∃ f ∈ productChains B (q + 1), d n f = c :=
  ⟨productRetraction B g, productRetraction_mem B hg,
    by rw [d_productRetraction, hd, productRetraction_eq_of_mem B hc]⟩

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.ProductChainRetraction

-- P1 SOURCE PaperA.SlabGoodNetwork block
/-
module

public import PaperA.SlabScanGeometry

/-! A good open network in the scan coordinates produces the films used by
the weighted path proof. Each tube filling is used once per incident cell. -/

@[expose] public section
namespace PaperA.SlabNetworkFilms

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L n : ℕ} [NeZero L] [NeZero n]

/-- Walk through old open cubical edges inside a single tube. -/
inductive OpenTubePath (U : Fin 4 → Arc L) (openEdges : Set (Word L 4)) :
    Word L 4 → Word L 4 → Prop where
  | nil (x : Word L 4) : OpenTubePath U openEdges x x
  | cons {x y z e : Word L 4} (he : e ∈ openEdges) (hin : insideWord U e) (hdeg : degree e = 1)
      (hd : d 4 (atom e) = atom x + atom y) (tail : OpenTubePath U openEdges y z) :
      OpenTubePath U openEdges x z

omit [NeZero n] in
theorem OpenTubePath.exists_chain {U : Fin 4 → Arc L} {openEdges : Set (Word L 4)}
    {x y : Word L 4} (path : OpenTubePath U openEdges x y) :
    ∃ c ∈ localChains U 1, (↑c.support : Set (Word L 4)) ⊆ openEdges ∧ d 4 c = atom x + atom y := by
  induction path with
  | nil x =>
    exact ⟨0, Submodule.zero_mem _, by simp, by simp only [map_zero, ZModModule.add_self]⟩
  | @cons x y z e he hin hdeg hd tail ih =>
    obtain ⟨c, hc, hsupport, hboundary⟩ := ih
    have hlocal : atom e ∈ localChains U 1 := hdeg ▸ atom_mem hin
    refine ⟨atom e + c, Submodule.add_mem _ hlocal hc, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h
      · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h)) ▸ he
      · exact hsupport h
    · rw [map_add, hd, hboundary]
      calc
        _ = (atom x + atom z) + (atom y + atom y) := by ac_rfl
        _ = _ := by simp only [ZModModule.add_self, add_zero]

namespace ScanMesh

def zone (m : ScanMesh L n) (T : Fin 2 → Arc L) (v : CoarseVertex n) : Fin 4 → Arc L :=
  box (m.vertexArc v.1) (m.vertexArc v.2) T

/-- The two transverse coordinates of the chosen reference plane. -/
def transverseRoot (T : Fin 2 → Arc L) : Word L 2 :=
  (vertex (T 0).start, vertex (T 1).start, ())

def referenceCorner (m : ScanMesh L n) (T : Fin 2 → Arc L) (v : CoarseVertex n) : Word L 4 :=
  (vertex (m.circle.start v.1), vertex (m.circle.start v.2), transverseRoot T)

omit [NeZero n] in
private theorem vertexArc_center (m : ScanMesh L n) (i : Fin n) :
    insideTile (m.vertexArc i) (vertex (m.circle.start i)) := by
  change (m.circle.start i - (m.circle.start i - (m.radius : Fin L))).val ≤ 2 * m.radius
  rw [sub_sub_cancel, Fin.val_natCast]
  exact (Nat.mod_le _ _).trans (by omega)

omit [NeZero n] in
theorem transverseRoot_mem (T : Fin 2 → Arc L) : atom (transverseRoot T) ∈ localChains T 0 := by
  apply atom_mem
  refine ⟨?_, ?_, trivial⟩
  · simp [insideTile, Arc.contains]
  · change (T 1).contains (T 1).start
    simp [Arc.contains]

omit [NeZero n] in
theorem referenceCorner_inside (m : ScanMesh L n) (T : Fin 2 → Arc L) (v : CoarseVertex n) :
    insideWord (m.zone T v) (m.referenceCorner T v) := by
  refine ⟨vertexArc_center m v.1, vertexArc_center m v.2, ?_, ?_, trivial⟩
  · change (T 0).contains (T 0).start
    simp [Arc.contains]
  · change (T 1).contains (T 1).start
    simp [Arc.contains]

omit [NeZero n] in
theorem zone_start_inside_tube (m : ScanMesh L n) (T : Fin 2 → Arc L) (e : CoarseEdge n)
    {w : Word L 4} (hw : insideWord (m.zone T (edgeStart e)) w) : insideWord (m.tube T e) w := by
  obtain ⟨a, b, tail⟩ := w
  cases e with
  | inl v =>
    obtain ⟨ha, hb, ht⟩ := hw
    exact ⟨vertexArc_inside_start m v.1 a ha, hb, ht⟩
  | inr v =>
    obtain ⟨ha, hb, ht⟩ := hw
    exact ⟨ha, vertexArc_inside_start m v.2 b hb, ht⟩

theorem zone_end_inside_tube (m : ScanMesh L n) (T : Fin 2 → Arc L) (e : CoarseEdge n)
    {w : Word L 4} (hw : insideWord (m.zone T (edgeEnd e)) w) : insideWord (m.tube T e) w := by
  obtain ⟨a, b, tail⟩ := w
  cases e with
  | inl v =>
    obtain ⟨ha, hb, ht⟩ := hw
    exact ⟨vertexArc_inside_end m v.1 a ha, hb, ht⟩
  | inr v =>
    obtain ⟨ha, hb, ht⟩ := hw
    exact ⟨ha, vertexArc_inside_end m v.2 b hb, ht⟩

omit [NeZero n] in
private theorem sweep_mem_enlarged (m : ScanMesh L n) {j q : ℕ} (U : Fin (j + 1) → Arc L)
    (i : Fin n) (hU : U 0 = m.enlargedArc i) (c : Chain (Word L j))
    (hc : c ∈ localChains (Fin.tail U) q) :
    sweep (m.circle.start i) (m.circle.width i) c ∈ localChains U (q + 1) := by
  have hw : m.radius + m.circle.width i ≤ (U 0).width := by
    rw [hU]
    change m.radius + m.circle.width i ≤ m.circle.width i + 2 * m.radius
    omega
  have hx : (U 0).start + (m.radius : Fin L) = m.circle.start i := by
    rw [hU]
    exact sub_add_cancel _ _
  have h := sweep_mem_at_offset U m.radius _ hw c hc
  rwa [hx] at h

omit [NeZero n] in
theorem straightPath_mem_tube (m : ScanMesh L n) (T : Fin 2 → Arc L) (e : CoarseEdge n) :
    m.circle.straightPath (atom (transverseRoot T)) e ∈ localChains (m.tube T e) 1 := by
  let U := m.tube T e
  have hT : Fin.tail (Fin.tail U) = T := by cases e <;> (funext i; fin_cases i <;> rfl)
  have hr : atom (transverseRoot T) ∈ localChains (Fin.tail (Fin.tail U)) 0 := by
    rw [hT]
    exact transverseRoot_mem T
  cases e with
  | inl v =>
    have h := cons_mem (a := vertex (m.circle.start v.2)) (B := Fin.tail U)
      (vertexArc_center m v.2) hr
    exact sweep_mem_enlarged m U v.1 rfl _ h
  | inr v =>
    have h := sweep_mem_enlarged m (Fin.tail U) v.2 rfl _ hr
    exact cons_mem (B := U) (vertexArc_center m v.1) h

theorem straightPath_boundary (m : ScanMesh L n) (T : Fin 2 → Arc L) (e : CoarseEdge n) :
    d 4 (m.circle.straightPath (atom (transverseRoot T)) e) =
      atom (m.referenceCorner T (edgeStart e)) + atom (m.referenceCorner T (edgeEnd e)) := by
  have hd : d 2 (atom (transverseRoot T)) = 0 := d_vertex_atom _ rfl
  cases e with
  | inl v =>
    have hd3 : d 3 (atom (vertex (m.circle.start v.2), transverseRoot T)) = 0 :=
      d_vertex_atom _ rfl
    simp only [CirclePartition.straightPath, Sum.elim_inl, d_sweep (n := 3),
      hd3, map_zero, zero_add, m.circle.start_add_width, cons_atom (n := 2), cons_atom (n := 3)]
    rfl
  | inr v =>
    simp only [CirclePartition.straightPath, Sum.elim_inr, d_vertex (n := 3), d_sweep (n := 2),
      hd, map_zero, zero_add, m.circle.start_add_width, map_add, cons_atom (n := 2), cons_atom (n := 3)]
    rfl

/-- A single choice of open-network vertices works for every incident path. -/
def GoodNetwork (m : ScanMesh L n) (T : Fin 2 → Arc L) (openEdges : Set (Word L 4)) : Prop :=
  ∃ x : CoarseVertex n → Word L 4,
    (∀ v, insideWord (m.zone T v) (x v) ∧ degree (x v) = 0) ∧
    ∀ e, OpenTubePath (m.tube T e) openEdges (x (edgeStart e)) (x (edgeEnd e))

/-- The boundary of each film is open, and all films sum to the reference
sheet, given a good network of tube paths with their common endpoints. -/
theorem exists_films_of_goodNetwork (m : ScanMesh L n) (T : Fin 2 → Arc L)
    (openEdges : Set (Word L 4)) (hG : m.GoodNetwork T openEdges) :
    ∃ films : CoarseVertex n → SlabChain L,
      (∀ c, films c ∈ localChains (m.patch T c) 2) ∧
      (∀ c, (↑(d 4 (films c)).support : Set (Word L 4)) ⊆ openEdges) ∧
      (∑ c, films c) = sweep (0 : Fin L) L (sweep 0 L (atom (transverseRoot T))) := by
  obtain ⟨x, hx, hwalk⟩ := hG
  have hpath (e : CoarseEdge n) := (hwalk e).exists_chain
  choose P hPmem hPopen hPbd using hpath
  let connector (v : CoarseVertex n) := cone (m.zone T v) (atom (m.referenceCorner T v) + atom (x v))
  have hconnector (v : CoarseVertex n) :
      connector v ∈ localChains (m.zone T v) 1 ∧
        d 4 (connector v) = atom (m.referenceCorner T v) + atom (x v) :=
    box_connect_vertices _ _ _ (m.referenceCorner_inside T v) (hx v).1 rfl (hx v).2
  let rootChain := atom (transverseRoot T)
  let N : NetworkPaths L n :=
    ⟨x, m.referenceCorner T, P, m.circle.straightPath rootChain, connector,
      hPbd, m.straightPath_boundary T, fun v => (hconnector v).2⟩
  have hcycle (e : CoarseEdge n) : edgeCycle N e ∈ localChains (m.tube T e) 1 := by
    apply edgeCycle_mem_tube N e (m.tube T e) (hPmem e) (m.straightPath_mem_tube T e)
    · intro w hw
      obtain ⟨hin, hdeg⟩ := (hconnector (edgeStart e)).1 hw
      exact ⟨m.zone_start_inside_tube T e hin, hdeg⟩
    · intro w hw
      obtain ⟨hin, hdeg⟩ := (hconnector (edgeEnd e)).1 hw
      exact ⟨m.zone_end_inside_tube T e hin, hdeg⟩
  have hroot : d 2 rootChain = 0 := d_vertex_atom _ rfl
  obtain ⟨hboundary, hsum⟩ := reference_film_identities N (m.tube T) m.circle rootChain hroot rfl hcycle
  refine ⟨film N (m.tube T) (m.circle.rectangle rootChain), ?_, ?_, hsum⟩
  · intro c
    exact m.film_mem_scan_patch T c N rootChain (transverseRoot_mem T) hcycle
  · intro c
    rw [hboundary]
    apply Submodule.sum_mem (Finsupp.supported (ZMod 2) (ZMod 2) openEdges)
    exact fun i _ => hPopen (cellSides c i)

/-- Select films from just the old field; give the zero family on a bad field. -/
def networkFilms (m : ScanMesh L n) (T : Fin 2 → Arc L) (openEdges : Set (Word L 4)) :
    CoarseVertex n → SlabChain L :=
  if h : m.GoodNetwork T openEdges then Classical.choose (m.exists_films_of_goodNetwork T openEdges h)
  else fun _ => 0

theorem networkFilms_mem (m : ScanMesh L n) (T : Fin 2 → Arc L)
    (openEdges : Set (Word L 4)) (c : CoarseVertex n) :
    m.networkFilms T openEdges c ∈ localChains (m.patch T c) 2 := by
  unfold networkFilms
  split
  · rename_i h
    exact (Classical.choose_spec (m.exists_films_of_goodNetwork T openEdges h)).1 c
  · exact Submodule.zero_mem _

theorem networkFilms_boundary_and_sum (m : ScanMesh L n) (T : Fin 2 → Arc L)
    (openEdges : Set (Word L 4)) (hG : m.GoodNetwork T openEdges) :
    (∀ c, (↑(d 4 (m.networkFilms T openEdges c)).support : Set (Word L 4)) ⊆ openEdges) ∧
    (∑ c, m.networkFilms T openEdges c) = sweep (0 : Fin L) L (sweep 0 L (atom (transverseRoot T))) := by
  simp only [networkFilms, dite_eq_left hG]
  exact (Classical.choose_spec (m.exists_films_of_goodNetwork T openEdges hG)).2

end ScanMesh
end
end PaperA.SlabNetworkFilms
-/
-- P1 END PaperA.SlabGoodNetwork
