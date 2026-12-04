module

public import PaperA.FKPhysicalSlabEnlargement
public import PaperA.FKSlabEnlargement

/-!
# F.5 · enlarging an admissible triple

Paper label: ae:lem:r5triple.

Checked Lean declarations:
- `PaperA.FK.SlabEnlargement.goodNetwork_of_restrict`
- `PaperA.FK.SlabEnlargement.badNetworkMass_enlarge`
- `PaperA.FK.SlabEnlargement.admissibleTriple_enlarge`
- `PaperA.PauliSlabScan.physicalSlabBadEvent_enlarge`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.CellCoordinates block
/-
module
public import PaperA.PhysicalCells

@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section
open scoped Classical Fin.NatCast
open Tile
variable {L : ℕ} [NeZero L]

def tiles (w : Word L 4) : Axis → Tile L := ![w.1,w.2.1,w.2.2.1,w.2.2.2.1]
def activeTile : Tile L → Bool | vertex _ => false | edge _ => true
def coord : Tile L → Fin L | vertex x | edge x => x
def dirs (w : Word L 4) := Finset.univ.filter fun i => activeTile (tiles w i) = true
def baseOf (w : Word L 4) : Vertex L := fun i => coord (tiles w i)

omit [NeZero L] in
@[simp] theorem tiles_four (t : Axis → Tile L) : tiles (four t) = t := by
  funext i; fin_cases i <;> rfl

omit [NeZero L] in
theorem four_tiles (w : Word L 4) : four (tiles w) = w := rfl

omit [NeZero L] in
theorem degree_dirs (w : Word L 4) : degree w = (dirs w).card := by
  have eqn : (dirs w).card = ∑ i : Axis, (if activeTile (tiles w i) = true then 1 else 0) := by
    simp [dirs,Finset.sum_boole]
  rw [eqn,Fin.sum_univ_four]
  obtain ⟨a,b,c,e,z⟩ := w
  cases z
  cases a <;> cases b <;> cases c <;> cases e <;> rfl

def native (I : Finset Axis) (x : Vertex L) := four fun i =>
  if i ∈ I then edge (x i) else vertex (x i)

theorem word_realize (hL : 5 ≤ L) (I : Finset Axis) (x : Vertex L) :
    word I (cellShape (· ∈ I) x) = native I x := by
  unfold word native
  congr 1
  funext i
  by_cases hi : i ∈ I <;> simp [fact,read_cell hL,cellShape,hi]

omit [NeZero L] in
@[simp] theorem dirs_native (I : Finset Axis) (x : Vertex L) : dirs (native I x) = I := by
  ext i
  by_cases hi : i ∈ I <;> simp [dirs,native,hi,activeTile]

omit [NeZero L] in
@[simp] theorem base_native (I : Finset Axis) (x : Vertex L) : baseOf (native I x) = x := by
  funext i
  by_cases hi : i ∈ I <;> simp [baseOf,native,hi,coord]

omit [NeZero L] in
theorem native_word (w : Word L 4) : native (dirs w) (baseOf w) = w := by
  conv_rhs => rw [← four_tiles w]
  unfold native
  congr 1
  funext i
  have mem : i ∈ dirs w ↔ activeTile (tiles w i) = true := by
    simp only [dirs,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [mem,baseOf]
  cases tiles w i <;> rfl

theorem legal_realize (hL : 5 ≤ L) (a : Axis → Prop) (x : Vertex L) : legal a (cellShape a x) :=
  (legal_iff_unique_anchor hL ..).mpr ⟨x,rfl,fun z hz =>
    (read_cell hL a z).symm.trans ((congrArg (readAnchor a) hz).trans (read_cell hL a x))⟩

theorem word_shape (hL : 5 ≤ L) (I : Finset Axis) (s : Shape (Fin L)) (hs : legal (· ∈ I) s) :
    dirs (word I s) = I ∧ cellShape (· ∈ I) (baseOf (word I s)) = s := by
  obtain ⟨x,hx,_⟩ := (legal_iff_unique_anchor hL _ _).mp hs
  rw [← hx,word_realize hL,dirs_native,base_native]
  exact ⟨rfl,rfl⟩

theorem key_injective (hL : 5 ≤ L) {e g : Edge (Fin L)} (he : legalEdge e) (hg : legalEdge g)
    (eqn : edgeKey e = edgeKey g) : e = g := by
  obtain ⟨i,s⟩ := e; obtain ⟨j,t⟩ := g
  obtain ⟨di,si⟩ := word_shape hL {i} s (by simpa [legal,legalEdge] using he)
  obtain ⟨dj,sj⟩ := word_shape hL {j} t (by simpa [legal,legalEdge] using hg)
  change word {i} s = word {j} t at eqn
  have h : i = j := Finset.singleton_inj.mp (di.symm.trans ((congrArg dirs eqn).trans dj))
  subst j
  rw [eqn,sj] at si
  subst s; rfl

theorem every_face (hL : 5 ≤ L) (w : Word L 4) (deg : degree w = 2) :
    ∃ p : Face (Fin L), legalFace p ∧ faceKey p = w := by
  obtain ⟨i,j,ne,h⟩ := Finset.card_eq_two.mp ((degree_dirs w).symm.trans deg)
  have build (i j : Axis) (lt : i < j) (hh : dirs w = {i,j}) :
      ∃ p : Face (Fin L), legalFace p ∧ faceKey p = w := by
    let s := cellShape (· ∈ ({i,j} : Finset Axis)) (baseOf w)
    refine ⟨⟨i,j,lt,s⟩,?_,?_⟩
    · simpa [legalFace,legal,s] using legal_realize hL (· ∈ ({i,j} : Finset Axis)) (baseOf w)
    · change word {i,j} s = w
      rw [show word {i,j} s = _ from word_realize hL _ _,← hh,native_word]
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact build i j lt h
  · exact build j i lt (h.trans (Finset.pair_comm ..))

theorem word_local (hL : 5 ≤ L) (B : ShortBox L) (I : Finset Axis) (s : Shape (Fin L))
    (hs : legal (· ∈ I) s) (hl : localized B s) :
    insideWord B.arc (word I s) ∧ degree (word I s) = I.card := by
  obtain ⟨x,hx,_⟩ := (legal_iff_unique_anchor hL _ _).mp hs
  rw [← hx] at hl ⊢
  rw [word_realize hL,degree_dirs,dirs_native]
  refine ⟨?_,rfl⟩
  have atAxis (i : Axis) :
      insideTile (B.arc i) (if i ∈ I then edge (x i) else vertex (x i)) := by
    have ends := hl i
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi]
      have inside : B.inside i (x i) ∧ B.inside i (x i+1) := by
        rcases le_total (x i) (x i+1) with h | h
        · simpa [cellShape,hi,min_eq_left h,max_eq_right h] using ends
        · simpa [cellShape,hi,min_eq_right h,max_eq_left h] using ends.symm
      have s₀ := inside.1
      have s₁ := inside.2
      change (x i - B.origin i).val ≤ B.width i at s₀
      change (x i+1 - B.origin i).val ≤ B.width i at s₁
      have sw := B.short i
      rw [show x i+1-B.origin i = (x i-B.origin i)+1 by abel,
        Fin.val_add_one_of_lt' (by omega)] at s₁
      exact s₁
    · simpa [cellShape,hi,insideTile,ShortBox.arc,Arc.contains,ShortBox.inside] using ends.1
  exact ⟨atAxis 0,atAxis 1,atAxis 2,atAxis 3,trivial⟩

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.CellCoordinates

-- P1 SOURCE PaperA.FKPhysicalSlabEnlargement block
/-
module

public import PaperA.FKSubgraph
public import PaperA.PauliSlabNetworkEvent

/-! Appendix U's slab comparison in the existing Pauli scan coordinates,
for aligned transverse blocks that fit strictly inside the physical torus. -/

@[expose] public section
namespace PaperA.PauliSlabScan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Slab
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabGibbs PaperA.PauliSlabFilling
open PaperA.PauliSlabPotential PaperA.SlabNetworkFilms
open PaperA.SlabNetworkFilms.ScanMesh

variable {L k k' : ℕ} [NeZero L]

omit [NeZero L] in
/-- The first block in both transverse directions. -/
def initialSlabBlock (hk : 0 < k) (hsize : k < L) : SlabBlock L k :=
  fun _ => ⟨0, Nat.div_pos hsize.le hk⟩

omit [NeZero L] in
private theorem initialBlock_contains_iff (hk : 0 < k) (hsize : k < L) (i : Fin 2) (x : Fin L) :
    inBlock k (initialSlabBlock hk hsize i) x ↔ x.val < k := by
  simp [inBlock, initialSlabBlock]

omit [NeZero L] in
theorem initialBlock_contains_widen (hk : 0 < k) (hk' : 0 < k') (hsize : k < L)
    (hsize' : k' < L) (hle : k ≤ k') (i : Fin 2) {x : Fin L}
    (hx : inBlock k (initialSlabBlock hk hsize i) x) :
    inBlock k' (initialSlabBlock hk' hsize' i) x :=
  (initialBlock_contains_iff hk' hsize' i x).2
    (((initialBlock_contains_iff hk hsize i x).1 hx).trans_le hle)

/-- Inclusion of the actual internal vertices and check labels of aligned slabs. -/
def physicalSlabEmbedding (j : SlabDirection) (hk : 0 < k) (hk' : 0 < k')
    (hsize : k < L) (hsize' : k' < L) (hle : k ≤ k') :
    (slabGraph j (initialSlabBlock hk hsize)).Embedding (slabGraph j (initialSlabBlock hk' hsize')) where
  vertex :=
    { toFun := fun x => ⟨x.val, fun i => initialBlock_contains_widen hk hk' hsize hsize' hle i (x.property i)⟩
      inj' := fun _ _ h => Subtype.ext
        (congrArg (fun v : SlabVertex j (initialSlabBlock hk' hsize') => v.val) h) }
  edge :=
    { toFun := fun a => ⟨a.val, by
        have h := (Finset.mem_filter.mp a.property).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        cases he : a.val <;> rw [he] at h
        all_goals exact ⟨h.1, h.2.1, fun i =>
          ⟨initialBlock_contains_widen hk hk' hsize hsize' hle i (h.2.2 i).1,
            initialBlock_contains_widen hk hk' hsize hsize' hle i (h.2.2 i).2⟩⟩⟩
      inj' := fun _ _ h => Subtype.ext
        (congrArg (fun a : SlabInternalEdge k' j (initialSlabBlock hk' hsize') => a.val) h) }
  src_eq := fun _ => rfl
  dst_eq := fun _ => rfl

omit [NeZero L] in
private theorem insideWord_widen {d : ℕ} {A B : Fin d → Arc L}
    (hs : ∀ i, (A i).start = (B i).start) (hw : ∀ i, (A i).width ≤ (B i).width)
    {z : Word L d} (hz : insideWord A z) : insideWord B z := by
  induction d with
  | zero => trivial
  | succ d ih =>
    obtain ⟨x, y⟩ := z
    refine ⟨?_, ih (fun i => hs i.succ) (fun i => hw i.succ) hz.2⟩
    have h := hz.1
    cases x <;> simp only [insideTile, Arc.contains, ← hs 0] at h ⊢
    all_goals exact h.trans (hw 0)

omit [NeZero L] in
private theorem insideBox_widen {A B : Arc L} {T T' : Fin 2 → Arc L}
    (hs : ∀ i, (T i).start = (T' i).start) (hw : ∀ i, (T i).width ≤ (T' i).width)
    {z : Word L 4} (hz : insideWord (box A B T) z) : insideWord (box A B T') z := by
  apply insideWord_widen _ _ hz
  · intro i
    fin_cases i
    · rfl
    · rfl
    · exact hs 0
    · exact hs 1
  · intro i
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact hw 0
    · exact hw 1

private theorem tubePath_widen {A B : Fin 4 → Arc L} {s t : Set (Word L 4)}
    (hA : ∀ {z}, insideWord A z → insideWord B z) (hst : s ⊆ t) {x y : Word L 4}
    (hp : OpenTubePath A s x y) : OpenTubePath B t x y := by
  induction hp with
  | nil x => exact .nil x
  | cons he hin hd hb _ ih => exact .cons (hst he) (hA hin) hd hb ih

/-- The existing physical good-network predicate is preserved on the same
scan mesh, with the original endpoints and actual internal edge labels. -/
theorem physicalSlabGood_of_restrict (hL : 5 ≤ L) (j : SlabDirection)
    (hk : 0 < k) (hk' : 0 < k') (hsize : k < L) (hsize' : k' < L) (hle : k ≤ k')
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    (ω : Finset (SlabInternalEdge k' j (initialSlabBlock hk' hsize')))
    (hgood : physicalSlabGood hL j (initialSlabBlock hk hsize) hk hsize r hr hmesh
      ((physicalSlabEmbedding j hk hk' hsize hsize' hle).restrict ω)) :
    physicalSlabGood hL j (initialSlabBlock hk' hsize') hk' hsize' r hr hmesh ω := by
  let B := initialSlabBlock hk hsize
  let B' := initialSlabBlock hk' hsize'
  let T := slabScanArcs B hk hsize
  let T' := slabScanArcs B' hk' hsize'
  let i := physicalSlabEmbedding j hk hk' hsize hsize' hle
  have hs (a : Fin 2) : (T a).start = (T' a).start := by
    apply Fin.ext
    change 0 * k = 0 * k'
    simp
  have hw (a : Fin 2) : (T a).width ≤ (T' a).width := Nat.sub_le_sub_right hle 1
  have hedge : framedEdgeWords hL j B (i.restrict ω) ⊆ framedEdgeWords hL j B' ω := by
    rintro z ⟨a, ha, rfl⟩
    exact ⟨i.edge a, (i.mem_restrict ω a).1 ha, rfl⟩
  obtain ⟨x, hx, hp⟩ := hgood
  refine ⟨x, fun v => ⟨insideBox_widen hs hw (hx v).1, (hx v).2⟩, fun e => ?_⟩
  apply tubePath_widen _ hedge (hp e)
  intro z hz
  cases e <;> exact insideBox_widen hs hw hz

/-- The finite-size comparison for the existing physical FK bad-network event. -/
theorem physicalSlabBadEvent_enlarge (hL : 5 ≤ L) (j : SlabDirection)
    (hk : 0 < k) (hk' : 0 < k') (hsize : k < L) (hsize' : k' < L) (hle : k ≤ k')
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    graphEvent (slabGraph j (initialSlabBlock hk' hsize')) (fun _ => p)
        (fun ω => ¬ physicalSlabGood hL j (initialSlabBlock hk' hsize') hk' hsize' r hr hmesh ω) ≤
      graphEvent (slabGraph j (initialSlabBlock hk hsize)) (fun _ => p)
        (fun ω => ¬ physicalSlabGood hL j (initialSlabBlock hk hsize) hk hsize r hr hmesh ω) := by
  let B := initialSlabBlock hk hsize
  let B' := initialSlabBlock hk' hsize'
  let i := physicalSlabEmbedding j hk hk' hsize hsize' hle
  let good := physicalSlabGood hL j B hk hsize r hr hmesh
  let good' := physicalSlabGood hL j B' hk' hsize' r hr hmesh
  change graphEvent (slabGraph j B') (fun _ => p) (fun ω => ¬ good' ω) ≤
    graphEvent (slabGraph j B) (fun _ => p) (fun ω => ¬ good ω)
  rw [graphEvent_compl _ (fun _ => hp), graphEvent_compl _ (fun _ => hp)]
  apply sub_le_sub_left
  have mono (a b) (hab : a ⊆ b) (ha : good a) : good b := by
    apply (physicalSlabGood_iff_graphGood hL j B hk hsize r hr hmesh b).2
    apply physicalSlabGraphGood_mono hL j B hk hsize r hr hmesh hab
    exact (physicalSlabGood_iff_graphGood hL j B hk hsize r hr hmesh a).1 ha
  exact (graphEvent_restrict_ge i (fun _ => hp) good mono).trans
    (graphEvent_mono_event _ (fun _ => hp)
      (physicalSlabGood_of_restrict hL j hk hk' hsize hsize' hle r hr hmesh))

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.FKPhysicalSlabEnlargement

-- P1 SOURCE PaperA.FKSlabEnlargement block
/-
module

public import PaperA.FKSubgraph
public import PaperA.SlabScanGeometry

/-! Appendix U, enlarging an admissible triple (ae:lem:r5triple).
The intrinsic slab has two periodic tangent coordinates and two free
transverse coordinates, with no bound on thickness in terms of period. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.SlabNetworkFilms

abbrev Vertex (L k : ℕ) := (Fin 2 → Fin L) × (Fin 2 → Fin k)
abbrev TangentEdge (L k : ℕ) := Fin 2 × Vertex L k
abbrev TransverseEdge (L k : ℕ) :=
  {a : Fin 2 × Vertex L k // (a.2.2 a.1).val + 1 < k}
abbrev Edge (L k : ℕ) := TangentEdge L k ⊕ TransverseEdge L k

/-- Positively labelled unit bonds of the product of two circles and two paths. -/
def slabGraph (L k : ℕ) [NeZero L] : Graph (Vertex L k) (Edge L k) where
  src := Sum.elim Prod.snd (fun a => a.val.2)
  dst := Sum.elim
    (fun (a, v) => (Function.update v.1 a (v.1 a + 1), v.2))
    (fun a => (a.val.2.1, Function.update a.val.2.2 a.val.1 ⟨_, a.property⟩))

variable {L k k' : ℕ}

def vertexEmbedding (h : k ≤ k') : Vertex L k ↪ Vertex L k' where
  toFun v := (v.1, Fin.castLE h ∘ v.2)
  inj' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ he
    refine Prod.ext (congrArg (fun v : Vertex L k' => v.1) he) ?_
    funext a
    exact Fin.ext (congrArg (fun v : Vertex L k' => (v.2 a).val) he)

def tangentEmbedding (h : k ≤ k') : TangentEdge L k ↪ TangentEdge L k' where
  toFun a := (a.1, vertexEmbedding h a.2)
  inj' := by
    intro a b hab
    exact Prod.ext (congrArg (fun x : TangentEdge L k' => x.1) hab)
      ((vertexEmbedding h).injective (congrArg (fun x : TangentEdge L k' => x.2) hab))

def transverseEmbedding (h : k ≤ k') : TransverseEdge L k ↪ TransverseEdge L k' where
  toFun a := ⟨tangentEmbedding h a.val, by
    change (a.val.2.2 a.val.1).val + 1 < k'
    exact a.property.trans_le h⟩
  inj' := fun _ _ he => Subtype.ext ((tangentEmbedding h).injective (congrArg Subtype.val he))

variable [NeZero L]

/-- Inclusion of the thin slab into the initial transverse square of the thick slab. -/
def slabEmbedding (h : k ≤ k') : (slabGraph L k).Embedding (slabGraph L k') where
  vertex := vertexEmbedding h
  edge := (tangentEmbedding h).sumMap (transverseEmbedding h)
  src_eq := by rintro (a | a) <;> rfl
  dst_eq := by
    rintro (a | a)
    · rfl
    · apply Prod.ext
      · rfl
      · let next : Fin k := ⟨_, a.property⟩
        change Function.update (Fin.castLE h ∘ a.val.2.2) a.val.1 (Fin.castLE h next) =
          Fin.castLE h ∘ Function.update a.val.2.2 a.val.1 next
        exact (Function.comp_update ..).symm

omit [NeZero L] in
theorem vertex_mem_range (h : k ≤ k') (x : Vertex L k') :
    x ∈ Set.range (vertexEmbedding h) ↔ ∀ i, (x.2 i).val < k := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact (y.2 i).isLt
  · intro hx
    refine ⟨(x.1, fun i => ⟨(x.2 i).val, hx i⟩), ?_⟩
    apply Prod.ext
    · rfl
    · funext i
      apply Fin.ext
      rfl

/-- Every bond of the thick slab with both endpoints in the initial
transverse square is an original thin-slab bond. -/
theorem edge_mem_range_iff (h : k ≤ k') (a : Edge L k') :
    a ∈ Set.range (slabEmbedding h).edge ↔
      (slabGraph L k').src a ∈ Set.range (slabEmbedding h).vertex ∧
      (slabGraph L k').dst a ∈ Set.range (slabEmbedding h).vertex := by
  let i := slabEmbedding (L := L) h
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨⟨_, (i.src_eq e).symm⟩, ⟨_, (i.dst_eq e).symm⟩⟩
  · rintro ⟨⟨x, hx⟩, hy⟩
    rcases a with ⟨axis, base⟩ | a
    · change vertexEmbedding h x = base at hx
      refine ⟨Sum.inl (axis, x), ?_⟩
      change Sum.inl (axis, vertexEmbedding h x) = Sum.inl (axis, base)
      rw [hx]
    · change vertexEmbedding h x = a.val.2 at hx
      have hd := (vertex_mem_range h ((slabGraph L k').dst (.inr a))).1 hy a.val.1
      change (Function.update a.val.2.2 a.val.1 (⟨_, a.property⟩ : Fin k') a.val.1).val < k at hd
      rw [Function.update_self] at hd
      have hbase := congrArg (fun v : Vertex L k' => (v.2 a.val.1).val) hx
      change (x.2 a.val.1).val = (a.val.2.2 a.val.1).val at hbase
      let a₀ : TransverseEdge L k := ⟨(a.val.1, x), by
        change (x.2 a.val.1).val + 1 < k
        rwa [hbase]⟩
      refine ⟨Sum.inr a₀, ?_⟩
      change Sum.inr (transverseEmbedding h a₀) = Sum.inr a
      apply congrArg Sum.inr
      apply Subtype.ext
      exact Prod.ext rfl hx

variable {n : ℕ} [NeZero n]

/-- The tangent footprint of a coarse zone, including its boundary. -/
def inZone (m : ScanMesh L n) (v : CoarseVertex n) (x : Fin 2 → Fin L) : Prop :=
  (m.vertexArc v.1).contains (x 0) ∧ (m.vertexArc v.2).contains (x 1)

/-- The tangent footprint of a coarse tube in its periodic arc coordinates. -/
def inTube (m : ScanMesh L n) (e : CoarseEdge n) (x : Fin 2 → Fin L) : Prop :=
  e.elim
    (fun v => (m.enlargedArc v.1).contains (x 0) ∧ (m.vertexArc v.2).contains (x 1))
    (fun v => (m.vertexArc v.1).contains (x 0) ∧ (m.enlargedArc v.2).contains (x 1))

/-- Steps use actual open unit bonds of the slab. A bond in a tube has
both endpoints in its tangent footprint, with all transverse positions allowed. -/
def tubeStep (m : ScanMesh L n) (e : CoarseEdge n) (ω : Finset (Edge L k))
    (x y : Vertex L k) : Prop :=
  inTube m e x.1 ∧ inTube m e y.1 ∧
    ∃ a ∈ ω, ((slabGraph L k).src a = x ∧ (slabGraph L k).dst a = y) ∨
      ((slabGraph L k).dst a = x ∧ (slabGraph L k).src a = y)

/-- Appendix I's event: shared zone vertices with an open path in each tube. -/
def goodNetwork (m : ScanMesh L n) (ω : Finset (Edge L k)) : Prop :=
  ∃ x : CoarseVertex n → Vertex L k,
    (∀ v, inZone m v (x v).1) ∧
    ∀ e, Relation.ReflTransGen (tubeStep m e ω) (x (edgeStart e)) (x (edgeEnd e))

theorem goodNetwork_mono (m : ScanMesh L n) {ω η : Finset (Edge L k)}
    (hω : ω ⊆ η) (hG : goodNetwork m ω) : goodNetwork m η := by
  obtain ⟨x, hx, hp⟩ := hG
  refine ⟨x, hx, fun e => Relation.ReflTransGen.mono ?_ _ _ (hp e)⟩
  rintro a b ⟨ha, hb, f, hf, he⟩
  exact ⟨ha, hb, f, hω hf, he⟩

/-- Every chosen endpoint and every edge of every original witness path
is retained under enlargement, using the same mesh. -/
theorem goodNetwork_of_restrict (m : ScanMesh L n) (h : k ≤ k')
    (ω : Finset (Edge L k')) (hG : goodNetwork m ((slabEmbedding h).restrict ω)) :
    goodNetwork m ω := by
  let i := slabEmbedding (L := L) h
  obtain ⟨x, hx, hp⟩ := hG
  refine ⟨i.vertex ∘ x, fun v => ?_, fun e => (hp e).lift i.vertex ?_⟩
  · change inZone m v (x v).1
    exact hx v
  intro a b hab
  obtain ⟨ha, hb, f, hf, hends⟩ := hab
  refine ⟨ha, hb, i.edge f, (i.mem_restrict ω f).1 hf, ?_⟩
  rw [i.src_eq, i.dst_eq]
  exact hends.elim (fun h => Or.inl ⟨congrArg i.vertex h.1, congrArg i.vertex h.2⟩)
    (fun h => Or.inr ⟨congrArg i.vertex h.1, congrArg i.vertex h.2⟩)

omit [NeZero L] [NeZero n] in
/-- The event at the paper's mesh spacing for a given finite period. -/
def meshGoodNetwork (L k r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) :
    Finset (Edge L k) → Prop :=
  let : NeZero L := ⟨(by omega : 0 < L).ne'⟩
  let : NeZero (L / r) := ⟨(Nat.div_pos (by omega) hr).ne'⟩
  goodNetwork (ScanMesh.atSpacing L r hr hmesh)

omit [NeZero L] [NeZero n] in
/-- Probability of the bad network event under ordinary free-transverse FK. -/
def badNetworkMass (p : ℝ) (L k r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) : ℝ :=
  letI : NeZero L := ⟨(by omega : 0 < L).ne'⟩
  graphEvent (slabGraph L k) (fun _ => p) (fun ω => ¬ meshGoodNetwork L k r hr hmesh ω)

omit [NeZero L] [NeZero n] in
theorem badNetworkMass_enlarge (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (h : k ≤ k')
    (L r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) :
    badNetworkMass p L k' r hr hmesh ≤ badNetworkMass p L k r hr hmesh := by
  let : NeZero L := ⟨(by omega : 0 < L).ne'⟩
  let : NeZero (L / r) := ⟨(Nat.div_pos (by omega) hr).ne'⟩
  let m := ScanMesh.atSpacing L r hr hmesh
  let i := slabEmbedding (L := L) h
  change graphEvent (slabGraph L k') (fun _ => p) (fun ω => ¬ goodNetwork m ω) ≤
    graphEvent (slabGraph L k) (fun _ => p) (fun ω => ¬ goodNetwork m ω)
  rw [graphEvent_compl _ (fun _ => hp), graphEvent_compl _ (fun _ => hp)]
  apply sub_le_sub_left
  exact (graphEvent_restrict_ge i (fun _ => hp) (goodNetwork m)
    (fun _ _ hab => goodNetwork_mono m hab)).trans
    (graphEvent_mono_event _ (fun _ => hp) (goodNetwork_of_restrict m h))

omit [NeZero L] [NeZero n] in
/-- The constants and finite-size quantifiers in Appendix U's admissibility condition. -/
def AdmissibleTriple (p : ℝ) (k : ℕ) (c : ℝ) (r₀ : ℕ) : Prop :=
  2 ≤ k ∧ 0 < c ∧ 20 ≤ r₀ ∧
    ∀ (L r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L), r₀ ≤ r →
      badNetworkMass p L k r hr hmesh ≤ 20 * (L : ℝ) ^ 2 * Real.exp (-c * r)

omit [NeZero L] [NeZero n] in
/-- Appendix U, ae:lem:r5triple. The network estimate at the original triple
is the premise. The comparison itself holds for any constant FK parameter. -/
theorem admissibleTriple_enlarge {p c c' : ℝ} {r₀ r₀' : ℕ}
    (hp : 0 ≤ p ∧ p ≤ 1) (old : AdmissibleTriple p k c r₀)
    (hk : k ≤ k') (hc : 0 < c') (hc' : c' ≤ c) (hr₀ : r₀ ≤ r₀') :
    AdmissibleTriple p k' c' r₀' := by
  obtain ⟨hk₀, _, hrmin, htail⟩ := old
  refine ⟨hk₀.trans hk, hc, hrmin.trans hr₀, fun L r hr hmesh hr' => ?_⟩
  calc
    _ ≤ badNetworkMass p L k r hr hmesh := badNetworkMass_enlarge p hp hk L r hr hmesh
    _ ≤ 20 * (L : ℝ) ^ 2 * Real.exp (-c * r) := htail L r hr hmesh (hr₀.trans hr')
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hc') (Nat.cast_nonneg r))) (by positivity)

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabEnlargement

-- P1 SOURCE PaperA.FKSubgraph block
/-
module

public import PaperA.FKClusters

/-! Closing all edges outside an embedded graph leaves its free FK law.
Reopening the exterior edges then gives stochastic domination on restriction. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped BigOperators Classical

variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]

/-- An inclusion of labelled graphs that preserves the endpoints of every edge. -/
structure Graph.Embedding (G : Graph V E) (H : Graph W F) where
  vertex : V ↪ W
  edge : E ↪ F
  src_eq (e : E) : H.src (edge e) = vertex (G.src e)
  dst_eq (e : E) : H.dst (edge e) = vertex (G.dst e)

variable {G : Graph V E} {H : Graph W F}

def Graph.Embedding.restrict (i : G.Embedding H) (ω : Finset F) : Finset E :=
  Finset.univ.filter fun e => i.edge e ∈ ω

omit [Fintype V] [Fintype W] [Fintype F] in
@[simp] theorem Graph.Embedding.mem_restrict (i : G.Embedding H) (ω : Finset F) (e : E) :
    e ∈ i.restrict ω ↔ i.edge e ∈ ω := by simp [Graph.Embedding.restrict]

omit [Fintype V] [Fintype W] [Fintype F] in
@[simp] theorem Graph.Embedding.restrict_map (i : G.Embedding H) (ω : Finset E) :
    i.restrict (ω.map i.edge) = ω := by ext e; simp

omit [Fintype V] [Fintype W] [Fintype F] in
theorem Graph.Embedding.restrict_mono (i : G.Embedding H) : Monotone i.restrict :=
  fun _ _ hab _ he => (i.mem_restrict ..).2 (hab ((i.mem_restrict ..).1 he))

private def exteriorSpins (i : G.Embedding H) (η : Finset E) :
    spins H (η.map i.edge) ≃ spins G η × ({x : W // x ∉ Set.range i.vertex} → Bit) where
  toFun s := ⟨⟨fun x => s.val (i.vertex x), fun e he => by
    have hs := s.property (i.edge e) (Finset.mem_map_of_mem i.edge he)
    rw [i.src_eq, i.dst_eq] at hs
    exact hs⟩, fun x => s.val x⟩
  invFun t := ⟨fun x =>
    if h : x ∈ Set.range i.vertex then t.1.val (Classical.choose h) else t.2 ⟨x, h⟩, by
      intro f hf
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hf
      rw [i.src_eq, i.dst_eq]
      have evalAt (x : V) :
          (if h : i.vertex x ∈ Set.range i.vertex then t.1.val (Classical.choose h)
            else t.2 ⟨i.vertex x, h⟩) = t.1.val x := by
        let hx : i.vertex x ∈ Set.range i.vertex := ⟨x, rfl⟩
        rw [dite_eq_left hx, i.vertex.injective (Classical.choose_spec hx)]
      exact (evalAt _).trans ((t.1.property e he).trans (evalAt _).symm)⟩
  left_inv s := by
    apply Subtype.ext
    funext x
    by_cases h : x ∈ Set.range i.vertex
    · dsimp
      rw [dite_eq_left h, Classical.choose_spec h]
    · dsimp
      rw [dite_eq_right h]
  right_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      funext x
      dsimp
      let hx : i.vertex x ∈ Set.range i.vertex := ⟨x, rfl⟩
      rw [dite_eq_left hx, i.vertex.injective (Classical.choose_spec hx)]
    · funext x
      dsimp
      rw [dite_eq_right x.property]

private theorem spin_card {V' E' : Type*} [Fintype V'] (K : Graph V' E') (ω : Finset E') :
    Nat.card (spins K ω) = 2 ^ clusters K ω := by
  rw [Module.natCard_eq_pow_finrank (K := Bit), Nat.card_zmod, spin_dimension]

omit [Fintype E] [Fintype F] in
private theorem spin_card_factor (i : G.Embedding H) (η : Finset E) :
    (2 : ℝ) ^ clusters H (η.map i.edge) =
      (2 : ℝ) ^ Nat.card {x : W // x ∉ Set.range i.vertex} * 2 ^ clusters G η := by
  have h := Nat.card_congr (exteriorSpins i η)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod,
    spin_card H (η.map i.edge), spin_card G η, mul_comm] at h
  exact_mod_cast h

/-- Parameters on the larger graph after forcing every exterior edge closed. -/
def Graph.Embedding.closedParameter (i : G.Embedding H) (p : F → ℝ) (f : F) : ℝ :=
  if f ∈ Set.range i.edge then p f else 0

private theorem closed_weight (i : G.Embedding H) (p : F → ℝ) (η : Finset E) :
    weight H (i.closedParameter p) (η.map i.edge) =
      (2 : ℝ) ^ Nat.card {x : W // x ∉ Set.range i.vertex} * weight G (p ∘ i.edge) η := by
  unfold weight
  rw [spin_card_factor, mul_assoc]
  apply congrArg (fun z => (2 : ℝ) ^ Nat.card {x : W // x ∉ Set.range i.vertex} *
    ((2 : ℝ) ^ clusters G η * z))
  symm
  apply Fintype.prod_of_injective i.edge i.edge.injective
  · intro f hf
    have hmem : f ∉ η.map i.edge := by
      intro h
      obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h
      exact hf ⟨e, rfl⟩
    simp [bondFactor, Graph.Embedding.closedParameter, hf, hmem]
  · intro e
    have h : i.edge e ∈ Set.range i.edge := ⟨e, rfl⟩
    simp [bondFactor, Graph.Embedding.closedParameter, h]

omit [Fintype V] [Fintype W] in
private theorem closed_weight_eq_zero (i : G.Embedding H) (p : F → ℝ) (ω : Finset F)
    (hω : ω ∉ Set.range (Finset.map i.edge)) : weight H (i.closedParameter p) ω = 0 := by
  have hex : ∃ f ∈ ω, f ∉ Set.range i.edge := by
    by_contra! h
    apply hω
    refine ⟨i.restrict ω, ?_⟩
    ext f
    constructor
    · rintro hf
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hf
      exact (i.mem_restrict ..).1 he
    · intro hf
      obtain ⟨e, rfl⟩ := h f hf
      exact Finset.mem_map_of_mem _ ((i.mem_restrict ..).2 hf)
  obtain ⟨f, hf, he⟩ := hex
  have hz : bondFactor (i.closedParameter p) ω f = 0 := by
    simp [bondFactor, Graph.Embedding.closedParameter, hf, he]
  rw [weight, Finset.prod_eq_zero (Finset.mem_univ f) hz, mul_zero]

private theorem closed_partition (i : G.Embedding H) (p : F → ℝ) :
    partition H (i.closedParameter p) =
      (2 : ℝ) ^ Nat.card {x : W // x ∉ Set.range i.vertex} * partition G (p ∘ i.edge) := by
  unfold partition
  rw [Finset.mul_sum]
  simp_rw [← closed_weight i p]
  symm
  exact Fintype.sum_of_injective (Finset.map i.edge) (Finset.map_injective i.edge) _ _
    (closed_weight_eq_zero i p) (fun _ => rfl)

/-- The FK event on the restricted configuration under deterministically closed
exterior edges is exactly the corresponding free subgraph event. -/
theorem graphEvent_closed_restrict (i : G.Embedding H) (p : F → ℝ) (B : Finset E → Prop) :
    graphEvent H (i.closedParameter p) (B ∘ i.restrict) = graphEvent G (p ∘ i.edge) B := by
  unfold graphEvent
  symm
  apply Fintype.sum_of_injective (Finset.map i.edge) (Finset.map_injective i.edge)
  · intro ω hω
    simp [graphLaw, closed_weight_eq_zero i p ω hω]
  · intro η
    simp only [Function.comp_apply, Graph.Embedding.restrict_map, graphLaw, closed_weight,
      closed_partition, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^
        Nat.card {x : W // x ∉ Set.range i.vertex} ≠ 0)]

/-- The restriction of the larger free FK law dominates the free law on the
embedded graph. The comparison uses the already proved FK parameter monotonicity. -/
theorem graphEvent_restrict_ge (i : G.Embedding H) {p : F → ℝ} (hp : admissible p)
    (B : Finset E → Prop) (hB : ∀ a b, a ⊆ b → B a → B b) :
    graphEvent G (p ∘ i.edge) B ≤ graphEvent H p (B ∘ i.restrict) := by
  rw [← graphEvent_closed_restrict i p]
  have hc : admissible (i.closedParameter p) := by
    intro f
    by_cases h : f ∈ Set.range i.edge
    · simpa [Graph.Embedding.closedParameter, h] using hp f
    · simp [Graph.Embedding.closedParameter, h]
  apply fk_monotone H hc hp
  · intro f
    by_cases h : f ∈ Set.range i.edge
    · simp [Graph.Embedding.closedParameter, h]
    · simpa [Graph.Embedding.closedParameter, h] using (hp f).1
  · exact fun a b hab => hB _ _ (i.restrict_mono hab)

omit [Fintype V] in
theorem graphEvent_mono_event (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    {A B : Finset E → Prop} (h : ∀ ω, A ω → B ω) : graphEvent G p A ≤ graphEvent G p B := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω
  · rw [ite_eq_left ha, ite_eq_left (h ω ha)]
  · rw [ite_eq_right ha]
    split
    · exact graphLaw_nonneg G hp ω
    · exact le_rfl

omit [Fintype V] in
theorem graphEvent_compl (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (A : Finset E → Prop) :
    graphEvent G p (fun ω => ¬ A ω) = 1 - graphEvent G p A := by
  apply eq_sub_of_add_eq
  unfold graphEvent
  rw [← Finset.sum_add_distrib, ← graphLaw_sum G hp]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : A ω <;> simp [h]

end
end PaperA.FK
-/
-- P1 END PaperA.FKSubgraph

-- P1 SOURCE PaperA.PauliSlabNetworkEvent block
/-
module

public import PaperA.PauliSlabAxisFrame

/-! The cubical good-network event is exactly connectivity in the original
open slab graph restricted to the specified tubes. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Slab
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabGibbs PaperA.PauliSlabFilling
open PaperA.PauliSlabPotential PaperA.SlabNetworkFilms

variable {L k : ℕ} [NeZero L]

def framedVertexWord {j : SlabDirection} {B : SlabBlock L k}
    (v : SlabVertex j B) : Word L 4 :=
  (axisWordEquiv (slabAxisFrame j)).symm (vertexWord v)

private theorem framedVertexWord_injective (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) :
    Function.Injective (framedVertexWord (j := j) (B := B)) := by
  intro p q hpq
  have h := (axisWordEquiv (L := L) (slabAxisFrame j)).symm.injective hpq
  apply Subtype.ext
  simpa only [vertexWord_eq_native hL, base_native] using congrArg baseOf h

private theorem framedVertexWord_degree (hL : 5 ≤ L) {j : SlabDirection} {B : SlabBlock L k}
    (p : SlabVertex j B) : degree (framedVertexWord p) = 0 := by
  rw [framedVertexWord, axisWordEquiv_symm, axisWordEquiv_degree, vertexWord_eq_native hL,
    degree_dirs, dirs_native, Finset.card_empty]

private theorem framedEdgeCode_boundary (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (a : SlabInternalEdge k j B) :
    d 4 (atom (framedEdgeCode hL j B a)) =
      atom (framedVertexWord ((slabGraph j B).src a)) + atom (framedVertexWord ((slabGraph j B).dst a)) := by
  let e := axisWordEquiv (L := L) (slabAxisFrame j)
  change d 4 (atom (e.symm (edgeWord a))) =
    atom (e.symm (vertexWord ((slabGraph j B).src a))) + atom (e.symm (vertexWord ((slabGraph j B).dst a)))
  rw [← recode_atom, axisWordEquiv_symm, ← axisWordEquiv_d, d_edgeWord j B, map_add]
  simp only [recode_atom, ← axisWordEquiv_symm]

private theorem slabGraph_src_ne_dst (j : SlabDirection) (B : SlabBlock L k)
    (e : SlabInternalEdge k j B) : (slabGraph j B).src e ≠ (slabGraph j B).dst e := by
  intro h
  let b := edgeBond e
  have hb : spans b.val.shape b.val.axis := ((b.property b.val.axis).2.1 rfl).1
  apply hb
  exact congrArg (fun v : SlabVertex j B => v.val b.val.axis) h

private theorem endpoints_of_atom_sum {A : Type*} {p q x y : A} (hpq : p ≠ q)
    (h : atom p + atom q = atom x + atom y) :
    (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  have hinj : Function.Injective (atom : A → Chain A) :=
    Finsupp.single_left_injective (one_ne_zero : (1 : ZMod 2) ≠ 0)
  by_cases hx : x = p
  · subst x
    exact Or.inl ⟨rfl, (hinj (add_left_cancel h)).symm⟩
  · have hy : y = p := by
      by_contra hy
      have hzero := congrArg (fun c : Chain A => c p) h
      simp [Finsupp.add_apply, atom, hpq, Ne.symm hx, Ne.symm hy] at hzero
    subst y
    rw [add_comm (atom x) (atom p)] at h
    exact Or.inr ⟨(hinj (add_left_cancel h)).symm, rfl⟩

/-- A step along an actual open edge contained in the indicated scan tube,
in either orientation. -/
def slabTubeStep (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (U : Fin 4 → Arc L) (ω : Finset (SlabInternalEdge k j B))
    (p q : SlabVertex j B) : Prop :=
  ∃ a ∈ ω, insideWord U (framedEdgeCode hL j B a) ∧
    ((slabGraph j B).src a = p ∧ (slabGraph j B).dst a = q ∨
      (slabGraph j B).dst a = p ∧ (slabGraph j B).src a = q)

theorem openTubePath_iff_slabConnected (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (U : Fin 4 → Arc L)
    (ω : Finset (SlabInternalEdge k j B)) (p q : SlabVertex j B) :
    OpenTubePath U (framedEdgeWords hL j B ω) (framedVertexWord p) (framedVertexWord q) ↔
      Relation.ReflTransGen (slabTubeStep hL j B U ω) p q := by
  constructor
  · suffices h : ∀ {x y : Word L 4}, OpenTubePath U (framedEdgeWords hL j B ω) x y →
        ∀ {u v : SlabVertex j B}, framedVertexWord u = x → framedVertexWord v = y →
          Relation.ReflTransGen (slabTubeStep hL j B U ω) u v from fun h' => h h' rfl rfl
    intro x y path
    induction path with
    | nil x =>
      intro u v hu hv
      have huv := framedVertexWord_injective hL j B (hu.trans hv.symm)
      subst v
      exact .refl
    | @cons x y z e he heTube _ hd _ ih =>
      intro u v hu hv
      obtain ⟨a, ha, rfl⟩ := he
      rw [framedEdgeCode_boundary hL j B] at hd
      have hne := (framedVertexWord_injective hL j B).ne (slabGraph_src_ne_dst j B a)
      rcases endpoints_of_atom_sum hne hd with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Relation.ReflTransGen.head
          ⟨a, ha, heTube, Or.inl ⟨framedVertexWord_injective hL j B (hx.symm.trans hu.symm), rfl⟩⟩
          (ih hy.symm hv)
      · exact Relation.ReflTransGen.head
          ⟨a, ha, heTube, Or.inr ⟨framedVertexWord_injective hL j B (hx.symm.trans hu.symm), rfl⟩⟩
          (ih hy.symm hv)
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .nil _
    | @head u v huv _ ih =>
      obtain ⟨a, ha, haTube, hends⟩ := huv
      have hdeg : degree (framedEdgeCode hL j B a) = 1 := by
        change degree ((axisWordEquiv (slabAxisFrame j)).symm (edgeWord a)) = 1
        rw [axisWordEquiv_symm, axisWordEquiv_degree]
        exact (edgeWord_inside hL j B hk hsize a).2
      have hd := framedEdgeCode_boundary hL j B a
      refine OpenTubePath.cons (e := framedEdgeCode hL j B a) ?_ haTube hdeg ?_ ih
      · exact ⟨a, ha, rfl⟩
      rcases hends with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · rwa [hs, ht] at hd
      · rw [hs, ht, add_comm] at hd
        exact hd

private theorem exists_framedVertexWord (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (x : Word L 4) (hx : degree x = 0)
    (hin : insideProduct (slabProduct j B hk hsize) (axisWordEquiv (slabAxisFrame j) x)) :
    ∃ p : SlabVertex j B, framedVertexWord p = x := by
  let z := axisWordEquiv (slabAxisFrame j) x
  have hz : degree z = 0 := (axisWordEquiv_degree _ _).trans hx
  obtain ⟨p, hp⟩ := exists_vertexWord hL j B hk hsize hin hz
  exact ⟨p, (congrArg (axisWordEquiv (slabAxisFrame j)).symm hp).trans
    ((axisWordEquiv (slabAxisFrame j)).symm_apply_apply x)⟩

/-- The good network from Appendix I, stated directly with physical
vertices and open-edge connectivity in each tube. -/
def physicalSlabGraphGood (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    (ω : Finset (SlabInternalEdge k j B)) : Prop :=
  letI : NeZero (L / r) := ⟨(Nat.div_pos (by omega) hr).ne'⟩
  let m := ScanMesh.atSpacing L r hr hmesh
  let T := slabScanArcs B hk hsize
  ∃ x : CoarseVertex (L / r) → SlabVertex j B,
    (∀ v, insideWord (m.zone T v) (framedVertexWord (x v))) ∧
    ∀ e, Relation.ReflTransGen (slabTubeStep hL j B (m.tube T e) ω) (x (edgeStart e)) (x (edgeEnd e))

theorem physicalSlabGood_iff_graphGood (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    (ω : Finset (SlabInternalEdge k j B)) :
    physicalSlabGood hL j B hk hsize r hr hmesh ω ↔ physicalSlabGraphGood hL j B hk hsize r hr hmesh ω := by
  let : NeZero (L / r) := ⟨(Nat.div_pos (by omega) hr).ne'⟩
  let m := ScanMesh.atSpacing L r hr hmesh
  let T := slabScanArcs B hk hsize
  constructor
  · rintro ⟨x, hx, hp⟩
    have hex (v : CoarseVertex (L / r)) : ∃ p : SlabVertex j B, framedVertexWord p = x v := by
      apply exists_framedVertexWord hL j B hk hsize _ (hx v).2
      apply scanPatch_inside_physical m j B hk hsize v
      exact m.tube_inside_patch T v 0 (x v) (m.zone_start_inside_tube T (.inl v) (hx v).1)
    choose y hy using hex
    refine ⟨y, fun v => (hy v).symm ▸ (hx v).1, fun e => ?_⟩
    apply (openTubePath_iff_slabConnected hL j B hk hsize (m.tube T e) ω _ _).mp
    rw [hy, hy]
    exact hp e
  · rintro ⟨x, hx, hp⟩
    exact ⟨fun v => framedVertexWord (x v), fun v => ⟨hx v, framedVertexWord_degree hL (x v)⟩,
      fun e => (openTubePath_iff_slabConnected hL j B hk hsize (m.tube T e) ω _ _).mpr (hp e)⟩

/-- Opening more edges preserves the witnesses in the physical graph. -/
theorem physicalSlabGraphGood_mono (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    {a b : Finset (SlabInternalEdge k j B)} (hab : a ⊆ b)
    (ha : physicalSlabGraphGood hL j B hk hsize r hr hmesh a) :
    physicalSlabGraphGood hL j B hk hsize r hr hmesh b := by
  obtain ⟨x, hx, hp⟩ := ha
  refine ⟨x, hx, fun e => Relation.ReflTransGen.mono ?_ _ _ (hp e)⟩
  rintro p q ⟨c, hc, hU, hends⟩
  exact ⟨c, hab hc, hU, hends⟩

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.PauliSlabNetworkEvent

-- P1 SOURCE PaperA.PhysicalCells block
/-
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

/-- The two endpoint contributions from the active coordinate of a word. -/
def endTerms (t : Axis → Tile L) (i : Axis) : Chain (Word L 4) :=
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

/-- The boundary is the sum of endpoint terms over the four axes. -/
theorem d_four (t : Axis → Tile L) : d 4 (atom (four t)) = ∑ i, endTerms t i := by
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
-/
-- P1 END PaperA.PhysicalCells

-- P1 SOURCE PaperA.SlabNetworkFilms block
/-
module

public import PaperA.BoxHomotopy
import Mathlib.Algebra.BigOperators.Fin

/-! Fill the edge cycles of an open coarse network and assemble the films.
Coarse coordinates are periodic, so shared fillings cancel also across the seam. -/

@[expose] public section
namespace PaperA.SlabNetworkFilms

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid
open Tile

abbrev CoarseVertex (n : ℕ) := Fin n × Fin n

/-- A horizontal or vertical edge indexed by its positively oriented start. -/
abbrev CoarseEdge (n : ℕ) := CoarseVertex n ⊕ CoarseVertex n

variable {L n : ℕ} [NeZero L] [NeZero n]

def stepX : CoarseVertex n ≃ CoarseVertex n :=
  (Equiv.addRight (1 : Fin n)).prodCongr (Equiv.refl _)

def stepY : CoarseVertex n ≃ CoarseVertex n :=
  (Equiv.refl _).prodCongr (Equiv.addRight (1 : Fin n))

def edgeStart (e : CoarseEdge n) : CoarseVertex n := e.elim id id

def edgeEnd (e : CoarseEdge n) : CoarseVertex n := e.elim stepX stepY

/-- The two horizontal and two vertical sides of the cell rooted at v. -/
def cellSides (v : CoarseVertex n) (i : Fin 4) : CoarseEdge n :=
  match i.val with
  | 0 => .inl v
  | 1 => .inl (stepY v)
  | 2 => .inr v
  | _ => .inr (stepX v)

def sumCellSides {M : Type*} [AddCommMonoid M] (a : CoarseEdge n → M) (v : CoarseVertex n) : M :=
  ∑ i : Fin 4, a (cellSides v i)

private theorem sumCellSides_eq {M : Type*} [AddCommMonoid M] (a : CoarseEdge n → M)
    (v : CoarseVertex n) :
    sumCellSides a v = a (.inl v) + a (.inl (stepY v)) + a (.inr v) + a (.inr (stepX v)) := by
  rw [sumCellSides, Fin.sum_univ_four]
  rfl

private theorem sumCellSides_add {M : Type*} [AddCommMonoid M] (a b : CoarseEdge n → M)
    (v : CoarseVertex n) :
    sumCellSides (fun e => a e + b e) v = sumCellSides a v + sumCellSides b v := by
  simp only [sumCellSides, Finset.sum_add_distrib]

private theorem sumCellSides_endpoints {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (a : CoarseVertex n → M) (v : CoarseVertex n) :
    sumCellSides (fun e => a (edgeStart e) + a (edgeEnd e)) v = 0 := by
  simp only [sumCellSides_eq, edgeStart, edgeEnd, Sum.elim_inl, Sum.elim_inr, id_eq]
  have hcomm : stepX (stepY v) = stepY (stepX v) := rfl
  rw [hcomm]
  calc
    _ = (a v + a v) + (a (stepX v) + a (stepX v)) +
        ((a (stepY v) + a (stepY v)) + (a (stepY (stepX v)) + a (stepY (stepX v)))) := by ac_rfl
    _ = 0 := by simp only [ZModModule.add_self]

/-- Summing over the entire periodic mesh counts each horizontal or vertical
edge twice by cyclic reindexing. -/
theorem sum_sumCellSides {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (a : CoarseEdge n → M) :
    (∑ v : CoarseVertex n, sumCellSides a v) = 0 := by
  simp only [sumCellSides_eq, Finset.sum_add_distrib]
  rw [Equiv.sum_comp stepY (fun v => a (.inl v)), Equiv.sum_comp stepX (fun v => a (.inr v)),
    ZModModule.add_self, zero_add, ZModModule.add_self]

abbrev SlabChain (L : ℕ) := Chain (Word L 4)

/-- Path data with the prescribed endpoints on a fixed good edge field. -/
structure NetworkPaths (L n : ℕ) [NeZero L] [NeZero n] where
  chosenVertex : CoarseVertex n → Word L 4
  rootVertex : CoarseVertex n → Word L 4
  openPath : CoarseEdge n → SlabChain L
  straightPath : CoarseEdge n → SlabChain L
  connector : CoarseVertex n → SlabChain L
  openPath_boundary : ∀ e, d 4 (openPath e) =
    atom (chosenVertex (edgeStart e)) + atom (chosenVertex (edgeEnd e))
  straightPath_boundary : ∀ e, d 4 (straightPath e) =
    atom (rootVertex (edgeStart e)) + atom (rootVertex (edgeEnd e))
  connector_boundary : ∀ v, d 4 (connector v) = atom (rootVertex v) + atom (chosenVertex v)

def edgeCycle (P : NetworkPaths L n) (e : CoarseEdge n) : SlabChain L :=
  P.openPath e + P.straightPath e + (P.connector (edgeStart e) + P.connector (edgeEnd e))

theorem edgeCycle_mem_tube (P : NetworkPaths L n) (e : CoarseEdge n) (tube : Fin 4 → Arc L)
    (hopen : P.openPath e ∈ localChains tube 1) (hstraight : P.straightPath e ∈ localChains tube 1)
    (hstart : P.connector (edgeStart e) ∈ localChains tube 1)
    (hend : P.connector (edgeEnd e) ∈ localChains tube 1) :
    edgeCycle P e ∈ localChains tube 1 :=
  Submodule.add_mem _ (Submodule.add_mem _ hopen hstraight) (Submodule.add_mem _ hstart hend)

theorem edgeCycle_closed (P : NetworkPaths L n) (e : CoarseEdge n) :
    d 4 (edgeCycle P e) = 0 := by
  simp only [edgeCycle, map_add, P.openPath_boundary, P.straightPath_boundary, P.connector_boundary]
  calc
    _ = (atom (P.chosenVertex (edgeStart e)) + atom (P.chosenVertex (edgeStart e))) +
        (atom (P.chosenVertex (edgeEnd e)) + atom (P.chosenVertex (edgeEnd e))) +
        ((atom (P.rootVertex (edgeStart e)) + atom (P.rootVertex (edgeStart e))) +
        (atom (P.rootVertex (edgeEnd e)) + atom (P.rootVertex (edgeEnd e)))) := by ac_rfl
    _ = 0 := by simp only [ZModModule.add_self]

/-- Use the same explicit box contraction on both sides of each coarse edge. -/
def edgeFilling (P : NetworkPaths L n) (tube : CoarseEdge n → Fin 4 → Arc L)
    (e : CoarseEdge n) : SlabChain L :=
  cone (tube e) (edgeCycle P e)

theorem edgeFilling_spec (P : NetworkPaths L n) (tube : CoarseEdge n → Fin 4 → Arc L)
    (e : CoarseEdge n) (he : edgeCycle P e ∈ localChains (tube e) 1) :
    edgeFilling P tube e ∈ localChains (tube e) 2 ∧ d 4 (edgeFilling P tube e) = edgeCycle P e :=
  box_exact (tube e) (by decide : 0 < 1) (edgeCycle P e) he (edgeCycle_closed P e)

def film (P : NetworkPaths L n) (tube : CoarseEdge n → Fin 4 → Arc L)
    (rectangle : CoarseVertex n → SlabChain L) (v : CoarseVertex n) : SlabChain L :=
  rectangle v + sumCellSides (edgeFilling P tube) v

theorem film_mem_patch (P : NetworkPaths L n) (tube : CoarseEdge n → Fin 4 → Arc L)
    (rectangle : CoarseVertex n → SlabChain L) (v : CoarseVertex n) (patch : Fin 4 → Arc L)
    (hcycle : ∀ e, edgeCycle P e ∈ localChains (tube e) 1)
    (hrectangle : rectangle v ∈ localChains patch 2)
    (htube : ∀ i w, insideWord (tube (cellSides v i)) w → insideWord patch w) :
    film P tube rectangle v ∈ localChains patch 2 := by
  apply Submodule.add_mem _ hrectangle
  apply Submodule.sum_mem
  intro i _ w hw
  obtain ⟨hin, hdeg⟩ := (edgeFilling_spec P tube (cellSides v i) (hcycle _)).1 hw
  exact ⟨htube i w hin, hdeg⟩

/-- The film boundary consists exactly of the four selected open paths.
Reference sides cancel in pairs and connectors cancel at their vertices. -/
theorem film_boundary (P : NetworkPaths L n) (tube : CoarseEdge n → Fin 4 → Arc L)
    (rectangle : CoarseVertex n → SlabChain L) (v : CoarseVertex n)
    (hcycle : ∀ e, edgeCycle P e ∈ localChains (tube e) 1)
    (hrectangle : d 4 (rectangle v) = sumCellSides P.straightPath v) :
    d 4 (film P tube rectangle v) = sumCellSides P.openPath v := by
  have hfill := fun e => (edgeFilling_spec P tube e (hcycle e)).2
  have hc : d 4 (sumCellSides (edgeFilling P tube) v) = sumCellSides (edgeCycle P) v := by
    simp only [sumCellSides, map_sum, hfill]
  rw [film, map_add, hrectangle, hc]
  change sumCellSides P.straightPath v +
      sumCellSides (fun e => P.openPath e + P.straightPath e +
        (P.connector (edgeStart e) + P.connector (edgeEnd e))) v = _
  rw [sumCellSides_add, sumCellSides_add, sumCellSides_endpoints, add_zero]
  rw [add_left_comm, ZModModule.add_self, add_zero]

/-- Along the full coarse torus the shared fillings cancel as chains. -/
theorem sum_films (P : NetworkPaths L n) (tube : CoarseEdge n → Fin 4 → Arc L)
    (rectangle : CoarseVertex n → SlabChain L) :
    (∑ v, film P tube rectangle v) = ∑ v, rectangle v := by
  simp only [film, Finset.sum_add_distrib, sum_sumCellSides, add_zero]

/-- Every collection of completed films has boundary supported in the old
edge field when each selected path is open in that field. -/
theorem completed_films_boundary_supported (P : NetworkPaths L n) (tube : CoarseEdge n → Fin 4 → Arc L)
    (rectangle : CoarseVertex n → SlabChain L) (cells : Finset (CoarseVertex n)) (ω : Set (Word L 4))
    (hcycle : ∀ e, edgeCycle P e ∈ localChains (tube e) 1)
    (hrectangle : ∀ v, d 4 (rectangle v) = sumCellSides P.straightPath v)
    (hopen : ∀ e, (↑(P.openPath e).support : Set (Word L 4)) ⊆ ω) :
    (↑(d 4 (∑ v ∈ cells, film P tube rectangle v)).support : Set (Word L 4)) ⊆ ω := by
  rw [map_sum]
  simp_rw [film_boundary P tube rectangle _ hcycle (hrectangle _)]
  apply Submodule.sum_mem (Finsupp.supported (ZMod 2) (ZMod 2) ω)
  intro v _
  apply Submodule.sum_mem (Finsupp.supported (ZMod 2) (ZMod 2) ω)
  exact fun i _ => hopen (cellSides v i)

/-- Cut positions on one tangent circle, with both ends of a full period. -/
structure CirclePartition (L n : ℕ) where
  cut : ℕ → ℕ
  cut_zero : cut 0 = 0
  cut_last : cut n = L
  cut_le_next : ∀ i < n, cut i ≤ cut (i + 1)

namespace CirclePartition

/-- The paper's mesh, ending the last interval at L even when r does not divide L. -/
def atSpacing (L r : ℕ) (hn : 0 < L / r) : CirclePartition L (L / r) where
  cut i := if i < L / r then i * r else L
  cut_zero := by simp [hn]
  cut_last := by simp
  cut_le_next i hi := by
    rw [ite_eq_left hi]
    split
    · exact Nat.mul_le_mul_right r (Nat.le_succ i)
    · exact (Nat.mul_le_mul_right r hi.le).trans (Nat.div_mul_le_self L r)

def start (C : CirclePartition L n) (i : Fin n) : Fin L := (C.cut i.val : Fin L)

def width (C : CirclePartition L n) (i : Fin n) : ℕ := C.cut (i.val + 1) - C.cut i.val

theorem start_add_width (C : CirclePartition L n) (i : Fin n) :
    C.start i + (C.width i : Fin L) = C.start (i + 1) := by
  have hcut := C.cut_le_next i.val i.isLt
  have hlen : C.cut i.val + C.width i = C.cut (i.val + 1) := by
    unfold width
    omega
  change (C.cut i.val : Fin L) + (C.width i : Fin L) = (C.cut (i + 1).val : Fin L)
  rw [← Nat.cast_add, hlen]
  by_cases h : i.val + 1 < n
  · rw [Fin.val_add_one_of_lt' h]
  · have hlast : i.val + 1 = n := by omega
    have hwrap : i + 1 = 0 := by
      have he := congrArg (fun z : ℕ => (z : Fin n)) hlast
      simpa using he
    rw [hlast, hwrap, Fin.val_zero, C.cut_zero, C.cut_last]
    simp

omit [NeZero n] in
private theorem sweep_append {m : ℕ} (o : Fin L) (a b : ℕ) (c : Chain (Word L m)) :
    sweep o (a + b) c = sweep o a c + sweep (o + (a : Fin L)) b c := by
  simp only [sweep, LinearMap.sum_apply]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_add, add_assoc]

omit [NeZero n] in
private theorem sum_cutSweeps {m : ℕ} (C : CirclePartition L n) (i : ℕ) (hi : i ≤ n)
    (c : Chain (Word L m)) :
    (∑ j ∈ Finset.range i, sweep (C.cut j : Fin L) (C.cut (j + 1) - C.cut j) c) =
      sweep 0 (C.cut i) c := by
  induction i with
  | zero => simp [C.cut_zero, sweep]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hi)]
    have hlen : C.cut i + (C.cut (i + 1) - C.cut i) = C.cut (i + 1) :=
      Nat.add_sub_of_le (C.cut_le_next i (Nat.lt_of_succ_le hi))
    conv_rhs => rw [← hlen, sweep_append, zero_add]

omit [NeZero n] in
theorem sum_sweeps {m : ℕ} (C : CirclePartition L n) (c : Chain (Word L m)) :
    (∑ i : Fin n, sweep (C.start i) (C.width i) c) = sweep 0 L c := by
  change (∑ i : Fin n, sweep (C.cut i.val : Fin L) (C.cut (i.val + 1) - C.cut i.val) c) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun j => sweep (C.cut j : Fin L) (C.cut (j + 1) - C.cut j) c) n,
    sum_cutSweeps C n le_rfl, C.cut_last]

/-- Reference segment of an edge in the plane with the chosen transverse chain. -/
def straightPath (C : CirclePartition L n) (root : Chain (Word L 2)) (e : CoarseEdge n) : SlabChain L :=
  e.elim
    (fun v => sweep (C.start v.1) (C.width v.1) (cons (vertex (C.start v.2)) root))
    (fun v => cons (vertex (C.start v.1)) (sweep (C.start v.2) (C.width v.2) root))

def rectangle (C : CirclePartition L n) (root : Chain (Word L 2)) (v : CoarseVertex n) : SlabChain L :=
  sweep (C.start v.1) (C.width v.1) (sweep (C.start v.2) (C.width v.2) root)

/-- A tiled rectangle has the four actual reference chains as its boundary. -/
theorem rectangle_boundary (C : CirclePartition L n) (root : Chain (Word L 2))
    (hroot : d 2 root = 0) (v : CoarseVertex n) :
    d 4 (C.rectangle root v) = sumCellSides (C.straightPath root) v := by
  simp only [rectangle, d_sweep (n := 3), d_sweep (n := 2), hroot,
    map_zero, zero_add, map_add, C.start_add_width,
    sumCellSides_eq, straightPath, Sum.elim_inl, Sum.elim_inr]
  change _ = _ + sweep (C.start v.1) (C.width v.1) (cons (vertex (C.start (v.2 + 1))) root) +
    _ + cons (vertex (C.start (v.1 + 1))) (sweep (C.start v.2) (C.width v.2) root)
  rfl

omit [NeZero n] in
/-- The reference rectangles tile the full tangent sheet as a chain. -/
theorem sum_rectangles (C : CirclePartition L n) (root : Chain (Word L 2)) :
    (∑ v, C.rectangle root v) = sweep (0 : Fin L) L (sweep 0 L root) := by
  rw [Fintype.sum_prod_type]
  simp only [rectangle, ← map_sum, C.sum_sweeps]

end CirclePartition

/-- For the paper's reference mesh, the assembled films sum to the full tangent sheet. -/
theorem sum_films_eq_sheet (P : NetworkPaths L n) (tube : CoarseEdge n → Fin 4 → Arc L)
    (C : CirclePartition L n) (root : Chain (Word L 2)) :
    (∑ v, film P tube (C.rectangle root) v) = sweep (0 : Fin L) L (sweep 0 L root) := by
  rw [sum_films, C.sum_rectangles]

/-- The two film identities for the reference mesh and selected open paths. -/
theorem reference_film_identities (P : NetworkPaths L n) (tube : CoarseEdge n → Fin 4 → Arc L)
    (C : CirclePartition L n) (root : Chain (Word L 2)) (hroot : d 2 root = 0)
    (hstraight : P.straightPath = C.straightPath root)
    (hcycle : ∀ e, edgeCycle P e ∈ localChains (tube e) 1) :
    (∀ v, d 4 (film P tube (C.rectangle root) v) = sumCellSides P.openPath v) ∧
      (∑ v, film P tube (C.rectangle root) v) = sweep (0 : Fin L) L (sweep 0 L root) := by
  refine ⟨fun v => film_boundary P tube _ v hcycle ?_, sum_films_eq_sheet P tube C root⟩
  rw [hstraight]
  exact C.rectangle_boundary root hroot v

end
end PaperA.SlabNetworkFilms
-/
-- P1 END PaperA.SlabNetworkFilms
