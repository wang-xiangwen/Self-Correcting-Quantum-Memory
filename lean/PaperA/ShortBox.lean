module
public import PaperA
public import PaperA.Cubical
public import Mathlib.Algebra.Group.Fin.Basic

/-! The four-dimensional short-box filling theorem of Appendix A.
All coordinates, including the box origins, are actual vertices of the cycle. -/

@[expose] public section
namespace PaperA.Cubical
noncomputable section
open scoped Classical

variable {L : ℕ} [NeZero L]

/-- Undirected unit edges of the physical coordinate circle. -/
def neighbors (x y : Fin L) : Prop := x + 1 = y ∨ y + 1 = x

private theorem neighbors_swap {x y : Fin L} (h : neighbors x y) : neighbors y x :=
  h.symm

structure ShortBox (L : ℕ) where
  origin : Axis → Fin L
  width : Axis → ℕ
  short : ∀ i, 2 * width i < L

namespace ShortBox
variable (B : ShortBox L)

def inside (i : Axis) (x : Fin L) : Prop := (x - B.origin i).val ≤ B.width i

def atZero (i : Axis) (z : Fin L) : Fin L :=
  ⟨retractCoord (B.width i) z.val, by
    have := retract_mem (B.width i) z.val
    have := B.short i
    omega⟩

def retract (i : Axis) (x : Fin L) : Fin L :=
  B.atZero i (x - B.origin i) + B.origin i

theorem retract_inside (i : Axis) (x : Fin L) : B.inside i (B.retract i x) := by
  simpa [inside, retract, atZero] using retract_mem (B.width i) (x - B.origin i).val

theorem retract_eq (i : Axis) (x : Fin L) (h : B.inside i x) : B.retract i x = x := by
  have hz : B.atZero i (x - B.origin i) = x - B.origin i :=
    Fin.ext (retract_fixes _ _ h)
  simp [retract, hz]

private theorem next_val (z : Fin L) : (z + 1).val = nextOnCycle L z.val := by
  cases L with
  | zero => exact Fin.elim0 z
  | succ n =>
    rw [Fin.val_add_one]
    unfold nextOnCycle
    by_cases h : z = Fin.last n
    · subst z; simp
    · have hn : z.val < n := (Fin.lt_last_iff_ne_last.mpr h)
      simp [h, show z.val + 1 < n + 1 by omega]

private theorem succ_of_val {u v : Fin L} (h : u.val + 1 = v.val) : u + 1 = v := by
  apply Fin.ext
  rw [next_val, nextOnCycle, ite_eq_left (by omega : u.val + 1 < L), h]

private theorem adjacent_zero (i : Axis) (z : Fin L) :
    B.atZero i z = B.atZero i (z+1) ∨ neighbors (B.atZero i z) (B.atZero i (z+1)) := by
  have h := retract_cycle_edge L (B.width i) z.val (B.short i) z.isLt
  rw [← next_val z] at h
  change (B.atZero i z).val ≤ (B.atZero i (z+1)).val + 1 ∧
    (B.atZero i (z+1)).val ≤ (B.atZero i z).val + 1 at h
  by_cases he : (B.atZero i z).val = (B.atZero i (z+1)).val
  · exact Or.inl (Fin.ext he)
  · right
    rcases lt_or_gt_of_ne he with hlt | hgt
    · exact Or.inl (succ_of_val (by omega))
    · exact Or.inr (succ_of_val (by omega))

private theorem adjacent_step (i : Axis) (x : Fin L) :
    B.retract i x = B.retract i (x+1) ∨ neighbors (B.retract i x) (B.retract i (x+1)) := by
  have shift : x + 1 - B.origin i = (x - B.origin i) + 1 := by
    simp [sub_eq_add_neg, add_right_comm]
  unfold retract
  rw [shift]
  rcases B.adjacent_zero i (x - B.origin i) with eq | h | h
  · exact Or.inl (congrArg (· + B.origin i) eq)
  · exact Or.inr (Or.inl (by rw [add_right_comm _ (B.origin i), h]))
  · exact Or.inr (Or.inr (by rw [add_right_comm _ (B.origin i), h]))

theorem adjacent_image (i : Axis) {u v : Fin L} (h : neighbors u v) :
    B.retract i u = B.retract i v ∨ neighbors (B.retract i u) (B.retract i v) := by
  rcases h with h | h
  · subst v; exact B.adjacent_step i u
  · subst u
    exact (B.adjacent_step i v).imp Eq.symm neighbors_swap

/-- On the box, a physical edge is an ordinary unit step in the interval
chart, including when the box crosses the original coordinate seam. -/
theorem inside_neighbors_unit_step (hL : 5 ≤ L) (i : Axis) {u v : Fin L}
    (hu : B.inside i u) (hv : B.inside i v) (h : neighbors u v) :
    (u - B.origin i).val + 1 = (v - B.origin i).val ∨
    (v - B.origin i).val + 1 = (u - B.origin i).val := by
  have step (x : Fin L) (hx : B.inside i x) :
      (x - B.origin i).val + 1 = (x + 1 - B.origin i).val := by
    have hs := B.short i
    change (x - B.origin i).val ≤ B.width i at hx
    have interior : (x - B.origin i).val + 1 < L := by omega
    rw [show x + 1 - B.origin i = (x - B.origin i) + 1 by simp [sub_eq_add_neg, add_right_comm],
      next_val, nextOnCycle, ite_eq_left interior]
  rcases h with h | h
  · subst v; exact Or.inl (step u hu)
  · subst u; exact Or.inr (step v hv)

end ShortBox

/-- Sorted endpoints. Each active direction is one genuine torus edge;
all other coordinates are vertices. A face has its two directions in increasing order. -/
def legal (active : Axis → Prop) (s : Shape (Fin L)) : Prop :=
  ∀ i, (s i).1 ≤ (s i).2 ∧
    (active i → spans s i ∧ neighbors (s i).1 (s i).2) ∧
    (¬active i → (s i).1 = (s i).2)

def legalEdge (e : Edge (Fin L)) : Prop := legal (· = e.axis) e.shape
def legalFace (p : Face (Fin L)) : Prop := legal (fun i => i = p.first ∨ i = p.second) p.shape

/-- Standard physical-cell indexing: a base vertex and its positive active directions. -/
def cellShape (active : Axis → Prop) (x : Axis → Fin L) : Shape (Fin L) := fun i =>
  if active i then (min (x i) (x i + 1), max (x i) (x i + 1)) else (x i, x i)

def readAnchor (active : Axis → Prop) (s : Shape (Fin L)) (i : Axis) : Fin L :=
  if active i ∧ (s i).1 + 1 ≠ (s i).2 then (s i).2 else (s i).1

private theorem no_return (hL : 5 ≤ L) (x : Fin L) : x + 1 + 1 ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [ShortBox.next_val] at hv
  unfold nextOnCycle at hv
  split at hv <;> split at hv <;> omega

theorem read_cell (hL : 5 ≤ L) (active : Axis → Prop) (x : Axis → Fin L) :
    readAnchor active (cellShape active x) = x := by
  funext i
  by_cases hi : active i
  · rcases le_total (x i) (x i + 1) with h | h
    · simp [readAnchor, cellShape, hi, min_eq_left h, max_eq_right h]
    · simp [readAnchor, cellShape, hi, min_eq_right h, max_eq_left h, no_return hL]
  · simp [readAnchor, cellShape, hi]

/-- Sorted endpoint pairs count precisely the original (base vertex, directions)
cells, even when a positive side is the edge from L−1 to 0. -/
theorem legal_iff_unique_anchor (hL : 5 ≤ L) (active : Axis → Prop) (s : Shape (Fin L)) :
    legal active s ↔ ∃! x : Axis → Fin L, cellShape active x = s := by
  constructor
  · intro hs
    refine ⟨readAnchor active s, ?_, ?_⟩
    · funext i
      have ord := (hs i).1
      by_cases hi : active i
      · by_cases h : (s i).1 + 1 = (s i).2
        · simp [cellShape, readAnchor, hi, h, min_eq_left ord, max_eq_right ord]
        · have back := ((hs i).2.1 hi).2.resolve_left h
          simp [cellShape, readAnchor, hi, h, back, min_eq_right ord, max_eq_left ord]
      · exact Prod.ext (by simp [cellShape, readAnchor, hi])
          (by simpa [cellShape, readAnchor, hi] using (hs i).2.2 hi)
    · intro x hx
      rw [← hx, read_cell hL]
  · rintro ⟨x,rfl,_⟩ i
    by_cases hi : active i
    · have ne : x i + 1 ≠ x i := fun h => no_return hL (x i) (by rw [h, h])
      rcases le_total (x i) (x i + 1) with h | h
      · simp [cellShape, hi, h, spans, neighbors, ne.symm]
      · simp [cellShape, hi, h, spans, neighbors, ne]
    · simp [cellShape, hi]

def localized (B : ShortBox L) (s : Shape (Fin L)) : Prop :=
  ∀ i, B.inside i (s i).1 ∧ B.inside i (s i).2

namespace ShortBox
variable (B : ShortBox L)

private theorem mapped_inside (s : Shape (Fin L)) : localized B (mapShape B.retract s) := by
  intro i
  rcases le_total (B.retract i (s i).1) (B.retract i (s i).2) with h | h
  · simpa [mapShape, min_eq_left h, max_eq_right h] using
      And.intro (B.retract_inside i (s i).1) (B.retract_inside i (s i).2)
  · simpa [mapShape, min_eq_right h, max_eq_left h] using
      And.intro (B.retract_inside i (s i).2) (B.retract_inside i (s i).1)

private theorem mapped_eq {a : Axis → Prop} {s : Shape (Fin L)} (hs : legal a s)
    (hl : localized B s) : mapShape B.retract s = s := by
  funext i
  simp [mapShape, B.retract_eq _ _ (hl i).1, B.retract_eq _ _ (hl i).2,
    min_eq_left (hs i).1, max_eq_right (hs i).1]

private theorem mapped_legal {a : Axis → Prop} {s : Shape (Fin L)} (hs : legal a s)
    (survives : ∀ i, a i → spans (mapShape B.retract s) i) : legal a (mapShape B.retract s) := by
  intro i
  refine ⟨(min_le_left ..).trans (le_max_left ..), fun ha => ⟨survives i ha, ?_⟩, fun hn => ?_⟩
  · rcases B.adjacent_image i ((hs i).2.1 ha).2 with he | he
    · exact False.elim ((survives i ha) (by simp [mapShape, he]))
    · rcases le_total (B.retract i (s i).1) (B.retract i (s i).2) with h | h
      · simpa [mapShape, min_eq_left h, max_eq_right h] using he
      · simpa [mapShape, min_eq_right h, max_eq_left h] using neighbors_swap he
  · simp [mapShape, (hs i).2.2 hn]

theorem fixes_edges (b : Chain (Edge (Fin L)))
    (hb : ∀ e ∈ b.support, legalEdge e ∧ localized B e.shape) : pushEdges B.retract b = b := by
  apply push_fixed
  · intro e he
    have h := hb e he
    obtain ⟨i,s⟩ := e
    exact congrArg (Edge.mk i) (B.mapped_eq h.1 h.2)
  · intro e he
    exact (((hb e he).1 e.axis).2.1 rfl).1

theorem fixes_faces (c : Chain (Face (Fin L)))
    (hc : ∀ p ∈ c.support, legalFace p ∧ localized B p.shape) : pushFaces B.retract c = c := by
  apply push_fixed
  · intro p hp
    have h := hc p hp
    obtain ⟨i,j,hij,s⟩ := p
    exact congrArg (Face.mk i j hij) (B.mapped_eq h.1 h.2)
  · intro p hp
    have h := (hc p hp).1
    exact ⟨((h p.first).2.1 (Or.inl rfl)).1, ((h p.second).2.1 (Or.inr rfl)).1⟩

theorem projected_faces (c : Chain (Face (Fin L))) (hc : ∀ p ∈ c.support, legalFace p) :
    ∀ q ∈ (pushFaces B.retract c).support, legalFace q ∧ localized B q.shape := by
  intro q hq
  obtain ⟨alive,p,hp,rfl⟩ := push_origin (mapFace B.retract) keepFace c hq
  refine ⟨B.mapped_legal (hc p hp) ?_, B.mapped_inside p.shape⟩
  intro i hi
  rcases hi with rfl | rfl
  · exact alive.1
  · exact alive.2

end ShortBox

def fills (b : Chain (Edge (Fin L))) (c : Chain (Face (Fin L))) : Prop :=
  (∀ p ∈ c.support, legalFace p) ∧ boundary₂ c = b

def fillsInside (B : ShortBox L) (b : Chain (Edge (Fin L))) (c : Chain (Face (Fin L))) : Prop :=
  fills b c ∧ ∀ p ∈ c.support, localized B p.shape

theorem retract_filling (B : ShortBox L) {b : Chain (Edge (Fin L))}
    (hb : ∀ e ∈ b.support, legalEdge e ∧ localized B e.shape)
    {c : Chain (Face (Fin L))} (hc : fills b c) :
    fillsInside B b (pushFaces B.retract c) ∧ (pushFaces B.retract c).support.card ≤ c.support.card := by
  have hq := B.projected_faces c hc.1
  exact ⟨⟨⟨fun q h => (hq q h).1, by rw [boundary₂_push, hc.2, B.fixes_edges b hb]⟩,
    fun q h => (hq q h).2⟩, push_weight _ _ c⟩

def fillingWeights {A : Type*} (P : Chain A → Prop) : Set ℕ :=
  {n | ∃ c, P c ∧ c.support.card = n}

/-- Both minima are attained. The syndrome may be disconnected or zero. -/
theorem minimum_filling_eq (B : ShortBox L) {b : Chain (Edge (Fin L))}
    (hb : ∀ e ∈ b.support, legalEdge e ∧ localized B e.shape)
    (fillable : ∃ c, fills b c) :
    sInf (fillingWeights (fillsInside B b)) = sInf (fillingWeights (fills b)) ∧
    ∃ c, fillsInside B b c ∧ c.support.card = sInf (fillingWeights (fills b)) := by
  obtain ⟨c₀,h₀⟩ := fillable
  have nonempty : (fillingWeights (fills b)).Nonempty := ⟨_, c₀, h₀, rfl⟩
  obtain ⟨c,hc,hmin⟩ := Nat.sInf_mem nonempty
  obtain ⟨hin,hle⟩ := retract_filling B hb hc
  have lower := Nat.sInf_le (s := fillingWeights (fills b)) ⟨_,hin.1,rfl⟩
  have eqWeight : (pushFaces B.retract c).support.card = sInf (fillingWeights (fills b)) :=
    le_antisymm (hle.trans hmin.le) lower
  have inMem : sInf (fillingWeights (fills b)) ∈ fillingWeights (fillsInside B b) :=
    ⟨_,hin,eqWeight⟩
  obtain ⟨d,hd,hdmin⟩ := Nat.sInf_mem (Set.nonempty_of_mem inMem)
  exact ⟨le_antisymm (Nat.sInf_le inMem) (Nat.sInf_le (s := fillingWeights (fills b))
    ⟨d,hd.1,hdmin⟩), _, hin, eqWeight⟩

end
end PaperA.Cubical
