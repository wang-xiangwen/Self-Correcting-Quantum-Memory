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
