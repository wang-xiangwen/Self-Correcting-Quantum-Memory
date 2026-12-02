module
public import PaperA.ShortBox
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Abel

/-! Cyclic coordinate intervals for the intrinsic component box and for a face update. -/
@[expose] public section
namespace PaperA.Cubical
noncomputable section
open scoped Classical Fin.NatCast
variable {L : ℕ} [NeZero L]

structure Arc (L : ℕ) where
  start : Fin L
  width : ℕ
  short : 2 * width < L

namespace Arc
def contains (A : Arc L) (x : Fin L) : Prop := (x - A.start).val ≤ A.width
def endpoint (A : Arc L) : Fin L := A.start + A.width

omit [NeZero L] in
private theorem val_sum_small (a b : Fin L) (h : a.val + b.val < L) :
    (a + b).val = a.val + b.val := Fin.val_add_eq_of_add_lt h

theorem cast_diff {a b : ℕ} (h : b ≤ a) : ((a-b : ℕ) : Fin L) = (a : Fin L) - b := by
  apply eq_sub_iff_add_eq.mpr
  rw [← Nat.cast_add, Nat.sub_add_cancel h]

/-- A short forward path starting in another short arc cannot make a full turn
in the coordinates of that arc. -/
private theorem offset_add (B : Arc L) {u : Fin L} (hu : B.contains u)
    {j : ℕ} (hj : 2*j < L) :
    (u + (j : Fin L) - B.start).val = (u - B.start).val + j := by
  have hB := B.short
  change (u - B.start).val ≤ B.width at hu
  have hj' : (j : Fin L).val = j := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [show u + (j : Fin L) - B.start = (u - B.start) + j by abel,
    val_sum_small _ _ (by rw [hj']; omega), hj']

theorem nested_of_ends (A B : Arc L) (h₀ : B.contains A.start) (h₁ : B.contains A.endpoint) :
    ∀ x, A.contains x → B.contains x := by
  intro x hx
  change (x - A.start).val ≤ A.width at hx
  change (A.start + (A.width : Fin L) - B.start).val ≤ B.width at h₁
  rw [offset_add B h₀ A.short] at h₁
  have ha := A.short
  have rep : A.start + ((x - A.start).val : Fin L) = x := by simp
  change (x - B.start).val ≤ B.width
  conv_lhs => rw [← rep]
  rw [offset_add B h₀ (by omega)]
  omega

theorem nested_width (A B : Arc L) (h : ∀ x, A.contains x → B.contains x) :
    (A.start - B.start).val + A.width ≤ B.width := by
  have hs := A.short
  have start : A.contains A.start := by simp [contains]
  have endpoint_mem : A.contains A.endpoint := by
    simp [contains,endpoint,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : A.width < L)]
  have he := h A.endpoint endpoint_mem
  change (A.start + (A.width : Fin L) - B.start).val ≤ B.width at he
  rwa [offset_add B (h _ start) A.short] at he

theorem eq_of_nested (A B : Arc L) (h : ∀ x, A.contains x → B.contains x)
    (rev : ∀ x, B.contains x → A.contains x) : A = B := by
  have a := nested_width A B h
  have b := nested_width B A rev
  have width : A.width = B.width := by omega
  have he : (A.start - B.start).val = 0 := by omega
  have start := sub_eq_zero.mp (show A.start - B.start = 0 from Fin.ext he)
  cases A; cases B; simp_all

/-- Existence of an actual shortest arc, with endpoints drawn from the
projection. It lies in every short arc containing that projection. -/
theorem intrinsic {S : Finset (Fin L)} (hne : S.Nonempty) (B : Arc L)
    (hB : ∀ x ∈ S, B.contains x) :
    ∃ A : Arc L, (∀ x ∈ S, A.contains x) ∧ A.start ∈ S ∧ A.endpoint ∈ S ∧
      ∀ C : Arc L, (∀ x ∈ S, C.contains x) → ∀ x, A.contains x → C.contains x := by
  let coords := S.image (fun x => (x - B.start).val)
  have ne : coords.Nonempty := hne.image _
  let lo := coords.min' ne
  let hi := coords.max' ne
  have ord : lo ≤ hi := coords.min'_le_max' ne
  obtain ⟨u, hu, eu⟩ := Finset.mem_image.mp (coords.min'_mem ne)
  obtain ⟨v, hv, ev⟩ := Finset.mem_image.mp (coords.max'_mem ne)
  change (u - B.start).val = lo at eu
  change (v - B.start).val = hi at ev
  have top : hi ≤ B.width := ev ▸ hB v hv
  have bshort := B.short
  let A : Arc L := ⟨u, hi - lo, by omega⟩
  have coord (x : Fin L) (hx : x ∈ S) :
      x = u + (((x - B.start).val - lo : ℕ) : Fin L) := by
    have low : lo ≤ (x - B.start).val := coords.min'_le _ (Finset.mem_image_of_mem _ hx)
    rw [cast_diff low, ← eu]
    simp
  have end_eq : A.endpoint = v := by
    simpa [A, endpoint, ev] using (coord v hv).symm
  have insideS : ∀ x ∈ S, A.contains x := by
    intro x hx
    have high : (x - B.start).val ≤ hi := coords.le_max' _ (Finset.mem_image_of_mem _ hx)
    change (x-u).val ≤ hi-lo
    conv_lhs => rw [coord x hx]
    simp only [add_sub_cancel_left, Fin.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  refine ⟨A, insideS, hu, end_eq ▸ hv, fun C hc => nested_of_ends A C (hc u hu) ?_⟩
  exact hc A.endpoint (end_eq ▸ hv)

end Arc

def ShortBox.arc (B : ShortBox L) (i : Axis) : Arc L :=
  ⟨B.origin i, B.width i, B.short i⟩

abbrev Vertex (L : ℕ) := Axis → Fin L

/-- Vertices of a cell, including contacts at a single corner. -/
def corner (s : Shape (Fin L)) (v : Vertex L) : Prop :=
  ∀ i, v i = (s i).1 ∨ v i = (s i).2

omit [NeZero L] in
theorem localized_iff_corners (B : ShortBox L) (s : Shape (Fin L)) :
    localized B s ↔ ∀ v, corner s v → ∀ i, B.inside i (v i) := by
  constructor
  · intro h v hv i
    rcases hv i with he | he
    · exact he ▸ (h i).1
    · exact he ▸ (h i).2
  · intro h i
    exact ⟨h (fun k => (s k).1) (fun _ => Or.inl rfl) i,
      h (fun k => (s k).2) (fun _ => Or.inr rfl) i⟩

def faceStep (f : Face (Fin L)) (i : Axis) : ℕ := if i = f.first ∨ i = f.second then 1 else 0

def updateBox (f : Face (Fin L)) (base : Vertex L) (τ : ℕ) (cut : 2*(2*τ+1)<L) :
    ShortBox L where
  origin i := base i - τ
  width i := 2*τ + faceStep f i
  short i := by unfold faceStep; split <;> omega

theorem corner_offset {f : Face (Fin L)} {base : Vertex L}
    (hf : f.shape = cellShape (fun i => i = f.first ∨ i = f.second) base)
    {v : Vertex L} (hv : corner f.shape v) (i : Axis) :
    (v i - base i).val ≤ faceStep f i := by
  have h := hv i
  rw [hf] at h
  by_cases hi : i = f.first ∨ i = f.second
  · rcases le_total (base i) (base i + 1) with hh | hh <;>
      simp [cellShape, hi, hh] at h <;> rcases h with h | h <;>
      simp [h, faceStep, hi, Nat.mod_le]
  · simp [cellShape, hi] at h
    simp [h, faceStep, hi]

/-- Every point of a width-τ component box meeting a corner of the updated
face lies in the very same box B_f. The corner may be its only contact. -/
theorem incident_inside_updateBox (A : ShortBox L) (f : Face (Fin L)) (base : Vertex L)
    (hf : f.shape = cellShape (fun i => i = f.first ∨ i = f.second) base)
    (τ : ℕ) (cut : 2*(2*τ+1)<L) (width : ∀ i, A.width i ≤ τ)
    (v : Vertex L) (hv : corner f.shape v) (hvA : ∀ i, A.inside i (v i)) :
    ∀ i x, A.inside i x → (updateBox f base τ cut).inside i x := by
  intro i x hx
  let t := (v i - A.origin i).val
  let a := (x - A.origin i).val
  let b := (v i - base i).val
  have ht : t ≤ τ := (hvA i).trans (width i)
  have ha : a ≤ τ := hx.trans (width i)
  have hb : b ≤ faceStep f i := corner_offset hf hv i
  have hstep : faceStep f i ≤ 1 := by unfold faceStep; split <;> omega
  have iden : x - (base i - (τ : Fin L)) = ((τ-t+b+a : ℕ) : Fin L) := by
    simp only [Nat.cast_add, Arc.cast_diff ht, t, b, a, Fin.cast_val_eq_self]
    abel
  change (x - (base i - (τ : Fin L))).val ≤ 2*τ + faceStep f i
  rw [iden, Fin.val_natCast]
  exact (Nat.mod_le _ _).trans (by omega)

theorem cutoff_valid {L : ℕ} (hL : 32 ≤ L) : 2 * (2*((L-3)/4)+1) < L := by omega

end
end PaperA.Cubical
