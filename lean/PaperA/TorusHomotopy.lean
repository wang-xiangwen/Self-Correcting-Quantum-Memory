module
public import PaperA.PhysicalCells

/-! Periodic chain homotopy. On a circle the closing edge projects to the
whole fundamental circle, while the other positive edges project to zero. -/
@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section
open scoped Classical Fin.NatCast
open Tile
variable {L : ℕ} [NeZero L]

def circleP {n} : Tile L → Map (Word L n) (Word L (n+1))
  | vertex _ => cons (vertex 0)
  | edge x => if x.val+1=L then sweep 0 L else 0

def torusP : (n : ℕ) → Map (Word L n) (Word L n)
  | 0 => LinearMap.id
  | n+1 => extend fun a => (circleP a).comp (torusP n)

def torusH : (n : ℕ) → Map (Word L n) (Word L n)
  | 0 => 0
  | n+1 => extend fun a => (match a with
    | vertex x => sweep 0 x.val
    | edge _ => 0) + (circleP a).comp (torusH n)

theorem p_cons {n} (a : Tile L) (c : Chain (Word L n)) :
    torusP (n+1) (cons a c) = circleP a (torusP n c) := by rw [torusP,extend_cons]; rfl
theorem h_vertex {n} (x : Fin L) (c : Chain (Word L n)) :
    torusH (n+1) (cons (vertex x) c) = sweep 0 x.val c + cons (vertex 0) (torusH n c) := by
  rw [torusH,extend_cons]; rfl
theorem h_edge {n} (x : Fin L) (c : Chain (Word L n)) :
    torusH (n+1) (cons (edge x) c) = circleP (edge x) (torusH n c) := by
  rw [torusH,extend_cons]; simp

theorem d_circleP {n} (a : Tile L) (c : Chain (Word L n)) :
    d (n+1) (circleP a c) = circleP a (d n c) := by
  cases a with
  | vertex x => exact d_vertex _ _
  | edge x =>
    simp only [circleP]
    split
    · rw [d_sweep]; simp [add_assoc,ZModModule.add_self]
    · simp

private theorem sweep_step {n} (x : Fin L) (c : Chain (Word L n)) :
    sweep 0 x.val c + sweep 0 (x+1).val c = cons (edge x) c + circleP (edge x) c := by
  by_cases last : x.val+1 = L
  · have zero : x + 1 = 0 := by
      have h := congrArg (fun z : ℕ => (z : Fin L)) last
      simpa using h
    have step := sweep_succ (0 : Fin L) x.val c
    rw [last] at step
    rw [circleP,ite_eq_left last,step,zero]
    simp only [Fin.val_zero,sweep,Finset.range_zero,Finset.sum_empty,LinearMap.zero_apply,add_zero,
      Fin.cast_val_eq_self,zero_add]
    rw [add_left_comm,ZModModule.add_self,add_zero]
  · rw [circleP,ite_eq_right last,LinearMap.zero_apply,add_zero,
      Fin.val_add_one_of_lt' (by omega),sweep_succ,← add_assoc,ZModModule.add_self,zero_add]
    simp

private theorem twice {A : Type*} (a b z : Chain A) :
    (a+z)+(b+z)=a+b := by
  calc _ = a+b+(z+z) := by ac_rfl
       _ = _ := by simp [ZModModule.add_self]

theorem torus_homotopy (n : ℕ) (c : Chain (Word L n)) :
    d n (torusH n c) + torusH n (d n c) = c + torusP n c := by
  induction n with
  | zero => simp [d,torusH,torusP,ZModModule.add_self]
  | succ n ih =>
    let F := ((d (L:=L) (n+1)).comp (torusH (n+1))) + ((torusH (n+1)).comp (d (n+1)))
    let K := LinearMap.id + torusP (L:=L) (n+1)
    suffices atoms : ∀ a ∈ c.support, F (atom a) = K (atom a) by
      simpa only [F,K,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply] using on_support F K c atoms
    rintro ⟨a,w⟩ _
    simp only [F,K,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,← cons_atom (n:=n) a w]
    let b := atom w
    cases a with
    | vertex x =>
      rw [h_vertex,map_add,d_sweep,d_vertex,d_vertex,h_vertex,p_cons]
      simp only [Fin.cast_val_eq_self,zero_add,circleP]
      have hh := congrArg (cons (vertex (0:Fin L))) (ih b)
      rw [map_add,map_add] at hh
      generalize sweep 0 x.val (d n (atom w)) = t
      change (t + _ + _ + _) + (t + _) = _
      calc
        _ = (cons (vertex x) b + cons (vertex 0) b +
          (cons (vertex 0) (d n (torusH n b)) + cons (vertex 0) (torusH n (d n b)))) + (t+t) := by ac_rfl
        _ = _ := by
          rw [hh,ZModModule.add_self,add_zero]
          calc _ = (cons (vertex x) b + cons (vertex 0) (torusP n b)) +
                   (cons (vertex 0) b + cons (vertex 0) b) := by ac_rfl
               _ = _ := by rw [ZModModule.add_self,add_zero]
    | edge x =>
      rw [h_edge,d_circleP,d_edge,map_add,map_add,h_edge,h_vertex,h_vertex,p_cons]
      change _ = cons (edge x) b + circleP (edge x) (torusP n b)
      calc
        _ = circleP (edge x) (d n (torusH n b) + torusH n (d n b)) +
          ((sweep 0 x.val b + cons (vertex 0) (torusH n b)) +
           (sweep 0 (x+1).val b + cons (vertex 0) (torusH n b))) := by rw [map_add]; ac_rfl
        _ = _ := by
          rw [twice,sweep_step,ih,map_add]
          calc _ = (cons (edge x) b + circleP (edge x) (torusP n b)) +
                   (circleP (edge x) b + circleP (edge x) b) := by ac_rfl
               _ = _ := by rw [ZModModule.add_self,add_zero]

def grade {n} (q : ℕ) : Submodule (ZMod 2) (Chain (Word L n)) :=
  Finsupp.supported _ _ {w | degree w = q}

omit [NeZero L] in
theorem grade_atom {n} (w : Word L n) : atom w ∈ grade (degree w) := by
  intro v hv
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hv) ▸ rfl

omit [NeZero L] in
private theorem grade_cons {n q} (a : Tile L) {c : Chain (Word L n)} (h : c ∈ grade q) :
    cons a c ∈ grade (match a with | vertex _ => q | edge _ => q+1) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  cases a <;> simp [degree,show degree v = q from h hv]

private theorem grade_sweep {n q} (j : ℕ) {c : Chain (Word L n)} (h : c ∈ grade q) :
    sweep 0 j c ∈ grade (q+1) := by
  rw [sweep,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun t _ => grade_cons (edge _) h

private theorem h_grade_atom {n} (w : Word L n) : torusH n (atom w) ∈ grade (degree w+1) := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    rw [← cons_atom a w]
    cases a with
    | vertex x =>
      rw [h_vertex]; exact Submodule.add_mem _ (grade_sweep _ (grade_atom w)) (grade_cons (vertex 0) (ih w))
    | edge x =>
      rw [h_edge,circleP]; split
      · exact grade_sweep L (ih w)
      · exact Submodule.zero_mem _

theorem torusH_grade {n q} {c : Chain (Word L n)} (hc : c ∈ grade q) : torusH n c ∈ grade (q+1) := by
  rw [← expand_atoms c,map_sum]
  apply Submodule.sum_mem
  intro w hw
  rw [map_smul,← show degree w = q from hc hw]
  exact Submodule.smul_mem _ _ (h_grade_atom w)

end
end PaperA.Cubical.Grid
