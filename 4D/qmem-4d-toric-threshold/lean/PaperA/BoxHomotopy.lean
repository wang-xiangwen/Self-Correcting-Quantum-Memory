module
public import PaperA.ComponentBox

/-! Cubical contraction on the positive physical vertex/edge words. A word with
q edges is a q-cell; the differential replaces exactly one edge by its ends. -/
@[expose] public section
namespace PaperA.Cubical.Grid
noncomputable section
open scoped Classical Fin.NatCast
variable {L : ℕ} [NeZero L]

inductive Tile (L : ℕ) | vertex (x : Fin L) | edge (x : Fin L)
open Tile
@[reducible] def Word (L : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Tile L × Word L n

abbrev Map (A B : Type*) := Chain A →ₗ[ZMod 2] Chain B
def cons {n} (a : Tile L) : Map (Word L n) (Word L (n+1)) :=
  Finsupp.lmapDomain _ _ (Prod.mk a)

def extend {n} {Y : Type*} (F : Tile L → Map (Word L n) Y) : Map (Word L (n+1)) Y :=
  Finsupp.linearCombination _ (fun w : Tile L × Word L n => F w.1 (atom w.2))

omit [NeZero L] in
@[simp] theorem cons_atom {n} (a : Tile L) (w : Word L n) :
    cons a (atom w) = atom (Prod.mk a w : Word L (n+1)) := by
  exact Finsupp.mapDomain_single

omit [NeZero L] in
@[simp] theorem extend_cons {n} {Y : Type*} (F : Tile L → Map (Word L n) Y)
    (a : Tile L) (c : Chain (Word L n)) : extend F (cons a c) = F a c := by
  suffices eqn : (extend F).comp (cons a) = F a from LinearMap.congr_fun eqn c
  apply Finsupp.lhom_ext
  intro w r
  have h : Finsupp.single w r = r • atom w := by simp [atom]
  rw [h]
  simp only [LinearMap.comp_apply,map_smul]
  congr 1
  rw [cons_atom (n := n) a w]
  simp [extend,atom]

def d : (n : ℕ) → Map (Word L n) (Word L n)
  | 0 => 0
  | n+1 => extend fun a => match a with
    | vertex x => (cons (vertex x)).comp (d n)
    | edge x => (cons (edge x)).comp (d n) + cons (vertex x) + cons (vertex (x+1))

@[simp] theorem d_vertex {n} (x : Fin L) (c : Chain (Word L n)) :
    d (n+1) (cons (vertex x) c) = cons (vertex x) (d n c) := by rw [d,extend_cons]; rfl
@[simp] theorem d_edge {n} (x : Fin L) (c : Chain (Word L n)) :
    d (n+1) (cons (edge x) c) =
    cons (edge x) (d n c) + cons (vertex x) c + cons (vertex (x+1)) c := by rw [d,extend_cons]; rfl

def sweep {n} (o : Fin L) (j : ℕ) : Map (Word L n) (Word L (n+1)) :=
  ∑ t ∈ Finset.range j, cons (edge (o + t))

theorem sweep_succ {n} (o : Fin L) (j : ℕ) (c : Chain (Word L n)) :
    sweep o (j+1) c = sweep o j c + cons (edge (o + (j : Fin L))) c := by simp [sweep,Finset.sum_range_succ]

private theorem regroup {A : Type*} (s z x u v : Chain A) :
    (s+z+x+u)+(s+v) = x+(z+(u+v)) := by
  calc
    _ = (x+(z+(u+v)))+(s+s) := by ac_rfl
    _ = _ := by rw [ZModModule.add_self,add_zero]

theorem d_sweep {n} (o : Fin L) (j : ℕ) (c : Chain (Word L n)) :
    d (n+1) (sweep o j c) =
      sweep o j (d n c) + cons (vertex o) c + cons (vertex (o+(j : Fin L))) c := by
  induction j with
  | zero => simp [sweep,ZModModule.add_self]
  | succ j ih =>
    rw [sweep_succ, map_add, ih, d_edge, sweep_succ, Nat.cast_succ, ← add_assoc o (j : Fin L) 1]
    generalize sweep o j (d n c) = a, cons (vertex o) c = b,
      cons (vertex (o+ (j : Fin L))) c = z, cons (edge (o+(j:Fin L))) (d n c) = e,
      cons (vertex (o+(j:Fin L)+1)) c = v
    calc
      _ = (a+e+b+v)+(z+z) := by ac_rfl
      _ = _ := by rw [ZModModule.add_self,add_zero]

def cone : {n : ℕ} → (Fin n → Arc L) → Map (Word L n) (Word L n)
  | 0, _ => 0
  | _+1, B => extend fun a => match a with
    | vertex x => sweep (B 0).start (x-(B 0).start).val +
      (cons (vertex (B 0).start)).comp (cone (Fin.tail B))
    | edge _ => 0

@[simp] theorem cone_vertex {n} (B : Fin (n+1) → Arc L) (x : Fin L) (c : Chain (Word L n)) :
    cone B (cons (vertex x) c) = sweep (B 0).start (x-(B 0).start).val c +
    cons (vertex (B 0).start) (cone (Fin.tail B) c) := by rw [cone,extend_cons]; rfl
@[simp] theorem cone_edge {n} (B : Fin (n+1) → Arc L) (x : Fin L) (c : Chain (Word L n)) :
    cone B (cons (edge x) c) = 0 := by rw [cone,extend_cons]; rfl

def degree : {n : ℕ} → Word L n → ℕ
  | 0, _ => 0
  | _+1, (vertex _,w) => degree w
  | _+1, (edge _,w) => degree w + 1

def insideTile (A : Arc L) : Tile L → Prop
  | vertex x => A.contains x
  | edge x => (x-A.start).val + 1 ≤ A.width

def insideWord : {n : ℕ} → (Fin n → Arc L) → Word L n → Prop
  | 0, _, _ => True
  | _+1, B, (a,w) => insideTile (B 0) a ∧ insideWord (Fin.tail B) w

def root : {n : ℕ} → (Fin n → Arc L) → Word L n
  | 0, _ => ()
  | _+1, B => (vertex (B 0).start, root (Fin.tail B))

private theorem forward {A : Arc L} {x : Fin L} (h : insideTile A (edge x)) :
    (x+1-A.start).val = (x-A.start).val+1 := by
  change (x-A.start).val + 1 ≤ A.width at h
  have hs := A.short
  rw [show x+1-A.start = (x-A.start)+1 by abel]
  exact Fin.val_add_one_of_lt' (by omega)

/-- On a basis word, dH+Hd is identity plus augmentation at the box origin. -/
theorem homotopy_atom {n} (B : Fin n → Arc L) (w : Word L n) (hw : insideWord B w) :
    d n (cone B (atom w)) + cone B (d n (atom w)) =
    atom w + (if degree w = 0 then atom (root B) else 0) := by
  induction n with
  | zero => cases w; simp [d,cone,degree,root,ZModModule.add_self]
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    obtain ⟨ha,hw⟩ := hw
    rw [← cons_atom a w]
    cases a with
    | vertex x =>
      rw [cone_vertex, map_add, d_sweep, d_vertex, d_vertex, cone_vertex]
      simp only [Fin.cast_val_eq_self, add_sub_cancel]
      have ih' := congrArg (cons (vertex (B 0).start)) (ih (Fin.tail B) w hw)
      rw [map_add,map_add] at ih'
      simp only [degree]
      rw [regroup, ih', ← add_assoc (cons (vertex (B 0).start) (atom w)),
        ZModModule.add_self,zero_add]
      by_cases hz : degree w = 0 <;> simp [hz,root]
      exact cons_atom (n := n) _ _
    | edge x =>
      rw [cone_edge,map_zero,zero_add,d_edge,map_add,map_add,cone_edge,zero_add,
        cone_vertex,cone_vertex,forward ha,sweep_succ]
      simp only [Fin.cast_val_eq_self, add_sub_cancel,degree,Nat.succ_ne_zero,ite_false,add_zero]
      generalize sweep (B 0).start (x-(B 0).start).val (atom w) = u,
        cons (vertex (B 0).start) (cone (Fin.tail B) (atom w)) = v,
        cons (edge x) (atom w) = t
      calc
        _ = t + (u+u) + (v+v) := by ac_rfl
        _ = _ := by simp [ZModModule.add_self]

def localChains {n} (B : Fin n → Arc L) (q : ℕ) : Submodule (ZMod 2) (Chain (Word L n)) :=
  Finsupp.supported _ _ {w | insideWord B w ∧ degree w = q}

omit [NeZero L] in
private theorem atom_mem {n} {B : Fin n → Arc L} {w : Word L n} (h : insideWord B w) :
    atom w ∈ localChains B (degree w) := by
  intro t hp
  have he : t = w := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  subst t; exact ⟨h,rfl⟩

omit [NeZero L] in
private theorem cons_mem {n} {B : Fin (n+1) → Arc L} {q : ℕ} {a : Tile L}
    {c : Chain (Word L n)} (ha : insideTile (B 0) a) (hc : c ∈ localChains (Fin.tail B) q) :
    cons a c ∈ localChains B (match a with | vertex _ => q | edge _ => q+1) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  obtain ⟨h,eq⟩ := hc hv
  exact ⟨⟨ha,h⟩,by cases a <;> simp [degree,eq]⟩

private theorem cone_atom_mem {n} (B : Fin n → Arc L) (w : Word L n) (hw : insideWord B w) :
    cone B (atom w) ∈ localChains B (degree w + 1) := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    obtain ⟨ha,hw⟩ := hw
    rw [← cons_atom a w]
    cases a with
    | edge x => rw [cone_edge]; exact Submodule.zero_mem _
    | vertex x =>
      rw [cone_vertex]
      apply Submodule.add_mem
      · rw [sweep,LinearMap.sum_apply]
        apply Submodule.sum_mem
        intro t ht
        have ht' := Finset.mem_range.mp ht
        change (x-(B 0).start).val ≤ (B 0).width at ha
        apply cons_mem (a := edge _) _ (atom_mem hw)
        change (((B 0).start + (t : Fin L)) - (B 0).start).val + 1 ≤ (B 0).width
        rw [add_sub_cancel_left,Fin.val_natCast]
        have := Nat.mod_le t L
        omega
      · apply cons_mem (a := vertex _) _ (ih _ _ hw)
        simp [insideTile,Arc.contains]

theorem expand_atoms {A : Type*} (c : Chain A) : ∑ w ∈ c.support, c w • atom w = c := by
  simpa [Finsupp.sum,atom] using Finsupp.sum_single c

/-- The constructed primitive uses only (q+1)-dimensional elementary cells of
the same box. In particular, closed edge chains bound faces, and closed face
chains bound cubes. -/
theorem box_exact {n q : ℕ} (B : Fin n → Arc L) (hq : 0 < q) (c : Chain (Word L n))
    (hc : c ∈ localChains B q) (closed : d n c = 0) :
    cone B c ∈ localChains B (q+1) ∧ d n (cone B c) = c := by
  have atomEq (w) (hw : w ∈ c.support) :
      d n (cone B (atom w)) + cone B (d n (atom w)) = atom w := by
    obtain ⟨hin,deg⟩ := hc hw
    simpa [deg,Nat.ne_of_gt hq] using homotopy_atom B w hin
  have mapEq : d n (cone B c) + cone B (d n c) = c := by
    conv_lhs => rw [← expand_atoms c]
    simp only [map_sum,map_smul,← Finset.sum_add_distrib,← smul_add]
    exact (Finset.sum_congr rfl fun w hw => congrArg (c w • ·) (atomEq w hw)).trans (expand_atoms c)
  refine ⟨?_, by simpa [closed] using mapEq⟩
  rw [← expand_atoms c]
  rw [map_sum]
  apply Submodule.sum_mem
  intro w hw
  obtain ⟨hin,deg⟩ := hc hw
  rw [map_smul,← deg]
  exact Submodule.smul_mem _ _ (cone_atom_mem B w hin)

end
end PaperA.Cubical.Grid
