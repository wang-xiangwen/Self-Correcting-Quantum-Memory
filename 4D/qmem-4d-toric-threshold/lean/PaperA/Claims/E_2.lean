module

public import PaperA.CubicalScan

/-!
# E.2 · Two-layer scan

Paper label: sharp:lem:scan.

Checked Lean declarations:
- `PaperA.Cubical.Grid.twoLayerScan`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA block
/-
module
public import Lean.Elab.Tactic.Omega

/-! A 篇附录 A，公式 `eq:B-box-retraction` 的一维坐标回缩。
顶点编号 0,…,L−1，目标区间为 0,…,a。自然数减法在 0 处截断。
-/

@[expose] public section
namespace PaperA

def retractCoord (a j : Nat) : Nat :=
  if j ≤ a then j else 2 * a - j

def nextOnCycle (L j : Nat) : Nat :=
  if j + 1 < L then j + 1 else 0

/-- 两个区间顶点相等或相邻，即两者相差至多一。 -/
def sameOrAdjacent (u v : Nat) : Prop :=
  u ≤ v + 1 ∧ v ≤ u + 1

/-- 像落在区间 [0,a]；非负性由 Nat 保证。 -/
theorem retract_mem (a j : Nat) : retractCoord a j ≤ a := by
  unfold retractCoord
  split <;> omega

/-- 区间内的每个顶点保持不动。 -/
theorem retract_fixes (a j : Nat) (inside : j ≤ a) : retractCoord a j = j := by
  simp [retractCoord, inside]

/-- 普通边与跨接缝的边都映为区间中的一个顶点或一条边。 -/
theorem retract_cycle_edge (L a j : Nat) (short : 2 * a < L) (vertex : j < L) :
    sameOrAdjacent (retractCoord a j) (retractCoord a (nextOnCycle L j)) := by
  by_cases interior : j + 1 < L
  · simp only [nextOnCycle, ite_eq_left interior]
    unfold sameOrAdjacent retractCoord
    by_cases left : j ≤ a <;> by_cases right : j + 1 ≤ a <;>
      simp only [left, right, ite_true, ite_false] <;> constructor <;> omega
  · -- 接缝：后继回到 0，且 2*a ≤ j，所以两个端点都映到 0。
    have endpoint : retractCoord a j = 0 := by
      unfold retractCoord
      split <;> omega
    have wrap : nextOnCycle L j = 0 := by simp [nextOnCycle, interior]
    have first : retractCoord a 0 = 0 := retract_fixes a 0 (Nat.zero_le a)
    rw [wrap, endpoint, first]
    constructor <;> omega

/-- 删掉短区间条件后，L=5、a=3 的接缝 4→0 映成 2→0。 -/
example : ¬ sameOrAdjacent (retractCoord 3 4) (retractCoord 3 (nextOnCycle 5 4)) := by
  unfold sameOrAdjacent retractCoord nextOnCycle
  decide

end PaperA

#print axioms PaperA.retract_cycle_edge
-/
-- P1 END PaperA

-- P1 SOURCE PaperA.BoxHomotopy block
/-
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
/-- Prefixing a tile keeps a coefficient exactly at words with that prefix. -/
theorem cons_coefficient {n : ℕ} (a b : Tile L)
    (c : Chain (Word L n)) (q : Word L n) :
    cons a c (b, q) = if a = b then c q else 0 := by
  classical
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    exact Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective a) c q
  · rw [ite_eq_right h]
    by_contra hn
    have hs : (b, q) ∈ (cons a c).support := Finsupp.mem_support_iff.mpr hn
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    exact h (congrArg Prod.fst heq)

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

/-- The cubical boundary squares to zero in every degree.  In the edge case,
the two endpoint contributions occur twice over F₂; this includes the
periodic closing edge because `x + 1` is computed in `Fin L`. -/
private theorem d_squared_atom : ∀ n (w : Word L n),
    d n (d n (atom w)) = 0
  | 0, w => by
      cases w
      simp [d]
  | n+1, w => by
      obtain ⟨a, w⟩ := w
      cases a with
      | vertex x =>
          rw [← cons_atom (n := n) (vertex x) w, d_vertex, d_vertex]
          simpa using congrArg (cons (vertex x)) (d_squared_atom n w)
      | edge x =>
          rw [← cons_atom (n := n) (edge x) w, d_edge (n := n)]
          simp only [map_add]
          rw [d_edge (n := n), d_vertex (n := n), d_vertex (n := n)]
          rw [d_squared_atom n w]
          simp only [map_zero, zero_add]
          let a := cons (vertex x) (d n (atom w))
          let b := cons (vertex (x + 1)) (d n (atom w))
          change a + b + a + b = 0
          rw [add_right_comm a b a, ZModModule.add_self, zero_add, ZModModule.add_self]

/-- Chain-level cubical boundary identity `d ∘ d = 0`. -/
theorem d_squared (n : ℕ) : (d (L := L) n).comp (d n) = 0 := by
  apply Finsupp.lhom_ext
  intro w r
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [show Finsupp.single w r = r • atom w by simp [atom]]
  simp only [map_smul]
  rw [d_squared_atom n w]
  simp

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

/-- The cubical boundary lowers cell degree by exactly one on every term
in the support.  This is the grading fact needed to identify the boundary of
an actual three-cell with a chain of legal physical faces. -/
theorem d_support_degree :
    ∀ {n : ℕ} (w : Word L n) (v : Word L n),
      v ∈ (d n (atom w)).support → degree v + 1 = degree w := by
  intro n
  induction n with
  | zero =>
      intro w v hv
      cases w
      simp [d] at hv
  | succ n ih =>
      intro w v hv
      obtain ⟨a, w⟩ := w
      cases a with
      | vertex x =>
          rw [← cons_atom (n := n) (vertex x) w, d_vertex] at hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
          simpa [degree] using ih w u hu
      | edge x =>
          rw [← cons_atom (n := n) (edge x) w, d_edge] at hv
          rcases Finset.mem_union.mp
              (Finsupp.support_add hv) with hAB | hC
          · rcases Finset.mem_union.mp
                (Finsupp.support_add hAB) with hA | hB
            · obtain ⟨u, hu, rfl⟩ :=
                  Finset.mem_image.mp (Finsupp.mapDomain_support hA)
              have h := ih w u hu
              simp only [degree]
              omega
            · have hvB : v = (vertex x, w) := by
                rw [cons_atom] at hB
                simpa [atom] using hB
              subst v
              simp [degree]
          · have hvC : v = (vertex (x + 1), w) := by
              rw [cons_atom] at hC
              simpa [atom] using hC
            subst v
            simp [degree]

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
  have hs := A.width_lt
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
theorem atom_mem {n} {B : Fin n → Arc L} {w : Word L n} (h : insideWord B w) :
    atom w ∈ localChains B (degree w) := by
  intro t hp
  have he : t = w := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  subst t; exact ⟨h,rfl⟩

omit [NeZero L] in
theorem cons_mem {n} {B : Fin (n+1) → Arc L} {q : ℕ} {a : Tile L}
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

/-- The boundary of a degree-zero basis cell is zero. -/
theorem d_vertex_atom {n : ℕ} (v : Word L n) (hv : degree v = 0) : d n (atom v) = 0 := by
  ext e
  by_contra he
  have h := d_support_degree v e (Finsupp.mem_support_iff.mpr (by simpa using he))
  omega

/-- Contracting two vertices to the same box root gives a local connector
whose boundary consists of the two vertices. -/
theorem box_connect_vertices {n : ℕ} (B : Fin n → Arc L) (v w : Word L n)
    (hv : insideWord B v) (hw : insideWord B w) (dv : degree v = 0) (dw : degree w = 0) :
    cone B (atom v + atom w) ∈ localChains B 1 ∧
      d n (cone B (atom v + atom w)) = atom v + atom w := by
  have hlocal (x : Word L n) (hx : insideWord B x) (hd : degree x = 0) :
      cone B (atom x) ∈ localChains B 1 := by
    simpa only [hd, zero_add] using cone_atom_mem B x hx
  have hboundary (x : Word L n) (hx : insideWord B x) (hd : degree x = 0) :
      d n (cone B (atom x)) = atom x + atom (root B) := by
    simpa only [d_vertex_atom x hd, map_zero, add_zero, hd, ite_true] using homotopy_atom B x hx
  rw [map_add]
  refine ⟨Submodule.add_mem _ (hlocal v hv dv) (hlocal w hw dw), ?_⟩
  rw [map_add, hboundary v hv dv, hboundary w hw dw]
  calc
    _ = (atom v + atom w) + (atom (root B) + atom (root B)) := by ac_rfl
    _ = _ := by simp only [ZModModule.add_self, add_zero]

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.BoxHomotopy

-- P1 SOURCE PaperA.ComponentBox block
/-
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

/-- A forward interval with distinct vertices in a cyclic coordinate. -/
structure Arc (L : ℕ) where
  start : Fin L
  width : ℕ
  width_lt : width < L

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
private theorem offset_add (B : Arc L) (hB : 2 * B.width < L) {u : Fin L} (hu : B.contains u)
    {j : ℕ} (hj : 2*j < L) :
    (u + (j : Fin L) - B.start).val = (u - B.start).val + j := by
  change (u - B.start).val ≤ B.width at hu
  have hj' : (j : Fin L).val = j := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [show u + (j : Fin L) - B.start = (u - B.start) + j by abel,
    val_sum_small _ _ (by rw [hj']; omega), hj']

theorem nested_of_ends (A B : Arc L) (ha : 2 * A.width < L) (hb : 2 * B.width < L)
    (h₀ : B.contains A.start) (h₁ : B.contains A.endpoint) :
    ∀ x, A.contains x → B.contains x := by
  intro x hx
  change (x - A.start).val ≤ A.width at hx
  change (A.start + (A.width : Fin L) - B.start).val ≤ B.width at h₁
  rw [offset_add B hb h₀ ha] at h₁
  have rep : A.start + ((x - A.start).val : Fin L) = x := by simp
  change (x - B.start).val ≤ B.width
  conv_lhs => rw [← rep]
  rw [offset_add B hb h₀ (by omega)]
  omega

theorem nested_width (A B : Arc L) (ha : 2 * A.width < L) (hb : 2 * B.width < L)
    (h : ∀ x, A.contains x → B.contains x) :
    (A.start - B.start).val + A.width ≤ B.width := by
  have start : A.contains A.start := by simp [contains]
  have endpoint_mem : A.contains A.endpoint := by
    simp [contains, endpoint, Fin.val_natCast, Nat.mod_eq_of_lt A.width_lt]
  have he := h A.endpoint endpoint_mem
  change (A.start + (A.width : Fin L) - B.start).val ≤ B.width at he
  rwa [offset_add B hb (h _ start) ha] at he

theorem eq_of_nested (A B : Arc L) (ha : 2 * A.width < L) (hb : 2 * B.width < L)
    (h : ∀ x, A.contains x → B.contains x)
    (rev : ∀ x, B.contains x → A.contains x) : A = B := by
  have a := nested_width A B ha hb h
  have b := nested_width B A hb ha rev
  have width : A.width = B.width := by omega
  have he : (A.start - B.start).val = 0 := by omega
  have start := sub_eq_zero.mp (show A.start - B.start = 0 from Fin.ext he)
  cases A; cases B; simp_all

/-- Existence of an actual shortest arc, with endpoints drawn from the
projection. It lies in every short arc containing that projection. -/
theorem intrinsic {S : Finset (Fin L)} (hne : S.Nonempty) (B : Arc L) (bshort : 2 * B.width < L)
    (hB : ∀ x ∈ S, B.contains x) :
    ∃ A : Arc L, 2 * A.width < L ∧ (∀ x ∈ S, A.contains x) ∧ A.start ∈ S ∧ A.endpoint ∈ S ∧
      ∀ C : Arc L, 2 * C.width < L → (∀ x ∈ S, C.contains x) → ∀ x, A.contains x → C.contains x := by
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
  let A : Arc L := ⟨u, hi - lo, by omega⟩
  have ashort : 2 * A.width < L := by dsimp [A]; omega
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
  refine ⟨A, ashort, insideS, hu, end_eq ▸ hv,
    fun C hC hc => nested_of_ends A C ashort hC (hc u hu) ?_⟩
  exact hc A.endpoint (end_eq ▸ hv)

end Arc

def ShortBox.arc (B : ShortBox L) (i : Axis) : Arc L :=
  ⟨B.origin i, B.width i, by have h := B.short i; omega⟩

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
-/
-- P1 END PaperA.ComponentBox

-- P1 SOURCE PaperA.Cubical block
/-
module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.ZMod.Basic

/-! Cubical chains in four coordinates, with unit weights and coefficients in 𝔽₂.
An elementary cell records its coordinate projections. Endpoints are sorted so
that traversing a side in reverse still denotes the same physical cell.
The predicates for legal elementary cells on the torus are in ShortBox. -/

@[expose] public section
namespace PaperA.Cubical
noncomputable section
open scoped Classical
open Classical in
def push {A B : Type*} (f : A → B) (keep : B → Prop) :
    (A →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2) where
  toFun c := (c.mapDomain f).filter keep
  map_add' c d := by rw [Finsupp.mapDomain_add, Finsupp.filter_add]
  map_smul' r c := by
    change (((Finsupp.lmapDomain (ZMod 2) (ZMod 2) f) (r • c)).filter keep) = _
    rw [map_smul, Finsupp.filter_smul]
    rfl

abbrev Chain (A : Type*) := A →₀ ZMod 2
abbrev Axis := Fin 4
abbrev Shape (V : Type*) := Axis → V × V

def atom {A : Type*} (x : A) : Chain A := Finsupp.single x 1

theorem push_single {A B : Type*} (f : A → B) (keep : B → Prop) (x : A) (r : ZMod 2) :
    push f keep (Finsupp.single x r) =
      if keep (f x) then Finsupp.single (f x) r else 0 := by
  classical
  change ((Finsupp.single x r).mapDomain f).filter keep = _
  rw [Finsupp.mapDomain_single]
  split <;> rename_i h
  · exact Finsupp.filter_single_of_pos _ h
  · exact Finsupp.filter_single_of_neg _ h

theorem push_origin {A B : Type*} (f : A → B) (keep : B → Prop) (c : Chain A)
    {y : B} (hy : y ∈ (push f keep c).support) : keep y ∧ ∃ x ∈ c.support, f x = y := by
  classical
  obtain ⟨h, hkeep⟩ := Finset.mem_filter.mp hy
  exact ⟨hkeep, Finset.mem_image.mp (Finsupp.mapDomain_support h)⟩

theorem push_weight {A B : Type*} (f : A → B) (keep : B → Prop) (c : Chain A) :
    (push f keep c).support.card ≤ c.support.card := by
  classical
  refine (Finset.card_le_card (t := c.support.image f) ?_).trans Finset.card_image_le
  intro y hy
  exact Finset.mem_image.mpr (push_origin f keep c hy).2

theorem push_fixed {A : Type*} (f : A → A) (keep : A → Prop) (c : Chain A)
    (fixes : ∀ x ∈ c.support, f x = x) (keeps : ∀ x ∈ c.support, keep x) :
    push f keep c = c := by
  classical
  have hid : c.mapDomain f = c := (Finsupp.mapDomain_congr (g := id) fixes).trans
    (Finsupp.mapDomain_id)
  change (c.mapDomain f).filter keep = c
  rw [hid, Finsupp.filter_eq_self_iff]
  exact fun x hx => keeps x (Finsupp.mem_support_iff.mpr hx)

structure Edge (V : Type*) where
  axis : Axis
  shape : Shape V

structure Face (V : Type*) where
  first : Axis
  second : Axis
  ordered : first < second
  shape : Shape V

variable {V W : Type*} [LinearOrder W]

def mapShape (f : Axis → V → W) (s : Shape V) : Shape W := fun k =>
  (min (f k (s k).1) (f k (s k).2), max (f k (s k).1) (f k (s k).2))

def mapEdge (f : Axis → V → W) (e : Edge V) : Edge W := ⟨e.axis, mapShape f e.shape⟩
def mapFace (f : Axis → V → W) (p : Face V) : Face W :=
  ⟨p.first, p.second, p.ordered, mapShape f p.shape⟩

def spans (s : Shape V) (i : Axis) : Prop := (s i).1 ≠ (s i).2
def keepEdge (e : Edge V) : Prop := spans e.shape e.axis
def keepFace (p : Face V) : Prop := spans p.shape p.first ∧ spans p.shape p.second

def pushEdges (f : Axis → V → W) := push (mapEdge f) keepEdge
def pushFaces (f : Axis → V → W) := push (mapFace f) keepFace

def slice (s : Shape V) (i : Axis) (v : V) : Shape V := Function.update s i (v,v)

theorem map_slice (f : Axis → V → W) (s : Shape V) (i : Axis) (x : V) :
    mapShape f (slice s i x) = slice (mapShape f s) i (f i x) := by
  funext k
  by_cases h : k = i
  · subst k; simp [mapShape, slice]
  · simp [mapShape, slice, Function.update_of_ne h]

/-- The two sides parallel to j, obtained by fixing coordinate i. -/
def sides (s : Shape V) (i j : Axis) : Chain (Edge V) :=
  atom ⟨j, slice s i (s i).1⟩ + atom ⟨j, slice s i (s i).2⟩

def boundaryFace (p : Face V) : Chain (Edge V) :=
  sides p.shape p.first p.second + sides p.shape p.second p.first

def boundary₂ : Chain (Face V) →ₗ[ZMod 2] Chain (Edge V) :=
  Finsupp.linearCombination (ZMod 2) boundaryFace

def boundaryEdge (e : Edge V) : Chain (Shape V) :=
  atom (slice e.shape e.axis (e.shape e.axis).1) + atom (slice e.shape e.axis (e.shape e.axis).2)

def boundary₁ : Chain (Edge V) →ₗ[ZMod 2] Chain (Shape V) :=
  Finsupp.linearCombination (ZMod 2) boundaryEdge

private theorem slice_other (s : Shape V) {i j : Axis} (h : j ≠ i) (v : V) :
    slice s i v j = s j := Function.update_of_ne h ..

private theorem corner_swap (s : Shape V) {i j : Axis} (h : i ≠ j) (u v : V) :
    slice (slice s i u) j v = slice (slice s j v) i u := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [slice, Function.update]

/-- Four corners of an elementary face each occur twice over 𝔽₂. -/
theorem boundary_boundary (c : Chain (Face V)) : boundary₁ (boundary₂ c) = 0 := by
  suffices eqn : boundary₁.comp (boundary₂ (V := V)) = 0 from LinearMap.congr_fun eqn c
  apply Finsupp.lhom_ext
  intro p r
  have same : boundary₁ (sides p.shape p.first p.second) =
      boundary₁ (sides p.shape p.second p.first) := by
    simp only [sides, atom, map_add, boundary₁, Finsupp.linearCombination_single,
      boundaryEdge, one_smul, slice_other _ p.ordered.ne, slice_other _ p.ordered.ne.symm]
    simp only [corner_swap _ p.ordered.ne]
    ac_rfl
  simp only [LinearMap.comp_apply, boundary₂, Finsupp.linearCombination_single, map_smul,
    boundaryFace, map_add, same, ZModModule.add_self, smul_zero, LinearMap.zero_apply]

private theorem sorted_sum {M : Type*} [AddCommMonoid M] (g : W → M) (u v : W) :
    g (min u v) + g (max u v) = g u + g v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

private theorem sides_zero (s : Shape V) (i j : Axis) (h : ¬spans s i) : sides s i j = 0 := by
  have eq : (s i).1 = (s i).2 := not_ne_iff.mp h
  simp [sides, eq, ZModModule.add_self]

private theorem push_sides (f : Axis → V → W) (s : Shape V) {i j : Axis} (h : i ≠ j) :
    pushEdges f (sides s i j) =
      if spans (mapShape f s) j then sides (mapShape f s) i j else 0 := by
  classical
  have hk (v : V) : keepEdge (mapEdge f ⟨j, slice s i v⟩) ↔ spans (mapShape f s) j := by
    simp [keepEdge, mapEdge, spans, mapShape, slice, Function.update_of_ne h.symm]
  simp only [sides, pushEdges, map_add, atom, push_single, hk]
  split <;> rename_i hsp
  · simp only [mapEdge, map_slice]
    exact (sorted_sum (fun v => Finsupp.single (Edge.mk j (slice (mapShape f s) i v)) (1 : ZMod 2))
      (f i (s i).1) (f i (s i).2)).symm
  · simp

theorem boundary₂_push (f : Axis → V → W) (c : Chain (Face V)) :
    boundary₂ (pushFaces f c) = pushEdges f (boundary₂ c) := by
  classical
  suffices eqn : boundary₂.comp (pushFaces f) = (pushEdges f).comp boundary₂ from
    LinearMap.congr_fun eqn c
  apply Finsupp.lhom_ext
  intro p r
  simp only [LinearMap.comp_apply, pushFaces, push_single, boundary₂, Finsupp.linearCombination_single,
    map_smul, boundaryFace, map_add, push_sides f _ p.ordered.ne, push_sides f _ p.ordered.ne.symm]
  by_cases hi : spans (mapShape f p.shape) p.first <;>
    by_cases hj : spans (mapShape f p.shape) p.second <;>
    simp [keepFace, mapFace, sides_zero, *, boundaryFace]

theorem boundary₁_push (f : Axis → V → W) (c : Chain (Edge V)) :
    boundary₁ (pushEdges f c) = Finsupp.lmapDomain (ZMod 2) (ZMod 2) (mapShape f) (boundary₁ c) := by
  classical
  let u := Finsupp.lmapDomain (ZMod 2) (ZMod 2) (mapShape f)
  suffices eqn : boundary₁.comp (pushEdges f) = u.comp boundary₁ from LinearMap.congr_fun eqn c
  apply Finsupp.lhom_ext
  intro e r
  simp only [LinearMap.comp_apply, pushEdges, push_single, boundary₁, Finsupp.linearCombination_single,
    map_smul, boundaryEdge, map_add, u, atom, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    map_slice]
  by_cases h : keepEdge (mapEdge f e)
  · rw [ite_eq_left h, Finsupp.linearCombination_single]
    simp only [boundaryEdge, mapEdge, atom]
    exact congrArg (r • ·) (sorted_sum (fun v => Finsupp.single (slice (mapShape f e.shape) e.axis v)
      (1 : ZMod 2)) _ _)
  · have heq : f e.axis (e.shape e.axis).1 = f e.axis (e.shape e.axis).2 := by
      rcases le_total (f e.axis (e.shape e.axis).1) (f e.axis (e.shape e.axis).2) with hl | hl
      · simpa [keepEdge, mapEdge, spans, mapShape, min_eq_left hl, max_eq_right hl] using h
      · exact (show f e.axis (e.shape e.axis).2 = f e.axis (e.shape e.axis).1 by
          simpa [keepEdge, mapEdge, spans, mapShape, min_eq_right hl, max_eq_left hl] using h).symm
    simp [h, heq, ZModModule.add_self]

end
end PaperA.Cubical
-/
-- P1 END PaperA.Cubical

-- P1 SOURCE PaperA.CubicalScan block
/-
module

public import PaperA.BoxHomotopy
import Mathlib.Algebra.BigOperators.Fin

/-! Boundary support of a scan prefix in a cubical box.
The lift coordinates are measured from each arc's start, so the same proof
applies when a short arc crosses the periodic seam. -/

@[expose] public section
namespace PaperA.Cubical.Grid

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open Tile

variable {L : ℕ} [NeZero L]

def wordTile : {n : ℕ} → Fin n → Word L n → Tile L
  | 0, j, _ => Fin.elim0 j
  | _ + 1, j, w => Fin.cases w.1 (fun i => wordTile i w.2) j

def tileAnchor (A : Arc L) : Tile L → ℕ
  | vertex x => (x - A.start).val
  | edge x => (x - A.start).val

/-- Anchor along the chosen axis in the box's injective local lift. -/
def scanAnchor {n : ℕ} (B : Fin n → Arc L) (j : Fin n) (w : Word L n) : ℕ :=
  tileAnchor (B j) (wordTile j w)

private theorem d_atom_cons_support {n : ℕ} (a : Tile L) (w : Word L n)
    {v : Word L (n + 1)} (hv : v ∈ (d (n + 1) (atom (a, w))).support) :
    (∃ z ∈ (d n (atom w)).support, (a, z) = v) ∨
      ∃ x, a = edge x ∧ (v = (vertex x, w) ∨ v = (vertex (x + 1), w)) := by
  rw [← cons_atom a w] at hv
  cases a with
  | vertex x =>
    rw [d_vertex] at hv
    exact Or.inl (Finset.mem_image.mp (Finsupp.mapDomain_support hv))
  | edge x =>
    rw [d_edge] at hv
    rcases Finset.mem_union.mp (Finsupp.support_add hv) with h | h
    · rcases Finset.mem_union.mp (Finsupp.support_add h) with h | h
      · exact Or.inl (Finset.mem_image.mp (Finsupp.mapDomain_support h))
      · rw [cons_atom] at h
        exact Or.inr ⟨x, rfl, Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h))⟩
    · rw [cons_atom] at h
      exact Or.inr ⟨x, rfl, Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h))⟩

/-- A boundary term stays inside the box. In each lifted coordinate its
anchor is the source anchor or one step forward. -/
theorem d_atom_scanAnchor {n : ℕ} (B : Fin n → Arc L) {w v : Word L n}
    (hw : insideWord B w) (hv : v ∈ (d n (atom w)).support) :
    insideWord B v ∧ ∀ j, scanAnchor B j w ≤ scanAnchor B j v ∧
      scanAnchor B j v ≤ scanAnchor B j w + 1 := by
  induction n with
  | zero => simp [d] at hv
  | succ n ih =>
    obtain ⟨a, w⟩ := w
    obtain ⟨ha, hw⟩ := hw
    rcases d_atom_cons_support a w hv with ⟨z, hz, rfl⟩ | ⟨x, rfl, h | h⟩
    · obtain ⟨hz, hcoords⟩ := ih (Fin.tail B) hw hz
      refine ⟨⟨ha, hz⟩, ?_⟩
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [scanAnchor, wordTile]
      · simpa [scanAnchor, wordTile, Fin.tail] using hcoords i
    · subst v
      change (x - (B 0).start).val + 1 ≤ (B 0).width at ha
      refine ⟨⟨?_, hw⟩, ?_⟩
      · change (x - (B 0).start).val ≤ (B 0).width
        omega
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [scanAnchor, wordTile, tileAnchor]
        · simp [scanAnchor, wordTile]
    · subst v
      change (x - (B 0).start).val + 1 ≤ (B 0).width at ha
      have hnext : (x + 1 - (B 0).start).val = (x - (B 0).start).val + 1 := by
        have hshort := (B 0).width_lt
        rw [show x + 1 - (B 0).start = (x - (B 0).start) + 1 by abel]
        exact Fin.val_add_one_of_lt' (by omega)
      refine ⟨⟨?_, hw⟩, ?_⟩
      · change (x + 1 - (B 0).start).val ≤ (B 0).width
        rwa [hnext]
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [scanAnchor, wordTile, tileAnchor, hnext]
        · simp [scanAnchor, wordTile]

private theorem exists_boundary_atom {n : ℕ} (c : Chain (Word L n)) {e : Word L n}
    (he : e ∈ (d n c).support) : ∃ w ∈ c.support, e ∈ (d n (atom w)).support := by
  by_contra! h
  apply Finsupp.mem_support_iff.mp he
  conv_lhs => rw [← expand_atoms c, map_sum, Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro w hw
  simp [map_smul, Finsupp.notMem_support_iff.mp (h w hw)]

/-- The two layers of local edges opened at the current face's anchor. -/
def scanStrip {n : ℕ} (B : Fin n → Arc L) (j : Fin n) (q : ℕ) : Set (Word L n) :=
  {e | insideWord B e ∧ degree e = 1 ∧ (scanAnchor B j e = q ∨ scanAnchor B j e = q + 1)}

private theorem boundary_support_of_prefix {n : ℕ} (B : Fin n → Arc L) (j : Fin n)
    (c P : Chain (Word L n)) (ω : Set (Word L n)) (q : ℕ)
    (hc : c ∈ localChains B 2) (hω : (↑(d n c).support : Set (Word L n)) ⊆ ω)
    (hP : P.support ⊆ c.support)
    (hleft : ∀ w, scanAnchor B j w < q → P w = c w)
    (hright : ∀ w, q < scanAnchor B j w → P w = 0) :
    (↑(d n P).support : Set (Word L n)) ⊆ ω ∪ scanStrip B j q := by
  intro e he
  have heP : e ∈ (d n P).support := he
  obtain ⟨w, hw, hwe⟩ := exists_boundary_atom P heP
  obtain ⟨hinside, hdegree⟩ := hc (hP hw)
  obtain ⟨heinside, hcoords⟩ := d_atom_scanAnchor B hinside hwe
  have hedegree := d_support_degree w e hwe
  have he₁ : degree e = 1 := by omega
  by_cases hlt : scanAnchor B j e < q
  · left
    apply hω
    have hdiff : d n (P - c) e = 0 := by
      by_contra hn
      obtain ⟨v, hv, hva⟩ := exists_boundary_atom (P - c) (Finsupp.mem_support_iff.mpr hn)
      have hvc : v ∈ c.support := by
        rcases Finset.mem_union.mp (Finsupp.support_sub hv) with hvP | hvc
        · exact hP hvP
        · exact hvc
      have hle := (d_atom_scanAnchor B (hc hvc).1 hva).2 j
      exact Finsupp.mem_support_iff.mp hv (by simp [hleft v (hle.1.trans_lt hlt)])
    rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at hdiff
    exact Finsupp.mem_support_iff.mpr (hdiff ▸ Finsupp.mem_support_iff.mp heP)
  · right
    have hle := hcoords j
    have hq : scanAnchor B j e ≤ q + 1 := by
      by_contra! hgt
      exact Finsupp.mem_support_iff.mp hw (hright w (by omega))
    exact ⟨heinside, he₁, by omega⟩

/-- Include all faces earlier than the current layer, then the faces chosen
by the tie order within that layer. -/
def scanPrefix {n : ℕ} (B : Fin n → Arc L) (j : Fin n) (c : Chain (Word L n))
    (q : ℕ) (earlier : Word L n → Prop) : Chain (Word L n) :=
  c.filter fun w => scanAnchor B j w < q ∨ scanAnchor B j w = q ∧ earlier w

private theorem boundary_scanPrefix {n : ℕ} (B : Fin n → Arc L) (j : Fin n)
    (c : Chain (Word L n)) (ω : Set (Word L n)) (q : ℕ) (earlier : Word L n → Prop)
    (hc : c ∈ localChains B 2) (hω : (↑(d n c).support : Set (Word L n)) ⊆ ω) :
    (↑(d n (scanPrefix B j c q earlier)).support : Set (Word L n)) ⊆ ω ∪ scanStrip B j q := by
  apply boundary_support_of_prefix B j c _ ω q hc hω
  · intro w hw
    exact (Finset.mem_filter.mp (by simpa only [scanPrefix, Finsupp.support_filter] using hw)).1
  · intro w hw
    simp [scanPrefix, hw]
  · intro w hw
    simp [scanPrefix, not_lt_of_gt hw, ne_of_gt hw]

/-- Immediately before and after the current face, every boundary edge
belongs to the old edge field or the two lifted layers at that face. -/
theorem scan_boundary_support {n : ℕ} (B : Fin n → Arc L) (j : Fin n)
    (c : Chain (Word L n)) (ω : Set (Word L n)) (i : Word L n) (earlier : Word L n → Prop)
    (hi : i ∈ c.support) (hnew : ¬ earlier i)
    (hc : c ∈ localChains B 2) (hω : (↑(d n c).support : Set (Word L n)) ⊆ ω) :
    let q := scanAnchor B j i
    let P := scanPrefix B j c q earlier
    (↑(d n P).support : Set (Word L n)) ⊆ ω ∪ scanStrip B j q ∧
    (↑(d n (P + atom i)).support : Set (Word L n)) ⊆ ω ∪ scanStrip B j q := by
  dsimp only
  refine ⟨boundary_scanPrefix B j c ω _ earlier hc hω, ?_⟩
  have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hci : c i = 1 := hone _ (Finsupp.mem_support_iff.mp hi)
  have hP : scanPrefix B j c (scanAnchor B j i) earlier + atom i =
      scanPrefix B j c (scanAnchor B j i) (fun w => earlier w ∨ w = i) := by
    ext w
    by_cases hw : w = i
    · subst w
      simp [scanPrefix, atom, hci, hnew]
    · simp [scanPrefix, Finsupp.filter_apply, atom, Finsupp.single_eq_of_ne hw, hw]
  rw [hP]
  exact boundary_scanPrefix B j c ω _ _ hc hω

private def isEdgeTile : Tile L → Prop
  | vertex _ => False
  | edge _ => True

omit [NeZero L] in
private theorem wordTile_injective {n : ℕ} :
    Function.Injective (fun w : Word L n => fun i => wordTile i w) := by
  induction n with
  | zero =>
    intro a b _
    exact Subsingleton.elim a b
  | succ n ih =>
    rintro ⟨a, w⟩ ⟨b, v⟩ h
    have hab : a = b := congrFun h 0
    have hwv : w = v := ih (funext fun i => by
      simpa only [wordTile, Fin.cases_succ] using congrFun h i.succ)
    rw [hab, hwv]

omit [NeZero L] in
private theorem wordTile_inside {n : ℕ} (B : Fin n → Arc L) (w : Word L n)
    (hw : insideWord B w) (i : Fin n) : insideTile (B i) (wordTile i w) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨a, w⟩ := w
    obtain ⟨ha, hw⟩ := hw
    refine Fin.cases ha (fun i => ?_) i
    simpa [wordTile, Fin.tail] using ih (Fin.tail B) w hw i

omit [NeZero L] in
private theorem wordTile_not_edge_of_degree_zero {n : ℕ} (w : Word L n)
    (hw : degree w = 0) (i : Fin n) : ¬ isEdgeTile (wordTile i w) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨a, w⟩ := w
    cases a with
    | vertex x =>
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [wordTile, isEdgeTile]
      · simpa [wordTile] using ih w hw i
    | edge x => simp [degree] at hw

omit [NeZero L] in
private theorem exists_edgeAxis_of_degree_one {n : ℕ} (w : Word L n) (hw : degree w = 1) :
    ∃ k, ∀ i, isEdgeTile (wordTile i w) ↔ i = k := by
  induction n with
  | zero => simp [degree] at hw
  | succ n ih =>
    obtain ⟨a, w⟩ := w
    cases a with
    | vertex x =>
      obtain ⟨k, hk⟩ := ih w hw
      refine ⟨k.succ, fun i => Fin.cases ?_ (fun i => ?_) i⟩
      · simp [wordTile, isEdgeTile, Ne.symm (Fin.succ_ne_zero k)]
      · simpa [wordTile] using hk i
    | edge x =>
      have hzero : degree w = 0 := by simpa [degree] using hw
      refine ⟨0, fun i => Fin.cases ?_ (fun i => ?_) i⟩
      · simp [wordTile, isEdgeTile]
      · simpa [wordTile] using wordTile_not_edge_of_degree_zero w hzero i

private theorem tile_eq_of_anchor_and_edge (A : Arc L) {a b : Tile L}
    (h : tileAnchor A a = tileAnchor A b) (ht : isEdgeTile a ↔ isEdgeTile b) : a = b := by
  cases a <;> cases b <;> simp [isEdgeTile] at ht
  all_goals
    rename_i x y
    have hxy : x - A.start = y - A.start := Fin.ext h
    cases sub_left_inj.mp hxy
    rfl

omit [NeZero L] in
private theorem tileAnchor_le_width (A : Arc L) (t : Tile L) (ht : insideTile A t) :
    tileAnchor A t ≤ A.width := by
  cases t with
  | vertex x => exact ht
  | edge x => exact Nat.le_of_succ_le ht

private def stripCoordinate {n : ℕ} (B : Fin n → Arc L) (j : Fin n) (q : ℕ)
    (e : scanStrip B j q) (i : Fin n) : Fin (if i = j then 2 else (B i).width + 1) :=
  ⟨if i = j then scanAnchor B i e.val - q else scanAnchor B i e.val, by
    by_cases h : i = j
    · subst i
      simp
      rcases e.property.2.2 with he | he <;> omega
    · simp only [ite_eq_right h]
      exact Nat.lt_succ_of_le (tileAnchor_le_width _ _ (wordTile_inside B e.val e.property.1 i))⟩

private def stripEncoding {n : ℕ} (B : Fin n → Arc L) (j : Fin n) (q : ℕ)
    (e : scanStrip B j q) : Fin n × (∀ i : Fin n, Fin (if i = j then 2 else (B i).width + 1)) :=
  ⟨(exists_edgeAxis_of_degree_one e.val e.property.2.1).choose, stripCoordinate B j q e⟩

private theorem stripEncoding_injective {n : ℕ} (B : Fin n → Arc L) (j : Fin n) (q : ℕ) :
    Function.Injective (stripEncoding B j q) := by
  intro e f hef
  have hdir := congrArg Prod.fst hef
  have hcoord := congrArg Prod.snd hef
  have he := (exists_edgeAxis_of_degree_one e.val e.property.2.1).choose_spec
  have hf := (exists_edgeAxis_of_degree_one f.val f.property.2.1).choose_spec
  apply Subtype.ext
  apply wordTile_injective
  funext i
  apply tile_eq_of_anchor_and_edge (B i)
  · have hrank := congrArg Fin.val (congrFun hcoord i)
    by_cases h : i = j
    · subst i
      have hgap : scanAnchor B j e.val - q = scanAnchor B j f.val - q := by
        simpa [stripEncoding, stripCoordinate] using hrank
      change scanAnchor B j e.val = scanAnchor B j f.val
      rcases e.property.2.2 with heq | heq <;> rcases f.property.2.2 with hfq | hfq <;> omega
    · simpa only [stripEncoding, stripCoordinate, ite_eq_right h, scanAnchor] using hrank
  · rw [he i, hf i]
    exact Iff.of_eq (congrArg (i = ·) hdir)

theorem scanStrip_finite {n : ℕ} (B : Fin n → Arc L) (j : Fin n) (q : ℕ) :
    (scanStrip B j q).Finite :=
  Set.finite_def.mpr ⟨Fintype.ofInjective (stripEncoding B j q) (stripEncoding_injective B j q)⟩

/-- At most one edge per orientation and allowed anchor. -/
theorem scanStrip_card_le {n : ℕ} (B : Fin n → Arc L) (j : Fin n) (q : ℕ) :
    Nat.card (scanStrip B j q) ≤ n * ∏ i : Fin n, if i = j then 2 else (B i).width + 1 := by
  have h := Nat.card_le_card_of_injective (stripEncoding B j q) (stripEncoding_injective B j q)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using h

/-- The four-dimensional two-layer strip bound, with the scan coordinate
first and the other tangent coordinate second in the local lift. -/
theorem twoLayerStrip_card_le (B : Fin 4 → Arc L) (q r k : ℕ)
    (hy : (B 1).width < 3 * r) (hz : (B 2).width + 1 = k) (ht : (B 3).width + 1 = k) :
    Nat.card (scanStrip B 0 q) ≤ 8 * k ^ 2 * (3 * r + 1) := by
  have h := scanStrip_card_le B 0 q
  have hy' : (B 1).width + 1 ≤ 3 * r + 1 := by omega
  simp only [Fin.prod_univ_four] at h
  norm_num [hz, ht] at h
  calc
    _ ≤ 4 * (2 * ((B 1).width + 1) * k * k) := by
      simpa only [Nat.card_coe_set_eq, mul_assoc] using h
    _ = 8 * k ^ 2 * ((B 1).width + 1) := by
      rw [pow_two, show (8 : ℕ) = 4 * 2 by decide]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hy'

/-- The two-layer scan for a four-dimensional lifted slab patch.
The finite strip depends only on the patch and the current face. -/
theorem twoLayerScan (B : Fin 4 → Arc L) (c : Chain (Word L 4)) (ω : Set (Word L 4))
    (i : Word L 4) (earlier : Word L 4 → Prop) (hi : i ∈ c.support) (hnew : ¬ earlier i)
    (hc : c ∈ localChains B 2) (hω : (↑(d 4 c).support : Set (Word L 4)) ⊆ ω)
    (r k : ℕ) (hy : (B 1).width < 3 * r) (hz : (B 2).width + 1 = k) (ht : (B 3).width + 1 = k) :
    let q := scanAnchor B 0 i
    let D := (scanStrip_finite B 0 q).toFinset
    let P := scanPrefix B 0 c q earlier
    D.card ≤ 8 * k ^ 2 * (3 * r + 1) ∧
      (↑(d 4 P).support : Set (Word L 4)) ⊆ ω ∪ ↑D ∧
      (↑(d 4 (P + atom i)).support : Set (Word L 4)) ⊆ ω ∪ ↑D := by
  dsimp only
  let _ : Fintype (scanStrip B 0 (scanAnchor B 0 i)) :=
    (scanStrip_finite B 0 (scanAnchor B 0 i)).fintype
  refine ⟨?_, ?_⟩
  · rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
    exact twoLayerStrip_card_le B _ r k hy hz ht
  · simpa only [Set.Finite.coe_toFinset] using scan_boundary_support B 0 c ω i earlier hi hnew hc hω

end
end PaperA.Cubical.Grid
-/
-- P1 END PaperA.CubicalScan

-- P1 SOURCE PaperA.ShortBox block
/-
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
-/
-- P1 END PaperA.ShortBox
