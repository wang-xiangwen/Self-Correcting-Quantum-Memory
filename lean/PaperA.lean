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
