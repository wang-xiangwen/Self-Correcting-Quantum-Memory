module

public import PaperA.IsingNativeFoldedArm

/-!
# O.4 · Folded-current arm bound

Paper label: lem:A-folded-current.

Checked Lean declarations:
- `PaperA.Ising.Torus.native_folded_current_arm_bound`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.IsingBoltzmann block
/-
module

public import PaperA.IsingTorusPaths
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-! Identification with the zero-field Ising Boltzmann distribution and its
ferromagnetic activity x = tanh K. -/

@[expose] public section
namespace PaperA.Ising
noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

def isingWeight (G : Graph V E) (K : E → ℝ) (s : Bits V) : ℝ :=
  Real.exp (∑ e, K e * spinSign (s (G.src e) + s (G.dst e)))

def isingCorrelation (G : Graph V E) (K : E → ℝ) (u v : V) : ℝ :=
  (∑ s : Bits V, spinSign (s u + s v) * isingWeight G K s) /
    (∑ s : Bits V, isingWeight G K s)

omit [Fintype E] in
theorem fk_parameter_tanh (K : E → ℝ) (e : E) :
    bondFromActivity (fun f => Real.tanh (K f)) e = 1 - Real.exp (-2 * K e) := by
  have hpos := Real.exp_pos (K e)
  have hneg := Real.exp_pos (-K e)
  have hsum : 0 < Real.exp (K e) + Real.exp (-K e) := add_pos hpos hneg
  have hden : 0 < 1 + (Real.exp (K e) - Real.exp (-K e)) /
      (Real.exp (K e) + Real.exp (-K e)) := by
    have h := (div_lt_div_iff_of_pos_right hsum).mpr (show
      -(Real.exp (K e) + Real.exp (-K e)) < Real.exp (K e) - Real.exp (-K e) by linarith)
    rw [neg_div, div_self hsum.ne'] at h
    linarith
  have hsq : Real.exp (-2 * K e) = (Real.exp (-K e)) ^ 2 := by
    rw [show -2 * K e = -K e + -K e by ring, Real.exp_add, pow_two]
  change 2 * Real.tanh (K e) / (1 + Real.tanh (K e)) = _
  rw [Real.tanh_eq, hsq]
  have hprod : Real.exp (K e) * Real.exp (-K e) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = (Real.exp (K e) - Real.exp (-K e)) / Real.exp (K e) := by
      field_simp
      ring
    _ = _ := by
      field_simp
      linear_combination Real.exp (-K e) * hprod

private theorem spinSign_eq_if_equal (s t : Bit) : spinSign (s + t) = if s = t then 1 else -1 := by
  by_cases h : s = t
  · simp [h, ZModModule.add_self]
  · have hn : s + t ≠ 0 := by
      intro hz
      exact h (add_left_cancel (hz.trans (ZModModule.add_self _).symm)).symm
    simp [spinSign, h, hn]

theorem isingCorrelation_eq_spinBond (G : Graph V E) (K : E → ℝ) (u v : V) :
    isingCorrelation G K u v = spinCorrelation G (bondFromActivity (fun e => Real.tanh (K e))) u v := by
  let c := ∏ e, Real.exp (-K e)
  have hc : 0 < c := Finset.prod_pos fun _ _ => Real.exp_pos _
  have hweight (s : Bits V) :
      spinBondWeight G (bondFromActivity (fun e => Real.tanh (K e))) s = c * isingWeight G K s := by
    rw [spinBondWeight, isingWeight, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    rw [fk_parameter_tanh, spinSign_eq_if_equal, ← Real.exp_add]
    by_cases h : s (G.src e) = s (G.dst e)
    · simp [h]
    · simp [h]
      ring
  unfold isingCorrelation spinCorrelation
  simp_rw [hweight, ← mul_left_comm c, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hc.ne']

private theorem tanh_le_tanh {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  apply (Real.artanh_le_artanh_iff
    (Set.mem_Ioo.mpr ⟨Real.neg_one_lt_tanh a, Real.tanh_lt_one a⟩)
    (Set.mem_Ioo.mpr ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩)).mp
  simpa only [Real.artanh_tanh] using h

theorem isingCorrelation_eq_source (G : Graph V E) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e)
    (u v : V) :
    isingCorrelation G K u v = sourceCorrelation G (fun e => Real.tanh (K e)) u v := by
  rw [isingCorrelation_eq_spinBond]
  apply spinCorrelation_eq_sourceCorrelation
  intro e
  simpa using tanh_le_tanh (hK e)

theorem ising_source_path_bound (G : Graph V E) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e)
    (u v : V) :
    isingCorrelation G K u v ≤ ∑ P : Finset E,
      if ∃ S, SimplePath G u v P S then sourceWeight (fun e => Real.tanh (K e)) P else 0 := by
  rw [isingCorrelation_eq_source G K hK]
  apply sourceCorrelation_le_simplePaths
  intro e
  simpa using tanh_le_tanh (hK e)

namespace Torus

open PaperA.FK.Torus PaperA.Cubical
variable {L : ℕ} [NeZero L]

theorem torus_ising_high_temperature (hL : 5 ≤ L) (K : Bond L → ℝ) (Kmax : ℝ)
    (hK : ∀ e, 0 ≤ K e) (hM : 0 ≤ Kmax) (hcap : ∀ e, K e ≤ Kmax)
    (hsmall : 7 * Real.tanh Kmax < 1) (u : Vertex L) {k : ℕ} (hk : 1 ≤ k) :
    (∑ v ∈ (Finset.univ.filter fun v : Vertex L => k ≤ distance u v),
        isingCorrelation (graph L) K u v) ≤
      (8 / 7 : ℝ) * (7 * Real.tanh Kmax) ^ k / (1 - 7 * Real.tanh Kmax) := by
  simp only [isingCorrelation_eq_source (graph L) K hK]
  exact torus_source_path_sum hL (fun e => Real.tanh (K e))
    (fun e => by simpa using tanh_le_tanh (hK e))
    (by simpa using tanh_le_tanh hM)
    (fun e => tanh_le_tanh (hcap e)) hsmall u hk

end Torus
end
end PaperA.Ising
-/
-- P1 END PaperA.IsingBoltzmann

-- P1 SOURCE PaperA.IsingFoldedAssembly block
/-
module

public import PaperA.IsingFoldedSplit

/-! A single current on a graph partitioned into the first half, its
reflection, and exterior bonds. The exterior counts are fixed by the
switch and then summed out. -/

@[expose] public section
namespace PaperA.Ising.Folded
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Relay.Current

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]

abbrev AssembledEdges (E F : Type*) := E ⊕ (E ⊕ F)

def assembledGraph (G : Graph V E) (r : V ↪ V) (free : Graph V F) :
    Graph V (AssembledEdges E F) :=
  ⟨Sum.elim G.src (Sum.elim (mapVertices G r).src free.src),
    Sum.elim G.dst (Sum.elim (mapVertices G r).dst free.dst)⟩

def assembledCoupling (K : E → ℝ≥0) (Kfree : F → ℝ≥0) : AssembledEdges E F → ℝ≥0 :=
  Sum.elim K (Sum.elim K Kfree)

def assembleCounts (left right : E → ℕ) (free : F → ℕ) : AssembledEdges E F → ℕ :=
  Sum.elim left (Sum.elim right free)

omit [Fintype V] in
theorem assembled_boundary (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (left right : E → ℕ) (f : F → ℕ) :
    multiplicityBoundary (assembledGraph G r free) (assembleCounts left right f) =
      unlabelledBoundary G r (multiplicityBoundary free f) left right := by
  funext v
  simp only [multiplicityBoundary, unlabelledBoundary, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.add_apply, incident,
    assembledGraph, assembleCounts, Sum.elim_inl, Sum.elim_inr, add_assoc]
  rfl

theorem assembled_weight (K : E → ℝ≥0) (Kfree : F → ℝ≥0)
    (left right : E → ℕ) (f : F → ℕ) :
    currentWeight (assembledCoupling K Kfree) (assembleCounts left right f) =
      currentWeight Kfree f * (currentWeight K left * currentWeight K right) := by
  simp only [currentWeight, totalWeight, assembledCoupling, assembleCounts,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  ac_rfl

abbrev AssembledEvent (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (a : Bits V) (event : (E → ℕ) → Prop) :=
  {n : AssembledEdges E F → ℕ // multiplicityBoundary (assembledGraph G r free) n = a ∧
    event (n ∘ Sum.inl)}

def currentAssemblyEquiv (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (a : Bits V) (event : (E → ℕ) → Prop) :
    AssembledEvent G r free a event ≃
      Σ f : F → ℕ, CurrentPairEvent G r (multiplicityBoundary free f) a event where
  toFun n := by
    let l : E → ℕ := n.val ∘ Sum.inl
    let b : E → ℕ := n.val ∘ Sum.inr ∘ Sum.inl
    let f : F → ℕ := n.val ∘ Sum.inr ∘ Sum.inr
    have h : assembleCounts l b f = n.val := by
      funext e
      rcases e with e | e <;> first | rfl | cases e <;> rfl
    refine ⟨f, ⟨(l,b), ?_, n.property.2⟩⟩
    rw [← assembled_boundary G r free, h]
    exact n.property.1
  invFun p := ⟨assembleCounts p.2.val.1 p.2.val.2 p.1, by
    rw [assembled_boundary G r free]
    exact p.2.property⟩
  left_inv n := Subtype.ext (by
    funext e
    rcases e with e | e <;> first | rfl | cases e <;> rfl)
  right_inv _ := rfl

def assembledMass (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (K : E → ℝ≥0) (Kfree : F → ℝ≥0) (a : Bits V) (event : (E → ℕ) → Prop) : ℝ≥0∞ :=
  ∑' n : AssembledEvent G r free a event, currentWeight (assembledCoupling K Kfree) n.val

theorem assembledMass_eq_pair_sums (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (K : E → ℝ≥0) (Kfree : F → ℝ≥0) (a : Bits V) (event : (E → ℕ) → Prop) :
    assembledMass G r free K Kfree a event =
      ∑' f : F → ℕ, currentWeight Kfree f *
        (∑' p : CurrentPairEvent G r (multiplicityBoundary free f) a event,
          currentWeight K p.val.1 * currentWeight K p.val.2) := by
  unfold assembledMass
  rw [← (currentAssemblyEquiv G r free a event).symm.tsum_eq, tsum_sigma']
  apply tsum_congr
  intro f
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  exact assembled_weight K Kfree p.val.1 p.val.2 f

/-- For a graph given with its reflected pair partition, the full integer
current with a left odd-edge arm has mass at most the two-source mass. -/
theorem folded_assembled_current_le (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (plane : Finset V) (hplane : ∀ v ∈ plane, r v = v)
    (K : E → ℝ≥0) (Kfree : F → ℝ≥0) (u : V) :
    assembledMass G r free K Kfree 0 (fun n => ∃ v ∈ plane, Reach G (parity n) u v) ≤
      assembledMass G r free K Kfree (twoSource u (r u)) (fun _ => True) := by
  rw [assembledMass_eq_pair_sums, assembledMass_eq_pair_sums]
  apply tsum_le_tsum
  intro f
  change currentWeight Kfree f * _ ≤ currentWeight Kfree f * _
  gcongr
  exact folded_unlabelled_arm_le G r plane hplane (multiplicityBoundary free f) K u

end
end PaperA.Ising.Folded
-/
-- P1 END PaperA.IsingFoldedAssembly

-- P1 SOURCE PaperA.IsingFoldedCurrent block
/-
module

public import PaperA.IsingBoltzmann
public import PaperA.RelayCurrentParity

/-! The one-current folded switch. It uses one set of labelled copies for
each reflected pair. The two sides of a copy contribute to the same vertex
boundary, so reflection-plane endpoint charges cancel. -/

@[expose] public section
namespace PaperA.Ising.Folded
noncomputable section
open scoped Classical BigOperators ENNReal symmDiff
open PaperA.FK PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

def mapVertices (G : Graph V E) (r : V ↪ V) : Graph V E :=
  ⟨r ∘ G.src, r ∘ G.dst⟩

omit [Fintype V] [Fintype E] in
theorem simplePath_mapVertices {G : Graph V E} (r : V ↪ V)
    {u v : V} {P : Finset E} {S : Finset V} (p : SimplePath G u v P S) :
    SimplePath (mapVertices G r) (r u) (r v) P (S.map r) := by
  induction p with
  | nil u => simpa only [Finset.map_singleton] using SimplePath.nil (G := mapVertices G r) (r u)
  | @cons u w v e P S ends hU hE hTail ih =>
    have hEnds : ((mapVertices G r).src e = r u ∧ (mapVertices G r).dst e = r w) ∨
        ((mapVertices G r).src e = r w ∧ (mapVertices G r).dst e = r u) := by
      rcases ends with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [mapVertices, hs, hd]
    have hfresh : r u ∉ S.map r := by simpa using hU
    rw [Finset.map_insert]
    exact .cons hEnds hfresh hE ih

def boundary (G : Graph V E) (r : V ↪ V) (fixed : Bits V) {q : E → ℕ}
    (R : Finset (Copies q)) : Bits V :=
  colourBoundary G R + colourBoundary (mapVertices G r) (Finset.univ \ R) + fixed

abbrev Fibre (G : Graph V E) (r : V ↪ V) (fixed : Bits V) (q : E → ℕ) (a : Bits V) :=
  {R : Finset (Copies q) // boundary G r fixed R = a}

private theorem folded_path_boundary (G : Graph V E) (r : V ↪ V) {q : E → ℕ}
    {u v : V} {P : Finset (Copies q)} {S : Finset V}
    (p : SimplePath (copyGraph G q) u v P S) (hv : r v = v) :
    colourBoundary G P + colourBoundary (mapVertices G r) P = twoSource u (r u) := by
  have hp₁ : colourBoundary G P = twoSource u v := p.boundary
  have hp₂ : colourBoundary (mapVertices G r) P = twoSource (r u) (r v) :=
    (simplePath_mapVertices r p).boundary
  rw [hp₁, hp₂, hv]
  unfold twoSource
  calc
    _ = (Pi.single u 1 + Pi.single (r u) 1) + (Pi.single v 1 + Pi.single v 1) := by abel
    _ = _ := by simp [ZModModule.add_self]

theorem boundary_switch_on_fold (G : Graph V E) (r : V ↪ V) (fixed : Bits V)
    {q : E → ℕ} (R : Finset (Copies q))
    {u v : V} {P : Finset (Copies q)} {S : Finset V}
    (p : SimplePath (copyGraph G q) u v P S) (hv : r v = v) :
    boundary G r fixed (R ∆ P) = boundary G r fixed R + twoSource u (r u) := by
  rw [boundary, complement_switch, colourBoundary_switch, colourBoundary_switch]
  rw [← folded_path_boundary G r p hv]
  unfold boundary
  abel

def switchEquiv (G : Graph V E) (r : V ↪ V) (fixed : Bits V)
    {q : E → ℕ} (a : Bits V) {u v : V} {P : Finset (Copies q)} {S : Finset V}
    (p : SimplePath (copyGraph G q) u v P S) (hv : r v = v) :
    Fibre G r fixed q a ≃ Fibre G r fixed q (a + twoSource u (r u)) where
  toFun R := ⟨R.val ∆ P, by rw [boundary_switch_on_fold G r fixed R.val p hv, R.property]⟩
  invFun R := ⟨R.val ∆ P, by
    rw [boundary_switch_on_fold G r fixed R.val p hv, R.property, add_assoc,
      ZModModule.add_self, add_zero]⟩
  left_inv R := Subtype.ext (by
    ext i
    simp only [Finset.mem_symmDiff]
    tauto)
  right_inv R := Subtype.ext (by
    ext i
    simp only [Finset.mem_symmDiff]
    tauto)

def leftArm (G : Graph V E) (plane : Finset V) {q : E → ℕ}
    (R : Finset (Copies q)) (u : V) : Prop :=
  ∃ v ∈ plane, Reach G (parity (counts R)) u v

theorem folded_fibre_card_bound (G : Graph V E) (r : V ↪ V) (plane : Finset V)
    (hplane : ∀ v ∈ plane, r v = v) (fixed : Bits V) (q : E → ℕ) (u : V) :
    Nat.card { R : Fibre G r fixed q 0 // leftArm G plane R.val u } ≤
      Nat.card (Fibre G r fixed q (twoSource u (r u))) := by
  by_cases hn : Nonempty { R : Fibre G r fixed q 0 // leftArm G plane R.val u }
  · let X := Classical.choice hn
    obtain ⟨v, hv, hp⟩ := X.property
    have hsub : parity (counts X.val.val) ⊆ commonPositive q Finset.univ Finset.univ := by
      intro e he
      have h := mem_parity.mp he
      have heq := counts_le (q := q) X.val.val e
      simp [commonPositive, show 0 < q e by omega]
    have hReach := reach_mono G hsub hp
    obtain ⟨P, S, _, hs⟩ := (reach_copies hReach).exists_simplePath
    have hEq : Nat.card (Fibre G r fixed q 0) =
        Nat.card (Fibre G r fixed q (twoSource u (r u))) := by
      simpa only [zero_add] using Nat.card_congr (switchEquiv G r fixed 0 hs (hplane v hv))
    rw [← hEq]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  · have : IsEmpty { R : Fibre G r fixed q 0 // leftArm G plane R.val u } :=
      not_nonempty_iff.mp hn
    simp

def armMass {F : Type*} (G : Graph V E) (r : V ↪ V) (plane : Finset V)
    (fixed : F → Bits V) (weight : F → (E → ℕ) → ℝ≥0∞) (u : V) : ℝ≥0∞ :=
  ∑' f : F, ∑' q : E → ℕ, weight f q *
    Nat.card {R : Fibre G r (fixed f) q 0 // leftArm G plane R.val u}

def chargeMass {F : Type*} (G : Graph V E) (r : V ↪ V)
    (fixed : F → Bits V) (weight : F → (E → ℕ) → ℝ≥0∞) (a : Bits V) : ℝ≥0∞ :=
  ∑' f : F, ∑' q : E → ℕ, weight f q * Nat.card (Fibre G r (fixed f) q a)

theorem folded_current_arm_mass_le {F : Type*} (G : Graph V E) (r : V ↪ V)
    (plane : Finset V) (hplane : ∀ v ∈ plane, r v = v)
    (fixed : F → Bits V) (weight : F → (E → ℕ) → ℝ≥0∞) (u : V) :
    armMass G r plane fixed weight u ≤ chargeMass G r fixed weight (twoSource u (r u)) := by
  apply tsum_le_tsum
  intro f
  apply tsum_le_tsum
  intro q
  change weight f q * (Nat.card {R : Fibre G r (fixed f) q 0 // leftArm G plane R.val u} : ℝ≥0∞) ≤
    weight f q * (Nat.card (Fibre G r (fixed f) q (twoSource u (r u))) : ℝ≥0∞)
  gcongr
  exact folded_fibre_card_bound G r plane hplane (fixed f) q u

/-- The folded-current inequality after identifying the frozen and paired
mass with the actual graph partition. That geometric and partition
identification appears as the two explicit mass comparisons. -/
theorem folded_even_arm_le_ising {F CE : Type*} [Fintype CE]
    (full : Graph V CE) (G : Graph V E) (r : V ↪ V)
    (plane : Finset V) (hplane : ∀ v ∈ plane, r v = v)
    (fixed : F → Bits V) (weight : F → (E → ℕ) → ℝ≥0∞)
    (K : CE → ℝ) (hK : ∀ e, 0 ≤ K e) (u : V)
    (event : Finset CE → Prop) {C : ℝ} (hC : 0 < C)
    (hEven : ENNReal.ofReal (C * ∑ A : Finset CE,
      if (incident full).mulVecLin (edgeBits A) = 0 ∧ event A
      then sourceWeight (fun e => Real.tanh (K e)) A else 0) ≤ armMass G r plane fixed weight u)
    (hSources : chargeMass G r fixed weight (twoSource u (r u)) ≤ ENNReal.ofReal
      (C * sourceSum full (fun e => Real.tanh (K e)) (twoSource u (r u)))) :
    (∑ A : Finset CE, if (incident full).mulVecLin (edgeBits A) = 0 ∧ event A
        then sourceWeight (fun e => Real.tanh (K e)) A else 0) /
      sourceSum full (fun e => Real.tanh (K e)) 0 ≤ isingCorrelation full K u (r u) := by
  rw [isingCorrelation_eq_source full K hK, sourceCorrelation]
  have hx (e : CE) : 0 ≤ Real.tanh (K e) := by
    rw [Real.tanh_eq]
    exact div_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hK e])))
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hnonneg : 0 ≤ C * sourceSum full (fun e => Real.tanh (K e)) (twoSource u (r u)) := by
    refine mul_nonneg hC.le (Finset.sum_nonneg fun A _ => ?_)
    split
    · exact Finset.prod_nonneg fun e _ => hx e
    · exact le_rfl
  have hm := hEven.trans ((folded_current_arm_mass_le G r plane hplane fixed weight u).trans hSources)
  apply div_le_div_of_nonneg_right _ (sourceSum_zero_pos full _ hx).le
  exact le_of_mul_le_mul_left ((ENNReal.ofReal_le_ofReal_iff hnonneg).mp hm) hC

open PaperA.Cubical
open scoped Fin.NatCast

/-- Cyclic coordinate reflection through a vertex plane. -/
def axisReflection {L : ℕ} [NeZero L] (axis : Axis) (plane : Fin L) : Equiv.Perm (Vertex L) :=
  let f := fun u : Vertex L => Function.update u axis (plane + plane - u axis)
  have h : Function.Involutive f := by
    intro u
    funext j
    by_cases hj : j = axis
    · subst j
      simp [f]
    · simp [f, Function.update_of_ne hj]
  h.toPerm f

theorem axisReflection_fixed {L : ℕ} [NeZero L] (axis : Axis) (plane : Fin L)
    {u : Vertex L} (h : u axis = plane) :
    axisReflection axis plane u = u := by
  funext j
  by_cases hj : j = axis
  · subst j
    simp [axisReflection, h]
  · simp [axisReflection, Function.update_of_ne hj]

theorem axisReflection_root {L : ℕ} [NeZero L] (axis : Axis) (u : Vertex L) (n : ℕ) :
    axisReflection axis (u axis + (n : Fin L)) u =
      Function.update u axis (u axis + ((2 * n : ℕ) : Fin L)) := by
  funext j
  by_cases hj : j = axis
  · subst j
    simp [axisReflection, two_mul]
    abel
  · simp [axisReflection, Function.update_of_ne hj]

end
end PaperA.Ising.Folded
-/
-- P1 END PaperA.IsingFoldedCurrent

-- P1 SOURCE PaperA.IsingFoldedGraphTransport block
/-
module

public import PaperA.IsingGraphRelabel
public import PaperA.IsingFoldedParityBridge

/-! Identify the assembled folded law with the original edge set using a
disjoint half-box, its reflected image, and all remaining edges. -/

@[expose] public section
namespace PaperA.Ising.Folded
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.FK

variable {V E : Type*}

def restrictedGraph (G : Graph V E) (P : Finset E) : Graph V P :=
  ⟨G.src ∘ Subtype.val, G.dst ∘ Subtype.val⟩

variable [Fintype E]

def exteriorBonds (P : Finset E) (m : Equiv.Perm E) : Finset E :=
  Finset.univ.filter fun e => e ∉ P ∧ m.symm e ∉ P

private theorem reflected_not_in (P : Finset E) (m : Equiv.Perm E)
    (h : Disjoint P (P.map m.toEmbedding)) (a : P) : m a.val ∉ P :=
  fun ha => (Finset.disjoint_left.mp h ha) (Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩)

def pairedEdgesEquiv (P : Finset E) (m : Equiv.Perm E)
    (h : Disjoint P (P.map m.toEmbedding)) :
    AssembledEdges P (exteriorBonds P m) ≃ E where
  toFun := Sum.elim (fun a : P => a.val)
    (Sum.elim (fun a : P => m a.val) (fun a : exteriorBonds P m => a.val))
  invFun e :=
    if h₁ : e ∈ P then .inl ⟨e, h₁⟩
    else if h₂ : m.symm e ∈ P then .inr (.inl ⟨m.symm e, h₂⟩)
    else .inr (.inr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h₁, h₂⟩⟩)
  left_inv := by
    rintro (a | a | a)
    · simp [a.property]
    · simp [reflected_not_in P m h a, a.property]
    · have hnot := (Finset.mem_filter.mp a.property).2
      simp [hnot.1, hnot.2]
  right_inv := by
    intro e
    by_cases h₁ : e ∈ P
    · simp [h₁]
    · by_cases h₂ : m.symm e ∈ P <;> simp [h₁, h₂]

def pairedGraphRelabel (G : Graph V E) (P : Finset E) (m : GraphRelabel G G)
    (h : Disjoint P (P.map m.edge.toEmbedding)) :
    GraphRelabel
      (assembledGraph (restrictedGraph G P) m.vertex.toEmbedding
        (restrictedGraph G (exteriorBonds P m.edge))) G where
  vertex := Equiv.refl V
  edge := pairedEdgesEquiv P m.edge h
  ends := by
    rintro (a | a | a)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact m.ends a.val
    · exact Or.inl ⟨rfl, rfl⟩

private theorem reach_to_paired_half (G : Graph V E) (P : Finset E)
    (m : Equiv.Perm E) (h : Disjoint P (P.map m.toEmbedding))
    (A : Finset (AssembledEdges P (exteriorBonds P m)))
    {u v : V} (hp : Reach G ((A.map (pairedEdgesEquiv P m h).toEmbedding) ∩ P) u v) :
    Reach (restrictedGraph G P) (leftSupport A) u v := by
  induction hp with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e, he, hEnds⟩ := step
    have hmem := Finset.mem_inter.mp he
    let b : P := ⟨e, hmem.2⟩
    have heq : pairedEdgesEquiv P m h (.inl b) = e := rfl
    have hb : (Sum.inl b : AssembledEdges P (exteriorBonds P m)) ∈ A := by
      have he := hmem.1
      rw [← heq, Finset.mem_map_equiv, Equiv.symm_apply_apply] at he
      exact he
    have hLeft : b ∈ leftSupport A := by
      simp only [leftSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hb
    exact ih.tail ⟨b, hLeft, hEnds⟩

variable [Fintype V]

/-- The reflected arm inequality on the original graph, for any half whose
image is edge-disjoint and whose target vertices are fixed by reflection. -/
theorem reflected_even_arm_bound (G : Graph V E) (P : Finset E)
    (m : GraphRelabel G G) (h : Disjoint P (P.map m.edge.toEmbedding))
    (plane : Finset V) (hp : ∀ v ∈ plane, m.vertex v = v) (K : ℝ≥0) (u : V) :
    sourceEventSum G (fun _ => Real.tanh (K : ℝ)) 0
      (fun A => ∃ v ∈ plane, Reach G (A ∩ P) u v) /
      sourceSum G (fun _ => Real.tanh (K : ℝ)) 0 ≤
      isingCorrelation G (fun _ => (K : ℝ)) u (m.vertex u) := by
  let R := restrictedGraph G P
  let F := restrictedGraph G (exteriorBonds P m.edge)
  let rel := pairedGraphRelabel G P m h
  let Asm := assembledGraph R m.vertex.toEmbedding F
  let k (_ : AssembledEdges P (exteriorBonds P m.edge)) := (K : ℝ)
  let x (_ : AssembledEdges P (exteriorBonds P m.edge)) := Real.tanh (K : ℝ)
  have hK : 0 ≤ (K : ℝ) := K.property
  have hx : ∀ e, 0 ≤ x e := by
    intro e
    dsimp [x]
    rw [Real.tanh_eq]
    exact div_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
  let event (A : Finset (AssembledEdges P (exteriorBonds P m.edge))) :=
    ∃ v ∈ plane, Reach R (leftSupport A) u v
  have hBound := folded_assembled_even_arm_le R m.vertex.toEmbedding F
    plane hp (fun _ => K) (fun _ => K) u
  have hk : (fun e => (assembledCoupling (fun _ : P => K) (fun _ : exteriorBonds P m.edge => K) e : ℝ)) = k := by
    funext e
    rcases e with (a | a | a) <;> rfl
  have hxk : (fun e => Real.tanh
      (assembledCoupling (fun _ : P => K) (fun _ : exteriorBonds P m.edge => K) e : ℝ)) = x :=
    congrArg (fun c e => Real.tanh (c e)) hk
  dsimp only at hBound
  rw [hxk, hk] at hBound
  have hEq : sourceEventSum Asm x 0 event =
      ∑ A : Finset (AssembledEdges P (exteriorBonds P m.edge)),
        if (incident Asm).mulVecLin (edgeBits A) = 0 ∧
          (∃ v ∈ plane, Reach R (leftSupport A) u v)
        then sourceWeight x A else 0 := by
    unfold sourceEventSum
    apply Finset.sum_congr rfl
    intro A _
    by_cases he : (incident Asm).mulVecLin (edgeBits A) = 0 ∧
        ∃ v ∈ plane, Reach R (leftSupport A) u v <;> simp only [event, he, ite_false]
  have hZ : sourceSum G (fun _ => Real.tanh (K : ℝ)) 0 = sourceSum Asm x 0 :=
    rel.sourceSum_map _ _
  have hCorr : isingCorrelation G (fun _ => (K : ℝ)) u (m.vertex u) =
      isingCorrelation Asm k u (m.vertex u) := rel.isingCorrelation_map _ (fun _ => hK) _ _
  rw [hZ, hCorr, rel.sourceEventSum_map]
  apply (div_le_div_of_nonneg_right ?_ (sourceSum_zero_pos Asm x hx).le).trans hBound
  rw [← hEq]
  apply sourceEventSum_mono Asm x hx 0
  intro A hA
  obtain ⟨v, hv, hReach⟩ := hA
  exact ⟨v, hv, reach_to_paired_half G P m.edge h A hReach⟩

end
end PaperA.Ising.Folded
-/
-- P1 END PaperA.IsingFoldedGraphTransport

-- P1 SOURCE PaperA.IsingFoldedParityBridge block
/-
module

public import PaperA.IsingFoldedAssembly

/-! Parity projection of the assembled reflected current. The finite
high-temperature arm and the sourced partition use the same cosh factor. -/

@[expose] public section
namespace PaperA.Ising.Folded
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Relay.Current

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]

def leftSupport (A : Finset (AssembledEdges E F)) : Finset E :=
  Finset.univ.filter fun e => Sum.inl e ∈ A

theorem leftSupport_parity (n : AssembledEdges E F → ℕ) :
    leftSupport (parity n) = parity (n ∘ Sum.inl) := by
  ext e
  simp [leftSupport, mem_parity]

theorem assembledMass_eq_currentEventMass (G : Graph V E) (r : V ↪ V)
    (free : Graph V F) (K : E → ℝ≥0) (Kfree : F → ℝ≥0) (a : Bits V)
    (A : Finset E → Prop) :
    assembledMass G r free K Kfree a (fun n => A (parity n)) =
      currentEventMass (assembledGraph G r free) Finset.univ (assembledCoupling K Kfree)
        a (fun s => A (leftSupport s)) := by
  let C := CurrentOn (assembledGraph G r free) Finset.univ a
  let ok : Set C := {n | A (parity (n.val ∘ Sum.inl))}
  let e : AssembledEvent G r free a (fun n => A (parity n)) ≃ ok :=
    { toFun := fun n => ⟨⟨n.val, (fun _ h => (h (Finset.mem_univ _)).elim), n.property.1⟩,
        n.property.2⟩
      invFun := fun n => ⟨n.val.val, n.val.property.2, n.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold assembledMass currentEventMass
  rw [← e.symm.tsum_eq]
  let mass : C → ℝ≥0∞ := fun n => currentWeight (assembledCoupling K Kfree) n.val
  change (∑' n : ok, mass n.val) =
    ∑' n : C, if A (leftSupport (parity n.val)) then mass n else 0
  rw [tsum_subtype]
  apply tsum_congr
  intro n
  rw [leftSupport_parity]
  by_cases h : A (parity (n.val ∘ Sum.inl)) <;> simp [ok, Set.indicator, h]

/-- Exact upper bound for finite even-subgraph weights on a graph with a
given reflected edge partition and any fixed exterior graph. -/
theorem folded_assembled_parity_le (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (plane : Finset V) (hplane : ∀ v ∈ plane, r v = v)
    (K : E → ℝ≥0) (Kfree : F → ℝ≥0) (u : V) :
    paritySubgraphMass (assembledGraph G r free) Finset.univ (assembledCoupling K Kfree) 0
      (fun A => ∃ v ∈ plane, Reach G (leftSupport A) u v) ≤
      paritySubgraphMass (assembledGraph G r free) Finset.univ (assembledCoupling K Kfree)
        (twoSource u (r u)) (fun _ => True) := by
  have h := folded_assembled_current_le G r free plane hplane K Kfree u
  rw [assembledMass_eq_currentEventMass G r free K Kfree 0
      (fun A => ∃ v ∈ plane, Reach G A u v),
    assembledMass_eq_currentEventMass G r free K Kfree (twoSource u (r u)) (fun _ => True),
    currentEventMass_eq_paritySubgraphMass, currentEventMass_eq_paritySubgraphMass] at h
  let c := ∏ e : AssembledEdges E F, Real.cosh (assembledCoupling K Kfree e)
  have hc : 0 < c := Finset.prod_pos fun _ _ => Real.cosh_pos _
  have he : coshFactor Finset.univ (assembledCoupling K Kfree) = ENNReal.ofReal c :=
    (ofReal_finset_prod _ _ (fun _ => (Real.cosh_pos _).le)).symm
  rw [he] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp h

theorem folded_assembled_even_arm_le (G : Graph V E) (r : V ↪ V) (free : Graph V F)
    (plane : Finset V) (hplane : ∀ v ∈ plane, r v = v)
    (K : E → ℝ≥0) (Kfree : F → ℝ≥0) (u : V) :
    let full := assembledGraph G r free
    let Kfull := fun e => (assembledCoupling K Kfree e : ℝ)
    let x := fun e => Real.tanh (Kfull e)
    (∑ A : Finset (AssembledEdges E F),
      if (incident full).mulVecLin (edgeBits A) = 0 ∧
        (∃ v ∈ plane, Reach G (leftSupport A) u v) then sourceWeight x A else 0) /
      sourceSum full x 0 ≤ isingCorrelation full Kfull u (r u) := by
  intro full Kfull x
  let k := assembledCoupling K Kfree
  have hx : ∀ e, 0 ≤ x e := by
    intro e
    simpa [x, Kfull, maskedTanh] using (maskedTanh_nonneg Finset.univ k e)
  let W (a : Bits V) (B : Finset (AssembledEdges E F) → Prop) :=
    ∑ A : Finset (AssembledEdges E F), if (incident full).mulVecLin (edgeBits A) = a ∧ B A
      then sourceWeight x A else 0
  have hn (a) (B) : 0 ≤ W a B :=
    Finset.sum_nonneg fun A _ => by
      split
      · exact Finset.prod_nonneg fun e _ => hx e
      · exact le_rfl
  have hW (a) (B) : paritySubgraphMass full Finset.univ k a B = ENNReal.ofReal (W a B) := by
    unfold paritySubgraphMass W
    rw [ENNReal.ofReal_sum_of_nonneg (fun A _ => by split <;>
      first | exact Finset.prod_nonneg (fun e _ => hx e) | exact le_rfl)]
    apply Finset.sum_congr rfl
    intro A _
    have hmask : maskedTanh Finset.univ k = x := by funext e; simp [maskedTanh, x, Kfull, k]
    rw [hmask]
    split <;> simp_all
  have h := folded_assembled_parity_le G r free plane hplane K Kfree u
  change paritySubgraphMass full Finset.univ k 0 _ ≤
    paritySubgraphMass full Finset.univ k (twoSource u (r u)) _ at h
  rw [hW, hW] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (hn (twoSource u (r u)) (fun _ => True))).mp h
  have hTrue (a : Bits V) : W a (fun _ => True) = sourceSum full x a := by
    unfold W sourceSum
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : (incident full).mulVecLin (edgeBits A) = a <;> simp only [h, and_self, and_true, ite_true, ite_false]
  rw [hTrue] at hreal
  rw [isingCorrelation_eq_source full Kfull (fun e => NNReal.zero_le_coe), sourceCorrelation]
  apply div_le_div_of_nonneg_right _ (sourceSum_zero_pos full x hx).le
  calc
    _ = W 0 (fun A => ∃ v ∈ plane, Reach G (leftSupport A) u v) := by
      unfold W
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : (incident full).mulVecLin (edgeBits A) = 0 ∧
          ∃ v ∈ plane, Reach G (leftSupport A) u v <;> simp only [h, ite_true, ite_false]
    _ ≤ _ := hreal

end
end PaperA.Ising.Folded
-/
-- P1 END PaperA.IsingFoldedParityBridge

-- P1 SOURCE PaperA.IsingFoldedSplit block
/-
module

public import PaperA.IsingFoldedCurrent

/-! Binomial recombination of the labelled units in a reflected pair.
Both side boundaries are taken in the same graph of vertices. -/

@[expose] public section
namespace PaperA.Ising.Folded
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

def unlabelledBoundary (G : Graph V E) (r : V ↪ V) (fixed : Bits V)
    (left right : E → ℕ) : Bits V :=
  multiplicityBoundary G left + multiplicityBoundary (mapVertices G r) right + fixed

theorem boundary_eq_unlabelledBoundary (G : Graph V E) (r : V ↪ V) (fixed : Bits V)
    {q : E → ℕ} (R : Finset (Copies q)) :
    boundary G r fixed R =
      unlabelledBoundary G r fixed (redCount (splitOf R)) (blueCount (splitOf R)) := by
  rw [boundary, colourBoundary_counts, colourBoundary_counts, counts_compl]
  rfl

abbrev SplitEvent (G : Graph V E) (r : V ↪ V) (fixed a : Bits V)
    (q : E → ℕ) (event : (E → ℕ) → Prop) :=
  {s : Splits q // unlabelledBoundary G r fixed (redCount s) (blueCount s) = a ∧ event (redCount s)}

abbrev LabelEvent (G : Graph V E) (r : V ↪ V) (fixed a : Bits V)
    (q : E → ℕ) (event : (E → ℕ) → Prop) :=
  {R : Finset (Copies q) // boundary G r fixed R = a ∧ event (counts R)}

def labelSplitEquiv (G : Graph V E) (r : V ↪ V) (fixed a : Bits V)
    (q : E → ℕ) (event : (E → ℕ) → Prop) :
    LabelEvent G r fixed a q event ≃ (Σ s : SplitEvent G r fixed a q event, SplitFibre s.val) where
  toFun R := ⟨⟨splitOf R.val,
    (boundary_eq_unlabelledBoundary G r fixed R.val) ▸ R.property.1,
    R.property.2⟩, ⟨R.val, rfl⟩⟩
  invFun R := ⟨R.2.val, by
    rw [boundary_eq_unlabelledBoundary G r fixed R.2.val]
    change unlabelledBoundary G r fixed (redCount (splitOf R.2.val)) (blueCount (splitOf R.2.val)) = a ∧
      event (redCount (splitOf R.2.val))
    rw [R.2.property]
    exact R.1.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨s, hs⟩, ⟨R, hR⟩⟩
    change splitOf R = s at hR
    subst s
    rfl

theorem folded_total_eq_unlabelled (G : Graph V E) (r : V ↪ V) (fixed a : Bits V)
    (q : E → ℕ) (K : E → ℝ≥0) (event : (E → ℕ) → Prop) :
    currentWeight K q * Nat.card (LabelEvent G r fixed a q event) =
      ∑ s : SplitEvent G r fixed a q event,
        currentWeight K (redCount s.val) * currentWeight K (blueCount s.val) := by
  rw [Nat.card_congr (labelSplitEquiv G r fixed a q event), Nat.card_sigma]
  simp only [card_splitFibre, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => split_weight K s.val

abbrev CurrentPairEvent (G : Graph V E) (r : V ↪ V) (fixed a : Bits V)
    (event : (E → ℕ) → Prop) :=
  {p : (E → ℕ) × (E → ℕ) // unlabelledBoundary G r fixed p.1 p.2 = a ∧ event p.1}

def countTotal {G : Graph V E} {r : V ↪ V} {fixed a : Bits V}
    {event : (E → ℕ) → Prop} (p : CurrentPairEvent G r fixed a event) : E → ℕ :=
  p.val.1 + p.val.2

def splitCountEquiv (G : Graph V E) (r : V ↪ V) (fixed a : Bits V)
    (q : E → ℕ) (event : (E → ℕ) → Prop) :
    SplitEvent G r fixed a q event ≃
      {p : CurrentPairEvent G r fixed a event // countTotal p = q} where
  toFun s := ⟨⟨(redCount s.val, blueCount s.val), s.property⟩, funext (split_sum s.val)⟩
  invFun p := by
    let s : Splits q := fun e => ⟨p.val.val.1 e, by
      have h := congrFun p.property e
      change p.val.val.1 e + p.val.val.2 e = q e at h
      omega⟩
    have hblue : blueCount s = p.val.val.2 := by
      funext e
      have h := congrFun p.property e
      change p.val.val.1 e + p.val.val.2 e = q e at h
      change q e - p.val.val.1 e = _
      omega
    refine ⟨s, ?_⟩
    change unlabelledBoundary G r fixed p.val.val.1 (blueCount s) = a ∧ event p.val.val.1
    rw [hblue]
    exact p.val.property
  left_inv s := Subtype.ext (funext fun e => Fin.ext rfl)
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext e
      have h := congrFun p.property e
      change p.val.val.1 e + p.val.val.2 e = q e at h
      change q e - p.val.val.1 e = p.val.val.2 e
      omega

theorem folded_tsum_eq_unlabelled (G : Graph V E) (r : V ↪ V) (fixed a : Bits V)
    (K : E → ℝ≥0) (event : (E → ℕ) → Prop) :
    (∑' q, currentWeight K q * Nat.card (LabelEvent G r fixed a q event)) =
      ∑' p : CurrentPairEvent G r fixed a event,
        currentWeight K p.val.1 * currentWeight K p.val.2 := by
  let F (p : CurrentPairEvent G r fixed a event) :=
    currentWeight K p.val.1 * currentWeight K p.val.2
  change _ = ∑' p, F p
  rw [← tsum_fiberwise F countTotal]
  apply tsum_congr
  intro q
  change _ = ∑' p : {p : CurrentPairEvent G r fixed a event // countTotal p = q}, F p.val
  rw [folded_total_eq_unlabelled,
    ← (splitCountEquiv G r fixed a q event).tsum_eq (fun p => F p.val), tsum_fintype]
  rfl

theorem folded_unlabelled_arm_le (G : Graph V E) (r : V ↪ V) (plane : Finset V)
    (hplane : ∀ v ∈ plane, r v = v) (fixed : Bits V) (K : E → ℝ≥0) (u : V) :
    (∑' p : CurrentPairEvent G r fixed 0 (fun n => ∃ v ∈ plane, Reach G (parity n) u v),
        currentWeight K p.val.1 * currentWeight K p.val.2) ≤
      ∑' p : CurrentPairEvent G r fixed (twoSource u (r u)) (fun _ => True),
        currentWeight K p.val.1 * currentWeight K p.val.2 := by
  let event := fun n : E → ℕ => ∃ v ∈ plane, Reach G (parity n) u v
  rw [← folded_tsum_eq_unlabelled G r fixed 0 K event,
    ← folded_tsum_eq_unlabelled G r fixed (twoSource u (r u)) K (fun _ => True)]
  apply tsum_le_tsum
  intro q
  let e1 : LabelEvent G r fixed 0 q event ≃
      {R : Fibre G r fixed q 0 // leftArm G plane R.val u} :=
    { toFun := fun R => ⟨⟨R.val, R.property.1⟩, R.property.2⟩
      invFun := fun R => ⟨R.val.val, R.val.property, R.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let a := twoSource u (r u)
  let e2 : LabelEvent G r fixed a q (fun _ => True) ≃ Fibre G r fixed q a :=
    { toFun := fun R => ⟨R.val, R.property.1⟩
      invFun := fun R => ⟨R.val, R.property, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change currentWeight K q * (Nat.card (LabelEvent G r fixed 0 q event) : ℝ≥0∞) ≤
    currentWeight K q * (Nat.card (LabelEvent G r fixed a q (fun _ => True)) : ℝ≥0∞)
  rw [Nat.card_congr e1, Nat.card_congr e2]
  gcongr
  exact folded_fibre_card_bound G r plane hplane fixed q u

end
end PaperA.Ising.Folded
-/
-- P1 END PaperA.IsingFoldedSplit

-- P1 SOURCE PaperA.IsingNativeFoldedArm block
/-
module

public import PaperA.IsingTorusAxes
public import PaperA.IsingTorusReflectionBox
public import PaperA.IsingFoldedGraphTransport

/-! The folded-current arm bound on the physical four-dimensional torus. -/

@[expose] public section
namespace PaperA.Ising.Torus
noncomputable section
open scoped Classical Fin.NatCast NNReal
open PaperA.FK PaperA.FK.Torus PaperA.Cubical PaperA.Ising.Folded

variable {L : ℕ} [NeZero L]

def nativeEvenFaceArmProbability (o : Vertex L) (n : ℕ) (axis : Axis) (positive : Bool)
    (K : ℝ≥0) : ℝ :=
  sourceEventSum (graph L) (fun _ => Real.tanh (K : ℝ)) 0 (faceArm o n axis positive) /
    sourceSum (graph L) (fun _ => Real.tanh (K : ℝ)) 0

private theorem tanh_nonnegative (K : ℝ≥0) : 0 ≤ Real.tanh (K : ℝ) := by
  have hK : 0 ≤ (K : ℝ) := K.property
  rw [Real.tanh_eq]
  exact div_nonneg
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).le

theorem native_folded_current_to_reflected_root (hL : 5 ≤ L) (o : Vertex L) {n : ℕ}
    (hn : 4 * n < L) (axis : Axis) (positive : Bool) (K : ℝ≥0) :
    nativeEvenFaceArmProbability o n axis positive K ≤
      isingCorrelation (graph L) (fun _ => (K : ℝ)) o
        (axisReflection axis (sideCoordinate positive (o axis) n) o) := by
  let m := reflectionRelabel hL axis (sideCoordinate positive (o axis) n)
  have h := reflected_even_arm_bound (graph L) (pairedBoxBonds o n axis positive)
    m (image_reflect_disjoint hL o hn axis positive) (coordinateFace o n axis positive)
    (fun _ hv => reflect_fixes_face o n axis positive hv) K o
  apply (div_le_div_of_nonneg_right ?_ (sourceSum_zero_pos (graph L)
    (fun _ => Real.tanh (K : ℝ)) (fun _ => tanh_nonnegative K)).le).trans h
  apply sourceEventSum_mono _ _ (fun _ => tanh_nonnegative K) _
  intro A hA
  obtain ⟨v, hv, hReach⟩ := faceArm_first_hit o n axis positive A hA
  refine ⟨v, hv, reach_mono _ ?_ hReach⟩
  intro b hb
  simpa only [Finset.mem_inter] using hb

theorem reflected_root_eq_add_displacement (o : Vertex L) (n : ℕ) (axis : Axis) (positive : Bool) :
    axisReflection axis (sideCoordinate positive (o axis) n) o =
      o + axialDisplacement axis (signedCoordinate positive ((2*n : ℕ) : Fin L)) := by
  funext i
  by_cases h : i = axis
  · subst i
    cases positive <;>
      simp [axisReflection_apply, sideCoordinate, axialDisplacement, signedCoordinate,
        Pi.add_apply, two_mul] <;> abel
  · simp [axisReflection_apply, axialDisplacement, Function.update_of_ne h]

private theorem axialDisplacement_neg (axis : Axis) (t : Fin L) :
    axialDisplacement axis (-t) = -axialDisplacement axis t := by
  funext i
  by_cases h : i = axis
  · subst i
    simp [axialDisplacement]
  · simp [axialDisplacement, Function.update_of_ne h]

theorem isingCorrelation_inverse_displacement (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K) (d : Vertex L) :
    isingCorrelation (graph L) (fun _ => K) 0 (-d) =
      isingCorrelation (graph L) (fun _ => K) 0 d := by
  calc
    _ = isingCorrelation (graph L) (fun _ => K) d 0 := by
      simpa using (isingCorrelation_translation hL hK d 0 (-d)).symm
    _ = _ := isingCorrelation_swap _ _ _

private theorem nativeEvenFaceArmProbability_zero (o : Vertex L) (axis : Axis) (positive : Bool)
    (K : ℝ≥0) : nativeEvenFaceArmProbability o 0 axis positive K = 1 := by
  have ho : o ∈ coordinateFace o 0 axis positive := by
    apply Finset.mem_filter.mpr
    constructor
    · exact mem_supBall.mpr (by simp)
    · cases positive <;> simp [sideCoordinate, signedCoordinate]
  have hEvent : faceArm o 0 axis positive = fun _ => True := by
    funext A
    exact propext ⟨fun _ => trivial, fun _ => ⟨o, ho, .refl⟩⟩
  unfold nativeEvenFaceArmProbability
  rw [hEvent, sourceEventSum_true]
  exact div_self (sourceSum_zero_pos _ _ (fun _ => tanh_nonnegative K)).ne'

private theorem isingCorrelation_self (K : ℝ≥0) (o : Vertex L) :
    isingCorrelation (graph L) (fun _ => (K : ℝ)) o o = 1 := by
  rw [isingCorrelation_eq_source (graph L) (fun _ => (K : ℝ)) (fun _ => K.property) o o]
  unfold sourceCorrelation
  rw [show twoSource o o = 0 by exact ZModModule.add_self _]
  exact div_self (sourceSum_zero_pos _ _ (fun _ => tanh_nonnegative K)).ne'

/-- Appendix A, folded-current arm bound. Every side of the cyclic box of
radius `L / 16` has the same upper bound by the canonical axial two-point
function. The edge distribution is the normalized homogeneous even-subgraph
law. -/
theorem native_folded_current_arm_bound (o : Vertex L) (axis : Axis) (positive : Bool) (K : ℝ≥0) :
    nativeEvenFaceArmProbability o (L / 16) axis positive K ≤
      isingCorrelation (graph L) (fun _ => (K : ℝ)) 0
        (axialDisplacement (0 : Axis) ((2 * (L / 16) : ℕ) : Fin L)) := by
  by_cases hL : 5 ≤ L
  · have hn : 4 * (L / 16) < L := by omega
    have h := native_folded_current_to_reflected_root hL o hn axis positive K
    rw [reflected_root_eq_add_displacement] at h
    let d := axialDisplacement axis (signedCoordinate positive ((2 * (L / 16) : ℕ) : Fin L))
    have hTrans := isingCorrelation_translation hL K.property o 0 d
    rw [zero_add, add_comm d o] at hTrans
    change nativeEvenFaceArmProbability o (L / 16) axis positive K ≤
      isingCorrelation (graph L) (fun _ => (K : ℝ)) o (o + d) at h
    have h' := h.trans_eq hTrans
    have hSign : isingCorrelation (graph L) (fun _ => (K : ℝ)) 0 d =
        isingCorrelation (graph L) (fun _ => (K : ℝ)) 0
          (axialDisplacement axis ((2 * (L / 16) : ℕ) : Fin L)) := by
      cases positive
      · simp only [d, signedCoordinate, Bool.false_eq_true, ite_false, axialDisplacement_neg]
        exact isingCorrelation_inverse_displacement hL K.property _
      · rfl
    exact (h'.trans_eq hSign).trans_eq (isingCorrelation_change_axis hL K.property axis (0 : Axis) _)
  · have hn : L / 16 = 0 := by omega
    rw [hn, nativeEvenFaceArmProbability_zero]
    have hzero : axialDisplacement (0 : Axis) (((2 * 0 : ℕ)) : Fin L) = 0 := by
      simp [axialDisplacement]
    rw [hzero, isingCorrelation_self]

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingNativeFoldedArm

-- P1 SOURCE PaperA.IsingSpinBond block
/-
module

public import PaperA.IsingSourcePaths

/-! The finite spin expansion and the Edwards–Sokal equality on the same
graph, with edge-dependent parameters and all isolated vertices retained. -/

@[expose] public section
namespace PaperA.Ising
noncomputable section
open scoped Classical BigOperators
open PaperA.FK

def spinSign (a : Bit) : ℝ := if a = 0 then 1 else -1

private theorem bit_zero_or_one (a : Bit) : a = 0 ∨ a = 1 := by
  have hv := a.val_lt
  have hh : a.val = 0 ∨ a.val = 1 := by omega
  rcases hh with hh | hh
  · exact Or.inl ((ZMod.val_eq_zero _).mp hh)
  · right
    apply ZMod.val_injective 2
    rw [hh, ZMod.val_one'' (by decide : 2 ≠ 1)]

@[simp] theorem spinSign_zero : spinSign 0 = 1 := by simp [spinSign]
@[simp] theorem spinSign_one : spinSign 1 = -1 := by simp [spinSign]

theorem spinSign_add (a b : Bit) : spinSign (a + b) = spinSign a * spinSign b := by
  rcases bit_zero_or_one a with rfl | rfl <;> rcases bit_zero_or_one b with rfl | rfl <;>
    simp [show (1 : Bit) + 1 = 0 by decide]

private theorem spinSign_sum {ι : Type*} (s : Finset ι) (f : ι → Bit) :
    spinSign (∑ i ∈ s, f i) = ∏ i ∈ s, spinSign (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, spinSign_add, ih]

private theorem sum_spinCharacter {I : Type*} [Fintype I] (q : Bits I) :
    (∑ s : Bits I, spinSign (dotProduct q s)) = if q = 0 then 2 ^ Fintype.card I else 0 := by
  by_cases h : q = 0
  · subst q
    simp [ZMod.card]
  · rw [ite_eq_right h]
    have hn : ∃ i, q i ≠ 0 := by
      by_contra! hz
      exact h (funext hz)
    obtain ⟨i, hi⟩ := hn
    have hq : q i = 1 := (bit_zero_or_one _).resolve_left hi
    let b : Bits I := Pi.single i 1
    have hdot : dotProduct q b = 1 := by
      simp [dotProduct, b, Pi.single_apply, mul_ite, hq]
    have hshift (s : Bits I) : spinSign (dotProduct q (s + b)) = -spinSign (dotProduct q s) := by
      rw [dotProduct_add, hdot, spinSign_add, spinSign_one, mul_neg, mul_one]
    have hsum := Equiv.sum_comp (Equiv.addRight b) (fun s : Bits I => spinSign (dotProduct q s))
    change (∑ s : Bits I, spinSign (dotProduct q (s + b))) = _ at hsum
    simp only [hshift, Finset.sum_neg_distrib] at hsum
    linarith

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem dotProduct_twoSource (u v : V) (s : Bits V) :
    dotProduct (twoSource u v) s = s u + s v := by
  rw [twoSource, add_dotProduct, single_dotProduct, single_dotProduct]
  simp

private theorem dotProduct_boundary (G : Graph V E) (A : Finset E) (s : Bits V) :
    dotProduct ((incident G).mulVecLin (edgeBits A)) s = ∑ e ∈ A, (s (G.src e) + s (G.dst e)) := by
  rw [Matrix.mulVecLin_apply, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct]
  calc
    _ = ∑ e : E, if e ∈ A then s (G.src e) + s (G.dst e) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      have h : Matrix.vecMul s (incident G) e = s (G.src e) + s (G.dst e) := by
        simp [Matrix.vecMul, dotProduct, incident, mul_add, Finset.sum_add_distrib, mul_ite]
      by_cases he : e ∈ A <;> simp [h, edgeBits, he]
    _ = _ := by rw [← Finset.sum_filter]; simp

def highTempSpinWeight (G : Graph V E) (x : E → ℝ) (s : Bits V) : ℝ :=
  ∏ e, (1 + x e * spinSign (s (G.src e) + s (G.dst e)))

private theorem highTempSpinWeight_expand (G : Graph V E) (x : E → ℝ) (s : Bits V) :
    highTempSpinWeight G x s = ∑ A : Finset E,
      sourceWeight x A * spinSign (dotProduct ((incident G).mulVecLin (edgeBits A)) s) := by
  unfold highTempSpinWeight
  simp_rw [add_comm (1 : ℝ)]
  rw [← sum_selected]
  apply Finset.sum_congr rfl
  intro A _
  rw [dotProduct_boundary, spinSign_sum, sourceWeight, ← Finset.prod_mul_distrib]
  simp [selected]

theorem highTemp_spin_expansion (G : Graph V E) (x : E → ℝ) (ξ : Bits V) :
    (∑ s : Bits V, spinSign (dotProduct ξ s) * highTempSpinWeight G x s) =
      2 ^ Fintype.card V * sourceSum G x ξ := by
  rw [sourceSum, Finset.mul_sum]
  simp_rw [highTempSpinWeight_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  let B := (incident G).mulVecLin (edgeBits A)
  change (∑ s : Bits V, spinSign (dotProduct ξ s) *
    (sourceWeight x A * spinSign (dotProduct B s))) =
    2 ^ Fintype.card V * (if B = ξ then sourceWeight x A else 0)
  have hterm (s : Bits V) :
      spinSign (dotProduct ξ s) * (sourceWeight x A * spinSign (dotProduct B s)) =
      sourceWeight x A * spinSign (dotProduct (ξ + B) s) := by
    rw [add_dotProduct, spinSign_add]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_spinCharacter]
  have hzero : ξ + B = 0 ↔ B = ξ := by
    constructor
    · intro h
      exact add_left_cancel (h.trans (ZModModule.add_self ξ).symm)
    · intro h
      rw [h, ZModModule.add_self]
  rw [if_congr hzero rfl rfl]
  by_cases h : B = ξ <;> simp [h, mul_comm]

/-- Spin weight with the common factor exp(∑ Kₑ) removed, where
the FK parameter is pₑ = 1 - exp(-2 Kₑ). -/
def spinBondWeight (G : Graph V E) (p : E → ℝ) (s : Bits V) : ℝ :=
  ∏ e, (1 - p e + if s (G.src e) = s (G.dst e) then p e else 0)

def spinCorrelation (G : Graph V E) (p : E → ℝ) (u v : V) : ℝ :=
  (∑ s : Bits V, spinSign (s u + s v) * spinBondWeight G p s) /
    (∑ s : Bits V, spinBondWeight G p s)

def bondFromActivity (x : E → ℝ) (e : E) : ℝ := 2 * x e / (1 + x e)

omit [Fintype V] [Fintype E] in
theorem bondFromActivity_mem (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) :
    admissible (bondFromActivity x) := by
  intro e
  have h : 0 < 1 + x e := by linarith [(hx e).1]
  exact ⟨div_nonneg (mul_nonneg (by norm_num) (hx e).1) h.le,
    (div_le_iff₀ h).mpr (by linarith [(hx e).2])⟩

theorem spinCorrelation_eq_sourceCorrelation (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (u v : V) :
    spinCorrelation G (bondFromActivity x) u v = sourceCorrelation G x u v := by
  let C := ∏ e, (1 + x e)⁻¹
  have hC : 0 < C := Finset.prod_pos fun e _ => inv_pos.mpr (by linarith [hx e])
  have hw (s : Bits V) : spinBondWeight G (bondFromActivity x) s = C * highTempSpinWeight G x s := by
    rw [spinBondWeight, highTempSpinWeight, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    have hne : 1 + x e ≠ 0 := ne_of_gt (by linarith [hx e])
    by_cases h : s (G.src e) = s (G.dst e)
    · simp [bondFromActivity, h, ZModModule.add_self]
      field_simp
    · have ha : s (G.src e) + s (G.dst e) ≠ 0 := by
        intro hz
        exact h (add_left_cancel (hz.trans (ZModModule.add_self _).symm)).symm
      simp [bondFromActivity, h, spinSign, ha]
      field_simp
      ring
  have hden := highTemp_spin_expansion G x (0 : Bits V)
  simp only [zero_dotProduct, spinSign_zero, one_mul] at hden
  have hnum := highTemp_spin_expansion G x (twoSource u v)
  simp only [dotProduct_twoSource] at hnum
  unfold spinCorrelation sourceCorrelation
  simp_rw [hw, ← mul_left_comm C, ← Finset.mul_sum]
  rw [hnum, hden]
  have hpow : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_pos hC hpow).ne']

omit [Fintype V] in
private theorem spinBondWeight_expand (G : Graph V E) (p : E → ℝ) (s : Bits V) :
    spinBondWeight G p s = ∑ A : Finset E,
      if s ∈ spins G A then ∏ e, bondFactor p A e else 0 := by
  unfold spinBondWeight
  simp_rw [add_comm (1 - p _)]
  rw [← sum_selected]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hs : s ∈ spins G A
  · rw [ite_eq_left hs]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ A
    · simp [he, hs e he, bondFactor]
    · simp [he, bondFactor]
  · rw [ite_eq_right hs]
    change ¬ ∀ e ∈ A, s (G.src e) = s (G.dst e) at hs
    push Not at hs
    obtain ⟨e, he, hne⟩ := hs
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, hne])

omit [Fintype E] in
private theorem cluster_sign_sum (G : Graph V E) (A : Finset E) (u v : V) :
    (∑ s : spins G A, spinSign (s.val u + s.val v)) =
      if Reach G A u v then 2 ^ clusters G A else 0 := by
  let _ : Fintype (Component G A) := Fintype.ofFinite _
  let e := (clusterSpins G A).toEquiv
  rw [← e.symm.sum_comp]
  change (∑ s : Bits (Component G A),
    spinSign (s (componentOf G A u) + s (componentOf G A v))) = _
  simp_rw [← dotProduct_twoSource (componentOf G A u) (componentOf G A v)]
  rw [sum_spinCharacter, ← componentOf_eq_iff_reach, clusters, Nat.card_eq_fintype_card]
  have h (a b : Component G A) : twoSource a b = 0 ↔ a = b := by
    constructor
    · intro h
      by_contra hne
      have h' := congrFun h a
      simp [twoSource, hne] at h'
    · rintro rfl
      simp [twoSource, ZModModule.add_self]
  simp only [h]

theorem spinCorrelation_eq_fk_connected (G : Graph V E) (p : E → ℝ)
    (u v : V) :
    spinCorrelation G p u v = graphEvent G p (fun A => Reach G A u v) := by
  have hnum (u v : V) : (∑ s : Bits V, spinSign (s u + s v) * spinBondWeight G p s) =
      ∑ A : Finset E, if Reach G A u v then weight G p A else 0 := by
    simp_rw [spinBondWeight_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro A _
    have hterm (s : Bits V) :
        spinSign (s u + s v) * (if s ∈ spins G A then ∏ e, bondFactor p A e else 0) =
        if s ∈ spins G A then (∏ e, bondFactor p A e) * spinSign (s u + s v) else 0 := by
      split <;> simp [mul_comm]
    simp only [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    rw [← Finset.sum_attach]
    change (∏ e, bondFactor p A e) *
      (∑ s : {s : Bits V // s ∈ (Finset.univ : Finset (Bits V)).filter (· ∈ spins G A)},
        spinSign (s.val u + s.val v)) = _
    let F : {s : Bits V // s ∈ (Finset.univ : Finset (Bits V)).filter (· ∈ spins G A)} ≃ spins G A :=
      Equiv.subtypeEquivRight (by simp)
    change (∏ e, bondFactor p A e) * (∑ s, spinSign ((F s).val u + (F s).val v)) = _
    have hF := Equiv.sum_comp F (fun s : spins G A => spinSign (s.val u + s.val v))
    rw [hF, cluster_sign_sum, weight]
    split <;> simp [mul_comm]
  have hden : (∑ s : Bits V, spinBondWeight G p s) = partition G p := by
    simpa [ZModModule.add_self, show ∀ A : Finset E, Reach G A u u from
      fun _ => Relation.ReflTransGen.refl, partition] using hnum u u
  rw [spinCorrelation, hnum, hden, Finset.sum_div, graphEvent]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : Reach G A u v <;> simp [h, graphLaw]

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingSpinBond

-- P1 SOURCE PaperA.IsingTorusAxes block
/-
module

public import PaperA.IsingTorusIsometries

/-! Coordinate permutations of the physical torus and their action on
axial displacements in the homogeneous Ising two-point function. -/

@[expose] public section
namespace PaperA.Ising.Torus
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Cubical

variable {L : ℕ} [NeZero L]

def axialDisplacement (i : Axis) (s : Fin L) : Vertex L := Function.update 0 i s

def permuteVertex (p : Equiv.Perm Axis) : Equiv.Perm (Vertex L) where
  toFun x i := x (p.symm i)
  invFun x i := x (p i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

@[simp] theorem permuteVertex_apply (p : Equiv.Perm Axis) (x : Vertex L) (i : Axis) :
    permuteVertex p x i = x (p.symm i) := rfl

@[simp] theorem permuteVertex_zero (p : Equiv.Perm Axis) :
    permuteVertex p (0 : Vertex L) = 0 := rfl

theorem permuteVertex_displacement (p : Equiv.Perm Axis) (i : Axis) (s : Fin L) :
    permuteVertex p (axialDisplacement i s) = axialDisplacement (p i) s := by
  funext j
  by_cases h : j = p i
  · subst j
    simp [axialDisplacement]
  · have h' : p.symm j ≠ i := fun hj => h (by simpa using congrArg p hj)
    simp [axialDisplacement, Function.update_of_ne h, Function.update_of_ne h']

theorem permuteVertex_forward (p : Equiv.Perm Axis) (d : Axis) (x : Vertex L) :
    permuteVertex p (forwardVertex d x) = forwardVertex (p d) (permuteVertex p x) := by
  funext j
  by_cases h : j = p d
  · subst j
    simp [forwardVertex]
  · have h' : p.symm j ≠ d := fun hj => h (by simpa using congrArg p hj)
    simp [forwardVertex, Function.update_of_ne h, Function.update_of_ne h']

def permuteBond (hL : 5 ≤ L) (p : Equiv.Perm Axis) : Equiv.Perm (Bond L) :=
  (bondAnchorEquiv hL).trans ((p.prodCongr (permuteVertex p)).trans (bondAnchorEquiv hL).symm)

theorem permuteBond_ofAnchor (hL : 5 ≤ L) (p : Equiv.Perm Axis) (d : Axis) (x : Vertex L) :
    permuteBond hL p (bondOfAnchor hL d x) = bondOfAnchor hL (p d) (permuteVertex p x) := by
  change bondOfAnchor hL (p (bondAnchor (bondOfAnchor hL d x)).1)
    (permuteVertex p (bondAnchor (bondOfAnchor hL d x)).2) = _
  rw [bondAnchor_bondOfAnchor]

theorem permuteBond_endpoint_pair (hL : 5 ≤ L) (p : Equiv.Perm Axis) (b : Bond L) :
    ({(graph L).src (permuteBond hL p b), (graph L).dst (permuteBond hL p b)} : Finset (Vertex L)) =
      {permuteVertex p ((graph L).src b), permuteVertex p ((graph L).dst b)} := by
  obtain ⟨⟨d,x⟩, rfl⟩ := (bondAnchorEquiv hL).symm.surjective b
  rw [show (bondAnchorEquiv hL).symm (d, x) = bondOfAnchor hL d x from rfl]
  have hend := congrArg (Finset.map (permuteVertex p).toEmbedding)
    (graph_endpoints_bondOfAnchor hL d x)
  simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
    ← forwardVertex_eq] at hend
  rw [permuteBond_ofAnchor, graph_endpoints_bondOfAnchor, hend]
  simp only [← forwardVertex_eq, permuteVertex_forward]

def axisRelabel (hL : 5 ≤ L) (p : Equiv.Perm Axis) : GraphRelabel (graph L) (graph L) where
  vertex := permuteVertex p
  edge := permuteBond hL p
  ends b := ordered_or_swapped_of_pair_eq (permuteBond_endpoint_pair hL p b)

theorem isingCorrelation_change_axis (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K)
    (i j : Axis) (t : Fin L) :
    isingCorrelation (graph L) (fun _ => K) 0 (axialDisplacement i t) =
      isingCorrelation (graph L) (fun _ => K) 0 (axialDisplacement j t) := by
  let p := Equiv.swap i j
  have h := (axisRelabel hL p).isingCorrelation_map (fun _ => K) (fun _ => hK)
    0 (axialDisplacement i t)
  change isingCorrelation (graph L) (fun _ => K) (permuteVertex p 0)
    (permuteVertex p (axialDisplacement i t)) = _ at h
  rw [permuteVertex_zero, permuteVertex_displacement, show p i = j by simp [p]] at h
  exact h.symm

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingTorusAxes

-- P1 SOURCE PaperA.IsingTorusIsometries block
/-
module

public import PaperA.IsingGraphRelabel
public import PaperA.IsingFoldedCurrent
public import PaperA.IsingTorusBondAnchors

/-! Reflections and translations of the physical periodic bond set.
All formulas use the positive cyclic anchor of an unoriented bond. -/

@[expose] public section
namespace PaperA.Ising.Torus
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Cubical
open PaperA.Ising.Folded

variable {L : ℕ} [NeZero L]

def forwardVertex (i : Axis) (x : Vertex L) : Vertex L :=
  Function.update x i (x i + 1)

theorem forwardVertex_eq (i : Axis) (x : Vertex L) :
    forwardVertex i x = Function.update x i (x i + 1) := rfl

theorem axisReflection_apply (i : Axis) (p : Fin L) (x : Vertex L) :
    axisReflection i p x = Function.update x i (p + p - x i) := rfl

@[simp] theorem axisReflection_same (i : Axis) (p : Fin L) (x : Vertex L) :
    axisReflection i p (axisReflection i p x) = x :=
  (axisReflection i p).symm_apply_apply x

private theorem reflect_forward_reflect (i : Axis) (p : Fin L) (x : Vertex L) :
    forwardVertex i (axisReflection i p (forwardVertex i x)) = axisReflection i p x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [forwardVertex, axisReflection_apply]
    abel
  · simp [forwardVertex, axisReflection_apply, Function.update_of_ne hj]

private theorem reflect_forward_other {i d : Axis} (hd : d ≠ i) (p : Fin L) (x : Vertex L) :
    forwardVertex d (axisReflection i p x) = axisReflection i p (forwardVertex d x) := by
  funext j
  by_cases hi : j = i
  · subst j
    simp [forwardVertex, axisReflection_apply, Function.update_of_ne hd.symm]
  · by_cases hj : j = d
    · subst j
      simp [forwardVertex, axisReflection_apply, Function.update_of_ne hd]
    · simp [forwardVertex, axisReflection_apply, Function.update_of_ne hi, Function.update_of_ne hj]

def reflectAnchor (i : Axis) (p : Fin L) (a : Axis × Vertex L) : Axis × Vertex L :=
  (a.1, if a.1 = i then axisReflection i p (forwardVertex a.1 a.2) else axisReflection i p a.2)

theorem reflectAnchor_involutive (i : Axis) (p : Fin L) : Function.Involutive (reflectAnchor i p) := by
  rintro ⟨d,x⟩
  by_cases h : d = i
  · subst d
    simp [reflectAnchor, reflect_forward_reflect]
  · simp only [reflectAnchor, ite_eq_right h, axisReflection_same]

def reflectBond (hL : 5 ≤ L) (i : Axis) (p : Fin L) : Equiv.Perm (Bond L) :=
  (bondAnchorEquiv hL).trans
    (((reflectAnchor_involutive i p).toPerm (reflectAnchor i p)).trans (bondAnchorEquiv hL).symm)

theorem reflectBond_ofAnchor (hL : 5 ≤ L) (i d : Axis) (p : Fin L) (x : Vertex L) :
    reflectBond hL i p (bondOfAnchor hL d x) =
      bondOfAnchor hL d (if d = i then axisReflection i p (forwardVertex d x) else axisReflection i p x) := by
  change bondOfAnchor hL (reflectAnchor i p (bondAnchor (bondOfAnchor hL d x))).1
    (reflectAnchor i p (bondAnchor (bondOfAnchor hL d x))).2 = _
  rw [bondAnchor_bondOfAnchor]
  rfl

theorem reflectBond_endpoint_pair (hL : 5 ≤ L) (i : Axis) (p : Fin L) (b : Bond L) :
    ({(graph L).src (reflectBond hL i p b), (graph L).dst (reflectBond hL i p b)} : Finset (Vertex L)) =
      {(axisReflection i p) ((graph L).src b), (axisReflection i p) ((graph L).dst b)} := by
  obtain ⟨⟨d,x⟩, rfl⟩ := (bondAnchorEquiv hL).symm.surjective b
  rw [show (bondAnchorEquiv hL).symm (d, x) = bondOfAnchor hL d x from rfl]
  have hend := congrArg (Finset.map (axisReflection i p).toEmbedding)
    (graph_endpoints_bondOfAnchor hL d x)
  simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
    ← forwardVertex_eq] at hend
  rw [reflectBond_ofAnchor, graph_endpoints_bondOfAnchor, hend]
  simp only [← forwardVertex_eq]
  by_cases h : d = i
  · subst d
    simp [reflect_forward_reflect, Finset.pair_comm]
  · simp [h, reflect_forward_other h]

def reflectionRelabel (hL : 5 ≤ L) (i : Axis) (p : Fin L) : GraphRelabel (graph L) (graph L) where
  vertex := axisReflection i p
  edge := reflectBond hL i p
  ends b := ordered_or_swapped_of_pair_eq (reflectBond_endpoint_pair hL i p b)

def translateVertex (s : Vertex L) : Equiv.Perm (Vertex L) := Equiv.addRight s

@[simp] theorem translateVertex_apply (s x : Vertex L) : translateVertex s x = x + s := rfl

theorem forward_translate (d : Axis) (x s : Vertex L) :
    forwardVertex d (translateVertex s x) = translateVertex s (forwardVertex d x) := by
  funext j
  by_cases hj : j = d
  · subst j
    simp [forwardVertex, add_right_comm]
  · simp [forwardVertex, Function.update_of_ne hj]

def translateBond (hL : 5 ≤ L) (s : Vertex L) : Equiv.Perm (Bond L) :=
  (bondAnchorEquiv hL).trans
    (((Equiv.refl Axis).prodCongr (translateVertex s)).trans (bondAnchorEquiv hL).symm)

theorem translateBond_ofAnchor (hL : 5 ≤ L) (s : Vertex L) (d : Axis) (x : Vertex L) :
    translateBond hL s (bondOfAnchor hL d x) = bondOfAnchor hL d (translateVertex s x) := by
  change bondOfAnchor hL (bondAnchor (bondOfAnchor hL d x)).1
    (translateVertex s (bondAnchor (bondOfAnchor hL d x)).2) = _
  rw [bondAnchor_bondOfAnchor]

theorem translateBond_endpoint_pair (hL : 5 ≤ L) (s : Vertex L) (b : Bond L) :
    ({(graph L).src (translateBond hL s b), (graph L).dst (translateBond hL s b)} : Finset (Vertex L)) =
      {translateVertex s ((graph L).src b), translateVertex s ((graph L).dst b)} := by
  obtain ⟨⟨d,x⟩, rfl⟩ := (bondAnchorEquiv hL).symm.surjective b
  rw [show (bondAnchorEquiv hL).symm (d, x) = bondOfAnchor hL d x from rfl]
  have hend := congrArg (Finset.map (translateVertex s).toEmbedding)
    (graph_endpoints_bondOfAnchor hL d x)
  simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
    ← forwardVertex_eq] at hend
  rw [translateBond_ofAnchor, graph_endpoints_bondOfAnchor, hend]
  simp only [← forwardVertex_eq, forward_translate]

def translationRelabel (hL : 5 ≤ L) (s : Vertex L) : GraphRelabel (graph L) (graph L) where
  vertex := translateVertex s
  edge := translateBond hL s
  ends b := ordered_or_swapped_of_pair_eq (translateBond_endpoint_pair hL s b)

theorem isingCorrelation_translation (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K) (s u v : Vertex L) :
    isingCorrelation (graph L) (fun _ => K) (u+s) (v+s) =
      isingCorrelation (graph L) (fun _ => K) u v :=
  (translationRelabel hL s).isingCorrelation_map _ (fun _ => hK) u v

theorem isingCorrelation_swap (K : Bond L → ℝ) (u v : Vertex L) :
    isingCorrelation (graph L) K u v = isingCorrelation (graph L) K v u := by
  unfold isingCorrelation
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [add_comm (s u) (s v)]

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingTorusIsometries

-- P1 SOURCE PaperA.IsingTorusReflectionBox block
/-
module

public import PaperA.IsingTorusIsometries

/-! The two reflected halves occupy disjoint bond sets in a short directed
normal chart. The chart follows the torus through its coordinate seam. -/

@[expose] public section
namespace PaperA.Ising.Torus
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.Cubical PaperA.Ising.Folded

variable {L : ℕ} [NeZero L]

def signedCoordinate (positive : Bool) (x : Fin L) : Fin L := if positive then x else -x

def sideCoordinate (positive : Bool) (x : Fin L) (n : ℕ) : Fin L :=
  x + signedCoordinate positive (n : Fin L)

def normalOffset (positive : Bool) (x : Fin L) (n : ℕ) (y : Fin L) : ℕ :=
  (signedCoordinate positive y - (signedCoordinate positive x - (n : Fin L))).val

omit [NeZero L] in
theorem signedCoordinate_injective (positive : Bool) :
    Function.Injective (signedCoordinate (L := L) positive) := by
  cases positive <;> simp [signedCoordinate, Function.Injective]

theorem coordDistance_signed (positive : Bool) (x y : Fin L) :
    coordDistance (signedCoordinate positive x) (signedCoordinate positive y) =
      coordDistance x y := by
  cases positive
  · simp only [signedCoordinate, Bool.false_eq_true, ite_false, coordDistance]
    rw [show -y - -x = x - y by abel]
    exact coordDistance_symm y x
  · rfl

private theorem signed_sideCoordinate (positive : Bool) (x : Fin L) (n : ℕ) :
    signedCoordinate positive (sideCoordinate positive x n) =
      signedCoordinate positive x + (n : Fin L) := by
  cases positive <;> simp [sideCoordinate, signedCoordinate, add_comm]

theorem normalOffset_le_of_coordDistance (positive : Bool) (x y : Fin L) {n : ℕ}
    (hn : 2 * n < L) (h : coordDistance x y ≤ n) : normalOffset positive x n y ≤ 2 * n :=
  (coordDistance_le_iff_offset (signedCoordinate positive x) (signedCoordinate positive y) hn).mp
    (by simpa only [coordDistance_signed] using h)

theorem normalOffset_sideCoordinate (positive : Bool) (x : Fin L) {n : ℕ} (hn : 2 * n < L) :
    normalOffset positive x n (sideCoordinate positive x n) = 2 * n := by
  unfold normalOffset
  rw [signed_sideCoordinate]
  have h : signedCoordinate positive x + (n : Fin L) -
      (signedCoordinate positive x - (n : Fin L)) = ((2*n : ℕ) : Fin L) := by
    rw [two_mul]
    push_cast
    abel
  rw [h, Fin.val_natCast, Nat.mod_eq_of_lt hn]

theorem normalOffset_injective (positive : Bool) (x : Fin L) (n : ℕ) :
    Function.Injective (normalOffset positive x n) := by
  intro y z h
  apply signedCoordinate_injective positive
  exact sub_left_inj.mp (Fin.ext h)

theorem normalOffset_eq_side_iff (positive : Bool) (x y : Fin L) {n : ℕ}
    (hn : 2 * n < L) :
    normalOffset positive x n y = 2 * n ↔ y = sideCoordinate positive x n := by
  rw [← normalOffset_sideCoordinate positive x hn, (normalOffset_injective positive x n).eq_iff]

theorem normalOffset_reflection (positive : Bool) (x y : Fin L) {n : ℕ} (hn : 4 * n < L)
    (h : normalOffset positive x n y ≤ 2 * n) :
    normalOffset positive x n
      (sideCoordinate positive x n + sideCoordinate positive x n - y) =
      4 * n - normalOffset positive x n y := by
  let t := signedCoordinate positive y - (signedCoordinate positive x - (n : Fin L))
  have hval : ((4*n : ℕ) : Fin L).val = 4*n := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hn]
  have hle : t ≤ ((4*n : ℕ) : Fin L) := by
    change t.val ≤ ((4*n : ℕ) : Fin L).val
    rw [hval]
    exact h.trans (by omega)
  have hs : signedCoordinate positive
        (sideCoordinate positive x n + sideCoordinate positive x n - y) =
      (signedCoordinate positive x + (n : Fin L)) +
        (signedCoordinate positive x + (n : Fin L)) - signedCoordinate positive y := by
    rw [← signed_sideCoordinate]
    cases positive <;> simp [signedCoordinate] <;> abel
  unfold normalOffset
  rw [hs]
  have he : (signedCoordinate positive x + (n : Fin L) +
      (signedCoordinate positive x + (n : Fin L)) - signedCoordinate positive y -
        (signedCoordinate positive x - (n : Fin L))) = ((4*n : ℕ) : Fin L) - t := by
    dsimp only [t]
    rw [show 4*n = n+n+n+n by omega]
    push_cast
    abel
  rw [he, Fin.sub_val_of_le hle, hval]

def coordinateFace (o : Vertex L) (n : ℕ) (axis : Axis) (positive : Bool) : Finset (Vertex L) :=
  (supBall o n).filter fun v => v axis = sideCoordinate positive (o axis) n

def boxBonds (o : Vertex L) (n : ℕ) : Finset (Bond L) :=
  Finset.univ.filter fun b => (graph L).src b ∈ supBall o n ∧ (graph L).dst b ∈ supBall o n

def pairedBoxBonds (o : Vertex L) (n : ℕ) (axis : Axis) (positive : Bool) : Finset (Bond L) :=
  (boxBonds o n).filter fun b => ¬
    ((graph L).src b axis = sideCoordinate positive (o axis) n ∧
      (graph L).dst b axis = sideCoordinate positive (o axis) n)

def faceArm (o : Vertex L) (n : ℕ) (axis : Axis) (positive : Bool) (A : Finset (Bond L)) : Prop :=
  ∃ v ∈ coordinateFace o n axis positive, Reach (graph L) (A ∩ boxBonds o n) o v

theorem reflect_fixes_face (o : Vertex L) (n : ℕ) (axis : Axis) (positive : Bool)
    {v : Vertex L} (hv : v ∈ coordinateFace o n axis positive) :
    axisReflection axis (sideCoordinate positive (o axis) n) v = v :=
  axisReflection_fixed _ _ (Finset.mem_filter.mp hv).2

theorem image_reflect_disjoint (hL : 5 ≤ L) (o : Vertex L) {n : ℕ} (hn : 4 * n < L)
    (axis : Axis) (positive : Bool) :
    Disjoint (pairedBoxBonds o n axis positive)
      ((pairedBoxBonds o n axis positive).map
        (reflectBond hL axis (sideCoordinate positive (o axis) n)).toEmbedding) := by
  rw [Finset.disjoint_left]
  intro b hb hbr
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hbr
  let p := sideCoordinate positive (o axis) n
  let r := axisReflection axis p
  let t := normalOffset positive (o axis) n
  have hn₂ : 2 * n < L := by omega
  have hleft (v : Vertex L) (hv : v ∈ supBall o n) : t (v axis) ≤ 2*n :=
    normalOffset_le_of_coordDistance positive _ _ hn₂ (mem_supBall.mp hv axis)
  have hright (v : Vertex L) (hv : v ∈ supBall o n) : 2*n ≤ t (r v axis) := by
    have he : r v axis = p + p - v axis := by simp [r, axisReflection_apply]
    rw [he]
    have hx : normalOffset positive (o axis) n (v axis) ≤ 2*n := hleft v hv
    change 2*n ≤ normalOffset positive (o axis) n (p + p - v axis)
    rw [normalOffset_reflection positive (o axis) (v axis) hn hx]
    omega
  have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hb' := Finset.mem_filter.mp hb
  have hloc := (Finset.mem_filter.mp hb'.1).2
  have hs1 := hleft _ hloc.1
  have hs2 := hleft _ hloc.2
  change t ((graph L).src (reflectBond hL axis p a) axis) ≤ 2*n at hs1
  change t ((graph L).dst (reflectBond hL axis p a) axis) ≤ 2*n at hs2
  have hr1 := hright _ ha'.1
  have hr2 := hright _ ha'.2
  have hend := (reflectionRelabel hL axis p).ends a
  change (((graph L).src (reflectBond hL axis p a) = r ((graph L).src a) ∧
      (graph L).dst (reflectBond hL axis p a) = r ((graph L).dst a)) ∨
    ((graph L).src (reflectBond hL axis p a) = r ((graph L).dst a) ∧
      (graph L).dst (reflectBond hL axis p a) = r ((graph L).src a))) at hend
  apply hb'.2
  constructor
  · apply (normalOffset_eq_side_iff positive (o axis) _ hn₂).mp
    rcases hend with h | h <;> change t ((graph L).src (reflectBond hL axis p a) axis) = _ <;>
      rw [h.1] at hs1 ⊢ <;> omega
  · apply (normalOffset_eq_side_iff positive (o axis) _ hn₂).mp
    rcases hend with h | h <;> change t ((graph L).dst (reflectBond hL axis p a) axis) = _ <;>
      rw [h.2] at hs2 ⊢ <;> omega

theorem faceArm_first_hit (o : Vertex L) (n : ℕ) (axis : Axis) (positive : Bool)
    (A : Finset (Bond L)) (h : faceArm o n axis positive A) :
    ∃ v ∈ coordinateFace o n axis positive,
      Reach (graph L) (A ∩ pairedBoxBonds o n axis positive) o v := by
  let face := coordinateFace o n axis positive
  let paired := A ∩ pairedBoxBonds o n axis positive
  have step_avoid {u v : Vertex L} (h : Step (graph L) (A ∩ boxBonds o n) u v)
      (hu : u ∉ face) : Step (graph L) paired u v := by
    obtain ⟨b, hb, he⟩ := h
    obtain ⟨hbA, hbBox⟩ := Finset.mem_inter.mp hb
    refine ⟨b, Finset.mem_inter.mpr ⟨hbA, Finset.mem_filter.mpr ⟨hbBox, ?_⟩⟩, he⟩
    intro hp
    have hloc := (Finset.mem_filter.mp hbBox).2
    rcases he with he | he
    · exact hu (he.1 ▸ Finset.mem_filter.mpr ⟨hloc.1, hp.1⟩)
    · exact hu (he.2 ▸ Finset.mem_filter.mpr ⟨hloc.2, hp.2⟩)
  have path (v : Vertex L) (p : Reach (graph L) (A ∩ boxBonds o n) o v) :
      (∃ w ∈ face, Reach (graph L) paired o w) ∨ (v ∉ face ∧ Reach (graph L) paired o v) := by
    induction p with
    | refl =>
      by_cases h : o ∈ face
      · exact Or.inl ⟨o, h, .refl⟩
      · exact Or.inr ⟨h, .refl⟩
    | @tail x y px hxy ih =>
      rcases ih with h | ⟨hx, h⟩
      · exact Or.inl h
      · have hy := h.tail (step_avoid hxy hx)
        by_cases h : y ∈ face
        · exact Or.inl ⟨y, h, hy⟩
        · exact Or.inr ⟨h, hy⟩
  obtain ⟨v, hv, hp⟩ := h
  exact (path v hp).resolve_right (fun h => h.1 hv)

end
end PaperA.Ising.Torus
-/
-- P1 END PaperA.IsingTorusReflectionBox

-- P1 SOURCE PaperA.RelayCurrentFactor block
/-
module

public import PaperA.RelayCurrentMultiplicity

/-! Factor the switched total-current partition into independent currents
on the two possibly different deleted-edge graphs. -/

@[expose] public section
namespace PaperA.Relay.Current
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype E]

def currentWeight (K : E → ℝ≥0) (n : E → ℕ) : ℝ≥0∞ :=
  totalWeight (fun e => (K e : ℝ≥0∞)) n

abbrev CurrentOn (G : Graph V E) (H : Finset E) (a : Bits V) :=
  {n : E → ℕ // Supported H n ∧ multiplicityBoundary G n = a}

def currentPartition (G : Graph V E) (H : Finset E) (K : E → ℝ≥0) (a : Bits V) : ℝ≥0∞ :=
  ∑' n : CurrentOn G H a, currentWeight K n.val

theorem edge_split_weight (k : ℝ≥0) (i j : ℕ) :
    ((k : ℝ≥0∞) ^ (i + j) / ↑(i + j).factorial) * ↑((i + j).choose i) =
      ((k : ℝ≥0∞) ^ i / ↑i.factorial) * ((k : ℝ≥0∞) ^ j / ↑j.factorial) := by
  have fac (n : ℕ) : (↑n.factorial : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have bin : (↑((i + j).choose i) : ℝ≥0) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (show i ≤ i + j by omega))
  simp only [← ENNReal.coe_pow, ← ENNReal.coe_natCast, ← ENNReal.coe_div (fac _), ← ENNReal.coe_mul]
  congr 1
  rw [pow_add]
  have hk : (↑(i + j).factorial : ℝ≥0) =
      ↑((i + j).choose i) * ↑i.factorial * ↑j.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := i + j) (k := i) (by omega)
    rw [show i + j - i = j by omega] at h
    exact_mod_cast h.symm
  rw [hk]
  field_simp [fac,bin]

omit [Fintype E] in
theorem split_sum {q : E → ℕ} (r : Splits q) (e : E) :
    redCount r e + blueCount r e = q e := by
  have h : redCount r e ≤ q e := Nat.lt_succ_iff.mp (r e).isLt
  unfold blueCount
  omega

theorem split_weight (K : E → ℝ≥0) {q : E → ℕ} (r : Splits q) :
    currentWeight K q * (∏ e, (q e).choose (redCount r e) : ℕ) =
      currentWeight K (redCount r) * currentWeight K (blueCount r) := by
  simp only [currentWeight,totalWeight,Nat.cast_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  conv_lhs => rw [← split_sum r e]
  exact edge_split_weight (K e) _ _

def pairTotal {G : Graph V E} {H₁ H₂ : Finset E} {a b : Bits V}
    (p : CurrentOn G H₁ a × CurrentOn G H₂ b) : E → ℕ :=
  fun e => p.1.val e + p.2.val e

def splitPairEquiv (G : Graph V E) (q : E → ℕ) (H₁ H₂ : Finset E) (a b : Bits V) :
    {r : Splits q // SplitOK G H₁ H₂ a b r} ≃
      {p : CurrentOn G H₁ a × CurrentOn G H₂ b // pairTotal p = q} where
  toFun r := ⟨(⟨redCount r.val,r.property.1.1,r.property.2.1⟩,
    ⟨blueCount r.val,r.property.1.2,r.property.2.2⟩), funext (split_sum r.val)⟩
  invFun p := by
    let r : Splits q := fun e => ⟨p.val.1.val e, by
      have h := congrFun p.property e
      change p.val.1.val e + p.val.2.val e = q e at h
      omega⟩
    have hb : blueCount r = p.val.2.val := by
      funext e
      have h := congrFun p.property e
      change p.val.1.val e + p.val.2.val e = q e at h
      change q e - p.val.1.val e = p.val.2.val e
      omega
    exact ⟨r, by
      change (Supported H₁ p.val.1.val ∧ Supported H₂ (blueCount r)) ∧
        multiplicityBoundary G p.val.1.val = a ∧ multiplicityBoundary G (blueCount r) = b
      rw [hb]
      exact ⟨⟨p.val.1.property.1,p.val.2.property.1⟩,p.val.1.property.2,p.val.2.property.2⟩⟩
  left_inv r := by
    apply Subtype.ext
    funext e
    apply Fin.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      funext e
      have h := congrFun p.property e
      change p.val.1.val e + p.val.2.val e = q e at h
      change q e - p.val.1.val e = p.val.2.val e
      omega

theorem totalMass_eq_splitSum [Fintype V] (G : Graph V E) (q : E → ℕ) (H₁ H₂ : Finset E)
    (K : E → ℝ≥0) (a b : Bits V) :
    totalMass G H₁ H₂ (fun e => ↑(K e)) a b q =
      ∑ r : {r : Splits q // SplitOK G H₁ H₂ a b r},
        currentWeight K (redCount r.val) * currentWeight K (blueCount r.val) := by
  rw [totalMass,card_fibre_splits,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => split_weight K r.val

/-- Keep an arbitrary event of the total while regrouping by the two
independently weighted unlabelled currents. -/
theorem totalMass_eq_pair_tsum [Fintype V] (G : Graph V E) (H₁ H₂ : Finset E)
    (K : E → ℝ≥0) (a b : Bits V) (A : (E → ℕ) → Prop) :
    (∑' q, if A q then totalMass G H₁ H₂ (fun e => ↑(K e)) a b q else 0) =
      ∑' p : CurrentOn G H₁ a × CurrentOn G H₂ b,
        if A (pairTotal p) then currentWeight K p.1.val * currentWeight K p.2.val else 0 := by
  let F (p : CurrentOn G H₁ a × CurrentOn G H₂ b) : ℝ≥0∞ :=
    if A (pairTotal p) then currentWeight K p.1.val * currentWeight K p.2.val else 0
  rw [← tsum_fiberwise F pairTotal]
  apply tsum_congr
  intro q
  change _ = ∑' p : {p : CurrentOn G H₁ a × CurrentOn G H₂ b // pairTotal p = q}, F p.val
  rw [← (splitPairEquiv G q H₁ H₂ a b).tsum_eq (fun p => F p.val)]
  rw [tsum_fintype]
  by_cases h : A q
  · rw [ite_eq_left h,totalMass_eq_splitSum]
    apply Finset.sum_congr rfl
    intro r _
    unfold F
    rw [((splitPairEquiv G q H₁ H₂ a b) r).property,ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro r _
    change F ((splitPairEquiv G q H₁ H₂ a b) r).val = 0
    unfold F
    rw [((splitPairEquiv G q H₁ H₂ a b) r).property,ite_eq_right h]

theorem tsum_pair_mul {X Y : Type*} (f : X → ℝ≥0∞) (g : Y → ℝ≥0∞) :
    (∑' p : X × Y, f p.1 * g p.2) = (∑' p, f p) * ∑' q, g q := by
  have h : (∑' (p : X) (q : Y), f p * g q) = (∑' p, f p) * ∑' q, g q := by
    simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  exact (tsum_prod (f := fun (p : X) (q : Y) => f p * g q)).trans h

theorem totalMass_factor [Fintype V] (G : Graph V E) (H₁ H₂ : Finset E)
    (K : E → ℝ≥0) (a b : Bits V) :
    (∑' q, totalMass G H₁ H₂ (fun e => ↑(K e)) a b q) =
      currentPartition G H₁ K a * currentPartition G H₂ K b := by
  have h := totalMass_eq_pair_tsum G H₁ H₂ K a b (fun _ => True)
  simp only [ite_true] at h
  rw [h]
  exact tsum_pair_mul (fun p : CurrentOn G H₁ a => currentWeight K p.val)
    (fun q : CurrentOn G H₂ b => currentWeight K q.val)

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.RelayCurrentFactor

-- P1 SOURCE PaperA.RelayCurrentMultiplicity block
/-
module

public import PaperA.RelayCurrentSwitch
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma

/-! Group distinguishable copies by their count on each edge. This accounts
for the factorials of the two unlabelled random currents. -/

@[expose] public section
namespace PaperA.Relay.Current
noncomputable section
open scoped Classical BigOperators ENNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype E]

def slice {q : E → ℕ} (R : Finset (Copies q)) (e : E) : Finset (Fin (q e)) :=
  Finset.univ.filter fun i => (⟨e,i⟩ : Copies q) ∈ R

omit [Fintype E] in
theorem mem_slice {q : E → ℕ} {R : Finset (Copies q)} {e : E} {i : Fin (q e)} :
    i ∈ slice R e ↔ (⟨e,i⟩ : Copies q) ∈ R := by simp [slice]

def sliceEquiv (q : E → ℕ) : Finset (Copies q) ≃ (∀ e, Finset (Fin (q e))) where
  toFun := slice
  invFun A := Finset.univ.sigma A
  left_inv R := by
    ext ⟨e,i⟩
    simp [Finset.mem_sigma, mem_slice]
  right_inv A := by
    funext e
    ext i
    simp [Finset.mem_sigma, mem_slice]

def counts {q : E → ℕ} (R : Finset (Copies q)) (e : E) : ℕ := (slice R e).card

omit [Fintype E] in
theorem counts_le {q : E → ℕ} (R : Finset (Copies q)) (e : E) : counts R e ≤ q e := by
  simpa [counts] using Finset.card_le_univ (slice R e)

theorem counts_compl {q : E → ℕ} (R : Finset (Copies q)) :
    counts (Finset.univ \ R) = fun e => q e - counts R e := by
  funext e
  have hs : slice (Finset.univ \ R) e = Finset.univ \ slice R e := by
    ext i
    simp [Finset.mem_sdiff,mem_slice]
  simp only [counts,hs,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin]

def Supported (H : Finset E) (n : E → ℕ) : Prop := ∀ e ∉ H, n e = 0

omit [Fintype E] in
theorem supported_counts {q : E → ℕ} (H : Finset E) (R : Finset (Copies q)) :
    Supported H (counts R) ↔ ∀ i ∈ R, i.1 ∈ H := by
  constructor
  · intro hn i hi
    by_contra he
    exact Finset.notMem_empty i.2
      (Finset.card_eq_zero.mp (hn i.1 he) ▸ mem_slice.mpr hi)
  · intro ha e he
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun i hi => he (ha ⟨e,i⟩ (mem_slice.mp hi))

theorem allowed_counts {q : E → ℕ} (H₁ H₂ : Finset E) (R : Finset (Copies q)) :
    Allowed H₁ H₂ R ↔ Supported H₁ (counts R) ∧ Supported H₂ (fun e => q e - counts R e) := by
  rw [← counts_compl, supported_counts, supported_counts]
  simp [Allowed,Finset.mem_sdiff]

def multiplicityBoundary (G : Graph V E) (n : E → ℕ) : Bits V :=
  (incident G).mulVecLin (fun e => (n e : Bit))

theorem colourBoundary_counts [Fintype V] (G : Graph V E) {q : E → ℕ}
    (R : Finset (Copies q)) : colourBoundary G R = multiplicityBoundary G (counts R) := by
  funext v
  change (∑ i : Copies q, incident (copyGraph G q) v i * edgeBits R i) =
    ∑ e : E, incident G v e * (counts R e : Bit)
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ i : Fin (q e), incident (copyGraph G q) v ⟨e,i⟩ * edgeBits R ⟨e,i⟩) = _
  have he (i : Fin (q e)) : incident (copyGraph G q) v ⟨e,i⟩ = incident G v e := rfl
  simp only [he, ← Finset.mul_sum]
  congr 1
  unfold counts slice
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (⟨e,i⟩ : Copies q) ∈ R <;> simp [edgeBits,hi]

abbrev Splits (q : E → ℕ) := ∀ e, Fin (q e + 1)

def redCount {q : E → ℕ} (r : Splits q) (e : E) : ℕ := (r e).val

def blueCount {q : E → ℕ} (r : Splits q) (e : E) : ℕ := q e - redCount r e

def splitOf {q : E → ℕ} (R : Finset (Copies q)) : Splits q :=
  fun e => ⟨counts R e, Nat.lt_succ_of_le (counts_le R e)⟩

abbrev SplitFibre {q : E → ℕ} (r : Splits q) :=
  {R : Finset (Copies q) // splitOf R = r}

def splitFibreEquiv {q : E → ℕ} (r : Splits q) :
    SplitFibre r ≃ (∀ e, {S : Finset (Fin (q e)) // S.card = redCount r e}) where
  toFun R e := ⟨slice R.val e, congrArg (fun t : Splits q => (t e).val) R.property⟩
  invFun A := ⟨(sliceEquiv q).symm (fun e => (A e).val), by
    funext e
    apply Fin.ext
    change (slice ((sliceEquiv q).symm (fun e => (A e).val)) e).card = redCount r e
    rw [show slice ((sliceEquiv q).symm (fun e => (A e).val)) e = (A e).val from
      congrFun ((sliceEquiv q).apply_symm_apply _) e]
    exact (A e).property⟩
  left_inv R := by
    apply Subtype.ext
    exact (sliceEquiv q).symm_apply_apply _
  right_inv A := by
    funext e
    apply Subtype.ext
    exact congrFun ((sliceEquiv q).apply_symm_apply _) e

theorem card_finsets_of_card (m k : ℕ) :
    Nat.card {S : Finset (Fin m) // S.card = k} = m.choose k := by
  let e : {S : Finset (Fin m) // S.card = k} ≃
      ↥((Finset.univ : Finset (Fin m)).powersetCard k) :=
    Equiv.subtypeEquivRight (by intro S; simp [Finset.mem_powersetCard])
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard]
  simp

theorem card_splitFibre {q : E → ℕ} (r : Splits q) :
    Nat.card (SplitFibre r) = ∏ e, (q e).choose (redCount r e) := by
  rw [Nat.card_congr (splitFibreEquiv r), Nat.card_pi]
  simp only [card_finsets_of_card]

def SplitOK (G : Graph V E) {q : E → ℕ} (H₁ H₂ : Finset E) (a b : Bits V)
    (r : Splits q) : Prop :=
  (Supported H₁ (redCount r) ∧ Supported H₂ (blueCount r)) ∧
    multiplicityBoundary G (redCount r) = a ∧ multiplicityBoundary G (blueCount r) = b

theorem splitOK_iff [Fintype V] (G : Graph V E) {q : E → ℕ} (H₁ H₂ : Finset E)
    (a b : Bits V) (R : Finset (Copies q)) :
    SplitOK G H₁ H₂ a b (splitOf R) ↔ Allowed H₁ H₂ R ∧
      colourBoundary G R = a ∧ colourBoundary G (Finset.univ \ R) = b := by
  rw [allowed_counts,colourBoundary_counts,colourBoundary_counts,counts_compl]
  rfl

def fibreSplitsEquiv [Fintype V] (G : Graph V E) (q : E → ℕ) (H₁ H₂ : Finset E) (a b : Bits V) :
    Fibre G q H₁ H₂ a b ≃ (Σ r : {r : Splits q // SplitOK G H₁ H₂ a b r}, SplitFibre r.val) where
  toFun R := ⟨⟨splitOf R.val,(splitOK_iff G H₁ H₂ a b R.val).mpr R.property⟩,⟨R.val,rfl⟩⟩
  invFun R := ⟨R.2.val, (splitOK_iff G H₁ H₂ a b R.2.val).mp
    (R.2.property.symm ▸ R.1.property)⟩
  left_inv R := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨r,hr⟩,⟨R,hR⟩⟩
    change splitOf R = r at hR
    subst r
    rfl

theorem card_fibre_splits [Fintype V] (G : Graph V E) (q : E → ℕ) (H₁ H₂ : Finset E)
    (a b : Bits V) :
    Nat.card (Fibre G q H₁ H₂ a b) =
      ∑ r : {r : Splits q // SplitOK G H₁ H₂ a b r}, ∏ e, (q e).choose (redCount r.val e) := by
  rw [Nat.card_congr (fibreSplitsEquiv G q H₁ H₂ a b),Nat.card_sigma]
  simp only [card_splitFibre]

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.RelayCurrentMultiplicity

-- P1 SOURCE PaperA.RelayCurrentParity block
/-
module

public import PaperA.RelayCurrentFactor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Parity projection of the two colour currents. The single-edge even and
odd exponential series have ratio tanh, also in a deleted-edge graph. -/

@[expose] public section
namespace PaperA.Relay.Current
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype E]

def parity (n : E → ℕ) : Finset E := Finset.univ.filter fun e => n e % 2 = 1

theorem mem_parity {n : E → ℕ} {e : E} : e ∈ parity n ↔ n e % 2 = 1 := by simp [parity]

theorem edgeBits_parity (n : E → ℕ) : edgeBits (parity n) = fun e => (n e : Bit) := by
  funext e
  rcases Nat.mod_two_eq_zero_or_one (n e) with h | h
  · have hc : (n e : Bit) = 0 := (ZMod.natCast_eq_natCast_iff (n e) 0 2).mpr h
    simp [edgeBits,mem_parity,h,hc]
  · have hc : (n e : Bit) = 1 := (ZMod.natCast_eq_natCast_iff (n e) 1 2).mpr h
    simp [edgeBits,mem_parity,h,hc]

theorem boundary_parity (G : Graph V E) (n : E → ℕ) :
    (incident G).mulVecLin (edgeBits (parity n)) = multiplicityBoundary G n := by
  rw [edgeBits_parity,multiplicityBoundary]

theorem parity_union_commonPos {G : Graph V E} {H₁ H₂ : Finset E} {a b : Bits V}
    (p : CurrentOn G H₁ a × CurrentOn G H₂ b) :
    (parity p.1.val ∪ parity p.2.val) ∩ (H₁ ∩ H₂) ⊆ commonPositive (pairTotal p) H₁ H₂ := by
  intro e he
  obtain ⟨hu,hcommon⟩ := Finset.mem_inter.mp he
  refine Finset.mem_filter.mpr ⟨hcommon,?_⟩
  change 0 < p.1.val e + p.2.val e
  rcases Finset.mem_union.mp hu with hu | hu <;> have hm := mem_parity.mp hu <;> omega

theorem tsum_pi_product {ι : Type*} [Fintype ι] {X : ι → Type} (f : ∀ i, X i → ℝ≥0∞) :
    (∑' x : (∀ i, X i), ∏ i, f i (x i)) = ∏ i, ∑' x, f i x := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ {X : ι → Type} (f : ∀ i, X i → ℝ≥0∞),
      (∑' x : (∀ i, X i), ∏ i, f i (x i)) = ∏ i, ∑' x, f i x) ?_ ?_ ?_ ι f
  · intro α β _ e ih X g
    let : Fintype α := Fintype.ofEquiv β e.symm
    let c : ((a : α) → X (e a)) ≃ ((b : β) → X b) :=
      Equiv.piCongrLeft X e
    rw [← c.tsum_eq]
    calc
      _ = ∑' x : ((a : α) → X (e a)), ∏ a, g (e a) (x a) := by
        apply tsum_congr
        intro x
        apply Fintype.prod_equiv e.symm
        intro b
        obtain ⟨a,rfl⟩ := e.surjective b
        rw [show c x (e a) = x a from Equiv.piCongrLeft_apply_apply X e x a]
        exact congrArg (fun t => g (e t) (x t)) (e.symm_apply_apply a).symm
      _ = ∏ a, ∑' x, g (e a) x := ih _
      _ = _ := Equiv.prod_comp e (fun b => ∑' x : X b, g b x)
  · intro X g
    have : Unique ((i : PEmpty) → X i) :=
      ⟨⟨fun i => PEmpty.elim i⟩,fun x => funext (fun i => PEmpty.elim i)⟩
    simp
  · intro α _ ih X g
    let c := Equiv.piOptionEquivProd (β := X)
    rw [← c.symm.tsum_eq]
    calc
      _ = ∑' p : X none × ((a : α) → X (some a)), g none p.1 * ∏ a, g (some a) (p.2 a) := by
        apply tsum_congr
        intro p
        rw [Fintype.prod_option]
        rfl
      _ = ∑' z : X none, ∑' x : ((a : α) → X (some a)), g none z * ∏ a, g (some a) (x a) :=
        tsum_prod (f := fun (z : X none) (x : ∀ a : α, X (some a)) =>
          g none z * ∏ a, g (some a) (x a))
      _ = _ := by
        simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,ih (fun a => g (some a)),
          Fintype.prod_option]

def parityBit (A : Finset E) (e : E) : ℕ := if e ∈ A then 1 else 0

abbrev ParityFibre (H A : Finset E) :=
  {n : E → ℕ // Supported H n ∧ parity n = A}

abbrev ParityCoord (H A : Finset E) (e : E) :=
  {n : ℕ // n % 2 = parityBit A e ∧ (e ∉ H → n = 0)}

theorem parity_eq_iff (n : E → ℕ) (A : Finset E) :
    parity n = A ↔ ∀ e, n e % 2 = parityBit A e := by
  constructor
  · intro h e
    by_cases he : e ∈ A
    · exact (mem_parity.mp (h.symm ▸ he)).trans (ite_eq_left he).symm
    · have hnot : n e % 2 ≠ 1 := fun hn => he (h ▸ mem_parity.mpr hn)
      simp [parityBit,he,(Nat.mod_two_eq_zero_or_one (n e)).resolve_right hnot]
  · intro h
    ext e
    have he := h e
    by_cases ha : e ∈ A <;> simp [mem_parity,ha,he,parityBit]

def parityCoordEquiv (H A : Finset E) : ParityFibre H A ≃ ((e : E) → ParityCoord H A e) where
  toFun n e := ⟨n.val e,(parity_eq_iff n.val A).mp n.property.2 e,n.property.1 e⟩
  invFun x := ⟨fun e => (x e).val, fun e => (x e).property.2,
    (parity_eq_iff _ _).mpr fun e => (x e).property.1⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ => Subtype.ext rfl

def singleCurrentWeight (k : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  (k : ℝ≥0∞) ^ n / ↑n.factorial

def parityMass (H A : Finset E) (K : E → ℝ≥0) : ℝ≥0∞ :=
  ∑' n : ParityFibre H A, currentWeight K n.val

theorem parityMass_eq_prod (H A : Finset E) (K : E → ℝ≥0) :
    parityMass H A K = ∏ e, ∑' n : ParityCoord H A e, singleCurrentWeight (K e) n.val := by
  unfold parityMass
  rw [← (parityCoordEquiv H A).symm.tsum_eq]
  exact tsum_pi_product fun e (n : ParityCoord H A e) => singleCurrentWeight (K e) n.val

def evenOddEquiv (b : ℕ) (hb : b < 2) : ℕ ≃ {n : ℕ // n % 2 = b} where
  toFun j := ⟨2 * j + b, by omega⟩
  invFun n := n.val / 2
  left_inv j := by simp only; omega
  right_inv n := by
    apply Subtype.ext
    have h := n.property
    change 2 * (n.val / 2) + b = n.val
    omega

theorem singleCurrentWeight_ofReal (k : ℝ≥0) (n : ℕ) :
    singleCurrentWeight k n = ENNReal.ofReal ((k : ℝ) ^ n / ↑n.factorial) := by
  unfold singleCurrentWeight
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos n)]
  have hp : ENNReal.ofReal ((k : ℝ) ^ n) = (k : ℝ≥0∞) ^ n := by
    rw [← NNReal.coe_pow, ← ENNReal.coe_nnreal_eq, ENNReal.coe_pow]
  have hf : ENNReal.ofReal (↑n.factorial : ℝ) = (↑n.factorial : ℝ≥0∞) := by
    rw [← NNReal.coe_natCast, ← ENNReal.coe_nnreal_eq, ENNReal.coe_natCast]
  rw [hp,hf]

theorem sum_even_weight (k : ℝ≥0) :
    (∑' n : {n : ℕ // n % 2 = 0}, singleCurrentWeight k n.val) =
      ENNReal.ofReal (Real.cosh k) := by
  rw [← (evenOddEquiv 0 (by decide)).tsum_eq]
  change (∑' j, singleCurrentWeight k (2 * j + 0)) = _
  simp only [add_zero,singleCurrentWeight_ofReal]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (Real.hasSum_cosh (k : ℝ)).summable,
    (Real.hasSum_cosh (k : ℝ)).tsum_eq]

theorem sum_odd_weight (k : ℝ≥0) :
    (∑' n : {n : ℕ // n % 2 = 1}, singleCurrentWeight k n.val) =
      ENNReal.ofReal (Real.sinh k) := by
  rw [← (evenOddEquiv 1 (by decide)).tsum_eq]
  change (∑' j, singleCurrentWeight k (2 * j + 1)) = _
  simp only [singleCurrentWeight_ofReal]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (Real.hasSum_sinh (k : ℝ)).summable,
    (Real.hasSum_sinh (k : ℝ)).tsum_eq]

def maskedTanh (H : Finset E) (K : E → ℝ≥0) (e : E) : ℝ :=
  if e ∈ H then Real.tanh (K e) else 0

omit [Fintype E] in
theorem maskedTanh_nonneg (H : Finset E) (K : E → ℝ≥0) (e : E) : 0 ≤ maskedTanh H K e := by
  unfold maskedTanh
  split
  · rw [Real.tanh_eq_sinh_div_cosh]
    apply div_nonneg _ (Real.cosh_pos _).le
    rw [Real.sinh_eq_tsum]
    exact tsum_nonneg (fun _ => by positivity)
  · exact le_rfl

theorem sinh_factor (k : ℝ≥0) :
    ENNReal.ofReal (Real.sinh k) = ENNReal.ofReal (Real.cosh k) *
      ENNReal.ofReal (Real.tanh k) := by
  rw [← ENNReal.ofReal_mul (Real.cosh_pos _).le,Real.tanh_eq_sinh_div_cosh,
    mul_div_cancel₀ _ (Real.cosh_pos _).ne']

omit [Fintype E] in
theorem coord_mass (H A : Finset E) (K : E → ℝ≥0) (e : E) :
    (∑' n : ParityCoord H A e, singleCurrentWeight (K e) n.val) =
      (if e ∈ H then ENNReal.ofReal (Real.cosh (K e)) else 1) *
        (if e ∈ A then ENNReal.ofReal (maskedTanh H K e) else 1) := by
  by_cases hH : e ∈ H
  · by_cases hA : e ∈ A
    · let c : ParityCoord H A e ≃ {n : ℕ // n % 2 = 1} :=
        Equiv.subtypeEquivRight fun _ => by simp [parityBit,hH,hA]
      rw [← c.symm.tsum_eq]
      change (∑' n : {n : ℕ // n % 2 = 1}, singleCurrentWeight (K e) n.val) = _
      simp [sum_odd_weight,maskedTanh,hH,hA,sinh_factor]
    · let c : ParityCoord H A e ≃ {n : ℕ // n % 2 = 0} :=
        Equiv.subtypeEquivRight fun _ => by simp [parityBit,hH,hA]
      rw [← c.symm.tsum_eq]
      change (∑' n : {n : ℕ // n % 2 = 0}, singleCurrentWeight (K e) n.val) = _
      simp [sum_even_weight,hH,hA]
  · by_cases hA : e ∈ A
    · have : IsEmpty (ParityCoord H A e) := ⟨fun n => by
        have hz := n.property.2 hH
        have hn := n.property.1
        simp [hz,parityBit,hA] at hn⟩
      simp [hA,hH,maskedTanh]
    · let z : ParityCoord H A e := ⟨0,by simp [parityBit,hA], fun _ => rfl⟩
      have : Unique (ParityCoord H A e) :=
        ⟨⟨z⟩,fun n => Subtype.ext (n.property.2 hH)⟩
      rw [tsum_eq_single z (fun n hn => (hn (Subsingleton.elim n z)).elim)]
      change singleCurrentWeight (K e) 0 = _
      simp [hA,hH,singleCurrentWeight]

def coshFactor (H : Finset E) (K : E → ℝ≥0) : ℝ≥0∞ :=
  ∏ e ∈ H, ENNReal.ofReal (Real.cosh (K e))

theorem ofReal_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∏ i ∈ S, f i) = ∏ i ∈ S, ENNReal.ofReal (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, ENNReal.ofReal_mul (hf i), ih]

theorem parityMass_formula (H A : Finset E) (K : E → ℝ≥0) :
    parityMass H A K = coshFactor H K * ENNReal.ofReal (sourceWeight (maskedTanh H K) A) := by
  rw [parityMass_eq_prod]
  simp_rw [coord_mass]
  rw [Finset.prod_mul_distrib]
  have fH : (Finset.univ.filter fun e => e ∈ H) = H := by ext e; simp
  have fA : (Finset.univ.filter fun e => e ∈ A) = A := by ext e; simp
  rw [← Finset.prod_filter, ← Finset.prod_filter, fH, fA]
  rw [coshFactor,sourceWeight,ofReal_finset_prod _ _ (maskedTanh_nonneg H K)]

def currentEventMass (G : Graph V E) (H : Finset E) (K : E → ℝ≥0) (a : Bits V)
    (B : Finset E → Prop) : ℝ≥0∞ :=
  ∑' n : CurrentOn G H a, if B (parity n.val) then currentWeight K n.val else 0

def paritySubgraphMass (G : Graph V E) (H : Finset E) (K : E → ℝ≥0) (a : Bits V)
    (B : Finset E → Prop) : ℝ≥0∞ :=
  ∑ A : Finset E, if (incident G).mulVecLin (edgeBits A) = a ∧ B A
    then ENNReal.ofReal (sourceWeight (maskedTanh H K) A) else 0

def currentEventFibreEquiv (G : Graph V E) (H A : Finset E) (a : Bits V)
    (h : (incident G).mulVecLin (edgeBits A) = a) :
    {n : CurrentOn G H a // parity n.val = A} ≃ ParityFibre H A where
  toFun n := ⟨n.val.val,n.val.property.1,n.property⟩
  invFun n := ⟨⟨n.val,n.property.1,by
    rw [← boundary_parity G n.val,n.property.2,h]⟩,n.property.2⟩
  left_inv n := Subtype.ext (Subtype.ext rfl)
  right_inv n := Subtype.ext rfl

/-- Exact parity projection, with the same factor for every source set
and every event of the parity support. -/
theorem currentEventMass_eq_paritySubgraphMass (G : Graph V E) (H : Finset E) (K : E → ℝ≥0)
    (a : Bits V) (B : Finset E → Prop) :
    currentEventMass G H K a B = coshFactor H K * paritySubgraphMass G H K a B := by
  unfold currentEventMass paritySubgraphMass
  let F (n : CurrentOn G H a) : ℝ≥0∞ :=
    if B (parity n.val) then currentWeight K n.val else 0
  change (∑' n : CurrentOn G H a, F n) = _
  rw [← tsum_fiberwise F (fun n => parity n.val),tsum_fintype,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  change (∑' n : {n : CurrentOn G H a // parity n.val = A}, F n.val) = _
  by_cases ha : (incident G).mulVecLin (edgeBits A) = a
  · rw [← (currentEventFibreEquiv G H A a ha).symm.tsum_eq]
    by_cases hB : B A
    · have lhs : (∑' n : ParityFibre H A, F ((currentEventFibreEquiv G H A a ha).symm n).val) =
          parityMass H A K := by
        apply tsum_congr
        intro n
        change (if B (parity n.val) then currentWeight K n.val else 0) = currentWeight K n.val
        rw [n.property.2,ite_eq_left hB]
      rw [lhs,parityMass_formula,ite_eq_left ⟨ha,hB⟩]
    · rw [ite_eq_right (fun h => hB h.2),mul_zero]
      have hz (n : ParityFibre H A) : F ((currentEventFibreEquiv G H A a ha).symm n).val = 0 := by
        change (if B (parity n.val) then currentWeight K n.val else 0) = 0
        rw [n.property.2,ite_eq_right hB]
      simp [hz]
  · have : IsEmpty {n : CurrentOn G H a // parity n.val = A} :=
      ⟨fun n => ha (by rw [← n.property,boundary_parity,n.val.property.2])⟩
    rw [ite_eq_right (fun h => ha h.1),mul_zero,tsum_empty]

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.RelayCurrentParity

-- P1 SOURCE PaperA.RelayCurrentSwitch block
/-
module

public import PaperA.RelayExchange
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Two colours on distinguishable copies of the edges of a fixed total
current. The switched path is chosen from the totals alone. -/

@[expose] public section
namespace PaperA.Relay.Current
noncomputable section
open scoped Classical BigOperators symmDiff ENNReal
open PaperA.FK PaperA.Ising PaperA.Relay.Exchange

variable {V E : Type*}

abbrev Copies (q : E → ℕ) := Σ e, Fin (q e)

def copyGraph (G : Graph V E) (q : E → ℕ) : Graph V (Copies q) :=
  ⟨fun i => G.src i.1, fun i => G.dst i.1⟩

def commonPositive (q : E → ℕ) (H₁ H₂ : Finset E) : Finset E :=
  (H₁ ∩ H₂).filter fun e => 0 < q e

theorem reach_copies [Fintype E] {G : Graph V E} {q : E → ℕ} {H₁ H₂ : Finset E}
    {u v : V} (h : Reach G (commonPositive q H₁ H₂) u v) :
    Reach (copyGraph G q) (Finset.univ.filter fun i => i.1 ∈ H₁ ∩ H₂) u v := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,he,ends⟩ := step
    obtain ⟨hcommon,hpos⟩ := Finset.mem_filter.mp he
    exact ih.tail ⟨⟨e,⟨0,hpos⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcommon⟩,ends⟩

variable [Fintype E]

/-- Every allowed red copy lies in the first graph, and every allowed blue
copy lies in the second graph. Thus the exclusive copies have fixed colours. -/
def Allowed {q : E → ℕ} (H₁ H₂ : Finset E) (R : Finset (Copies q)) : Prop :=
  (∀ i ∈ R, i.1 ∈ H₁) ∧ (∀ i ∉ R, i.1 ∈ H₂)

def colourBoundary [Fintype V] (G : Graph V E) {q : E → ℕ} (R : Finset (Copies q)) :
    Bits V := (incident (copyGraph G q)).mulVecLin (edgeBits R)

def Fibre [Fintype V] (G : Graph V E) (q : E → ℕ) (H₁ H₂ : Finset E) (a b : Bits V) :=
  {R : Finset (Copies q) // Allowed H₁ H₂ R ∧
    colourBoundary G R = a ∧ colourBoundary G (Finset.univ \ R) = b}

omit [Fintype E] in
theorem allowed_switch {q : E → ℕ} {H₁ H₂ : Finset E} {R P : Finset (Copies q)}
    (hR : Allowed H₁ H₂ R) (hP : ∀ i ∈ P, i.1 ∈ H₁ ∩ H₂) :
    Allowed H₁ H₂ (R ∆ P) := by
  constructor
  · intro i hi
    rcases Finset.mem_symmDiff.mp hi with h | h
    · exact hR.1 i h.1
    · exact (Finset.mem_inter.mp (hP i h.1)).1
  · intro i hi
    by_cases hp : i ∈ P
    · exact (Finset.mem_inter.mp (hP i hp)).2
    · exact hR.2 i (fun hr => hi (Finset.mem_symmDiff.mpr (.inl ⟨hr,hp⟩)))

theorem complement_switch {q : E → ℕ} (R P : Finset (Copies q)) :
    Finset.univ \ (R ∆ P) = (Finset.univ \ R) ∆ P := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_symmDiff]
  tauto

theorem colourBoundary_switch [Fintype V] (G : Graph V E) {q : E → ℕ} (R P : Finset (Copies q)) :
    colourBoundary G (R ∆ P) = colourBoundary G R + colourBoundary G P := by
  simp only [colourBoundary, edgeBits_xor, map_add]

/-- Recolour a fixed path from the given total, leaving all exclusive copies
unchanged and shifting both source assignments by its boundary. -/
def switchEquiv [Fintype V] (G : Graph V E) {q : E → ℕ} {H₁ H₂ : Finset E}
    {a b : Bits V} (P : Finset (Copies q)) (hP : ∀ i ∈ P, i.1 ∈ H₁ ∩ H₂) :
    Fibre G q H₁ H₂ a b ≃
      Fibre G q H₁ H₂ (a + colourBoundary G P) (b + colourBoundary G P) where
  toFun R := ⟨R.val ∆ P, allowed_switch R.property.1 hP,
    by rw [colourBoundary_switch, R.property.2.1],
    by rw [complement_switch, colourBoundary_switch, R.property.2.2]⟩
  invFun R := ⟨R.val ∆ P, allowed_switch R.property.1 hP,
    by rw [colourBoundary_switch, R.property.2.1, add_assoc, ZModModule.add_self, add_zero],
    by rw [complement_switch, colourBoundary_switch, R.property.2.2, add_assoc,
      ZModModule.add_self, add_zero]⟩
  left_inv R := by
    apply Subtype.ext
    change (R.val ∆ P) ∆ P = R.val
    ext i
    simp only [Finset.mem_symmDiff]
    tauto
  right_inv R := by
    apply Subtype.ext
    change (R.val ∆ P) ∆ P = R.val
    ext i
    simp only [Finset.mem_symmDiff]
    tauto

theorem fibre_card_switch [Fintype V] {G : Graph V E} {q : E → ℕ} {H₁ H₂ : Finset E}
    {u v : V} (path : Reach G (commonPositive q H₁ H₂) u v) :
    Nat.card (Fibre G q H₁ H₂ 0 0) =
      Nat.card (Fibre G q H₁ H₂ (twoSource u v) (twoSource u v)) := by
  obtain ⟨P,S,hP,simple⟩ := (reach_copies path).exists_simplePath
  have common : ∀ i ∈ P, i.1 ∈ H₁ ∩ H₂ :=
    fun i hi => (Finset.mem_filter.mp (hP hi)).2
  have source : colourBoundary G P = twoSource u v := simple.boundary
  simpa only [source, zero_add] using
    Nat.card_congr (switchEquiv G (a := 0) (b := 0) P common)

def totalWeight (K : E → ℝ≥0∞) (q : E → ℕ) : ℝ≥0∞ :=
  ∏ e, K e ^ q e / ↑(q e).factorial

def totalMass [Fintype V] (G : Graph V E) (H₁ H₂ : Finset E)
    (K : E → ℝ≥0∞) (a b : Bits V) (q : E → ℕ) : ℝ≥0∞ :=
  totalWeight K q * Nat.card (Fibre G q H₁ H₂ a b)

/-- Switching at each total and dropping the connectivity restriction bounds
the whole current sum. ENNReal allows countably many current totals here. -/
theorem connected_total_mass_le [Fintype V] (G : Graph V E) (H₁ H₂ : Finset E)
    (K : E → ℝ≥0∞) (u v : V) :
    (∑' q, if Reach G (commonPositive q H₁ H₂) u v then totalMass G H₁ H₂ K 0 0 q else 0)
      ≤ ∑' q, totalMass G H₁ H₂ K (twoSource u v) (twoSource u v) q := by
  apply tsum_le_tsum
  intro q
  change (if Reach G (commonPositive q H₁ H₂) u v then totalMass G H₁ H₂ K 0 0 q else 0) ≤ _
  split
  · rename_i h
    rw [totalMass,totalMass,fibre_card_switch h]
  · exact bot_le

end
end PaperA.Relay.Current
-/
-- P1 END PaperA.RelayCurrentSwitch

-- P1 SOURCE PaperA.RelayExchange block
/-
module

public import PaperA.IsingSourcePaths
public import PaperA.OccupiedComponents

/-! The exchange of the XOR components that meet the designated tubes.
The finite exchange acts on two copies of the same ambient edge set. -/

@[expose] public section
namespace PaperA.Relay.Exchange
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.FK PaperA.Ising PaperA.Components

variable {V E : Type*}

def Hits (G : Graph V E) (U : Set V) (e : E) : Prop :=
  G.src e ∈ U ∨ G.dst e ∈ U

def Adjacent (G : Graph V E) (e f : E) : Prop :=
  ∃ v, Hits G {v} e ∧ Hits G {v} f

/-- Take precisely the XOR components incident to one of the selected vertices. -/
def touching (G : Graph V E) (S : Finset E) (U : Set V) : Finset E :=
  S.filter fun e => ∃ a ∈ S, Hits G U a ∧ Connected (Adjacent G) S a e

theorem touching_subset (G : Graph V E) (S : Finset E) (U : Set V) :
    touching G S U ⊆ S := Finset.filter_subset _ _

theorem touching_mono {G : Graph V E} {S T : Finset E} {U : Set V} (hST : S ⊆ T) :
    touching G S U ⊆ touching G T U := by
  have conn {a b : E} (h : Connected (Adjacent G) S a b) :
      Connected (Adjacent G) T a b := by
    induction h with
    | rel _ _ h => exact .rel _ _ ⟨hST h.1,hST h.2.1,h.2.2⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  intro e he
  obtain ⟨hS,a,ha,hit,r⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hST hS,a,hST ha,hit,conn r⟩

theorem mem_touching_of_hits {G : Graph V E} {S : Finset E} {U : Set V} {e : E}
    (he : e ∈ S) (ht : Hits G U e) : e ∈ touching G S U :=
  Finset.mem_filter.mpr ⟨he, e, he, ht, .refl _⟩

theorem touching_closed {G : Graph V E} {S : Finset E} {U : Set V} {e f : E}
    (he : e ∈ touching G S U) (hf : f ∈ S) (hadj : Adjacent G e f) :
    f ∈ touching G S U := by
  obtain ⟨heS, a, ha, hit, reach⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hf, a, ha, hit, .trans _ _ _ reach (.rel _ _ ⟨heS,hf,hadj⟩)⟩

theorem touching_union (G : Graph V E) (S : Finset E) (U W : Set V) :
    touching G S (U ∪ W) = touching G S U ∪ touching G S W := by
  ext e
  have hit a : Hits G (U ∪ W) a ↔ Hits G U a ∨ Hits G W a := by
    simp only [Hits, Set.mem_union]
    tauto
  rw [Finset.mem_union]
  constructor
  · intro h
    obtain ⟨he,a,ha,hab,conn⟩ := Finset.mem_filter.mp h
    rcases (hit a).mp hab with hU | hW
    · exact .inl (Finset.mem_filter.mpr ⟨he,a,ha,hU,conn⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨he,a,ha,hW,conn⟩)
  · rintro (h | h) <;> obtain ⟨he,a,ha,hu,conn⟩ := Finset.mem_filter.mp h
    · exact Finset.mem_filter.mpr ⟨he,a,ha,(hit a).mpr (.inl hu),conn⟩
    · exact Finset.mem_filter.mpr ⟨he,a,ha,(hit a).mpr (.inr hu),conn⟩

/-- Both occupancies are toggled by a mask specified by the invariant XOR. -/
def toggle (mask : Finset E → Finset E) (P : Finset E × Finset E) : Finset E × Finset E :=
  (P.1 ∆ mask (P.1 ∆ P.2), P.2 ∆ mask (P.1 ∆ P.2))

theorem edgeBits_xor [DecidableEq E] (A B : Finset E) :
    edgeBits (A ∆ B) = edgeBits A + edgeBits B := by
  funext e
  have mem (T : Finset E) : edgeBits T e = if e ∈ T then 1 else 0 := by
    unfold edgeBits
    split <;> simp [*]
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;>
    simp [Pi.add_apply, mem, Finset.mem_symmDiff, ha, hb, show (1 : Bit) + 1 = 0 by decide]

theorem toggle_xor (mask : Finset E → Finset E) (P : Finset E × Finset E) :
    (toggle mask P).1 ∆ (toggle mask P).2 = P.1 ∆ P.2 := by
  change ((P.1 ∆ mask (P.1 ∆ P.2)) ∆ (P.2 ∆ mask (P.1 ∆ P.2))) = P.1 ∆ P.2
  ext e
  simp only [Finset.mem_symmDiff]
  tauto

theorem toggle_involutive (mask : Finset E → Finset E) : Function.Involutive (toggle mask) := by
  intro P
  have inv := toggle_xor mask P
  unfold toggle at *
  simp only at inv ⊢
  rw [inv]
  apply Prod.ext <;> ext e <;> simp only [Finset.mem_symmDiff] <;> tauto

theorem toggle_mem_swap {mask : Finset E → Finset E} {P : Finset E × Finset E} {e : E}
    (hsub : mask (P.1 ∆ P.2) ⊆ P.1 ∆ P.2)
    (hm : e ∈ P.1 ∆ P.2 → e ∈ mask (P.1 ∆ P.2)) :
    (e ∈ (toggle mask P).1 ↔ e ∈ P.2) ∧ (e ∈ (toggle mask P).2 ↔ e ∈ P.1) := by
  have h := fun he => @hsub e he
  simp only [toggle, Finset.mem_symmDiff] at hm h ⊢
  tauto

theorem toggle_mem_fixed {mask : Finset E → Finset E} {P : Finset E × Finset E} {e : E}
    (hm : e ∉ mask (P.1 ∆ P.2)) :
    (e ∈ (toggle mask P).1 ↔ e ∈ P.1) ∧ (e ∈ (toggle mask P).2 ↔ e ∈ P.2) := by
  simp [toggle, Finset.mem_symmDiff, hm]

theorem toggle_product_weight [Fintype E] (x : E → ℝ) (mask : Finset E → Finset E)
    (P : Finset E × Finset E) (hsub : mask (P.1 ∆ P.2) ⊆ P.1 ∆ P.2) :
    sourceWeight x (toggle mask P).1 * sourceWeight x (toggle mask P).2 =
      sourceWeight x P.1 * sourceWeight x P.2 := by
  have hw (A : Finset E) : sourceWeight x A = ∏ e : E, if e ∈ A then x e else 1 := by
    rw [← Finset.prod_filter]
    simp [sourceWeight]
  simp only [hw, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases hm : e ∈ mask (P.1 ∆ P.2)
  · have hs := toggle_mem_swap hsub (fun _ => hm)
    simp only [hs.1, hs.2, mul_comm]
  · have hs := toggle_mem_fixed hm
    simp only [hs.1, hs.2]

/-- Whole components are specified by their actual nonempty edge set, including
closure against every occupied edge adjacent to one of their edges. -/
structure Whole (G : Graph V E) (S C : Finset E) : Prop where
  nonempty : C.Nonempty
  subset : C ⊆ S
  connected : ∀ a ∈ C, ∀ b ∈ C, Connected (Adjacent G) C a b
  closed : ∀ a ∈ C, ∀ b ∈ S, Adjacent G a b → b ∈ C

theorem Whole.congr_occupancy {G : Graph V E} {S T C : Finset E} (h : Whole G S C)
    (agree : ∀ e, (e ∈ C ∨ ∃ a ∈ C, Adjacent G a e) → (e ∈ T ↔ e ∈ S)) :
    Whole G T C :=
  ⟨h.nonempty, fun _ he => (agree _ (.inl he)).mpr (h.subset he), h.connected,
    fun a ha b hb hab => h.closed a ha b ((agree b (.inr ⟨a,ha,hab⟩)).mp hb) hab⟩

def exchange (G : Graph V E) (U : Set V) : (Finset E × Finset E) → Finset E × Finset E :=
  toggle fun S => touching G S U

theorem exchange_involutive (G : Graph V E) (U : Set V) :
    Function.Involutive (exchange G U) := toggle_involutive _

theorem exchange_product_weight [Fintype E] (G : Graph V E) (U : Set V)
    (x : E → ℝ) (P : Finset E × Finset E) :
    sourceWeight x (exchange G U P).1 * sourceWeight x (exchange G U P).2 =
      sourceWeight x P.1 * sourceWeight x P.2 :=
  toggle_product_weight _ _ _ (touching_subset G _ U)

theorem exchange_mem_at_tube {G : Graph V E} {U : Set V} {P : Finset E × Finset E} {e : E}
    (h : Hits G U e) :
    (e ∈ (exchange G U P).1 ↔ e ∈ P.2) ∧
      (e ∈ (exchange G U P).2 ↔ e ∈ P.1) :=
  toggle_mem_swap (touching_subset G _ U) (fun he => mem_touching_of_hits he h)

theorem exchange_transfers_whole {G : Graph V E} {U : Set V} {P : Finset E × Finset E}
    {C : Finset E} (inside : ∀ e ∈ C, G.src e ∈ U ∧ G.dst e ∈ U) :
    (Whole G P.1 C → Whole G (exchange G U P).2 C) ∧
      (Whole G P.2 C → Whole G (exchange G U P).1 C) := by
  have hit e (he : e ∈ C ∨ ∃ a ∈ C, Adjacent G a e) : Hits G U e := by
    rcases he with he | ⟨a, ha, v, hva, hve⟩
    · exact .inl (inside e he).1
    · have hv : v ∈ U := by
        rcases hva with hva | hva
        · exact (Set.mem_singleton_iff.mp hva) ▸ (inside a ha).1
        · exact (Set.mem_singleton_iff.mp hva) ▸ (inside a ha).2
      rcases hve with hve | hve
      · exact .inl ((Set.mem_singleton_iff.mp hve).symm ▸ hv)
      · exact .inr ((Set.mem_singleton_iff.mp hve).symm ▸ hv)
  exact ⟨fun h => h.congr_occupancy (fun e he => (exchange_mem_at_tube (P := P) (hit e he)).2),
    fun h => h.congr_occupancy (fun e he => (exchange_mem_at_tube (P := P) (hit e he)).1)⟩

theorem exchange_fixes_whole {G : Graph V E} {U : Set V} {P : Finset E × Finset E}
    {C : Finset E}
    (away : ∀ e, (e ∈ C ∨ ∃ a ∈ C, Adjacent G a e) → e ∉ touching G (P.1 ∆ P.2) U) :
    (Whole G P.1 C → Whole G (exchange G U P).1 C) ∧
      (Whole G P.2 C → Whole G (exchange G U P).2 C) :=
  ⟨fun h => h.congr_occupancy (fun e he => (toggle_mem_fixed (away e he)).1),
    fun h => h.congr_occupancy (fun e he => (toggle_mem_fixed (away e he)).2)⟩

/-- The first visit to the forbidden set after the last visit to the tube
would expose a path entirely in the background. -/
theorem reach_avoids_of_background {G : Graph V E} {A B : Finset E} {U W : Set V}
    (disjoint : Disjoint U W)
    (interior : ∀ a b, a ∉ U → b ∉ U → a ∉ W → b ∉ W → Step G A a b → Step G B a b)
    (noJump : ∀ a ∈ U, ∀ b ∈ W, ¬Step G A a b)
    (short : ∀ a ∈ U, ∀ d ∈ W, ∀ b c, Step G A a b → Reach G B b c →
      Step G A c d → False)
    {u v : V} (hu : u ∈ U) (path : Reach G A u v) : v ∉ W := by
  have inv : ∀ {w}, Reach G A u w →
      w ∈ U ∨ (w ∉ W ∧ ∃ a ∈ U, ∃ b, Step G A a b ∧ Reach G B b w) := by
    intro w h
    induction h with
    | refl => exact .inl hu
    | @tail x y _ step ih =>
      by_cases hy : y ∈ U
      · exact .inl hy
      · rcases ih with hx | ⟨hxW,a,ha,b,first,rest⟩
        · exact .inr ⟨fun hyW => noJump x hx y hyW step, x,hx,y,step,.refl⟩
        · have hyW : y ∉ W := fun hyW => short a ha y hyW b x first rest step
          by_cases hx : x ∈ U
          · exact .inr ⟨hyW,x,hx,y,step,.refl⟩
          · exact .inr ⟨hyW,a,ha,b,first,rest.tail (interior x y hx hy hxW hyW step)⟩
  rcases inv path with hv | hv
  · exact fun hw => Set.disjoint_left.mp disjoint hv hw
  · exact hv.1

/-- Goodness excludes a background path with endpoints more than `h` apart.
The two discarded tube-contact edges cost at most two in the distance bound. -/
theorem reach_avoids_of_diameter {G : Graph V E} {A B : Finset E} {U W : Set V}
    (d : V → V → ℕ) (h : ℕ)
    (self : ∀ a, d a a = 0)
    (triangle : ∀ a b c, d a c ≤ d a b + d b c)
    (unit : ∀ a b, Step G A a b → d a b ≤ 1)
    (separated : ∀ a ∈ U, ∀ b ∈ W, h + 2 < d a b)
    (interior : ∀ a b, a ∉ U → b ∉ U → a ∉ W → b ∉ W → Step G A a b → Step G B a b)
    (background : ∀ a b, Reach G B a b → d a b ≤ h)
    {u v : V} (hu : u ∈ U) (path : Reach G A u v) : v ∉ W := by
  apply reach_avoids_of_background (B := B) _ interior _ _ hu path
  · apply Set.disjoint_left.mpr
    intro a ha haw
    have hs := separated a ha a haw
    rw [self] at hs
    omega
  · intro a ha b hb hop
    have hs := separated a ha b hb
    have hu := unit a b hop
    omega
  · intro a ha e he b c first mid last
    have hs := separated a ha e he
    have h₁ := triangle a b e
    have h₂ := triangle b c e
    have u₁ := unit a b first
    have u₂ := unit c e last
    have hm := background b c mid
    omega

theorem touching_endpoints {G : Graph V E} {S : Finset E} {U W : Set V}
    (safe : ∀ u ∈ U, ∀ v, Reach G S u v → v ∉ W)
    {e : E} (he : e ∈ touching G S U) : ¬Hits G W e := by
  obtain ⟨heS,a,ha,hit,conn⟩ := Finset.mem_filter.mp he
  obtain ⟨u,hu,initial⟩ : ∃ u ∈ U, Hits G {u} a := by
    rcases hit with h | h
    · exact ⟨G.src a,h,.inl rfl⟩
    · exact ⟨G.dst a,h,.inr rfl⟩
  have across (f : E) (hf : f ∈ S) (x y : V) (hx : Hits G {x} f) (hy : Hits G {y} f) :
      Reach G S x y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp only [Set.mem_singleton_iff] at hx hy
    · exact (hx.symm.trans hy) ▸ Relation.ReflTransGen.refl
    · exact .single ⟨f,hf,.inl ⟨hx,hy⟩⟩
    · exact .single ⟨f,hf,.inr ⟨hy,hx⟩⟩
    · exact (hx.symm.trans hy) ▸ Relation.ReflTransGen.refl
  have connMem {b c : E} (hc : Connected (Adjacent G) S b c) : b ∈ S ↔ c ∈ S := by
    induction hc with
    | rel _ _ h => exact iff_of_true h.1 h.2.1
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have reverse {x y : V} (h : Reach G S x y) : Reach G S y x := by
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact ih.head (step_symm G S step)
  have connectedEnds {b c : E} (hc : Connected (Adjacent G) S b c) :
      b ∈ S → c ∈ S → ∀ x y, Hits G {x} b → Hits G {y} c → Reach G S x y := by
    induction hc with
    | rel b c h =>
      obtain ⟨_,_,v,hbv,hcv⟩ := h
      exact fun hb hc x y hx hy =>
        (across b hb x v hx hbv).trans (across c hc v y hcv hy)
    | refl b => exact fun hb _ x y => across b hb x y
    | symm b c _ ih =>
      exact fun hc hb x y hx hy => reverse (ih hb hc y x hy hx)
    | trans b c d h₁ _ ih₁ ih₂ =>
      intro hb hd x y hx hy
      have hc := (connMem h₁).mp hb
      exact (ih₁ hb hc x (G.src c) hx (.inl rfl)).trans
        (ih₂ hc hd (G.src c) y (.inl rfl) hy)
  intro hw
  obtain ⟨v,hv,ending⟩ : ∃ v ∈ W, Hits G {v} e := by
    rcases hw with h | h
    · exact ⟨G.src e,h,.inl rfl⟩
    · exact ⟨G.dst e,h,.inr rfl⟩
  apply safe u hu v _ hv
  exact connectedEnds conn ha heS u v initial ending

/-- A union of complete XOR components of an even edge set is even. -/
theorem boundary_touching [Fintype E] {G : Graph V E} {S : Finset E} (U : Set V)
    (hS : (incident G).mulVecLin (edgeBits S) = 0) :
    (incident G).mulVecLin (edgeBits (touching G S U)) = 0 := by
  have coeff (T : Finset E) (v : V) :
      (incident G).mulVecLin (edgeBits T) v = ∑ e ∈ T, incident G v e := by
    change (∑ e : E, incident G v e * edgeBits T e) = _
    have univFilter : (Finset.univ.filter fun e => e ∈ T) = T := by ext e; simp
    calc
      _ = ∑ e : E, if e ∈ T then incident G v e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∈ T <;> simp [edgeBits,he]
      _ = ∑ e ∈ Finset.univ.filter (fun e => e ∈ T), incident G v e :=
        (Finset.sum_filter ..).symm
      _ = _ := by rw [univFilter]
  have nonzero_hit {e : E} {v : V} (h : incident G v e ≠ 0) : Hits G {v} e := by
    by_contra hn
    simp only [Hits, Set.mem_singleton_iff, not_or] at hn
    exact h (by simp [incident, Ne.symm hn.1, Ne.symm hn.2])
  funext v
  rw [coeff]
  change _ = 0
  by_cases present : ∃ e ∈ touching G S U, incident G v e ≠ 0
  · obtain ⟨e,he,hv⟩ := present
    calc
      _ = ∑ f ∈ S, incident G v f := by
        apply Finset.sum_subset (touching_subset G S U)
        intro f hf hout
        by_contra hvf
        exact hout (touching_closed he hf ⟨v,nonzero_hit hv,nonzero_hit hvf⟩)
      _ = 0 := (coeff S v).symm.trans (congrFun hS v)
  · exact Finset.sum_eq_zero fun e he => not_not.mp fun h => present ⟨e,he,h⟩

/-- Localized contributions of equal class cancel in characteristic two.
The source and winding of each updated copy therefore stay zero. -/
theorem exchange_preserves_null [Fintype E] (G : Graph V E) (U W : Set V)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (P : Finset E × Finset E)
    (b₁ : (incident G).mulVecLin (edgeBits P.1) = 0)
    (b₂ : (incident G).mulVecLin (edgeBits P.2) = 0)
    (z₁ : H (edgeBits P.1) = 0) (z₂ : H (edgeBits P.2) = 0)
    (apart : Disjoint (touching G (P.1 ∆ P.2) U) (touching G (P.1 ∆ P.2) W))
    (same : H (edgeBits (touching G (P.1 ∆ P.2) U)) =
      H (edgeBits (touching G (P.1 ∆ P.2) W))) :
    (incident G).mulVecLin (edgeBits (exchange G (U ∪ W) P).1) = 0 ∧
      (incident G).mulVecLin (edgeBits (exchange G (U ∪ W) P).2) = 0 ∧
      H (edgeBits (exchange G (U ∪ W) P).1) = 0 ∧
      H (edgeBits (exchange G (U ∪ W) P).2) = 0 := by
  have bX : (incident G).mulVecLin (edgeBits (P.1 ∆ P.2)) = 0 := by
    simp only [edgeBits_xor, map_add, b₁, b₂, add_zero]
  have bMask := boundary_touching (U ∪ W) bX
  have zMask : H (edgeBits (touching G (P.1 ∆ P.2) (U ∪ W))) = 0 := by
    have decomp : touching G (P.1 ∆ P.2) (U ∪ W) =
        touching G (P.1 ∆ P.2) U ∆ touching G (P.1 ∆ P.2) W := by
      rw [touching_union]
      ext e
      simp only [Finset.mem_union, Finset.mem_symmDiff]
      have h : e ∈ touching G (P.1 ∆ P.2) U →
          e ∈ touching G (P.1 ∆ P.2) W → False := fun he => Finset.disjoint_left.mp apart he
      tauto
    simp [decomp, edgeBits_xor, same, ZModModule.add_self]
  simp only [exchange,toggle,edgeBits_xor,map_add,b₁,b₂,bMask,z₁,z₂,zMask,add_zero,and_self]

/-- Identify the selected class by removing only zero-class XOR components
from the tube's full connected region in the union. -/
theorem class_touching_of_region {G : Graph V E} (H : Bits E →ₗ[Bit] Bits (Fin 4))
    (U : Set V) (P : Finset E × Finset E) (region : Finset E) (ei : Bits (Fin 4))
    (contains : touching G (P.1 ∆ P.2) U ⊆ (P.1 ∆ P.2) ∩ region)
    (marked : H (edgeBits (P.1 ∩ region)) + H (edgeBits (P.2 ∩ region)) = ei)
    (omitted : H (edgeBits (((P.1 ∆ P.2) ∩ region) \ touching G (P.1 ∆ P.2) U)) = 0) :
    H (edgeBits (touching G (P.1 ∆ P.2) U)) = ei := by
  have restrictXor : (P.1 ∆ P.2) ∩ region = (P.1 ∩ region) ∆ (P.2 ∩ region) := by
    ext e
    simp only [Finset.mem_inter,Finset.mem_symmDiff]
    tauto
  have decomp : touching G (P.1 ∆ P.2) U ∆
      (((P.1 ∆ P.2) ∩ region) \ touching G (P.1 ∆ P.2) U) = (P.1 ∆ P.2) ∩ region := by
    ext e
    have hs := fun he => @contains e he
    simp only [Finset.mem_sdiff,Finset.mem_symmDiff]
    tauto
  have eqClass := congrArg (fun S : Finset E => H (edgeBits S)) decomp
  rw [edgeBits_xor,map_add,omitted,add_zero,restrictXor,edgeBits_xor,map_add,marked] at eqClass
  exact eqClass

end
end PaperA.Relay.Exchange
-/
-- P1 END PaperA.RelayExchange
