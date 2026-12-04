module

public import PaperA.ClassicalQuantumReadout
public import PaperA.NativeClassicalMessageBridge
public import PaperA.NativeClassicalMessageLifetime
public import PaperA.NativeSectorWarmLaw

/-!
# V.7 · Lifetime of the 64 classical messages

Paper label: mixed:cor:messages.

Checked Lean declarations:
- `PaperA.Ising.StaticWinding.native_paper_classical_message_lifetime_exponent`
- `PaperA.CompletePauliLift.warmLaw_eq_sector_product`
- `PaperA.CompletePauliLift.geometric_messagePOVM_eq_nativeDecoder`
- `PaperA.ClassicalShiftReadout.optimal_worst_message_measurement`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.ClassicalQuantumReadout block
/-
module

public import PaperA.ClassicalShiftReadout
public import PaperA.QuantumChannels

/-! Born probabilities for a finite shift channel whose outputs are
diagonal in one complete physical basis. -/

@[expose] public section
namespace PaperA.ClassicalShiftReadout
noncomputable section
open scoped BigOperators Classical ComplexOrder Matrix
open Matrix PaperA.EntanglementWitness

structure POVM (H G : Type*) [Fintype G] [DecidableEq H] where
  effect : G → Matrix H H ℂ
  posSemidef : ∀ b, (effect b).PosSemidef
  normalized : ∑ b, effect b = 1

variable {H S U G : Type*} [Fintype H] [DecidableEq H] [Fintype S] [Fintype U]
  [Fintype G] [AddCommGroup G] [DecidableEq (S × U × G)]

def diagonalOutput (P : S → G → ℝ) (q : U → ℝ) (B : Matrix H (S × U × G) ℂ)
    (b : G) : Matrix H H ℂ :=
  B * diagonal (fun o : S × U × G => ((q o.2.1 * P o.1 (o.2.2-b) : ℝ) : ℂ)) * Bᴴ

omit [Fintype H] [DecidableEq H] in
theorem diagonalOutput_eq_sum (P : S → G → ℝ) (q : U → ℝ) (B : Matrix H (S × U × G) ℂ)
    (b : G) :
    diagonalOutput P q B b =
      ∑ s, ∑ u, ∑ y, ((q u * P s (y-b) : ℝ) : ℂ) • pureState (B.col (s, u, y)) := by
  ext i j
  let d (o : S × U × G) : ℂ := (q o.2.1 * P o.1 (o.2.2-b) : ℝ)
  change ((B * diagonal d) * Bᴴ) i j = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro y _
  let o : S × U × G := (s, u, y)
  rw [Matrix.mul_diagonal d B i o]
  change (B i o * d o) * star (B j o) = d o * (B i o * star (B j o))
  ring

def measurementSuccess (P : S → G → ℝ) (q : U → ℝ)
    (B : Matrix H (S × U × G) ℂ) (M : POVM H G) (b : G) : ℝ :=
  (Matrix.trace (M.effect b * diagonalOutput P q B b)).re

/-- Every POVM gives a stochastic decision on the common physical basis. -/
def decisionOfPOVM (B : Matrix H (S × U × G) ℂ) (hB : Bᴴ * B = 1)
    (M : POVM H G) : Decision S U G where
  probability s u y b := ((Bᴴ * M.effect b * B) (s, u, y) (s, u, y)).re
  nonneg s u y b :=
    (Complex.nonneg_iff.mp ((M.posSemidef b).conjTranspose_mul_mul_same B).diag_nonneg).1
  normalized s u y := by
    rw [← Complex.re_sum, ← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum,
      M.normalized, Matrix.mul_one, hB]
    simp

theorem measurementSuccess_eq_decisionSuccess (P : S → G → ℝ) (q : U → ℝ)
    (B : Matrix H (S × U × G) ℂ) (hB : Bᴴ * B = 1) (M : POVM H G) (b : G) :
    measurementSuccess P q B M b = success P q (decisionOfPOVM B hB M) b := by
  let d (o : S × U × G) : ℂ := (q o.2.1 * P o.1 (o.2.2-b) : ℝ)
  let A := M.effect b
  change (Matrix.trace (A * (B * diagonal d * Bᴴ))).re = _
  have rotate : Matrix.trace (A * (B * diagonal d * Bᴴ)) =
      Matrix.trace ((Bᴴ * A * B) * diagonal d) := by
    calc
      _ = Matrix.trace (((A * B) * diagonal d) * Bᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Bᴴ * ((A * B) * diagonal d)) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [rotate]
  simp only [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
  unfold success
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let o : S × U × G := (s, u, y)
  let m : ℂ := (Bᴴ * A * B) o o
  change (((Bᴴ * A * B) * diagonal d) o o).re = q u * (P s (y-b) * m.re)
  rw [Matrix.mul_diagonal d (Bᴴ * A * B) o o]
  change (m * ((q u * P s (y-b) : ℝ) : ℂ)).re = _
  rw [Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re]
  ring

def decisionDiagonal (D : Decision S U G) (b : G) : Matrix (S × U × G) (S × U × G) ℂ :=
  diagonal (fun o => (D.probability o.1 o.2.1 o.2.2 b : ℂ))

/-- Any stochastic decision can be implemented by a diagonal POVM in
the physical basis. -/
def povmOfDecision (B : Matrix H (S × U × G) ℂ) (hB : B * Bᴴ = 1)
    (D : Decision S U G) : POVM H G where
  effect b := B * decisionDiagonal D b * Bᴴ
  posSemidef b := by
    let d (o : S × U × G) : ℂ := (D.probability o.1 o.2.1 o.2.2 b : ℂ)
    have h : (diagonal d).PosSemidef := Matrix.PosSemidef.diagonal fun o =>
      Complex.zero_le_real.mpr (D.nonneg o.1 o.2.1 o.2.2 b)
    exact h.mul_mul_conjTranspose_same B
  normalized := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have total : (∑ b, decisionDiagonal D b) = 1 := by
      ext i j
      by_cases h : i = j
      · subst j
        simp only [Matrix.sum_apply, decisionDiagonal, Matrix.diagonal_apply_eq, ← Complex.ofReal_sum,
          D.normalized, Complex.ofReal_one, Matrix.one_apply_eq]
      · simp [Matrix.sum_apply, decisionDiagonal, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    rw [total, Matrix.mul_one, hB]

omit [AddCommGroup G] in
theorem decisionOfPOVM_povmOfDecision (B : Matrix H (S × U × G) ℂ)
    (hB : Bᴴ * B = 1) (hB' : B * Bᴴ = 1) (D : Decision S U G) :
    decisionOfPOVM B hB (povmOfDecision B hB' D) = D := by
  have compress (b : G) : Bᴴ * (povmOfDecision B hB' D).effect b * B = decisionDiagonal D b := by
    change Bᴴ * (B * decisionDiagonal D b * Bᴴ) * B = _
    rw [← Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul,
      Matrix.mul_assoc, hB, Matrix.mul_one]
  apply Decision.ext
  funext s u y b
  change ((Bᴴ * (povmOfDecision B hB' D).effect b * B) (s, u, y) (s, u, y)).re = _
  rw [compress]
  simp [decisionDiagonal]

/-- On the diagonal physical output, a single POVM attains the
maximum-shift mass for every input message, and every POVM falls
below it on at least one message. -/
theorem optimal_worst_message_measurement (P : S → G → ℝ) (q : U → ℝ)
    (qNonneg : ∀ u, 0 ≤ q u) (hq : ∑ u, q u = 1)
    (B : Matrix H (S × U × G) ℂ) (hB : Bᴴ * B = 1) (hB' : B * Bᴴ = 1) :
    (∃ M : POVM H G, ∀ b, measurementSuccess P q B M b = bestMass P) ∧
      ∀ M : POVM H G, ∃ b, measurementSuccess P q B M b ≤ bestMass P := by
  obtain ⟨⟨D, attain⟩, upper⟩ := optimal_worst_message_success P q qNonneg hq
  constructor
  · refine ⟨povmOfDecision B hB' D, fun b => ?_⟩
    rw [measurementSuccess_eq_decisionSuccess P q B hB, decisionOfPOVM_povmOfDecision, attain]
  · intro M
    simpa only [measurementSuccess_eq_decisionSuccess P q B hB M] using upper (decisionOfPOVM B hB M)

theorem measure_zero_shift_success (P : S → G → ℝ) (q : U → ℝ) (hq : ∑ u, q u = 1)
    (B : Matrix H (S × U × G) ℂ) (hB : Bᴴ * B = 1) (hB' : B * Bᴴ = 1) (b : G) :
    measurementSuccess P q B (povmOfDecision B hB' (shiftDecision fun _ => 0)) b = ∑ s, P s 0 := by
  rw [measurementSuccess_eq_decisionSuccess P q B hB, decisionOfPOVM_povmOfDecision,
    success_shiftDecision P q hq]

end
end PaperA.ClassicalShiftReadout
-/
-- P1 END PaperA.ClassicalQuantumReadout

-- P1 SOURCE PaperA.ClassicalShiftReadout block
/-
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! Optimal worst-message decisions for an additive shift channel
with a syndrome and an independent classical observation. -/

@[expose] public section
namespace PaperA.ClassicalShiftReadout
noncomputable section
open scoped BigOperators Classical

variable {S U G : Type*} [Fintype S] [Fintype U] [Fintype G] [AddCommGroup G]

/-- A randomized estimate given a syndrome, auxiliary observation and
reported message. -/
@[ext] structure Decision (S U G : Type*) [Fintype G] where
  probability : S → U → G → G → ℝ
  nonneg : ∀ s u y b, 0 ≤ probability s u y b
  normalized : ∀ s u y, ∑ b, probability s u y b = 1

def success (P : S → G → ℝ) (q : U → ℝ) (D : Decision S U G) (b : G) : ℝ :=
  ∑ s, ∑ u, q u * ∑ y, P s (y-b) * D.probability s u y b

def bestShift (P : S → G → ℝ) (s : S) : G :=
  (Finset.exists_max_image Finset.univ (P s) ⟨0, Finset.mem_univ _⟩).choose

omit [Fintype S] in
theorem le_bestShift (P : S → G → ℝ) (s : S) (z : G) :
    P s z ≤ P s (bestShift P s) :=
  (Finset.exists_max_image Finset.univ (P s) ⟨0, Finset.mem_univ _⟩).choose_spec.2
    z (Finset.mem_univ z)

def bestMass (P : S → G → ℝ) : ℝ :=
  ∑ s, P s (bestShift P s)

def shiftDecision (shift : S → G) : Decision S U G where
  probability s _ y b := if y - shift s = b then 1 else 0
  nonneg s u y b := by split <;> simp
  normalized s u y := by simp

theorem success_shiftDecision (P : S → G → ℝ) (q : U → ℝ) (hq : ∑ u, q u = 1)
    (shift : S → G) (b : G) :
    success P q (shiftDecision shift) b = ∑ s, P s (shift s) := by
  unfold success
  apply Finset.sum_congr rfl
  intro s _
  have branch (u : U) : (∑ y, P s (y-b) * (shiftDecision shift).probability s u y b) =
      P s (shift s) := by
    rw [Finset.sum_eq_single (b + shift s)]
    · simp [shiftDecision, sub_eq_iff_eq_add, add_comm b]
    · intro y _ hy
      have h : y - shift s ≠ b := fun he => hy ((sub_eq_iff_eq_add).mp he)
      simp [shiftDecision, h]
    · simp
  simp_rw [branch, ← Finset.sum_mul, hq, one_mul]

/-- Every randomized decision has average success bounded by the
maximum-shift decision, summed over all equiprobable messages. -/
theorem sum_success_le_card_mul_bestMass (P : S → G → ℝ) (q : U → ℝ)
    (qNonneg : ∀ u, 0 ≤ q u) (hq : ∑ u, q u = 1) (D : Decision S U G) :
    (∑ b, success P q D b) ≤ (Fintype.card G : ℝ) * bestMass P := by
  have bound (s : S) (u : U) :
      (∑ b, ∑ y, P s (y-b) * D.probability s u y b) ≤
        (Fintype.card G : ℝ) * P s (bestShift P s) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ y : G, ∑ b : G, P s (bestShift P s) * D.probability s u y b :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_right (le_bestShift P s (y-b)) (D.nonneg s u y b)
      _ = _ := by
        simp only [← Finset.mul_sum, D.normalized, mul_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
  calc
    _ = ∑ s, ∑ u, q u * (∑ b, ∑ y, P s (y-b) * D.probability s u y b) := by
      unfold success
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ s, ∑ u, q u * ((Fintype.card G : ℝ) * P s (bestShift P s)) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (bound s u) (qNonneg u)
    _ = _ := by
      unfold bestMass
      simp_rw [← Finset.sum_mul, hq, one_mul]
      exact (Finset.mul_sum ..).symm

/-- The shift maximizing the cold posterior optimizes the worst-message
success. The same choice attains it for every message. -/
theorem optimal_worst_message_success (P : S → G → ℝ) (q : U → ℝ)
    (qNonneg : ∀ u, 0 ≤ q u) (hq : ∑ u, q u = 1) :
    (∃ D : Decision S U G, ∀ b, success P q D b = bestMass P) ∧
      ∀ D : Decision S U G, ∃ b, success P q D b ≤ bestMass P := by
  refine ⟨⟨shiftDecision (bestShift P), success_shiftDecision P q hq (bestShift P)⟩, ?_⟩
  intro D
  by_contra! h
  have strict : (∑ _b : G, bestMass P) < ∑ b, success P q D b :=
    Finset.sum_lt_sum (fun b _ => (h b).le) ⟨0, Finset.mem_univ _, h 0⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at strict
  exact strict.not_ge (sum_success_le_card_mul_bestMass P q qNonneg hq D)

end
end PaperA.ClassicalShiftReadout
-/
-- P1 END PaperA.ClassicalShiftReadout

-- P1 SOURCE PaperA.IsingFiniteGraphGKS block
/-
module

public import PaperA.IsingCertificateEmbedding
public import PaperA.IsingStaticClosingBond
public import PaperA.RelayTubeProbability

/-! Finite two-point comparisons from positive association of free FK
connectivity. Zero activities allow edges to be deleted exactly. -/

@[expose] public section
namespace PaperA.Ising
noncomputable section
open scoped Classical BigOperators
open PaperA.FK

variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]

omit [Fintype W] [Fintype F] in
@[simp] theorem sourceCorrelationOn_univ (G : Graph V E) (x : E → ℝ) (u v : V) :
    sourceCorrelationOn G x Finset.univ u v = sourceCorrelation G x u v := by
  simp [sourceCorrelationOn, sourceCorrelation, sourceSumOn_eq_zero_extension]

omit [Fintype W] [Fintype F] in
theorem sourceCorrelation_ge_mul (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (u v w : V) :
    sourceCorrelation G x u v * sourceCorrelation G x v w ≤ sourceCorrelation G x u w := by
  simp only [sourceCorrelation_eq_fk_connected G x hx]
  exact (graphEvent_inter_ge_mul G (bondFromActivity_mem x hx)
    (fun A => Reach G A u v) (fun A => Reach G A v w)
    (fun _ _ h hp => reach_mono G h hp) (fun _ _ h hp => reach_mono G h hp)).trans
      (graphEvent_mono_event G (bondFromActivity_mem x hx) (fun _ h => h.1.trans h.2))

theorem sourceCorrelation_le_embedding {G : Graph V E} {H : Graph W F}
    (i : G.Embedding H) (x : F → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (u v : V) :
    sourceCorrelation G (x ∘ i.edge) u v ≤ sourceCorrelation H x (i.vertex u) (i.vertex v) := by
  rw [sourceCorrelation_eq_fk_connected G (x ∘ i.edge) (fun e => hx (i.edge e)) u v,
    sourceCorrelation_eq_fk_connected H x hx]
  exact (graphEvent_restrict_ge i (bondFromActivity_mem x hx) (fun A => Reach G A u v)
      (fun _ _ h hp => reach_mono G h hp)).trans
    (graphEvent_mono_event H (bondFromActivity_mem x hx)
      (fun A h => StaticWinding.reach_restrict_image i A h))

omit [Fintype W] [Fintype F] in
private theorem sourceSumOn_singleton (G : Graph V E) (x : E → ℝ) (e : E) (a : Bits V) :
    sourceSumOn G x {e} a = (if a = 0 then 1 else 0) +
      (if twoSource (G.src e) (G.dst e) = a then x e else 0) := by
  unfold sourceSumOn
  let t (A : Finset E) :=
    if A ⊆ {e} ∧ (incident G).mulVecLin (edgeBits A) = a then sourceWeight x A else 0
  have hsum : (∑ A, t A) = ∑ A ∈ ({∅, {e}} : Finset (Finset E)), t A := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro A _ hA
    have hn : ¬A ⊆ {e} := by
      intro he
      apply hA
      rcases Finset.subset_singleton_iff.mp he with h | h <;> simp [h]
    simp only [t, hn, false_and, ite_false]
  change (∑ A, t A) = _
  rw [hsum, Finset.sum_pair (by simp)]
  have hzero : edgeBits (∅ : Finset E) = 0 := by funext v; simp [edgeBits]
  simp only [t, Finset.empty_subset, Finset.Subset.rfl, true_and, hzero, map_zero,
    boundary_singleton, sourceWeight, Finset.prod_empty, Finset.prod_singleton]
  simp only [eq_comm (a := (0 : Bits V)) (b := a)]

omit [Fintype W] [Fintype F] in
theorem sourceCorrelation_self (G : Graph V E) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (u : V) :
    sourceCorrelation G x u u = 1 := by
  have hzero : twoSource u u = 0 := ZModModule.add_self _
  rw [sourceCorrelation, hzero, div_self (sourceSum_zero_pos G x hx).ne']

omit [Fintype W] [Fintype F] in
theorem sourceCorrelation_ge_edge (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (e : E) :
    x e ≤ sourceCorrelation G x (G.src e) (G.dst e) := by
  by_cases he : G.src e = G.dst e
  · rw [he, sourceCorrelation_self G x (fun a => (hx a).1)]
    exact (hx e).2
  have hsource : twoSource (G.src e) (G.dst e) ≠ 0 := by
    intro hz
    have h := congrFun hz (G.src e)
    simp [twoSource, he] at h
  let y (a : E) := if a = e then x a else 0
  have hzero : (fun a => if a ∈ ({e} : Finset E) then x a else 0) = y := by
    funext a
    simp [y]
  have hOne : sourceCorrelation G y (G.src e) (G.dst e) = x e := by
    rw [sourceCorrelation, ← hzero, ← sourceSumOn_eq_zero_extension, ← sourceSumOn_eq_zero_extension,
      sourceSumOn_singleton, sourceSumOn_singleton]
    simp [hsource]
  have hY (a : E) : 0 ≤ y a := by
    dsimp only [y]
    split
    · exact (hx a).1
    · rfl
  have hYX (a : E) : y a ≤ x a := by
    dsimp only [y]
    split
    · rfl
    · exact (hx a).1
  rw [← hOne, ← sourceCorrelationOn_univ, ← sourceCorrelationOn_univ]
  exact sourceCorrelationOn_mono G Finset.univ hY (fun a => (hx a).2) hYX _ _

omit [Fintype W] [Fintype F] in
theorem sourceCorrelation_symm (G : Graph V E) (x : E → ℝ) (u v : V) :
    sourceCorrelation G x u v = sourceCorrelation G x v u := by
  have h : twoSource u v = twoSource v u := add_comm _ _
  rw [sourceCorrelation, sourceCorrelation, h]

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingFiniteGraphGKS

-- P1 SOURCE PaperA.IsingStaticBallDecayDeepCold block
/-
module

public import PaperA.IsingStaticBallDecayFreeLimit
public import PaperA.IsingStaticMatchedBoundaryDecay

/-! Conditional Appendix T protection consumes the canonical free limit,
finite GHS concavity, and the explicit physical experiment premises. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped ENNReal Topology
open Filter PaperA.Targets PaperA.Ising.Xi

theorem protectionMatchedPlus_of_free_limit {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hGHS : NonnegativeFieldMagnetizationConcavity) :
    ∃ C > 0, ∃ c > 0, ProtectionMatchedPlus w C c := by
  obtain ⟨A,hA,m,hm,hBall⟩ := ballInteriorCorrelationDecay_of_free_limit hw hDecay
  exact protectionMatchedPlus_of_ball_field_inputs hA.le hm hGHS hBall

theorem native_axial_residual_eventually_of_free_limit {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hGHS : NonnegativeFieldMagnetizationConcavity) :
    ∃ C > 0, ∃ c > 0, ∀ᶠ (L : ℕ) in atTop,
      nativeProtectionResidual w L ≤ nativeProtectionAxialEnvelope w C c L := by
  obtain ⟨C,hC,c,hc,hPlus⟩ := protectionMatchedPlus_of_free_limit hw hDecay hGHS
  exact ⟨C,hC,c,hc,native_axial_residual_eventually_of_matched_plus hw hC.le hPlus⟩

theorem frame_protection_at_native_static_rate_of_free_limit (experiment : Experiment)
    (mismatch : ℕ → ℝ) {w γ ε : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hε : 0 < ε)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hGHS : NonnegativeFieldMagnetizationConcavity)
    (hMismatch : Tendsto mismatch atTop (𝓝 0))
    (hError : ∀ᶠ (L : ℕ) in atTop, ∀ t ≥ 0,
      experiment.error L 64 (experiment.frame L) (experiment.decoder L) t ≤
        min 2 (4*mismatch L + 48*γ*(L : ℝ)^4*t*nativeProtectionResidual w L))
    (hRecovery : ∀ L t (D : experiment.Recovery L 64),
      0 ≤ experiment.error L 64 (experiment.frame L) D t) (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤ liminf
      (protectionLogRate fun L => ENNReal.ofReal γ * frameLife experiment L ε X) atTop := by
  obtain ⟨C,hC,c,hc,hPlus⟩ := protectionMatchedPlus_of_free_limit hw hDecay hGHS
  exact frame_protection_at_native_static_rate_of_bond_locality experiment mismatch
    hw hC.le hc hγ hε hDecay (protectionBondLocality_of_matched_plus hw hPlus)
    hMismatch hError hRecovery X

theorem native_axial_residual_eventually_deepCold_of_field_inputs {w : ℝ}
    (hw : 0 < w) (hSmall : 7*Real.exp (-w) < 1) (hGHS : NonnegativeFieldMagnetizationConcavity) :
    ∃ C > 0, ∃ c > 0, ∀ᶠ (L : ℕ) in atTop,
      nativeProtectionResidual w L ≤ nativeProtectionAxialEnvelope w C c L :=
  native_axial_residual_eventually_of_free_limit hw
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos _) hSmall) hGHS

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticBallDecayDeepCold

-- P1 SOURCE PaperA.IsingStaticSliceTransfer block
/-
module

public import PaperA.IsingSpinBond
public import PaperA.RelayCavityNullLaw
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The signed transverse-source kernel is a positive sum of rank-one
character matrices. This gives a positive semidefinite transfer matrix
on each cut-parity space and nonnegative trace at every integer power. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {U E : Type*} [Fintype U] [Fintype E]

def cutParity (a : Bits U) : Bit := ∑ u, a u

abbrev CutParityState (U : Type*) [Fintype U] (p : Bit) := {a : Bits U // cutParity a = p}

def sliceAmplitude (x : ℝ) (a : Bits U) : ℝ := Real.sqrt (x ^ (edgeSupport a).card)

def signedSliceActivity (x : ℝ) (χ : E → Bit) (e : E) : ℝ := x * spinSign (χ e)

def signedSliceTransfer (G : Graph U E) (x : ℝ) (χ : E → Bit) (p : Bit) :
    Matrix (CutParityState U p) (CutParityState U p) ℝ :=
  fun a b => sliceAmplitude x a.val * sourceSum G (signedSliceActivity x χ) (a.val+b.val) *
    sliceAmplitude x b.val

def signedSliceTrace (G : Graph U E) (x : ℝ) (χ : E → Bit) (p : Bit) (n : ℕ) : ℝ :=
  Matrix.trace ((signedSliceTransfer G x χ p)^n)

theorem signedSliceTransfer_apply (G : Graph U E) (x : ℝ) (χ : E → Bit) (p : Bit)
    (a b : CutParityState U p) :
    signedSliceTransfer G x χ p a b =
      sliceAmplitude x a.val * sourceSum G (signedSliceActivity x χ) (a.val+b.val) *
        sliceAmplitude x b.val := rfl

theorem signed_highTempSpinWeight_nonneg (G : Graph U E) {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1)
    (χ : E → Bit) (s : Bits U) :
    0 ≤ highTempSpinWeight G (signedSliceActivity x χ) s := by
  unfold highTempSpinWeight
  apply Finset.prod_nonneg
  intro e _
  rw [signedSliceActivity,mul_assoc,← spinSign_add]
  unfold spinSign
  split <;> linarith

def sliceCharacterColumn (x : ℝ) (p : Bit) (s : Bits U) (a : CutParityState U p) : ℝ :=
  sliceAmplitude x a.val * spinSign (dotProduct a.val s)

theorem signedSliceTransfer_eq_character_sum (G : Graph U E) (x : ℝ) (χ : E → Bit) (p : Bit) :
    signedSliceTransfer G x χ p =
      ∑ s : Bits U, (highTempSpinWeight G (signedSliceActivity x χ) s / (2 : ℝ)^Fintype.card U) •
        Matrix.vecMulVec (sliceCharacterColumn x p s) (sliceCharacterColumn x p s) := by
  let W := signedSliceActivity x χ
  let N := (2 : ℝ)^Fintype.card U
  have hN : 0 < N := by unfold N; positivity
  ext a b
  have hExp := highTemp_spin_expansion G W (a.val+b.val)
  have hSource : sourceSum G W (a.val+b.val) =
      (∑ s : Bits U, spinSign (dotProduct (a.val+b.val) s) * highTempSpinWeight G W s) / N := by
    rw [hExp,mul_comm N,mul_div_cancel_right₀ _ hN.ne']
  rw [signedSliceTransfer_apply,hSource,Matrix.sum_apply]
  rw [Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,sliceCharacterColumn,add_dotProduct,
    spinSign_add]
  ring

theorem signedSliceTransfer_posSemidef (G : Graph U E) {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1)
    (χ : E → Bit) (p : Bit) : (signedSliceTransfer G x χ p).PosSemidef := by
  rw [signedSliceTransfer_eq_character_sum]
  apply Matrix.posSemidef_sum
  intro s _
  have h : (Matrix.vecMulVec (sliceCharacterColumn x p s) (sliceCharacterColumn x p s)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (R := ℝ) (sliceCharacterColumn x p s)
  exact h.smul (div_nonneg (signed_highTempSpinWeight_nonneg G hx h₁ χ s) (by positivity))

theorem signed_slice_trace_pow_nonneg (G : Graph U E) {x : ℝ} (hx : 0 ≤ x) (h₁ : x ≤ 1)
    (χ : E → Bit) (p : Bit) (n : ℕ) :
    0 ≤ Matrix.trace ((signedSliceTransfer G x χ p)^n) :=
  ((signedSliceTransfer_posSemidef G hx h₁ χ p).pow n).trace_nonneg

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticSliceTransfer

-- P1 SOURCE PaperA.NativeClassicalMessageBridge block
/-
module

public import PaperA.NativeMessageSyndromeBasis
public import PaperA.ClassicalQuantumReadout
public import PaperA.RegionPauliAlgebra

/-! The exact diagonal output of the physical thermal channel, once
the cold shift and complementary phase action on the message basis
have been established on individual Pauli blocks. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.PauliQuotient
open PaperA.NativeDavies
open PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics PaperA.PauliBlockChannel
open PaperA.ClassicalShiftReadout PaperA.EntanglementWitness PaperA.LogicalFiber PaperA.PauliDiamondNorm

variable {L : ℕ} [NeZero L]

def orderedMessageCoordinates (hL : 5 ≤ L) (k : PauliKind) :
    PauliClass L ≃ (SectorSyndrome L × MessageBits) × (SectorSyndrome L × MessageBits) :=
  match k with
  | .z => (sectorReadoutCoordinates hL .z).prodCongr (sectorReadoutCoordinates hL .x)
  | .x => (Equiv.prodComm _ _).trans
      ((sectorReadoutCoordinates hL .x).prodCongr (sectorReadoutCoordinates hL .z))

def logicalMessageShift (hL : 5 ≤ L) (k : PauliKind) (ℓ : logicalKernel hL) : MessageBits :=
  match k with
  | .z => (logicalKernelCoordinates hL ℓ).1
  | .x => (logicalKernelCoordinates hL ℓ).2

private def messageResidual (hL : 5 ≤ L) (x : PauliClass L) : logicalKernel hL :=
  ⟨x - correctionOrigin hL (canonicalR1BFullData hL) (syndrome hL x),
    (syndrome_eq_iff_sub_mem hL _ _).mp
      ((syndrome_correctionOrigin hL (canonicalR1BFullData hL) (syndrome hL x)).symm)⟩

private theorem logicalMessageShift_residual (hL : 5 ≤ L) (k : PauliKind) (x : PauliClass L) :
    logicalMessageShift hL k (messageResidual hL x) = (orderedMessageCoordinates hL k x).1.2 := by
  cases k <;> rfl

private theorem orderedMessageCoordinates_syndrome (hL : 5 ≤ L) (k : PauliKind) (x : PauliClass L) :
    let a := orderedMessageCoordinates hL k x
    orderedMessageSyndrome k (a.1.1, a.2.1) = syndrome hL x := by
  cases k <;> rfl

private theorem blockChannel_add (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V) (x y : PauliClass L) :
    blockChannel hL V (x+y) = sandwich
      (wordPauli hL (chooseSectorRepresentative x.1) (chooseSectorRepresentative x.2) *
        blockEmbedding hL V y) := by
  let a := chooseSectorRepresentative x.1
  let b := chooseSectorRepresentative x.2
  let c := chooseSectorRepresentative y.1
  let d := chooseSectorRepresentative y.2
  have class_eq (p q : SectorClass L) :
      sectorClass (chooseSectorRepresentative p + chooseSectorRepresentative q) = p+q := by
    change (cubeBoundaries L).mkQ (chooseSectorRepresentative p + chooseSectorRepresentative q) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (sectorClass_chooseSectorRepresentative p) (sectorClass_chooseSectorRepresentative q)
  have sum : (sectorClass (a+c),sectorClass (b+d)) = x+y :=
    Prod.ext (class_eq x.1 y.1) (class_eq x.2 y.2)
  obtain ⟨u, hu, eq⟩ := PaperA.RegionUpdate.wordPauli_comp hL a b c d
  calc
    _ = sandwich (wordPauli hL (a+c) (b+d) * V) := by
      rw [← sum]
      exact blockChannel_of_representatives hL V hCode _ _
    _ = _ := by
      change sandwich (wordPauli hL (a+c) (b+d) * V) =
        sandwich (wordPauli hL a b * (wordPauli hL c d * V))
      rw [← Matrix.mul_assoc, eq, Matrix.smul_mul, sandwich_phase _ _ hu]

private theorem sandwich_pureState {J H : Type*} [Fintype J] (A : Matrix H J ℂ) (v : J → ℂ) :
    sandwich A (pureState v) = pureState (A *ᵥ v) := by
  change A * vecMulVec v (star v) * Aᴴ = vecMulVec (A *ᵥ v) (star (A *ᵥ v))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

private theorem pureState_smul_phase {J : Type*} (v : J → ℂ) (c : ℂ) (hc : c * star c = 1) :
    pureState (c • v) = pureState v := by
  ext i j
  have ec : (c * v i) * star (c * v j) = v i * star (v j) := by
    rw [star_mul]
    calc
      _ = (c * star c) * (v i * star (v j)) := by ring
      _ = _ := by rw [hc, one_mul]
  exact ec

/-- It suffices to check the phase and shift action inside the logical
code. The exact native block maps then give the same action after each
canonical syndrome correction. -/
theorem native_message_block_action_of_logical_shift (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (M : Matrix (Fin 64) MessageBits ℂ)
    (shift : ∀ (ℓ : logicalKernel hL) (b : MessageBits), ∃ c : ℂ, c * star c = 1 ∧
      blockEmbedding hL V ℓ.val *ᵥ M.col b =
        c • (V *ᵥ M.col (b + logicalMessageShift hL k ℓ))) (b : MessageBits) (x : PauliClass L) :
    let a := orderedMessageCoordinates hL k x
    blockChannel hL V x (pureState (M.col b)) =
      pureState ((messageObservationBasis hL k V M).col (a.1.1, a.2.1, b + a.1.2)) := by
  intro a
  let q := correctionOrigin hL (canonicalR1BFullData hL) (syndrome hL x)
  let ℓ := messageResidual hL x
  let A := wordPauli hL (chooseSectorRepresentative q.1) (chooseSectorRepresentative q.2)
  have sum : q + ℓ.val = x := by
    change q + (x-q) = x
    abel
  have syn : orderedMessageSyndrome k (a.1.1,a.2.1) = syndrome hL x :=
    orderedMessageCoordinates_syndrome hL k x
  obtain ⟨c, hc, move⟩ := shift ℓ b
  have hx : logicalMessageShift hL k ℓ = a.1.2 := logicalMessageShift_residual hL k x
  conv_lhs => rw [← sum, blockChannel_add hL V hCode, sandwich_pureState]
  change pureState ((A * blockEmbedding hL V ℓ.val) *ᵥ M.col b) = _
  rw [← Matrix.mulVec_mulVec, move, Matrix.mulVec_smul, pureState_smul_phase _ _ hc, hx]
  congr 1
  change A *ᵥ (V *ᵥ M.col (b + a.1.2)) =
    (messageSyndromeBlock hL k V M (a.1.1,a.2.1)).col (b + a.1.2)
  rw [messageSyndromeBlock, syn, Matrix.col_mul_eq_mulVec_col, blockEmbedding, ← Matrix.mulVec_mulVec]

def observedMessageMass (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (k : PauliKind) (t : ℝ) : SectorSyndrome L → MessageBits → ℝ :=
  match k with
  | .z => sectorWarmMessageMass hL wX r .z t
  | .x => sectorWarmMessageMass hL wZ r .x t

def complementaryMessageMass (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (k : PauliKind) (t : ℝ) : SectorSyndrome L → MessageBits → ℝ :=
  match k with
  | .z => sectorWarmMessageMass hL wZ r .x t
  | .x => sectorWarmMessageMass hL wX r .z t

def complementarySyndromeMass (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (k : PauliKind) (t : ℝ) (u : SectorSyndrome L) : ℝ :=
  ∑ v, complementaryMessageMass hL wX wZ r k t u v

theorem complementarySyndromeMass_probability (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (k : PauliKind) (hr : ∀ a ω, 0 ≤ r a ω) (t : ℝ) (ht : 0 ≤ t) :
    (∀ u, 0 ≤ complementarySyndromeMass hL wX wZ r k t u) ∧
      ∑ u, complementarySyndromeMass hL wX wZ r k t u = 1 := by
  cases k
  · have h := sectorWarmMessageMass_probability hL wX r .z hr t ht
    exact ⟨fun u => Finset.sum_nonneg fun v _ => h.1 u v, h.2⟩
  · have h := sectorWarmMessageMass_probability hL wZ r .x hr t ht
    exact ⟨fun u => Finset.sum_nonneg fun v _ => h.1 u v, h.2⟩

private theorem warmLaw_at_orderedMessageCoordinates (hL : 5 ≤ L)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (k : PauliKind) (t : ℝ)
    (p : (SectorSyndrome L × MessageBits) × (SectorSyndrome L × MessageBits)) :
    warmLaw hL wX wZ r (correctionOrigin hL (canonicalR1BFullData hL)) t
        ((orderedMessageCoordinates hL k).symm p) =
      observedMessageMass hL wX wZ r k t p.1.1 p.1.2 *
        complementaryMessageMass hL wX wZ r k t p.2.1 p.2.2 := by
  obtain ⟨⟨s,z⟩,⟨u,v⟩⟩ := p
  cases k
  · exact (warmLaw_at_messagePair hL wX wZ r t u s v z).trans (mul_comm _ _)
  · exact warmLaw_at_messagePair hL wX wZ r t s u z v

/-- Convert the native Pauli block action on the 64 messages to a
diagonal expansion of the actual encoded evolution. -/
theorem encodedMessageOutput_eq_diagonal_of_block_action (hL : 5 ≤ L) (k : PauliKind)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (M : Matrix (Fin 64) MessageBits ℂ) (t : ℝ) (b : MessageBits)
    (action : ∀ x : PauliClass L,
      let a := orderedMessageCoordinates hL k x
      blockChannel hL V x (pureState (M.col b)) =
        pureState ((messageObservationBasis hL k V M).col (a.1.1, a.2.1, b + a.1.2))) :
    encodedEvolution hL wX wZ r HLS (canonicalR1BFullData hL) V t (pureState (M.col b)) =
      diagonalOutput (observedMessageMass hL wX wZ r k t)
        (complementarySyndromeMass hL wX wZ r k t) (messageObservationBasis hL k V M) b := by
  let R := canonicalR1BFullData hL
  let B := messageObservationBasis hL k V M
  let C := orderedMessageCoordinates hL k
  let μ := warmLaw hL wX wZ r (correctionOrigin hL R) t
  let P := observedMessageMass hL wX wZ r k t
  let Q := complementaryMessageMass hL wX wZ r k t
  let f (s u : SectorSyndrome L) (y : MessageBits) := pureState (B.col (s,u,y))
  rw [encodedEvolution_eq_warmLaw hL wX wZ r HLS ha hs R V hCode t]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, action]
  change (∑ x, (μ x : ℂ) • f (C x).1.1 (C x).2.1 (b + (C x).1.2)) =
    diagonalOutput P (fun u => ∑ v, Q u v) B b
  rw [← Equiv.sum_comp C.symm
    (fun x => (μ x : ℂ) • f (C x).1.1 (C x).2.1 (b + (C x).1.2))]
  simp only [C.apply_symm_apply, Fintype.sum_prod_type, diagonalOutput_eq_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = ∑ z, (((∑ v, Q u v) * P s z : ℝ) : ℂ) • f s u (b+z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_smul, ← Complex.ofReal_sum]
      have factored : (∑ v, μ (C.symm ((s,z),u,v))) = ∑ v, P s z * Q u v :=
        Finset.sum_congr rfl fun v _ =>
          warmLaw_at_orderedMessageCoordinates hL wX wZ r k t ((s,z),u,v)
      rw [factored]
      rw [← Finset.mul_sum, mul_comm (P s z)]
    _ = _ := by
      symm
      rw [← Equiv.sum_comp (Equiv.addLeft b)
        (fun y => (((∑ v, Q u v) * P s (y-b) : ℝ) : ℂ) • f s u y)]
      simp [add_comm b]

/-- At any time the physical worst-message criterion is the corresponding
single-sector guessing criterion, given the native block action on the
chosen logical message basis. -/
theorem native_message_measurement_criterion_of_block_action (hL : 5 ≤ L) (k : PauliKind)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (hr : ∀ a ω, 0 ≤ r a ω)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (M : Matrix (Fin 64) MessageBits ℂ) (hM : Mᴴ * M = 1) (hM' : M * Mᴴ = 1)
    (t : ℝ) (ht : 0 ≤ t) (ε : ℝ)
    (action : ∀ (b : MessageBits) (x : PauliClass L),
      let a := orderedMessageCoordinates hL k x
      blockChannel hL V x (pureState (M.col b)) =
        pureState ((messageObservationBasis hL k V M).col (a.1.1, a.2.1, b + a.1.2))) :
    let B := messageObservationBasis hL k V M
    let P := observedMessageMass hL wX wZ r k t
    let geom : POVM (PhysicalConfig (L := L)) MessageBits :=
      povmOfDecision B (messageObservationBasis_complete hL k V M hV hCode hM')
        (shiftDecision fun _ => 0)
    let ρ (b : MessageBits) := encodedEvolution hL wX wZ r HLS
      (canonicalR1BFullData hL) V t (pureState (M.col b))
    ((∀ b, 1 - (Matrix.trace (geom.effect b * ρ b)).re ≤ ε) ↔ 1-zeroShiftMass P ≤ ε) ∧
      ((∃ D : POVM (PhysicalConfig (L := L)) MessageBits, ∀ b,
        1 - (Matrix.trace (D.effect b * ρ b)).re ≤ ε) ↔ 1-bestMass P ≤ ε) := by
  intro B P geom ρ
  let q := complementarySyndromeMass hL wX wZ r k t
  have qb := complementarySyndromeMass_probability hL wX wZ r k hr t ht
  have hB := messageObservationBasis_isometry hL k V M hV hCode hM
  have hB' := messageObservationBasis_complete hL k V M hV hCode hM'
  have diag (b : MessageBits) : ρ b = diagonalOutput P q B b :=
    encodedMessageOutput_eq_diagonal_of_block_action hL k wX wZ r HLS ha hs V hCode M t b (action b)
  have read (D : POVM (PhysicalConfig (L := L)) MessageBits) (b : MessageBits) :
      (Matrix.trace (D.effect b * ρ b)).re = measurementSuccess P q B D b := by
    rw [diag b]
    rfl
  have geomRead (b : MessageBits) : (Matrix.trace (geom.effect b * ρ b)).re = zeroShiftMass P :=
    (read geom b).trans (measure_zero_shift_success P q qb.2 B hB hB' b)
  obtain ⟨⟨D, attain⟩, upper⟩ := optimal_worst_message_measurement P q qb.1 qb.2 B hB hB'
  constructor
  · simp_rw [geomRead]
    exact ⟨fun h => h 0, fun h _ => h⟩
  · constructor
    · rintro ⟨E, h⟩
      obtain ⟨b, hb⟩ := upper E
      have he := h b
      rw [read E b] at he
      exact (sub_le_sub_left hb 1).trans he
    · intro h
      exact ⟨D, fun b => by rw [read D b, attain b]; exact h⟩

/-- Measuring the message column in the canonical syndrome basis is
exactly the original geometric thermal decoder followed by logical
message measurement. -/
theorem geometric_messagePOVM_eq_nativeDecoder (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (M : Matrix (Fin 64) MessageBits ℂ) (hM' : M * Mᴴ = 1)
    (b : MessageBits) (Y : NativeOperator L) :
    let B := messageObservationBasis hL k V M
    let geo : POVM (PhysicalConfig (L := L)) MessageBits :=
      povmOfDecision B (messageObservationBasis_complete hL k V M hV hCode hM')
        (shiftDecision fun _ => 0)
    Matrix.trace (geo.effect b * Y) =
      Matrix.trace (pureState (M.col b) *
        thermalDecoderMap (nativeDecodingFrame hL (canonicalR1BFullData hL) V hV hCode) Y) := by
  intro B geo
  let R := canonicalR1BFullData hL
  let Φ := nativeDecodingFrame hL R V hV hCode
  let G := fun _ : SectorSyndrome L => fun z : MessageBits => if z = 0 then (1 : ℝ) else 0
  let σ := pureState (M.col b)
  have diag : geo.effect b = diagonalOutput G (fun _ : SectorSyndrome L => 1) B b := by
    change B * decisionDiagonal (shiftDecision fun _ : SectorSyndrome L => (0 : MessageBits)) b * Bᴴ = _
    unfold diagonalOutput
    apply congrArg (fun A => B * A * Bᴴ)
    apply congrArg Matrix.diagonal
    funext a
    simp [shiftDecision, G, sub_eq_zero]
  have effect : geo.effect b = ∑ s, blockChannel hL V (correctionOrigin hL R s) σ := by
    rw [diag, diagonalOutput_eq_sum]
    have one (s : SectorSyndrome L) (y : MessageBits) :
        ((1 * G s (y-b) : ℝ) : ℂ) = if y = b then 1 else 0 := by
      simp [G, sub_eq_zero, apply_ite Complex.ofReal]
    have localSum (s u : SectorSyndrome L) :
        (∑ y : MessageBits, ((1 * G s (y-b) : ℝ) : ℂ) • pureState (B.col (s,u,y))) =
          blockChannel hL V (correctionOrigin hL R (orderedMessageSyndrome k (s,u))) σ := by
      simp only [one s, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      change pureState ((messageSyndromeBlock hL k V M (s,u)).col b) = _
      rw [messageSyndromeBlock, Matrix.col_mul_eq_mulVec_col]
      change pureState (_ *ᵥ M.col b) = sandwich _ (pureState (M.col b))
      rw [sandwich_pureState]
      rfl
    change (∑ s, ∑ u, ∑ y : MessageBits, ((1 * G s (y-b) : ℝ) : ℂ) • pureState (B.col (s,u,y))) = _
    simp only [localSum]
    rw [← Fintype.sum_prod_type (fun p : SectorSyndrome L × SectorSyndrome L =>
      blockChannel hL V (correctionOrigin hL R (orderedMessageSyndrome k p)) σ)]
    exact Equiv.sum_comp (orderedMessageSyndrome k) (fun s => blockChannel hL V (correctionOrigin hL R s) σ)
  rw [effect, Matrix.sum_mul, Matrix.trace_sum, thermalDecoderMap_apply, thermalDecode,
    Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [correction_blockChannel hL R V hCode, frameOperatorAdj_is_adjoint]
  let W := frameOperator Φ s
  change Matrix.trace (((W * σ) * Wᴴ) * Y) = Matrix.trace (σ * ((Wᴴ * Y) * W))
  calc
    _ = Matrix.trace (W * (σ * (Wᴴ * Y))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((σ * (Wᴴ * Y)) * W) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeClassicalMessageBridge

-- P1 SOURCE PaperA.NativeClassicalMessageLifetime block
/-
module

public import PaperA.NativeSectorLogicalReadout
public import PaperA.NativeColdExactLifetime
public import PaperA.NativeOrderedTwoSidedLifetime
public import PaperA.NativeGroundDualMessages

section NativeSectorLabelLifetime

/-! Lifetime of the classical additive shift law of the actual sector
quotient. The two comparisons use the initial-interval lifetimes at two
different quantum tolerances. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped ENNReal Topology
open Filter PaperA.Targets PaperA.Cubical PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.CompletePauliLift PaperA.ClassicalShiftReadout PaperA.Ising.Xi PaperA.LowTemperature

def nativeSectorLabelError {L : ℕ} [NeZero L] (hL : 5 ≤ L) (w : ℝ) (r : Rates L)
    (k : PauliKind) (X : Readout) (t : ℝ) : ℝ :=
  let P := sectorWarmMessageMass hL (fun _ => w) r k t
  1 - match X with
      | .prescribed => zeroShiftMass P
      | .optimal => bestMass P

def nativeSectorLabelLife (F : NativeLowTemperatureFamily) (w ε : ℝ)
    (k : PauliKind) (X : Readout) (L : ℕ) : ℝ≥0∞ :=
  if hL : 5 ≤ L then
    let : NeZero L := ⟨by omega⟩
    lifetime (nativeSectorLabelError hL w (F w L hL).rates.rate k X) ε
  else 0

theorem native_sector_label_error_comparisons {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (F : NativeLowTemperatureData hL) (w : ℝ) (k : PauliKind) (t : ℝ) (ht : 0 ≤ t) :
    2 * nativeSectorLabelError hL w F.rates.rate k .prescribed t ≤
      nativeLowTemperatureError hL F w .prescribed t ∧
    nativeSectorLabelError hL w F.rates.rate k .optimal t ≤
      nativeSectorLabelError hL w F.rates.rate k .prescribed t ∧
    nativeLowTemperatureError hL F w .optimal t ≤
      2 * (1 - (1 - nativeSectorLabelError hL w F.rates.rate k .optimal t)/64) := by
  let v : Edge (Fin L) → ℝ := fun _ => w
  let R := canonicalR1BFullData hL
  let origin := correctionOrigin hL R
  let ho := syndrome_correctionOrigin hL R
  let ρ := warmSourceResponse hL v v F.rates.rate origin t
  let P (k : PauliKind) := sectorWarmMessageMass hL v F.rates.rate k t
  let geometric (k : PauliKind) := zeroShiftMass (P k)
  let best (k : PauliKind) := bestMass (P k)
  have hr := F.rates.rate_nonneg
  have hkms := F.rates.kms
  have fixedEq : nativeLowTemperatureError hL F w .prescribed t = (4095/2048 : ℝ)*(1-ρ) :=
    native_prescribed_error_eq_warmSourceResponse hL v v F.rates.rate hkms hr F.lambShift
      F.lambShift_allowed F.lambShift_selfAdjoint R F.basis F.basis_isometry F.basis_code t ht
  have optEq : nativeLowTemperatureError hL F w .optimal t =
      2*(1 - warmSourceGuessMass hL v v F.rates.rate origin ho t) :=
    native_optimalDecoderError_eq_warmSourceGuess hL v v F.rates.rate hkms hr F.lambShift
      F.lambShift_allowed F.lambShift_selfAdjoint R F.basis F.basis_isometry F.basis_code t ht
  have geometricProd : geometric .z * geometric .x = 1/4096 + (4095/4096 : ℝ)*ρ :=
    zeroShiftMass_sector_product_eq_response hL v v F.rates.rate hkms t
  have geometricBound (k : PauliKind) : 0 ≤ geometric k ∧ geometric k ≤ 1 :=
    zeroShiftMass_bounds hL v F.rates.rate k hr t ht
  have bestProd : warmSourceGuessMass hL v v F.rates.rate origin ho t = best .z * best .x :=
    warmSourceGuessMass_eq_sector_product hL v v F.rates.rate hkms hr t ht
  have bestBound (k : PauliKind) : (1/64 : ℝ) ≤ best k :=
    sectorWarmMessageMass_best_ge_uniform hL v F.rates.rate k hr t ht
  have invBound (k : PauliKind) : (64 : ℝ)⁻¹ ≤ best k := by
    simpa only [one_div] using bestBound k
  have bestNonneg (k : PauliKind) : 0 ≤ best k :=
    (by norm_num : (0 : ℝ) ≤ 1/64).trans (bestBound k)
  have geomLe : geometric .z * geometric .x ≤ geometric k := by
    cases k
    · exact mul_le_of_le_one_left (geometricBound .x).1 (geometricBound .z).2
    · exact mul_le_of_le_one_right (geometricBound .z).1 (geometricBound .x).2
  have bestLe : best k / 64 ≤ best .z * best .x := by
    rw [div_eq_mul_inv]
    cases k
    · rw [mul_comm (best .x) (64 : ℝ)⁻¹]
      exact mul_le_mul_of_nonneg_right (invBound .z) (bestNonneg .x)
    · exact mul_le_mul_of_nonneg_left (invBound .x) (bestNonneg .z)
  change 2*(1-geometric k) ≤ nativeLowTemperatureError hL F w .prescribed t ∧
    1-best k ≤ 1-geometric k ∧
    nativeLowTemperatureError hL F w .optimal t ≤ 2*(1-(1-(1-best k))/64)
  rw [fixedEq, optEq, bestProd]
  rw [geometricProd] at geomLe
  exact ⟨by linarith only [geomLe], by linarith only [zeroShiftMass_le_bestMass (P k)],
    by linarith only [bestLe]⟩

private theorem lifetime_le_of_good_interval {e₁ e₂ : ℝ → ℝ} {a b : ℝ}
    (imp : ∀ t ≥ 0, e₁ t ≤ a → e₂ t ≤ b) :
    lifetime e₁ a ≤ lifetime e₂ b := by
  unfold lifetime
  refine iSup_le fun T => iSup_le fun hT => iSup_le fun good => ?_
  exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le
    (fun t ht => imp t ht.1 (good t ht)) le_rfl))

theorem native_sector_label_lifetime_sandwich (F : NativeLowTemperatureFamily)
    (w ε : ℝ) (k : PauliKind) (X : Readout) (L : ℕ) :
    nativeLowTemperatureLife F w (2*ε) .prescribed L ≤ nativeSectorLabelLife F w ε k X L ∧
      nativeSectorLabelLife F w ε k X L ≤
        nativeLowTemperatureLife F w (2*(1-(1-ε)/64)) .optimal L := by
  by_cases hL : 5 ≤ L
  · let : NeZero L := ⟨by omega⟩
    simp only [nativeLowTemperatureLife, nativeSectorLabelLife, dite_eq_left hL]
    let D := F w L hL
    let e := nativeSectorLabelError hL w D.rates.rate k
    have comparison (t : ℝ) (ht : 0 ≤ t) := native_sector_label_error_comparisons hL D w k t ht
    have lower : lifetime (nativeLowTemperatureError hL D w .prescribed) (2*ε) ≤
        lifetime (e .prescribed) ε := by
      apply lifetime_le_of_good_interval
      intro t ht hg
      have h := (comparison t ht).1
      change 2*e .prescribed t ≤ _ at h
      linarith only [hg, h]
    have between : lifetime (e .prescribed) ε ≤ lifetime (e .optimal) ε :=
      lifetime_le_of_good_interval fun t ht he => (comparison t ht).2.1.trans he
    have upper : lifetime (e .optimal) ε ≤
        lifetime (nativeLowTemperatureError hL D w .optimal) (2*(1-(1-ε)/64)) := by
      apply lifetime_le_of_good_interval
      intro t ht he
      have h := (comparison t ht).2.2
      change _ ≤ 2*(1-(1-e .optimal t)/64) at h
      linarith only [he, h]
    cases X
    · exact ⟨lower, between.trans upper⟩
    · exact ⟨lower.trans between, upper⟩
  · simp [nativeLowTemperatureLife, nativeSectorLabelLife, hL]

/-- Exact lifetime exponent on the classical shifted-label law of the
physical quotient, for either coordinate sector and either decision. -/
theorem native_cold_sector_label_lifetime_exponent (F : NativeLowTemperatureFamily)
    {w γ g ε : ℝ} (cold : plusCriticalPenalty < w) (hγ : 0 < γ) (hg : 0 < g)
    (hε : 0 < ε) (hε' : ε < 63/64)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g)
    (k : PauliKind) (X : Readout) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    Tendsto (fun L : ℕ => Real.log (γ * (nativeSectorLabelLife F w ε k X L).toReal) / (L : ℝ))
      atTop (𝓝 (2*ξ⁻¹)) := by
  intro hw decay ξ
  have early : admissible (2*ε) := by
    unfold admissible replacementThreshold
    constructor <;> linarith only [hε, hε']
  have late : admissible (2*(1-(1-ε)/64)) := by
    unfold admissible replacementThreshold
    constructor <;> linarith only [hε, hε']
  let a := nativeLowTemperatureLife F w (2*ε) .prescribed
  let b := nativeLowTemperatureLife F w (2*(1-(1-ε)/64)) .optimal
  let c := nativeSectorLabelLife F w ε k X
  let logRate (time : ℕ → ℝ≥0∞) (L : ℕ) := Real.log (γ*(time L).toReal) / (L : ℝ)
  have low : Tendsto (logRate a) atTop (𝓝 (2*ξ⁻¹)) :=
    native_paper_exact_lifetime_exponent F cold hγ hg early cap floor .prescribed
  have up : Tendsto (logRate b) atTop (𝓝 (2*ξ⁻¹)) :=
    native_paper_exact_lifetime_exponent F cold hγ hg late cap floor .optimal
  obtain ⟨_,_,_,_,lo⟩ := native_ordered_log_lifetime_linear F cold hγ hg early cap floor .prescribed
  obtain ⟨_,_,_,_,hi⟩ := native_ordered_log_lifetime_linear F cold hγ hg late cap floor .optimal
  have between : ∀ᶠ L : ℕ in atTop, logRate a L ≤ logRate c L ∧ logRate c L ≤ logRate b L := by
    filter_upwards [lo,hi] with L lower upper
    have h := native_sector_label_lifetime_sandwich F w ε k X L
    have ha : 0 < a L := lower.1
    have hb : b L < ⊤ := upper.2.1
    have hc : c L < ⊤ := h.2.trans_lt hb
    have hapos : 0 < (a L).toReal := ENNReal.toReal_pos ha.ne' lower.2.1.ne
    have hac : (a L).toReal ≤ (c L).toReal := ENNReal.toReal_mono hc.ne h.1
    have hcb : (c L).toReal ≤ (b L).toReal := ENNReal.toReal_mono hb.ne h.2
    have hcpos := hapos.trans_le hac
    have size : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
    exact ⟨div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hγ hapos)
      (mul_le_mul_of_nonneg_left hac hγ.le)) size,
      div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hγ hcpos)
        (mul_le_mul_of_nonneg_left hcb hγ.le)) size⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low up
    (between.mono fun _ h => h.1) (between.mono fun _ h => h.2)

end
end PaperA.Ising.StaticWinding

end
end NativeSectorLabelLifetime

section NativeClassicalMessageLifetime

/-! Initial-interval lifetimes for the actual 64-message experiment.
Only the selected logical membrane basis is needed to pass from the
physical measurement criterion to the sector exponent. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical ENNReal Matrix Topology
open Matrix Filter PaperA.Targets PaperA.Cubical PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.CompletePauliLift PaperA.ClassicalShiftReadout PaperA.Ising.Xi PaperA.LowTemperature
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.ThermalFrame PaperA.PauliQuotient
open PaperA.PauliDiamondNorm PaperA.EntanglementWitness PaperA.LogicalFiber
open PaperA.Relay

structure NativeMessageBasis {L : ℕ} [NeZero L] (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) where
  matrix : Matrix (Fin 64) MessageBits ℂ
  isometry : matrixᴴ * matrix = 1
  complete : matrix * matrixᴴ = 1
  logicalAction : ∀ (ℓ : logicalKernel hL) (b : MessageBits), ∃ c : ℂ, c * star c = 1 ∧
    blockEmbedding hL V ℓ.val *ᵥ matrix.col b = c • (V *ᵥ matrix.col (b + logicalMessageShift hL k ℓ))

def nativeGroundMessageBasisX {L : ℕ} [NeZero L] (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) :
    NativeMessageBasis hL .x F.basis where
  matrix := logicalGroundMessageBasis hL F.basis
  isometry := (logicalGroundMessageBasis_unitary hL F.basis F.basis_isometry F.basis_code).1
  complete := (logicalGroundMessageBasis_unitary hL F.basis F.basis_isometry F.basis_code).2
  logicalAction := nativeGroundMessage_logical_action_x hL F.basis F.basis_isometry F.basis_code

def nativeGroundMessageBasisZ {L : ℕ} [NeZero L] (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) :
    NativeMessageBasis hL .z F.basis where
  matrix := logicalGroundDualMessageBasis hL F.basis
  isometry := (logicalGroundDualMessageBasis_unitary hL F.basis F.basis_isometry F.basis_code).1
  complete := (logicalGroundDualMessageBasis_unitary hL F.basis F.basis_isometry F.basis_code).2
  logicalAction := nativeGroundMessage_logical_action_z hL F.basis F.basis_isometry F.basis_code

def nativeGroundMessageBasis {L : ℕ} [NeZero L] (hL : 5 ≤ L) (k : PauliKind)
    (F : NativeLowTemperatureData hL) : NativeMessageBasis hL k F.basis :=
  match k with
  | .x => nativeGroundMessageBasisX hL F
  | .z => nativeGroundMessageBasisZ hL F

def messageWithinTolerance {L : ℕ} [NeZero L] (hL : 5 ≤ L) (k : PauliKind)
    (F : NativeLowTemperatureData hL) (M : NativeMessageBasis hL k F.basis)
    (wX wZ : Edge (Fin L) → ℝ) (ε : ℝ) (X : Readout) (t : ℝ) : Prop :=
  let R := canonicalR1BFullData hL
  let σ (b : MessageBits) := pureState (M.matrix.col b)
  let ρ (b : MessageBits) := encodedEvolution hL wX wZ F.rates.rate F.lambShift R F.basis t (σ b)
  match X with
  | .prescribed => ∀ b, 1 - (Matrix.trace (σ b * thermalDecoderMap
      (nativeDecodingFrame hL R F.basis F.basis_isometry F.basis_code) (ρ b))).re ≤ ε
  | .optimal => ∃ D : POVM (PhysicalConfig (L := L)) MessageBits, ∀ b,
      1 - (Matrix.trace (D.effect b * ρ b)).re ≤ ε

theorem messageWithinTolerance_iff_sector {L : ℕ} [NeZero L] (hL : 5 ≤ L) (k : PauliKind)
    (F : NativeLowTemperatureData hL) (M : NativeMessageBasis hL k F.basis)
    (w w' ε : ℝ) (X : Readout) (t : ℝ) (ht : 0 ≤ t) :
    let wX : Edge (Fin L) → ℝ := fun _ => if k = .z then w else w'
    let wZ : Edge (Fin L) → ℝ := fun _ => if k = .x then w else w'
    messageWithinTolerance hL k F M wX wZ ε X t ↔ nativeSectorLabelError hL w F.rates.rate k X t ≤ ε := by
  intro wX wZ
  have out := native_message_measurement_criterion_of_block_action hL k wX wZ F.rates.rate
    F.rates.rate_nonneg F.lambShift F.lambShift_allowed F.lambShift_selfAdjoint F.basis
    F.basis_isometry F.basis_code M.matrix M.isometry M.complete t ht ε
    (native_message_block_action_of_logical_shift hL k F.basis F.basis_code M.matrix M.logicalAction)
  cases X
  · have geom := out.1
    simp_rw [geometric_messagePOVM_eq_nativeDecoder hL k F.basis F.basis_isometry
      F.basis_code M.matrix M.complete] at geom
    cases k <;> exact geom
  · cases k <;> exact out.2

def nativePhysicalMessageLife (F : NativeLowTemperatureFamily) (w w' ε : ℝ) (k : PauliKind)
    (M : ∀ L [NeZero L] (hL : 5 ≤ L), NativeMessageBasis hL k (F w L hL).basis)
    (X : Readout) (L : ℕ) : ℝ≥0∞ :=
  if hL : 5 ≤ L then
    let : NeZero L := ⟨by omega⟩
    let wX : Edge (Fin L) → ℝ := fun _ => if k = .z then w else w'
    let wZ : Edge (Fin L) → ℝ := fun _ => if k = .x then w else w'
    ⨆ (T : ℝ) (_ : 0 ≤ T) (_ : ∀ t ∈ Set.Icc 0 T,
      messageWithinTolerance hL k (F w L hL) (M L hL) wX wZ ε X t), ENNReal.ofReal T
  else 0

theorem nativePhysicalMessageLife_eq_sector (F : NativeLowTemperatureFamily) (w w' ε : ℝ) (k : PauliKind)
    (M : ∀ L [NeZero L] (hL : 5 ≤ L), NativeMessageBasis hL k (F w L hL).basis)
    (X : Readout) (L : ℕ) :
    nativePhysicalMessageLife F w w' ε k M X L = nativeSectorLabelLife F w ε k X L := by
  by_cases hL : 5 ≤ L
  · let : NeZero L := ⟨by omega⟩
    rw [nativePhysicalMessageLife, nativeSectorLabelLife, dite_eq_left hL, dite_eq_left hL]
    unfold lifetime
    apply iSup_congr
    intro T
    apply iSup_congr
    intro _
    have good : (∀ t ∈ Set.Icc (0 : ℝ) T, messageWithinTolerance hL k (F w L hL) (M L hL)
        (fun _ => if k = .z then w else w') (fun _ => if k = .x then w else w') ε X t) =
        (∀ t ∈ Set.Icc (0 : ℝ) T, nativeSectorLabelError hL w (F w L hL).rates.rate k X t ≤ ε) :=
      propext (forall_congr' fun t => forall_congr' fun ht =>
        messageWithinTolerance_iff_sector hL k (F w L hL) (M L hL) w w' ε X t ht.1)
    rw [good]
  · simp [nativePhysicalMessageLife, nativeSectorLabelLife, hL]

/-- The exact classical-message exponent for a physical message basis
that realizes the designated sector's shift. -/
theorem native_classical_message_lifetime_exponent (F : NativeLowTemperatureFamily)
    {w γ g ε : ℝ} (cold : plusCriticalPenalty < w) (hγ : 0 < γ) (hg : 0 < g)
    (hε : 0 < ε) (hε' : ε < 63/64)
    (cap : ∀ L [NeZero L] (hL : 5 ≤ L), (F w L hL).rates.gamma0 = γ)
    (floor : ∀ L [NeZero L] (hL : 5 ≤ L), NativeHomogeneousBathFloor hL (F w L hL) w g)
    (w' : ℝ) (k : PauliKind)
    (M : ∀ L [NeZero L] (hL : 5 ≤ L), NativeMessageBasis hL k (F w L hL).basis) (X : Readout) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    Tendsto (fun L : ℕ => Real.log (γ * (nativePhysicalMessageLife F w w' ε k M X L).toReal) / (L : ℝ))
      atTop (𝓝 (2*ξ⁻¹)) := by
  simpa only [nativePhysicalMessageLife_eq_sector] using
    native_cold_sector_label_lifetime_exponent F cold hγ hg hε hε' cap floor k X

def nativeMessageHeatBath (input : NativeR1BPhysicalInputFamily) (γ : ℝ) (hγ : 0 < γ) :
    NativeLowTemperatureFamily := fun _ L _ hL =>
  let D := input L hL
  { rates := referenceRelayRates γ hγ
    lambShift := 0
    lambShift_allowed := Subalgebra.zero_mem _
    lambShift_selfAdjoint := Matrix.conjTranspose_zero
    basis := D.basis
    basis_isometry := D.basis_isometry
    basis_code := D.basis_code }

/-- V.7 for the native heat bath and zero added Lamb shift, with either
sector cold and either terminal readout. -/
theorem native_paper_classical_message_lifetime_exponent (input : NativeR1BPhysicalInputFamily)
    {w γ ε : ℝ} (cold : plusCriticalPenalty < w) (hγ : 0 < γ)
    (hε : 0 < ε) (hε' : ε < 63/64) (w' : ℝ) (k : PauliKind) (X : Readout) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    let F := nativeMessageHeatBath input γ hγ
    Tendsto (fun L : ℕ => Real.log (γ * (nativePhysicalMessageLife F w w' ε k
      (fun L _ hL => nativeGroundMessageBasis hL k (F w L hL)) X L).toReal) / (L : ℝ))
      atTop (𝓝 (2*ξ⁻¹)) := by
  intro hw decay ξ F
  have hg : 0 < referenceRateFloor w γ :=
    mul_pos hγ (PaperA.PairChainSurvival.gw_bounds w).1
  have floor (L : ℕ) [NeZero L] (hL : 5 ≤ L) :
      NativeHomogeneousBathFloor hL (F w L hL) w (referenceRateFloor w γ) := by
    intro a s
    exact native_reference_rate_floor hL (correctionRepresentative hL (canonicalR1BFullData hL))
      0 hw.le hγ s a
  exact native_classical_message_lifetime_exponent F cold hγ hg hε hε'
    (fun _ _ _ => rfl) floor w' k _ X

end
end PaperA.Ising.StaticWinding

end
end NativeClassicalMessageLifetime
-/
-- P1 END PaperA.NativeClassicalMessageLifetime

-- P1 SOURCE PaperA.NativeGroundDualMessages block
/-
module

public import PaperA.NativeGroundMessageReadout

/-! The conjugate membrane message basis is the orbit of the uniform
ground vector under one sector of logical Paulis. Orthogonality follows
from the native Pauli trace identity. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.Cubical.Grid PaperA.NativePauli PaperA.NativeCheckAlgebra
open PaperA.NativeCodeSpace PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliDiamondNorm PaperA.PauliBlockChannel PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.NativePauliProducts

variable {L : ℕ} [NeZero L]

def sectorMessageKernel (hL : 5 ≤ L) : MessageBits ≃ₗ[ZMod 2] LinearMap.ker (sectorBoundary hL) :=
  ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L)).symm

def sectorMessageRepresentative (hL : 5 ≤ L) (a : MessageBits) : TwoChain L :=
  chooseSectorRepresentative (sectorMessageKernel hL a).val

private theorem sectorMessageRepresentative_class (hL : 5 ≤ L) (a : MessageBits) :
    sectorClass (sectorMessageRepresentative hL a) = (sectorMessageKernel hL a).val :=
  sectorClass_chooseSectorRepresentative _

private theorem sectorMessageRepresentative_cycle (hL : 5 ≤ L) (a : MessageBits) :
    d 4 (sectorMessageRepresentative hL a).val = 0 := by
  apply (boundaryOnTwoChains_zero_iff hL _).mp
  change sectorBoundary hL (sectorClass (sectorMessageRepresentative hL a)) = 0
  rw [sectorMessageRepresentative_class]
  exact (sectorMessageKernel hL a).property

def groundUniformVector (hL : 5 ≤ L) : PhysicalConfig (L := L) → ℂ :=
  groundMessageBasis hL *ᵥ (fun _ => 1/8)

/-- The orbit states are indexed by the actual homology of the
physical Z word used to prepare them. -/
def groundDualMessageBasis (hL : 5 ≤ L) : Matrix (PhysicalConfig (L := L)) MessageBits ℂ :=
  Matrix.of fun i a => (zWord (sectorMessageRepresentative hL a) *ᵥ groundUniformVector hL) i

private theorem wordPauli_pureZ (hL : 5 ≤ L) (z : TwoChain L) :
    wordPauli hL z 0 = zWord z := by
  have zero : xWord hL (0 : TwoChain L) = 1 := by
    have empty : binarySupport (fun _ : PhysicalFace (L := L) => (0 : ZMod 2)) = ∅ := by
      simp [binarySupport]
    change xProduct (binarySupport (fun _ => 0)) = _
    rw [empty, xProduct_empty]
  rw [wordPauli, zero, Matrix.one_mul]

theorem groundDualMessageBasis_isometry (hL : 5 ≤ L) :
    (groundDualMessageBasis hL)ᴴ * groundDualMessageBasis hL = 1 := by
  let B := groundMessageBasis hL
  let Z (a : MessageBits) := zWord (sectorMessageRepresentative hL a)
  let c : MessageBits → ℂ := fun _ => 1/8
  let u := B *ᵥ c
  have action (a i : MessageBits) : ∃ η : ℂ, η * star η = 1 ∧
      Z a *ᵥ B.col i = η • B.col i :=
    zWord_mulVec_groundMessageBasis_col hL _ (sectorMessageRepresentative_cycle hL a) i
  let phase (a i : MessageBits) := (action a i).choose
  have phaseUnit (a i : MessageBits) : phase a i * star (phase a i) = 1 :=
    (action a i).choose_spec.1
  have diagAction (a : MessageBits) : Z a * B = B * diagonal (phase a) := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact (congrFun (action a j).choose_spec.2 i).trans (mul_comm _ _)
  have applyUniform (a : MessageBits) :
      Z a *ᵥ u = B *ᵥ (fun j => phase a j * (1/8 : ℂ)) := by
    change Z a *ᵥ (B *ᵥ c) = _
    rw [Matrix.mulVec_mulVec, diagAction, ← Matrix.mulVec_mulVec]
    congr 1
    exact funext fun j => Matrix.mulVec_diagonal (phase a) c j
  have inner (f g : MessageBits → ℂ) :
      star (B *ᵥ f) ⬝ᵥ (B *ᵥ g) = star f ⬝ᵥ g := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      groundMessageBasis_isometry hL, Matrix.vecMul_one]
  have trace_eq (a b : MessageBits) :
      Matrix.trace ((Z a)ᴴ * Z b * nativeSyndromeProjector hL zeroSyndrome) =
        ∑ i, star (phase a i) * phase b i := by
    rw [← groundMessageBasis_complete hL]
    calc
      _ = Matrix.trace (Bᴴ * (((Z a)ᴴ * Z b) * B)) := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = Matrix.trace ((Z a * B)ᴴ * (Z b * B)) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [diagAction a, diagAction b, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Bᴴ, groundMessageBasis_isometry hL, Matrix.one_mul]
        simp [Matrix.trace]
  ext a b
  change star (Z a *ᵥ u) ⬝ᵥ (Z b *ᵥ u) =
    (1 : Matrix MessageBits MessageBits ℂ) a b
  rw [applyUniform, applyUniform, inner, dotProduct, Matrix.one_apply]
  have times : (∑ i, star (phase a i * (1/8 : ℂ)) * (phase b i * (1/8 : ℂ))) =
      (1/64 : ℂ) * ∑ i, star (phase a i) * phase b i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_mul, show star (1/8 : ℂ) = 1/8 by simp]
    ring
  change (∑ i, star (phase a i * (1/8 : ℂ)) * (phase b i * (1/8 : ℂ))) = _
  rw [times]
  by_cases hab : a = b
  · subst b
    have one (i : MessageBits) : star (phase a i) * phase a i = 1 :=
      (mul_comm _ _).trans (phaseUnit a i)
    simp only [one, Finset.sum_const, Finset.card_univ, messageBits_card, nsmul_eq_mul]
    norm_num
  · rw [ite_eq_right hab, ← trace_eq]
    have different :
        (sectorClass (sectorMessageRepresentative hL a), sectorClass (0 : TwoChain L)) ≠
        (sectorClass (sectorMessageRepresentative hL b), sectorClass 0) := by
      intro eq
      have h := (Prod.mk.inj eq).1
      rw [sectorMessageRepresentative_class, sectorMessageRepresentative_class] at h
      exact hab ((sectorMessageKernel hL).injective (Subtype.ext h))
    have h := trace_wordPauli_adjoint_mul_syndromeProjector hL zeroSyndrome _ _ _ _ different
    rw [wordPauli_pureZ, wordPauli_pureZ] at h
    change Matrix.trace ((Z a)ᴴ * Z b * nativeSyndromeProjector hL zeroSyndrome) = 0 at h
    rw [h, mul_zero]

theorem groundDualMessageBasis_supported (hL : 5 ≤ L) :
    nativeSyndromeProjector hL zeroSyndrome * groundDualMessageBasis hL = groundDualMessageBasis hL := by
  let P := nativeSyndromeProjector hL zeroSyndrome
  have base : P *ᵥ groundUniformVector hL = groundUniformVector hL := by
    unfold groundUniformVector
    rw [Matrix.mulVec_mulVec, groundMessageBasis_supported]
  have ground : groundUniformVector hL ∈ nativeGroundSpace hL := by
    rw [← range_nativeZeroProjector]
    exact ⟨_,base⟩
  ext i a
  let v := zWord (sectorMessageRepresentative hL a) *ᵥ groundUniformVector hL
  have inGround : v ∈ nativeGroundSpace hL :=
    zWord_preserves_nativeGroundSpace hL _ (sectorMessageRepresentative_cycle hL a) ⟨_,ground⟩
  have image : v ∈ LinearMap.range P.mulVecLin := (range_nativeZeroProjector hL).symm ▸ inGround
  obtain ⟨v',h⟩ := image
  change P *ᵥ v' = v at h
  change (P *ᵥ v) i = v i
  rw [← h, Matrix.mulVec_mulVec, nativeSyndromeProjector_mul_self]

private theorem xWord_groundUniformVector (hL : 5 ≤ L) (x : TwoChain L) (hx : d 4 x.val = 0) :
    xWord hL x *ᵥ groundUniformVector hL = groundUniformVector hL := by
  let B := groundMessageBasis hL
  let s := membraneCoordinates L (⟨x.val,x.property,hx⟩ : torusTwoCycles L)
  let e := Equiv.addRight s
  have columns (i : PhysicalConfig (L := L)) (a : MessageBits) :
      (xWord hL x * B) i a = B i (e a) :=
    congrFun (xWord_mulVec_groundMessageBasis_col hL x hx a) i
  unfold groundUniformVector
  rw [Matrix.mulVec_mulVec]
  funext i
  change (∑ a, (xWord hL x * B) i a * (1/8 : ℂ)) = ∑ a, B i a * (1/8 : ℂ)
  simp only [columns]
  exact Equiv.sum_comp e (fun a => B i a * (1/8 : ℂ))

private theorem zWord_groundDualMessageBasis_shift (hL : 5 ≤ L) (z : TwoChain L)
    (s a : MessageBits) (label : sectorClass z = (sectorMessageKernel hL s).val) :
    ∃ c : ℂ, c * star c = 1 ∧ zWord z *ᵥ (groundDualMessageBasis hL).col a =
      c • (groundDualMessageBasis hL).col (a+s) := by
  let p := sectorMessageRepresentative hL a
  let q := sectorMessageRepresentative hL (a+s)
  have same : sectorClass (z+p) = sectorClass q := by
    change (cubeBoundaries L).mkQ (z+p) = sectorClass q
    rw [map_add]
    change sectorClass z + sectorClass p = sectorClass q
    rw [label, sectorMessageRepresentative_class, sectorMessageRepresentative_class, map_add]
    change (sectorMessageKernel hL s).val + (sectorMessageKernel hL a).val =
      (sectorMessageKernel hL a).val + (sectorMessageKernel hL s).val
    exact add_comm _ _
  obtain ⟨e,he,prod⟩ := PaperA.RegionUpdate.wordPauli_comp hL z 0 p 0
  simp only [add_zero, wordPauli_pureZ] at prod
  obtain ⟨f,hf,eq⟩ := wordPauli_mul_eq_phase hL (groundMessageBasis hL)
    (groundMessageBasis_supported hL) same (rfl : sectorClass (0 : TwoChain L) = sectorClass 0)
  simp only [wordPauli_pureZ] at eq
  have action : zWord (z+p) *ᵥ groundUniformVector hL =
      f • (zWord q *ᵥ groundUniformVector hL) := by
    have v := congrArg (fun M : Matrix (PhysicalConfig (L := L)) MessageBits ℂ =>
      M *ᵥ (fun _ => 1/8)) eq
    simpa only [groundUniformVector, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec] using v
  refine ⟨e*f, ?_, ?_⟩
  · rw [star_mul]
    calc
      _ = (e * star e) * (f * star f) := by ring
      _ = _ := by rw [he,hf,mul_one]
  · change zWord z *ᵥ (zWord p *ᵥ groundUniformVector hL) =
      (e*f) • (zWord q *ᵥ groundUniformVector hL)
    rw [Matrix.mulVec_mulVec, prod, Matrix.smul_mulVec, action, smul_smul]

private theorem xWord_groundDualMessageBasis_phase (hL : 5 ≤ L) (x : TwoChain L)
    (hx : d 4 x.val = 0) (a : MessageBits) :
    ∃ f : ℂ, f * star f = 1 ∧ xWord hL x *ᵥ (groundDualMessageBasis hL).col a =
      f • (groundDualMessageBasis hL).col a := by
  let z := sectorMessageRepresentative hL a
  let A := binarySupport (fun p => x.val (PaperA.NativeCSSChains.dualFaceWord hL p))
  let B := binarySupport (fun p => z.val (faceKey p.val))
  let f := pauliCommutationSign A B
  refine ⟨f, ?_, ?_⟩
  · simp only [f, pauliCommutationSign, star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, mul_one, one_pow]
  · change xWord hL x *ᵥ (zWord z *ᵥ groundUniformVector hL) =
      f • (zWord z *ᵥ groundUniformVector hL)
    have comm : xWord hL x * zWord z = f • (zWord z * xWord hL x) := xProduct_mul_zProduct A B
    rw [Matrix.mulVec_mulVec, comm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      xWord_groundUniformVector hL x hx]

def logicalGroundDualMessageBasis (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) : Matrix (Fin 64) MessageBits ℂ :=
  Vᴴ * groundDualMessageBasis hL

theorem logicalGroundDualMessageBasis_image (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    V * logicalGroundDualMessageBasis hL V = groundDualMessageBasis hL := by
  rw [logicalGroundDualMessageBasis, ← Matrix.mul_assoc,
    code_isometry_mul_adjoint hL V hV hCode, groundDualMessageBasis_supported]

theorem logicalGroundDualMessageBasis_unitary (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    let M := logicalGroundDualMessageBasis hL V
    Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
  intro M
  constructor
  · have eq := congrArg (fun U : Matrix (PhysicalConfig (L := L)) MessageBits ℂ => Uᴴ * U)
      (logicalGroundDualMessageBasis_image hL V hV hCode)
    change (V * M)ᴴ * (V * M) = (groundDualMessageBasis hL)ᴴ * groundDualMessageBasis hL at eq
    rwa [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
      hV, Matrix.one_mul, groundDualMessageBasis_isometry] at eq
  · change (Vᴴ * groundDualMessageBasis hL) * (Vᴴ * groundDualMessageBasis hL)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (groundDualMessageBasis hL), messageCodeBasis_complete hL _
        (groundDualMessageBasis_isometry hL) (groundDualMessageBasis_supported hL), hCode, hV]

/-- In the conjugate membrane basis the roles of the physical X and Z
words are interchanged, with the original primal shift coordinates. -/
theorem nativeGroundMessage_logical_action_z (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (ℓ : logicalKernel hL) (a : MessageBits) :
    let M := logicalGroundDualMessageBasis hL V
    ∃ c : ℂ, c * star c = 1 ∧ blockEmbedding hL V ℓ.val *ᵥ M.col a =
      c • (V *ᵥ M.col (a + logicalMessageShift hL .z ℓ)) := by
  intro M
  let z := chooseSectorRepresentative ℓ.val.1
  let x := chooseSectorRepresentative ℓ.val.2
  let s := logicalMessageShift hL .z ℓ
  have hx : d 4 x.val = 0 := by
    apply (boundaryOnTwoChains_zero_iff hL _).mp
    change sectorBoundary hL (sectorClass x) = 0
    rw [sectorClass_chooseSectorRepresentative]
    exact ℓ.property.2
  have hs : sectorClass z = (sectorMessageKernel hL s).val := by
    rw [sectorClass_chooseSectorRepresentative]
    exact (congrArg Subtype.val ((sectorMessageKernel hL).apply_symm_apply
      ⟨ℓ.val.1, ℓ.property.1⟩)).symm
  obtain ⟨c,hc,move⟩ := zWord_groundDualMessageBasis_shift hL z s a hs
  obtain ⟨f,hf,phase⟩ := xWord_groundDualMessageBasis_phase hL x hx (a+s)
  refine ⟨c*f, ?_, ?_⟩
  · rw [star_mul]
    calc
      _ = (c * star c) * (f * star f) := by ring
      _ = _ := by rw [hc,hf,mul_one]
  have image (b : MessageBits) : V *ᵥ M.col b = (groundDualMessageBasis hL).col b := by
    rw [← Matrix.col_mul_eq_mulVec_col, logicalGroundDualMessageBasis_image hL V hV hCode]
  change ((xWord hL x * zWord z) * V) *ᵥ M.col a = (c*f) • (V *ᵥ M.col (a+s))
  simp only [← Matrix.mulVec_mulVec]
  rw [image, image, move, Matrix.mulVec_smul, phase, smul_smul]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeGroundDualMessages

-- P1 SOURCE PaperA.NativeGroundMessageReadout block
/-
module

public import PaperA.NativeGroundMessageShift
public import PaperA.NativeClassicalMessageBridge

/-! Install the native ground membrane basis inside the arbitrary
64-dimensional isometry used by the thermal encoder. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.Cubical.Grid PaperA.NativePauli PaperA.NativeCheckAlgebra
open PaperA.NativeCodeSpace PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliDiamondNorm PaperA.PauliBlockChannel PaperA.PauliQuotient PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

theorem messageCodeBasis_complete (hL : 5 ≤ L)
    (B : Matrix (PhysicalConfig (L := L)) MessageBits ℂ) (hIso : Bᴴ * B = 1)
    (hSupport : nativeSyndromeProjector hL zeroSyndrome * B = B) :
    B * Bᴴ = nativeSyndromeProjector hL zeroSyndrome := by
  let e := (Fintype.equivFinOfCardEq messageBits_card).symm
  let W : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ := B.submatrix id e
  have iso : Wᴴ * W = 1 := by
    ext i j
    change (Bᴴ * B) (e i) (e j) = _
    rw [hIso]
    simp [Matrix.one_apply, e.injective.eq_iff]
  have support : nativeSyndromeProjector hL zeroSyndrome * W = W := by
    ext i j
    exact congrFun (congrFun hSupport i) (e j)
  have image : B * Bᴴ = W * Wᴴ := by
    ext i j
    change (∑ a : MessageBits, B i a * star (B j a)) =
      ∑ a : Fin 64, B i (e a) * star (B j (e a))
    exact (Equiv.sum_comp e (fun a => B i a * star (B j a))).symm
  exact image.trans (code_isometry_mul_adjoint hL W iso support)

theorem groundMessageBasis_complete (hL : 5 ≤ L) :
    groundMessageBasis hL * (groundMessageBasis hL)ᴴ = nativeSyndromeProjector hL zeroSyndrome :=
  messageCodeBasis_complete hL _ (groundMessageBasis_isometry hL) (groundMessageBasis_supported hL)

def logicalGroundMessageBasis (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) : Matrix (Fin 64) MessageBits ℂ :=
  Vᴴ * groundMessageBasis hL

theorem logicalGroundMessageBasis_image (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    V * logicalGroundMessageBasis hL V = groundMessageBasis hL := by
  rw [logicalGroundMessageBasis, ← Matrix.mul_assoc,
    code_isometry_mul_adjoint hL V hV hCode, groundMessageBasis_supported]

theorem logicalGroundMessageBasis_unitary (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    let M := logicalGroundMessageBasis hL V
    Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
  intro M
  constructor
  · have eq := congrArg (fun U : Matrix (PhysicalConfig (L := L)) MessageBits ℂ => Uᴴ * U)
      (logicalGroundMessageBasis_image hL V hV hCode)
    change (V * M)ᴴ * (V * M) = (groundMessageBasis hL)ᴴ * groundMessageBasis hL at eq
    rwa [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
      hV, Matrix.one_mul, groundMessageBasis_isometry] at eq
  · change (Vᴴ * groundMessageBasis hL) * (Vᴴ * groundMessageBasis hL)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (groundMessageBasis hL), groundMessageBasis_complete, hCode, hV]

private theorem quotKer_apply_class {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod 2) A] [Module (ZMod 2) B] (f : A →ₗ[ZMod 2] B)
    (onto : Function.Surjective f) {S : Submodule (ZMod 2) A} (eq : S = f.ker) (x : A) :
    (Eq.mpr (congrArg (fun T : Submodule (ZMod 2) A => (A ⧸ T) ≃ₗ[ZMod 2] B) eq)
      (f.quotKerEquivOfSurjective onto)) (S.mkQ x) = f x := by
  subst S
  exact f.quotKerEquivOfSurjective_apply_mk onto x

private theorem messageCoordinates_of_cycle (hL : 5 ≤ L) (c : torusTwoCycles L) :
    ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L))
      (cycleToSectorKernel hL c) = membraneCoordinates L c := by
  let q := (torusTwoBoundaries L).mkQ c
  have eq : sectorKernelHomology hL q = cycleToSectorKernel hL c :=
    quotKer_apply_class _ _ (cycleToSectorKernel_ker hL).symm c
  rw [← eq, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact quotKer_apply_class _ _ (membraneCoordinates_ker L).symm c

theorem groundMessageBasis_col_apply (hL : 5 ≤ L) (a : MessageBits) :
    (groundMessageBasis hL).col a =
      ((Real.sqrt (groundMessageSize hL a))⁻¹ : ℝ) • (groundMessageVector hL a).val := rfl

/-- In the actual ground message basis the closed X history shifts the
message by its shifted-dual homology, while the closed Z history
contributes only a phase. -/
theorem nativeGroundMessage_logical_action_x (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (ℓ : logicalKernel hL) (a : MessageBits) :
    let M := logicalGroundMessageBasis hL V
    ∃ c : ℂ, c * star c = 1 ∧ blockEmbedding hL V ℓ.val *ᵥ M.col a =
      c • (V *ᵥ M.col (a + logicalMessageShift hL .x ℓ)) := by
  intro M
  let z := chooseSectorRepresentative ℓ.val.1
  let x := chooseSectorRepresentative ℓ.val.2
  have boundary (v : SectorClass L) (hv : sectorBoundary hL v = 0) :
      d 4 (chooseSectorRepresentative v).val = 0 := by
    apply (boundaryOnTwoChains_zero_iff hL _).mp
    change sectorBoundary hL (sectorClass (chooseSectorRepresentative v)) = 0
    rwa [sectorClass_chooseSectorRepresentative]
  have hz : d 4 z.val = 0 := boundary ℓ.val.1 ℓ.property.1
  have hx : d 4 x.val = 0 := boundary ℓ.val.2 ℓ.property.2
  let cycle : torusTwoCycles L := ⟨x.val,x.property,hx⟩
  have coord : (cycleToSectorKernel hL cycle : SectorClass L) = ℓ.val.2 :=
    sectorClass_chooseSectorRepresentative _
  have eq : membraneCoordinates L cycle = logicalMessageShift hL .x ℓ := by
    rw [← messageCoordinates_of_cycle hL cycle]
    change ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L))
      (cycleToSectorKernel hL cycle) =
        ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L))
          ⟨ℓ.val.2, ℓ.property.2⟩
    exact congrArg _ (Subtype.ext coord)
  obtain ⟨c,hc,phase⟩ := zWord_mulVec_groundMessageVector hL z hz a
  refine ⟨c,hc,?_⟩
  let B := groundMessageBasis hL
  have image (b : MessageBits) : V *ᵥ M.col b = B.col b := by
    rw [← Matrix.col_mul_eq_mulVec_col, logicalGroundMessageBasis_image hL V hV hCode]
  change ((xWord hL x * zWord z) * V) *ᵥ M.col a =
    c • (V *ᵥ M.col (a + logicalMessageShift hL .x ℓ))
  simp only [← Matrix.mulVec_mulVec]
  rw [image, image, groundMessageBasis_col_apply hL a, Matrix.mulVec_smul, phase,
    smul_comm, Matrix.mulVec_smul, Matrix.mulVec_smul, xWord_mulVec_groundMessageVector hL x hx a]
  change c • (((Real.sqrt (groundMessageSize hL a))⁻¹ : ℝ) •
      (groundMessageVector hL (a + membraneCoordinates L cycle)).val) = _
  rw [groundMessageBasis_col_apply, ← eq, groundMessageSize_add_cycle hL x hx]

theorem xWord_mulVec_groundMessageBasis_col (hL : 5 ≤ L) (c : TwoChain L)
    (hc : d 4 c.val = 0) (a : MessageBits) :
    xWord hL c *ᵥ (groundMessageBasis hL).col a =
      (groundMessageBasis hL).col (a + membraneCoordinates L ⟨c.val, c.property, hc⟩) := by
  rw [groundMessageBasis_col_apply, groundMessageBasis_col_apply, Matrix.mulVec_smul,
    xWord_mulVec_groundMessageVector hL c hc a, groundMessageSize_add_cycle hL c hc a]

theorem zWord_mulVec_groundMessageBasis_col (hL : 5 ≤ L) (c : TwoChain L)
    (hc : d 4 c.val = 0) (a : MessageBits) :
    ∃ e : ℂ, e * star e = 1 ∧ zWord c *ᵥ (groundMessageBasis hL).col a =
      e • (groundMessageBasis hL).col a := by
  obtain ⟨e,he,action⟩ := zWord_mulVec_groundMessageVector hL c hc a
  refine ⟨e,he,?_⟩
  rw [groundMessageBasis_col_apply, Matrix.mulVec_smul, action, smul_comm]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeGroundMessageReadout

-- P1 SOURCE PaperA.NativeGroundMessageShift block
/-
module

public import PaperA.NativeSectorLogicalReadout
public import PaperA.NativeCodeSpace
public import PaperA.NativeCodeIsometry

/-! The bit-flip sector translates the physical code's membrane-label
amplitudes by the actual homology class of its word. -/

@[expose] public section
namespace PaperA.NativeCodeSpace
noncomputable section
open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.Cubical.Grid PaperA.NativePauli PaperA.NativeCSSChains
open PaperA.NativeCheckActions PaperA.PauliBlockChannel PaperA.PauliQuotient
open PaperA.CompletePauliLift PaperA.LogicalFiber
open PaperA.NativeChecks PaperA.NativePauliProducts
open PaperA.NativeCheckAlgebra PaperA.ThermalFrame PaperA.PauliDiamondNorm PaperA.DiagonalPauliComparison

variable {L : ℕ} [NeZero L]

private theorem dualConfigChain_toggle_word (hL : 5 ≤ L) (c : TwoChain L)
    (b : PhysicalConfig (L := L)) :
    dualConfigChain hL (toggleFaces (binarySupport (fun p => c.val (dualFaceWord hL p))) b) =
      dualConfigChain hL b + c.val := by
  let S := binarySupport (fun p => c.val (dualFaceWord hL p))
  obtain ⟨a, ha⟩ := dualConfigChain_surjective_on_grade hL
    (Submodule.add_mem _ (dualConfigChain_grade hL b) c.property)
  have config : a = toggleFaces S b := by
    funext p
    have coefficient := congrArg (fun f : Chain (Word L 4) => f (dualFaceWord hL p)) ha
    rw [dualConfigChain_coeff, Finsupp.add_apply, dualConfigChain_coeff] at coefficient
    have toggle : bitCoefficient (toggleFaces S b p) =
        bitCoefficient (b p) + c.val (dualFaceWord hL p) := by
      rw [show toggleFaces S b p = Bool.xor (b p) (decide (p ∈ S)) by rfl, bitCoefficient_xor]
      by_cases h : c.val (dualFaceWord hL p) = 0
      · simp [S, binarySupport, h, bitCoefficient]
      · simp [S, binarySupport, bitCoefficient, zmod_two_eq_one_of_ne_zero _ h]
    have bits := coefficient.trans toggle.symm
    cases hp : a p <;> cases hq : toggleFaces S b p <;> simp [hp, hq, bitCoefficient] at bits ⊢
  exact config ▸ ha

/-- The ground vector with amplitude one on a specified membrane class
and zero on the other classes. -/
def groundMessageVector (hL : 5 ≤ L) (a : MessageBits) : nativeGroundSpace hL :=
  (nativeGroundMembraneEquiv hL).symm (Pi.single a 1)

theorem groundMessageVector_apply (hL : 5 ≤ L) (a : MessageBits) (b : PhysicalConfig (L := L)) :
    (groundMessageVector hL a).val b =
      if d 4 (dualConfigChain hL b) = 0 then
        (Pi.single a 1 : MessageBits → ℂ) (configMembraneLabel hL b) else 0 := by
  let u := groundMessageVector hL a
  by_cases hb : d 4 (dualConfigChain hL b) = 0
  · rw [ite_eq_left hb]
    let m := configMembraneLabel hL b
    let r := membraneLabelConfig hL m
    have hr := membraneLabelConfig_spec hL m
    have equal : u.val b = u.val r :=
      groundAmplitude_eq_of_membraneLabel hL _ u.property b r hb hr.1 hr.2.symm
    have eval := congrFun ((nativeGroundMembraneEquiv hL).apply_symm_apply (Pi.single a 1)) m
    exact equal.trans eval
  · rw [ite_eq_right hb]
    exact ((nativeGroundSpace_amplitudes hL u.val).mp u.property).1 b hb

theorem xWord_mulVec_groundMessageVector (hL : 5 ≤ L) (c : TwoChain L)
    (hc : d 4 c.val = 0) (a : MessageBits) :
    xWord hL c *ᵥ (groundMessageVector hL a).val =
      (groundMessageVector hL (a + membraneCoordinates L ⟨c.val, c.property, hc⟩)).val := by
  let v : MessageBits := membraneCoordinates L ⟨c.val, c.property, hc⟩
  let S := binarySupport (fun p => c.val (dualFaceWord hL p))
  funext b
  have toggle := dualConfigChain_toggle_word hL c b
  change dualConfigChain hL (toggleFaces S b) = _ at toggle
  have cycle := congrArg (d 4) toggle
  rw [map_add, hc, add_zero] at cycle
  have label : configMembraneLabel hL (toggleFaces S b) = configMembraneLabel hL b + v := by
    funext I
    change (torusP 4 (dualConfigChain hL (toggleFaces S b))) (membraneRepresentative I.val) =
      (torusP 4 (dualConfigChain hL b)) (membraneRepresentative I.val) +
        (torusP 4 c.val) (membraneRepresentative I.val)
    rw [toggle, map_add, Finsupp.add_apply]
  change (xProduct S *ᵥ (groundMessageVector hL a).val) b = _
  rw [xProduct_mulVec_apply, groundMessageVector_apply, groundMessageVector_apply, cycle, label]
  congr 1
  have cancel : configMembraneLabel hL b + v = a ↔ configMembraneLabel hL b = a + v := by
    constructor
    · intro h
      rw [← h, add_assoc, ZModModule.add_self, add_zero]
    · intro h
      rw [h, add_assoc, ZModModule.add_self, add_zero]
  simp only [Pi.single_apply, cancel]
  rfl

theorem zWord_preserves_nativeGroundSpace (hL : 5 ≤ L) (c : TwoChain L)
    (hc : d 4 c.val = 0) (v : nativeGroundSpace hL) :
    zWord c *ᵥ v.val ∈ nativeGroundSpace hL := by
  obtain ⟨V, hV, hCode⟩ := exists_nativeCodeIsometry hL
  let P := nativeSyndromeProjector hL zeroSyndrome
  let q : PauliClass L := (sectorClass c, sectorClass 0)
  have zero : sectorClass (0 : TwoChain L) = 0 := (cubeBoundaries L).mkQ.map_zero
  have bnd : sectorBoundary hL (sectorClass c) = 0 :=
    (boundaryOnTwoChains_zero_iff hL c).mpr hc
  have sy : syndrome hL q = zeroSyndrome := by
    apply Subtype.ext
    change (sectorBoundary hL (sectorClass c),sectorBoundary hL (sectorClass 0)) = (0,0)
    rw [bnd, zero, map_zero]
  have zWord_eq : wordPauli hL c 0 = zWord c := by
    have x0 : xWord hL (0 : TwoChain L) = 1 := by
      have empty : binarySupport (fun _ : PhysicalFace (L := L) => (0 : ZMod 2)) = ∅ := by
        simp [binarySupport]
      change xProduct (binarySupport (fun _ => 0)) = _
      rw [empty, xProduct_empty]
    rw [wordPauli, x0, Matrix.one_mul]
  have prod : zWord c * P * (zWord c)ᴴ = P := by
    have full := blockEmbedding_mul_adjoint hL V hV hCode q
    rw [sy] at full
    have he : blockChannel hL V q (1 : Matrix (Fin 64) (Fin 64) ℂ) = P := by
      change (blockEmbedding hL V q * (1 : Matrix (Fin 64) (Fin 64) ℂ)) *
        (blockEmbedding hL V q)ᴴ = P
      rw [Matrix.mul_one]
      exact full
    change blockChannel hL V (sectorClass c, sectorClass 0)
      (1 : Matrix (Fin 64) (Fin 64) ℂ) = P at he
    rw [blockChannel_of_representatives hL V hCode, zWord_eq] at he
    change ((zWord c * V) * (1 : Matrix (Fin 64) (Fin 64) ℂ)) * (zWord c * V)ᴴ = P at he
    rw [Matrix.mul_one, Matrix.conjTranspose_mul, ← Matrix.mul_assoc (zWord c * V),
      Matrix.mul_assoc (zWord c), code_isometry_mul_adjoint hL V hV hCode] at he
    exact he
  have unitary : (zWord c)ᴴ * zWord c = 1 := by
    rw [← zWord_eq]
    exact wordPauli_adjoint_mul hL c 0
  have comm : P * zWord c = zWord c * P := by
    calc
      _ = (zWord c * P * (zWord c)ᴴ) * zWord c := by rw [prod]
      _ = _ := by rw [Matrix.mul_assoc, unitary, Matrix.mul_one]
  have preserved : zWord c *ᵥ v.val ∈ LinearMap.range P.mulVecLin := by
    have hv : v.val ∈ LinearMap.range P.mulVecLin := (range_nativeZeroProjector hL).symm ▸ v.property
    obtain ⟨u, hu⟩ := hv
    change P *ᵥ u = v.val at hu
    refine ⟨zWord c *ᵥ u, ?_⟩
    change P *ᵥ (zWord c *ᵥ u) = _
    rw [Matrix.mulVec_mulVec, comm, ← Matrix.mulVec_mulVec, hu]
  exact Eq.mp (congrArg (fun S : Submodule ℂ (PhysicalConfig (L := L) → ℂ) =>
    zWord c *ᵥ v.val ∈ S) (range_nativeZeroProjector hL)) preserved

/-- In the same ground message coordinates, any closed word of pure
physical Z acts on each line by a scalar of modulus one. -/
theorem zWord_mulVec_groundMessageVector (hL : 5 ≤ L) (c : TwoChain L)
    (hc : d 4 c.val = 0) (a : MessageBits) :
    ∃ e : ℂ, e * star e = 1 ∧
      zWord c *ᵥ (groundMessageVector hL a).val = e • (groundMessageVector hL a).val := by
  let S := binarySupport (fun p => c.val (faceKey p.val))
  let u := groundMessageVector hL a
  let b₀ := membraneLabelConfig hL a
  let e (b : PhysicalConfig (L := L)) := coefficientSign (∑ p ∈ S, bitCoefficient (b p))
  have base := membraneLabelConfig_spec hL a
  have baseAmplitude : u.val b₀ = 1 := by
    rw [groundMessageVector_apply, ite_eq_left base.1, base.2, Pi.single_eq_same]
  have sign (b : PhysicalConfig (L := L)) : (zWord c *ᵥ u.val) b = e b * u.val b :=
    zProduct_mulVec_apply S u.val b
  refine ⟨e b₀, ?_, ?_⟩
  · let bit := ∑ p ∈ S, bitCoefficient (b₀ p)
    change coefficientSign bit * star (coefficientSign bit) = 1
    by_cases h : bit = 0
    · simp [h]
    · simp [zmod_two_eq_one_of_ne_zero _ h]
  · let out := zWord c *ᵥ u.val
    have outGround : out ∈ nativeGroundSpace hL := zWord_preserves_nativeGroundSpace hL c hc u
    funext b
    change out b = e b₀ * u.val b
    by_cases h : d 4 (dualConfigChain hL b) = 0 ∧ configMembraneLabel hL b = a
    · have eq := groundAmplitude_eq_of_membraneLabel hL out outGround b b₀ h.1 base.1 (h.2.trans base.2.symm)
      change out b = out b₀ at eq
      rw [eq, show out b₀ = e b₀ * u.val b₀ from sign b₀, baseAmplitude]
      have hu : u.val b = 1 := by
        rw [groundMessageVector_apply, ite_eq_left h.1, h.2, Pi.single_eq_same]
      rw [hu]
    · have hu : u.val b = 0 := by
        rw [groundMessageVector_apply]
        by_cases cyc : d 4 (dualConfigChain hL b) = 0
        · rw [ite_eq_left cyc]
          simp only [Pi.single_apply, ite_eq_right (fun he => h ⟨cyc, he⟩)]
        · exact ite_eq_right cyc
      rw [show out b = e b * u.val b from sign b, hu, mul_zero, mul_zero]

def groundMessageSize (hL : 5 ≤ L) (a : MessageBits) : ℝ :=
  ∑ b : PhysicalConfig (L := L),
    if d 4 (dualConfigChain hL b) = 0 ∧ configMembraneLabel hL b = a then 1 else 0

theorem groundMessageSize_pos (hL : 5 ≤ L) (a : MessageBits) : 0 < groundMessageSize hL a := by
  unfold groundMessageSize
  exact Finset.sum_pos' (fun b _ => by split <;> norm_num)
    ⟨membraneLabelConfig hL a, Finset.mem_univ _,
      by rw [ite_eq_left (membraneLabelConfig_spec hL a)]; norm_num⟩

private theorem groundMessageVector_eq_indicator (hL : 5 ≤ L) (a : MessageBits)
    (b : PhysicalConfig (L := L)) :
    (groundMessageVector hL a).val b =
      ((if d 4 (dualConfigChain hL b) = 0 ∧ configMembraneLabel hL b = a then 1 else 0 : ℝ) : ℂ) := by
  rw [groundMessageVector_apply]
  by_cases cyc : d 4 (dualConfigChain hL b) = 0
  · by_cases eq : configMembraneLabel hL b = a <;> simp [cyc, eq]
  · simp [cyc]

theorem groundMessageSize_add_cycle (hL : 5 ≤ L) (c : TwoChain L)
    (hc : d 4 c.val = 0) (a : MessageBits) :
    groundMessageSize hL (a + membraneCoordinates L ⟨c.val, c.property, hc⟩) =
      groundMessageSize hL a := by
  let S := binarySupport (fun p => c.val (dualFaceWord hL p))
  let E : Equiv.Perm (PhysicalConfig (L := L)) := Function.Involutive.toPerm (toggleFaces S) (by
    intro b
    funext p
    change Bool.xor (Bool.xor (b p) (decide (p ∈ S))) (decide (p ∈ S)) = b p
    cases b p <;> by_cases hp : p ∈ S <;> simp [hp])
  have count (z : MessageBits) : (groundMessageSize hL z : ℂ) =
      ∑ b : PhysicalConfig (L := L), (groundMessageVector hL z).val b := by
    simp only [groundMessageSize, Complex.ofReal_sum, groundMessageVector_eq_indicator]
  apply Complex.ofReal_injective
  rw [count, count, ← xWord_mulVec_groundMessageVector hL c hc a]
  have applyWord (b : PhysicalConfig (L := L)) :
      (xWord hL c *ᵥ (groundMessageVector hL a).val) b = (groundMessageVector hL a).val (E b) :=
    xProduct_mulVec_apply S (groundMessageVector hL a).val b
  simp only [applyWord, Equiv.sum_comp]

private theorem groundMessageInner (hL : 5 ≤ L) (a b : MessageBits) :
    (∑ i : PhysicalConfig (L := L), star ((groundMessageVector hL a).val i) *
      (groundMessageVector hL b).val i) =
        if a = b then (groundMessageSize hL a : ℂ) else 0 := by
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, groundMessageSize, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [groundMessageVector_eq_indicator]
    by_cases h : d 4 (dualConfigChain hL i) = 0 ∧ configMembraneLabel hL i = a <;> simp [h]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    rw [groundMessageVector_eq_indicator, groundMessageVector_eq_indicator]
    by_cases ha : d 4 (dualConfigChain hL i) = 0 ∧ configMembraneLabel hL i = a
    · have hb : ¬ (d 4 (dualConfigChain hL i) = 0 ∧ configMembraneLabel hL i = b) :=
        fun hb => h (ha.2.symm.trans hb.2)
      simp [hb]
    · simp [ha]

/-- An orthonormal physical code matrix indexed by the 64 ground
message labels. -/
def groundMessageBasis (hL : 5 ≤ L) : Matrix (PhysicalConfig (L := L)) MessageBits ℂ :=
  Matrix.of fun i a => ((Real.sqrt (groundMessageSize hL a))⁻¹ : ℝ) • (groundMessageVector hL a).val i

theorem groundMessageBasis_isometry (hL : 5 ≤ L) :
    (groundMessageBasis hL)ᴴ * groundMessageBasis hL = 1 := by
  ext a b
  let t (j : MessageBits) := ((Real.sqrt (groundMessageSize hL j))⁻¹ : ℝ)
  let u (j : MessageBits) := (groundMessageVector hL j).val
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ i, star (t a • u a i) * (t b • u b i)) = _
  have scalar (i : PhysicalConfig (L := L)) :
      star (t a • u a i) * (t b • u b i) =
        ((t a * t b : ℝ) : ℂ) * (star (u a i) * u b i) := by
    simp only [Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  simp only [scalar, ← Finset.mul_sum, u, groundMessageInner]
  by_cases he : a = b
  · subst b
    simp only [ite_true, ← Complex.ofReal_mul, ← pow_two]
    have calcNorm : (t a)^2 * groundMessageSize hL a = 1 := by
      dsimp [t]
      rw [inv_pow, Real.sq_sqrt (groundMessageSize_pos hL a).le,
        inv_mul_cancel₀ (groundMessageSize_pos hL a).ne']
    rw [calcNorm, Complex.ofReal_one]
  · simp [he]

theorem groundMessageBasis_supported (hL : 5 ≤ L) :
    nativeSyndromeProjector hL zeroSyndrome * groundMessageBasis hL = groundMessageBasis hL := by
  ext i a
  let u := groundMessageVector hL a
  let c : ℝ := (Real.sqrt (groundMessageSize hL a))⁻¹
  let P := nativeSyndromeProjector hL zeroSyndrome
  have ground : (c • u.val) ∈ nativeGroundSpace hL := by
    exact Submodule.smul_mem _ (c : ℂ) u.property
  have supported : (c • u.val) ∈ LinearMap.range P.mulVecLin :=
    (range_nativeZeroProjector hL).symm ▸ ground
  obtain ⟨v,hv⟩ := supported
  change P *ᵥ v = c • u.val at hv
  change (P *ᵥ (c • u.val)) i = (c • u.val) i
  rw [← hv, Matrix.mulVec_mulVec, nativeSyndromeProjector_mul_self]

end
end PaperA.NativeCodeSpace
-/
-- P1 END PaperA.NativeGroundMessageShift

-- P1 SOURCE PaperA.NativeMessageSyndromeBasis block
/-
module

public import PaperA.NativeSectorLogicalReadout
public import PaperA.NativeProtectionDecoder

/-! The common physical basis obtained by applying the canonical
syndrome corrections to a chosen orthonormal logical message basis. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Matrix
open Matrix PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeSyndromeResolution
open PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics
open PaperA.PauliDiamondNorm PaperA.DiagonalPauliComparison PaperA.PauliQuotient

variable {L : ℕ} [NeZero L]

/-- View the two legal syndromes in cold-then-complementary order. -/
def orderedMessageSyndrome (k : PauliKind) : SectorSyndrome L × SectorSyndrome L ≃ Syndrome (L := L) :=
  match k with
  | .z => sectorSyndromeEquiv.symm
  | .x => (Equiv.prodComm _ _).trans sectorSyndromeEquiv.symm

def messageSyndromeBlock (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (M : Matrix (Fin 64) MessageBits ℂ)
    (p : SectorSyndrome L × SectorSyndrome L) :
    Matrix (PhysicalConfig (L := L)) MessageBits ℂ :=
  blockEmbedding hL V (correctionOrigin hL (canonicalR1BFullData hL) (orderedMessageSyndrome k p)) * M

def messageObservationBasis (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (M : Matrix (Fin 64) MessageBits ℂ) :
    Matrix (PhysicalConfig (L := L)) (SectorSyndrome L × SectorSyndrome L × MessageBits) ℂ :=
  Matrix.of fun i o => messageSyndromeBlock hL k V M (o.1, o.2.1) i o.2.2

private theorem messageSyndromeBlock_cross (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (M : Matrix (Fin 64) MessageBits ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (hM : Mᴴ * M = 1) (p q : SectorSyndrome L × SectorSyndrome L) :
    (messageSyndromeBlock hL k V M p)ᴴ * messageSyndromeBlock hL k V M q =
      if p = q then 1 else 0 := by
  let R := canonicalR1BFullData hL
  let s := orderedMessageSyndrome k p
  let u := orderedMessageSyndrome k q
  let U := blockEmbedding hL V (correctionOrigin hL R s)
  let W := blockEmbedding hL V (correctionOrigin hL R u)
  change (U * M)ᴴ * (W * M) = _
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ W M]
  by_cases hp : p = q
  · subst q
    rw [show W = U from rfl, blockEmbedding_isometry hL V hV, Matrix.one_mul, hM, ite_eq_left rfl]
  · have hs : s ≠ u := fun h => hp ((orderedMessageSyndrome k).injective h)
    have supU : nativeSyndromeProjector hL s * U = U := by
      simpa only [syndrome_correctionOrigin] using
        blockEmbedding_supported hL V hV hCode (correctionOrigin hL R s)
    have supW : nativeSyndromeProjector hL u * W = W := by
      simpa only [syndrome_correctionOrigin] using
        blockEmbedding_supported hL V hV hCode (correctionOrigin hL R u)
    have cross : Uᴴ * W = 0 := by
      calc
        _ = (nativeSyndromeProjector hL s * U)ᴴ * (nativeSyndromeProjector hL u * W) := by
          rw [supU, supW]
        _ = _ := by
          rw [Matrix.conjTranspose_mul, nativeSyndromeProjector_selfAdjoint, Matrix.mul_assoc,
            ← Matrix.mul_assoc (nativeSyndromeProjector hL s),
            nativeSyndromeProjector_orthogonal hL s u hs, Matrix.zero_mul, Matrix.mul_zero]
    rw [cross, Matrix.zero_mul, Matrix.mul_zero, ite_eq_right hp]

theorem messageObservationBasis_isometry (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (M : Matrix (Fin 64) MessageBits ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (hM : Mᴴ * M = 1) :
    (messageObservationBasis hL k V M)ᴴ * messageObservationBasis hL k V M = 1 := by
  ext ⟨s,u,z⟩ ⟨s',u',z'⟩
  change ((messageSyndromeBlock hL k V M (s,u))ᴴ *
    messageSyndromeBlock hL k V M (s',u')) z z' = _
  rw [messageSyndromeBlock_cross hL k V M hV hCode hM]
  by_cases hp : (s,u) = (s',u')
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    simp [Matrix.one_apply]
  · have he : (s,u,z) ≠ (s',u',z') := by
      intro h
      exact hp (congrArg (fun p : SectorSyndrome L × SectorSyndrome L × MessageBits => (p.1,p.2.1)) h)
    simp [hp, Matrix.one_apply_ne he]

theorem messageObservationBasis_complete (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (M : Matrix (Fin 64) MessageBits ℂ)
    (hV : Vᴴ * V = 1) (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (hM : M * Mᴴ = 1) :
    messageObservationBasis hL k V M * (messageObservationBasis hL k V M)ᴴ = 1 := by
  let U := messageSyndromeBlock hL k V M
  have blocks : messageObservationBasis hL k V M * (messageObservationBasis hL k V M)ᴴ =
      ∑ p, U p * (U p)ᴴ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Fintype.sum_prod_type,
      messageObservationBasis, Matrix.of_apply, U]
  have covers (p : SectorSyndrome L × SectorSyndrome L) :
      U p * (U p)ᴴ = nativeSyndromeProjector hL (orderedMessageSyndrome k p) := by
    let b := blockEmbedding hL V
      (correctionOrigin hL (canonicalR1BFullData hL) (orderedMessageSyndrome k p))
    change (b * M) * (b * M)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M, hM, Matrix.one_mul,
      blockEmbedding_mul_adjoint hL V hV hCode, syndrome_correctionOrigin]
  rw [blocks]
  simp only [covers, Equiv.sum_comp, nativeSyndromeProjectors_complete]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeMessageSyndromeBasis

-- P1 SOURCE PaperA.NativeSectorLogicalReadout block
/-
module

public import PaperA.NativeSectorWarmLaw
public import PaperA.ClassicalShiftReadout
public import PaperA.NativeWarmSourceReadout

/-! The origin and six logical coordinates of each actual sector fiber.
The sector and full maximum-posterior probabilities use these same fibers. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.ThermalFrameBridge PaperA.LogicalFiber
open PaperA.ClassicalShiftReadout

variable {L : ℕ} [NeZero L]

abbrev MessageBits := MembraneDirection → ZMod 2

theorem messageBits_card : Fintype.card MessageBits = 64 := by
  rw [Fintype.card_fun, ZMod.card, membraneDirection_card]
  decide

def sectorSyndromeOf (hL : 5 ≤ L) (q : SectorClass L) : SectorSyndrome L :=
  ⟨sectorBoundary hL q, sectorBoundary_fillable hL q⟩

theorem sectorSyndromeOf_origin (hL : 5 ≤ L) (k : PauliKind) (s : SectorSyndrome L) :
    sectorSyndromeOf hL (sectorOrigin hL k s) = s := by
  apply Subtype.ext
  cases k
  · exact congrArg (fun u : Syndrome (L := L) => u.val.2)
      (syndrome_correctionOrigin hL (canonicalR1BFullData hL)
        (sectorSyndromeEquiv.symm (sectorZero, s)))
  · exact congrArg (fun u : Syndrome (L := L) => u.val.1)
      (syndrome_correctionOrigin hL (canonicalR1BFullData hL)
        (sectorSyndromeEquiv.symm (s, sectorZero)))

abbrev SectorFiber (hL : 5 ≤ L) (s : SectorSyndrome L) :=
  {q : SectorClass L // sectorSyndromeOf hL q = s}

/-- The origin is the original canonical correction in this sector,
and the coordinates are those of the native torus membrane basis. -/
def sectorFiberEquiv (hL : 5 ≤ L) (k : PauliKind) (s : SectorSyndrome L) :
    SectorFiber hL s ≃ MessageBits := by
  let o := sectorOrigin hL k s
  let B := sectorBoundary hL
  have ho : B o = s.val := congrArg Subtype.val (sectorSyndromeOf_origin hL k s)
  let E : SectorFiber hL s ≃ LinearMap.ker B :=
    { toFun := fun q => ⟨q.val-o, by
        have hq : B q.val = s.val := congrArg Subtype.val q.property
        change B (q.val-o) = 0
        rw [map_sub, hq, ho, sub_self]⟩
      invFun := fun z => ⟨z.val+o, by
        apply Subtype.ext
        change B (z.val+o) = s.val
        rw [map_add, z.property, zero_add, ho]⟩
      left_inv := fun q => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right _ _) }
  exact E.trans ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L)).toEquiv

def sectorMessagePoint (hL : 5 ≤ L) (k : PauliKind) (s : SectorSyndrome L) (z : MessageBits) :
    SectorClass L :=
  ((sectorFiberEquiv hL k s).symm z).val

theorem sectorSyndromeOf_messagePoint (hL : 5 ≤ L) (k : PauliKind) (s : SectorSyndrome L)
    (z : MessageBits) :
    sectorSyndromeOf hL (sectorMessagePoint hL k s z) = s :=
  ((sectorFiberEquiv hL k s).symm z).property

theorem sectorMessagePoint_zero (hL : 5 ≤ L) (k : PauliKind) (s : SectorSyndrome L) :
    sectorMessagePoint hL k s 0 = sectorOrigin hL k s := by
  change (((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L)).symm 0).val
    + sectorOrigin hL k s = _
  rw [map_zero]
  exact zero_add _

def sectorReadoutCoordinates (hL : 5 ≤ L) (k : PauliKind) :
    SectorClass L ≃ SectorSyndrome L × MessageBits :=
  (Equiv.sigmaFiberEquiv (sectorSyndromeOf hL)).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (sectorFiberEquiv hL k))

def sectorWarmMessageMass (hL : 5 ≤ L) (w : Edge (Fin L) → ℝ) (r : Rates L)
    (k : PauliKind) (t : ℝ) (s : SectorSyndrome L) (z : MessageBits) : ℝ :=
  sectorWarmLaw hL w r k t (sectorMessagePoint hL k s z)

theorem sectorWarmMessageMass_probability (hL : 5 ≤ L) (w : Edge (Fin L) → ℝ) (r : Rates L)
    (k : PauliKind) (hr : ∀ a ω, 0 ≤ r a ω) (t : ℝ) (ht : 0 ≤ t) :
    (∀ s z, 0 ≤ sectorWarmMessageMass hL w r k t s z) ∧
      (∑ s, ∑ z, sectorWarmMessageMass hL w r k t s z) = 1 := by
  have law := sectorWarmLaw_probability hL w r k hr t ht
  refine ⟨fun s z => law.1 _, ?_⟩
  rw [← law.2, ← Equiv.sum_comp (sectorReadoutCoordinates hL k).symm (sectorWarmLaw hL w r k t),
    Fintype.sum_prod_type]
  rfl

theorem sectorWarmMessageMass_best_ge_uniform (hL : 5 ≤ L) (w : Edge (Fin L) → ℝ) (r : Rates L)
    (k : PauliKind) (hr : ∀ a ω, 0 ≤ r a ω) (t : ℝ) (ht : 0 ≤ t) :
    (1/64 : ℝ) ≤ bestMass (sectorWarmMessageMass hL w r k t) := by
  let p := sectorWarmMessageMass hL w r k t
  have total : (∑ s, ∑ z, p s z) = 1 := (sectorWarmMessageMass_probability hL w r k hr t ht).2
  have bound : (∑ s, ∑ z, p s z) ≤ 64 * bestMass p := by
    calc
      _ ≤ ∑ s, ∑ _z : MessageBits, p s (bestShift p s) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun z _ => le_bestShift p s z
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, messageBits_card, nsmul_eq_mul, bestMass,
          Finset.mul_sum, Nat.cast_ofNat]
  linarith

theorem warmLaw_at_messagePair (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (t : ℝ)
    (s u : SectorSyndrome L) (z v : MessageBits) :
    warmLaw hL wX wZ r (correctionOrigin hL (canonicalR1BFullData hL)) t
      (sectorMessagePoint hL .z s z, sectorMessagePoint hL .x u v) =
        sectorWarmMessageMass hL wX r .z t s z * sectorWarmMessageMass hL wZ r .x t u v :=
  warmLaw_eq_sector_product hL wX wZ r t _

def zeroShiftMass (P : SectorSyndrome L → MessageBits → ℝ) : ℝ :=
  ∑ s, P s 0

theorem zeroShiftMass_le_bestMass (P : SectorSyndrome L → MessageBits → ℝ) :
    zeroShiftMass P ≤ bestMass P :=
  Finset.sum_le_sum fun s _ => le_bestShift P s 0

theorem zeroShiftMass_bounds (hL : 5 ≤ L) (w : Edge (Fin L) → ℝ) (r : Rates L)
    (k : PauliKind) (hr : ∀ a ω, 0 ≤ r a ω) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ zeroShiftMass (sectorWarmMessageMass hL w r k t) ∧
      zeroShiftMass (sectorWarmMessageMass hL w r k t) ≤ 1 := by
  have law := sectorWarmMessageMass_probability hL w r k hr t ht
  refine ⟨Finset.sum_nonneg fun s _ => law.1 s 0, ?_⟩
  rw [← law.2]
  exact Finset.sum_le_sum fun s _ =>
    Finset.single_le_sum (f := sectorWarmMessageMass hL w r k t s)
      (fun z _ => law.1 s z) (Finset.mem_univ 0)

theorem zeroShiftMass_sector_product_eq_response (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (t : ℝ) :
    zeroShiftMass (sectorWarmMessageMass hL wX r .z t) *
      zeroShiftMass (sectorWarmMessageMass hL wZ r .x t) =
        1/4096 + (4095/4096 : ℝ) *
          warmSourceResponse hL wX wZ r (correctionOrigin hL (canonicalR1BFullData hL)) t := by
  let R := canonicalR1BFullData hL
  let origin := correctionOrigin hL R
  let ho := syndrome_correctionOrigin hL R
  let μ := warmLaw hL wX wZ r origin t
  have pair (s u : SectorSyndrome L) :
      μ (origin (sectorSyndromeEquiv.symm (s, u))) =
        sectorWarmMessageMass hL wX r .z t s 0 * sectorWarmMessageMass hL wZ r .x t u 0 := by
    change warmLaw hL wX wZ r origin t (correctionOrigin hL R (sectorSyndromeEquiv.symm (s, u))) = _
    rw [correctionOrigin_eq_sector_product hL s u, ← sectorMessagePoint_zero hL .z s,
      ← sectorMessagePoint_zero hL .x u]
    exact warmLaw_at_messagePair hL wX wZ r t s u 0 0
  have sum : (∑ a, μ (origin a)) =
      1/4096 + (4095/4096 : ℝ) * warmSourceResponse hL wX wZ r origin t := by
    rw [← warmSourcePosterior_fixed_label hL wX wZ r origin ho t]
    apply Finset.sum_congr rfl
    intro a _
    change warmLaw hL wX wZ r origin t (origin a) = _
    rw [warmLaw_eq_syndromePosterior hL wX wZ r hkms origin ho, ho a]
  rw [← sum, ← Equiv.sum_comp sectorSyndromeEquiv.symm (fun a => μ (origin a)), Fintype.sum_prod_type]
  simp only [pair, zeroShiftMass, Fintype.sum_mul_sum]

theorem warmSourceGuessMass_eq_sector_product (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (hr : ∀ a ω, 0 ≤ r a ω) (t : ℝ) (ht : 0 ≤ t) :
    warmSourceGuessMass hL wX wZ r (correctionOrigin hL (canonicalR1BFullData hL))
      (syndrome_correctionOrigin hL (canonicalR1BFullData hL)) t =
      bestMass (sectorWarmMessageMass hL wX r .z t) *
        bestMass (sectorWarmMessageMass hL wZ r .x t) := by
  let R := canonicalR1BFullData hL
  let origin := correctionOrigin hL R
  let ho := syndrome_correctionOrigin hL R
  let j := warmSourceBestLabel hL wX wZ r origin ho t
  let μ := warmLaw hL wX wZ r origin t
  let p := sectorWarmMessageMass hL wX r .z t
  let q := sectorWarmMessageMass hL wZ r .x t
  have μeq (a : Syndrome (L := L)) (x : SyndromeFiber hL a) :
      μ x.val = syndromeGibbsWeight wX wZ a * warmSourcePosterior hL wX wZ r origin t x.val := by
    change warmLaw hL wX wZ r origin t x.val = _
    rw [warmLaw_eq_syndromePosterior hL wX wZ r hkms origin ho, x.property]
  have maxμ (a : Syndrome (L := L)) (x : SyndromeFiber hL a) : μ x.val ≤ μ (j a).val := by
    rw [μeq, μeq]
    exact mul_le_mul_of_nonneg_left (warmSourceBestLabel_max hL wX wZ r origin ho t a x)
      ((syndromeGibbsLaw wX wZ).weight_nonneg a)
  have pair (s u : SectorSyndrome L) :
      μ (j (sectorSyndromeEquiv.symm (s, u))).val = p s (bestShift p s) * q u (bestShift q u) := by
    let a := sectorSyndromeEquiv.symm (s, u)
    let fst : SectorFiber hL s :=
      ⟨(j a).val.1, Subtype.ext (congrArg (fun a : Syndrome (L := L) => a.val.1) (j a).property)⟩
    let snd : SectorFiber hL u :=
      ⟨(j a).val.2, Subtype.ext (congrArg (fun a : Syndrome (L := L) => a.val.2) (j a).property)⟩
    let z := sectorFiberEquiv hL .z s fst
    let v := sectorFiberEquiv hL .x u snd
    have eqpoint : (sectorMessagePoint hL .z s z, sectorMessagePoint hL .x u v) = (j a).val :=
      Prod.ext (congrArg Subtype.val ((sectorFiberEquiv hL .z s).symm_apply_apply fst))
        (congrArg Subtype.val ((sectorFiberEquiv hL .x u).symm_apply_apply snd))
    have read : μ (j a).val = p s z * q u v := by
      rw [← eqpoint]
      exact warmLaw_at_messagePair hL wX wZ r t s u z v
    let w₁ := sectorMessagePoint hL .z s (bestShift p s)
    let w₂ := sectorMessagePoint hL .x u (bestShift q u)
    let witness : SyndromeFiber hL a := ⟨(w₁, w₂), by
      apply Subtype.ext
      change (sectorBoundary hL w₁, sectorBoundary hL w₂) = (s.val, u.val)
      exact Prod.ext
        (congrArg (fun a : SectorSyndrome L => a.val)
          (sectorSyndromeOf_messagePoint hL .z s (bestShift p s)))
        (congrArg (fun a : SectorSyndrome L => a.val)
          (sectorSyndromeOf_messagePoint hL .x u (bestShift q u)))⟩
    have bestWitness : μ witness.val = p s (bestShift p s) * q u (bestShift q u) := by
      change warmLaw hL wX wZ r origin t (w₁, w₂) = _
      exact warmLaw_at_messagePair hL wX wZ r t s u (bestShift p s) (bestShift q u)
    refine le_antisymm ?_ (bestWitness ▸ maxμ a witness)
    rw [read]
    exact mul_le_mul (le_bestShift p s z) (le_bestShift q u v)
      ((sectorWarmMessageMass_probability hL wZ r .x hr t ht).1 u v)
      ((sectorWarmMessageMass_probability hL wX r .z hr t ht).1 s (bestShift p s))
  change (∑ a, syndromeGibbsWeight wX wZ a *
    warmSourcePosterior hL wX wZ r origin t (j a).val) = bestMass p * bestMass q
  simp_rw [← μeq]
  rw [← Equiv.sum_comp sectorSyndromeEquiv.symm (fun a => μ (j a).val), Fintype.sum_prod_type]
  simp only [pair, bestMass, Fintype.sum_mul_sum]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeSectorLogicalReadout

-- P1 SOURCE PaperA.NativeSectorWarmLaw block
/-
module

public import PaperA.NativeAllDecoder
public import PaperA.R1BFullCorrection
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Sector factorization of the physical Pauli law initialized by the
canonical thermal frame. The two factors use the original physical face
labels and the primal and shifted-dual correction orders. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Kronecker Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.ThermalFrameBridge PaperA.FiniteChainEvolution

private theorem exp_kronecker_sum {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix J J ℝ) + (1 : Matrix I I ℝ) ⊗ₖ B) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  let left : Matrix I I ℝ →ₐ[ℝ] Matrix (I × J) (I × J) ℝ := {
    toFun X := X ⊗ₖ (1 : Matrix J J ℝ)
    map_one' := one_kronecker_one
    map_mul' X Y := by rw [← mul_kronecker_mul, one_mul]
    map_zero' := zero_kronecker _
    map_add' X Y := add_kronecker X Y _
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_kronecker, one_kronecker_one] }
  let right : Matrix J J ℝ →ₐ[ℝ] Matrix (I × J) (I × J) ℝ := {
    toFun Y := (1 : Matrix I I ℝ) ⊗ₖ Y
    map_one' := one_kronecker_one
    map_mul' X Y := by rw [← mul_kronecker_mul, one_mul]
    map_zero' := kronecker_zero _
    map_add' X Y := kronecker_add _ X Y
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        kronecker_smul, one_kronecker_one] }
  have commute : Commute (left A) (right B) := by
    change (A ⊗ₖ 1) * (1 ⊗ₖ B) = (1 ⊗ₖ B) * (A ⊗ₖ 1)
    simp only [← mul_kronecker_mul, one_mul, mul_one]
  change NormedSpace.exp (left A + right B) = _
  calc
    _ = NormedSpace.exp (left A) * NormedSpace.exp (right B) :=
      NormedSpace.exp_add_of_commute commute
    _ = left (NormedSpace.exp A) * right (NormedSpace.exp B) :=
      congrArg₂ (· * ·)
        (NormedSpace.map_exp left left.toLinearMap.continuous_of_finiteDimensional A).symm
        (NormedSpace.map_exp right right.toLinearMap.continuous_of_finiteDimensional B).symm
    _ = _ := by
      change (NormedSpace.exp A ⊗ₖ 1) * (1 ⊗ₖ NormedSpace.exp B) = _
      rw [← mul_kronecker_mul, mul_one, one_mul]

variable {L : ℕ} [NeZero L]

abbrev SectorSyndrome (L : ℕ) [NeZero L] := {s : EC L // FillableSector s}

noncomputable instance sectorSyndromeFintype : Fintype (SectorSyndrome L) :=
  Fintype.ofFinite _

def sectorZero : SectorSyndrome L := ⟨0, (zeroSyndrome (L := L)).property.1⟩

/-- Every pair of legal primal and shifted-dual syndromes occurs. -/
def sectorSyndromeEquiv : Syndrome (L := L) ≃ SectorSyndrome L × SectorSyndrome L where
  toFun s := (⟨s.val.1, s.property.1⟩, ⟨s.val.2, s.property.2⟩)
  invFun s := ⟨(s.1.val, s.2.val), s.1.property, s.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sectorGibbsWeight (w : Edge (Fin L) → ℝ) : SectorSyndrome L → ℝ :=
  gibbsWeight (fun s => ∑ e ∈ s.val.support, w e)

private theorem sectorPartition_pos (w : Edge (Fin L) → ℝ) :
    0 < partitionFunction (fun s : SectorSyndrome L => ∑ e ∈ s.val.support, w e) := by
  unfold partitionFunction
  exact Finset.sum_pos' (fun _ _ => (Real.exp_pos _).le)
    ⟨sectorZero, Finset.mem_univ _, Real.exp_pos _⟩

theorem sectorGibbsWeight_nonneg (w : Edge (Fin L) → ℝ) (s : SectorSyndrome L) :
    0 ≤ sectorGibbsWeight w s :=
  (div_pos (Real.exp_pos _) (sectorPartition_pos w)).le

theorem sectorGibbsWeight_sum (w : Edge (Fin L) → ℝ) :
    ∑ s, sectorGibbsWeight w s = 1 :=
  gibbsWeight_sum _ (sectorPartition_pos w)

theorem syndromeGibbsWeight_eq_sector_product (wX wZ : Edge (Fin L) → ℝ)
    (s : SectorSyndrome L) (u : SectorSyndrome L) :
    syndromeGibbsWeight wX wZ (sectorSyndromeEquiv.symm (s, u)) =
      sectorGibbsWeight wX s * sectorGibbsWeight wZ u := by
  let e (w : Edge (Fin L) → ℝ) (a : SectorSyndrome L) := ∑ j ∈ a.val.support, w j
  have energy (p : SectorSyndrome L × SectorSyndrome L) :
      syndromeEnergy wX wZ (sectorSyndromeEquiv.symm p) = e wX p.1 + e wZ p.2 := rfl
  have partition : partitionFunction (syndromeEnergy wX wZ) =
      partitionFunction (e wX) * partitionFunction (e wZ) := by
    unfold partitionFunction
    rw [← Equiv.sum_comp sectorSyndromeEquiv.symm
      (fun a => Real.exp (-syndromeEnergy wX wZ a)), Fintype.sum_prod_type]
    simp only [energy, neg_add, Real.exp_add]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
  unfold syndromeGibbsWeight gibbsWeight sectorGibbsWeight
  change Real.exp (-(e wX s + e wZ u)) / partitionFunction (syndromeEnergy wX wZ) =
    Real.exp (-e wX s) / partitionFunction (e wX) *
      (Real.exp (-e wZ u) / partitionFunction (e wZ))
  rw [partition, neg_add, Real.exp_add, div_mul_div_comm]

/-- The first quotient factor changes under physical Z, the second under
physical X. The second uses the inverse shifted-dual face map. -/
def sectorProjection (k : PauliKind) (x : PauliClass L) : SectorClass L :=
  match k with
  | .z => x.1
  | .x => x.2

def sectorMove (hL : 5 ≤ L) (a : SingleFaceLabel L) (x : SectorClass L) : SectorClass L :=
  x + sectorProjection a.kind (labelClass hL a)

def sectorRate (hL : 5 ≤ L) (w : Edge (Fin L) → ℝ) (r : Rates L)
    (a : SingleFaceLabel L) (x : SectorClass L) : ℝ :=
  r a ((∑ e ∈ (sectorBoundary hL x).support, w e) -
    (∑ e ∈ (sectorBoundary hL (sectorMove hL a x)).support, w e))

private theorem rate_eq_sectorRate (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (x : PauliClass L) (a : SingleFaceLabel L) :
    rate hL wX wZ r x a = sectorRate hL (if a.kind = .z then wX else wZ) r a
      (sectorProjection a.kind x) := by
  unfold rate bohrDrop
  rw [← syndrome_move]
  cases hk : a.kind <;>
    simp [sectorRate, syndromeEnergy, syndrome, sectorMove, sectorProjection, move, labelClass, hk]

/-- The actual single-sector jump generator. Rates retain their original
labels, including the orientation and position of the physical face. -/
def sectorGenerator (hL : 5 ≤ L) (w : Edge (Fin L) → ℝ) (r : Rates L) (k : PauliKind) :
    Matrix (SectorClass L) (SectorClass L) ℝ :=
  Matrix.of fun x y => ∑ a : SingleFaceLabel L, if a.kind = k then
    (if sectorMove hL a x = y then sectorRate hL w r a x else 0) -
      (if x = y then sectorRate hL w r a x else 0)
    else 0

theorem generator_eq_sector_sum (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) :
    generator hL wX wZ r =
      sectorGenerator hL wX r .z ⊗ₖ 1 + 1 ⊗ₖ sectorGenerator hL wZ r .x := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [generator, sectorGenerator, Matrix.of_apply, Matrix.add_apply, kronecker_apply,
    Matrix.one_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [rate_eq_sectorRate]
  cases hk : a.kind
  · by_cases eq : x₁ = y₁ <;>
      simp [hk, eq, move, labelClass, sectorProjection, sectorMove, Prod.mk.injEq]
  · by_cases eq : x₂ = y₂ <;>
      simp [hk, eq, move, labelClass, sectorProjection, sectorMove, Prod.mk.injEq]

theorem kernel_eq_sector_product (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (t : ℝ)
    (x y : PauliClass L) :
    NormedSpace.exp (t • generator hL wX wZ r) x y =
      NormedSpace.exp (t • sectorGenerator hL wX r .z) x.1 y.1 *
      NormedSpace.exp (t • sectorGenerator hL wZ r .x) x.2 y.2 := by
  rw [generator_eq_sector_sum, smul_add, ← smul_kronecker, ← kronecker_smul, exp_kronecker_sum]
  rfl

theorem sectorKernel_probability (hL : 5 ≤ L) (w : Edge (Fin L) → ℝ) (r : Rates L)
    (k : PauliKind) (hr : ∀ a ω, 0 ≤ r a ω) (t : ℝ) (ht : 0 ≤ t) (x : SectorClass L) :
    (∀ y, 0 ≤ NormedSpace.exp (t • sectorGenerator hL w r k) x y) ∧
      ∑ y, NormedSpace.exp (t • sectorGenerator hL w r k) x y = 1 := by
  let A := sectorGenerator hL w r k
  have offDiag (i j : SectorClass L) (hne : i ≠ j) : 0 ≤ A i j := by
    change 0 ≤ sectorGenerator hL w r k i j
    unfold sectorGenerator
    apply Finset.sum_nonneg
    intro a _
    by_cases hk : a.kind = k
    · simp only [hk, ite_true, hne, ite_false, sub_zero]
      split
      · exact hr _ _
      · exact le_rfl
    · simp [hk]
  have rowZero : A *ᵥ (fun _ => 1) = 0 := by
    funext j
    simp only [A, Matrix.mulVec, dotProduct, sectorGenerator, Matrix.of_apply, mul_one, Pi.zero_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hk : a.kind = k
    · simp [hk, Finset.sum_sub_distrib]
    · simp [hk]
  refine ⟨fun y => ?_, ?_⟩
  · have h := evolve_nonneg A offDiag t ht (Pi.single y 1)
      (fun z => by by_cases hz : z = y <;> simp [hz]) x
    simpa only [evolve, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using h
  · simpa only [evolve, Matrix.mulVec, dotProduct, mul_one] using
      evolve_of_mulVec_zero A (fun _ => 1) rowZero t x

/-- The appropriate component of the canonical correction, for its own
syndrome. The opposite sector is filled at zero only to name the component. -/
def sectorOrigin (hL : 5 ≤ L) (k : PauliKind) (s : SectorSyndrome L) : SectorClass L :=
  let pair := match k with
  | .z => (s, sectorZero)
  | .x => (sectorZero, s)
  sectorProjection k (correctionOrigin hL (canonicalR1BFullData hL) (sectorSyndromeEquiv.symm pair))

theorem correctionOrigin_eq_sector_product (hL : 5 ≤ L) (s u : SectorSyndrome L) :
    correctionOrigin hL (canonicalR1BFullData hL) (sectorSyndromeEquiv.symm (s, u)) =
      (sectorOrigin hL .z s, sectorOrigin hL .x u) := rfl

def sectorWarmLaw (hL : 5 ≤ L) (w : Edge (Fin L) → ℝ) (r : Rates L)
    (k : PauliKind) (t : ℝ) (x : SectorClass L) : ℝ :=
  ∑ s, sectorGibbsWeight w s *
    NormedSpace.exp (t • sectorGenerator hL w r k) (sectorOrigin hL k s) x

theorem sectorWarmLaw_probability (hL : 5 ≤ L) (w : Edge (Fin L) → ℝ) (r : Rates L)
    (k : PauliKind) (hr : ∀ a ω, 0 ≤ r a ω) (t : ℝ) (ht : 0 ≤ t) :
    (∀ x, 0 ≤ sectorWarmLaw hL w r k t x) ∧ ∑ x, sectorWarmLaw hL w r k t x = 1 := by
  constructor
  · intro x
    exact Finset.sum_nonneg fun s _ => mul_nonneg (sectorGibbsWeight_nonneg w s)
      ((sectorKernel_probability hL w r k hr t ht (sectorOrigin hL k s)).1 x)
  · unfold sectorWarmLaw
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,
      fun s => (sectorKernel_probability hL w r k hr t ht (sectorOrigin hL k s)).2,
      mul_one, sectorGibbsWeight_sum]

/-- The canonical warm law of the actual mixed-penalty physical lift
is a product at every time. Each component depends only on its own
penalty and the rates of labels that act there. -/
theorem warmLaw_eq_sector_product (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (t : ℝ) (x : PauliClass L) :
    warmLaw hL wX wZ r (correctionOrigin hL (canonicalR1BFullData hL)) t x =
      sectorWarmLaw hL wX r .z t x.1 * sectorWarmLaw hL wZ r .x t x.2 := by
  unfold warmLaw sectorWarmLaw
  rw [← Equiv.sum_comp sectorSyndromeEquiv.symm (fun s => syndromeGibbsWeight wX wZ s *
    NormedSpace.exp (t • generator hL wX wZ r) (correctionOrigin hL (canonicalR1BFullData hL) s) x),
    Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum, syndromeGibbsWeight_eq_sector_product, correctionOrigin_eq_sector_product]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  rw [kernel_eq_sector_product hL wX wZ r t (sectorOrigin hL .z s, sectorOrigin hL .x u) x]
  ring

theorem warmLaw_primal_marginal (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (t : ℝ) (ht : 0 ≤ t) (x : SectorClass L) :
    (∑ y : SectorClass L,
      warmLaw hL wX wZ r (correctionOrigin hL (canonicalR1BFullData hL)) t (x, y)) =
      sectorWarmLaw hL wX r .z t x := by
  simp only [warmLaw_eq_sector_product, ← Finset.mul_sum,
    (sectorWarmLaw_probability hL wZ r .x hr t ht).2, mul_one]

theorem warmLaw_dual_marginal (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (t : ℝ) (ht : 0 ≤ t) (y : SectorClass L) :
    (∑ x : SectorClass L,
      warmLaw hL wX wZ r (correctionOrigin hL (canonicalR1BFullData hL)) t (x, y)) =
      sectorWarmLaw hL wZ r .x t y := by
  simp only [warmLaw_eq_sector_product, ← Finset.sum_mul,
    (sectorWarmLaw_probability hL wX r .z hr t ht).2, one_mul]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeSectorWarmLaw

-- P1 SOURCE PaperA.RelayNativeMaskLift block
/-
module

public import PaperA.RelayNativeScanPrefix
public import PaperA.CubicalAxisChange

/-! The cubical prefix count is exactly the count of physical bonds
outside the selected exchange, also after permuting the scan frame. -/

@[expose] public section
namespace PaperA.Relay.Scan
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def physicalBondWord (hL : 5 ≤ L) : Bond L ↪ Grid.Word L 4 :=
  ⟨fun e => edgeKey e.val, fun e g eq => Subtype.ext (key_injective hL e.property g.property eq)⟩

def bondMaskChain (A : Finset (Bond L)) : Chain (Grid.Word L 4) :=
  recode edgeKey (edgeEncoding (edgeBits A))

theorem edgeEncoding_support_map (A : Finset (Bond L)) :
    (edgeEncoding (edgeBits A)).support = A.map ⟨Subtype.val,Subtype.val_injective⟩ := by
  ext e
  constructor
  · intro he
    let b : Bond L := ⟨e,encoding_legal _ _ he⟩
    have key := Finsupp.mem_support_iff.mp he
    change edgeEncoding (edgeBits A) b.val ≠ 0 at key
    rw [edgeEncoding_read] at key
    have mem : b ∈ A := by
      by_contra absent
      simp [edgeBits,absent] at key
    exact Finset.mem_map.mpr ⟨b,mem,rfl⟩
  · intro he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp he
    apply Finsupp.mem_support_iff.mpr
    change edgeEncoding (edgeBits A) b.val ≠ 0
    rw [edgeEncoding_read]
    simp [edgeBits,hb]

theorem bondMaskChain_support (hL : 5 ≤ L) (A : Finset (Bond L)) :
    (bondMaskChain A).support = A.map (physicalBondWord hL) := by
  change ((edgeEncoding (edgeBits A)).mapDomain edgeKey).support = _
  have inj : Set.InjOn (edgeKey (L := L)) (↑(edgeEncoding (edgeBits A)).support : Set (Edge (Fin L))) := by
    intro a ha b hb eq
    exact key_injective hL (encoding_legal _ _ ha) (encoding_legal _ _ hb) eq
  rw [Finsupp.mapDomain_support_of_injOn _ inj, edgeEncoding_support_map]
  ext w
  simp only [Finset.mem_image,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,eq⟩
    exact ⟨b,hb,eq⟩
  · rintro ⟨b,hb,eq⟩
    exact ⟨b.val,⟨b,hb,rfl⟩,eq⟩

theorem bondMaskChain_closed (A : Finset (Bond L)) (evenA : even (graph L) (edgeBits A)) :
    d 4 (bondMaskChain A) = 0 := by
  rw [bondMaskChain,d_edges _ (encoding_legal _), (even_iff _).mp evenA,map_zero]

theorem faceWordMask_chain (w : FaceWord L) :
    bondMaskChain (faceWordMask w) = d 4 (recode faceKey (faceWordChain w)) := by
  rw [bondMaskChain,faceWordMask_encoding,d_faces _ (faceWordChain_legal w)]

def framedMaskChain (f : Equiv.Perm Axis) (A : Finset (Bond L)) : Chain (Grid.Word L 4) :=
  recode (axisWordEquiv f.symm) (bondMaskChain A)

theorem framedMaskChain_support (hL : 5 ≤ L) (f : Equiv.Perm Axis) (A : Finset (Bond L)) :
    (framedMaskChain f A).support =
      A.map ((physicalBondWord hL).trans (axisWordEquiv f.symm).toEmbedding) := by
  rw [framedMaskChain,axisWordEquiv_support,bondMaskChain_support hL]
  change ((A.map (physicalBondWord hL)).image (axisWordEquiv f.symm).toEmbedding) = _
  rw [← Finset.map_eq_image, Finset.map_map]

theorem framedMaskChain_outside_count (hL : 5 ≤ L) (f : Equiv.Perm Axis) (A E : Finset (Bond L)) :
    ((framedMaskChain f A).support \ (framedMaskChain f E).support).card = (A \ E).card := by
  rw [framedMaskChain_support hL f A, framedMaskChain_support hL f E, ← Finset.map_sdiff, Finset.card_map]

theorem framedMaskChain_injective (hL : 5 ≤ L) (f : Equiv.Perm Axis) :
    Function.Injective (framedMaskChain f (L := L)) := by
  intro A E eq
  have h := congrArg Finsupp.support eq
  rw [framedMaskChain_support hL f A, framedMaskChain_support hL f E] at h
  exact Finset.map_injective _ h

theorem framedFaceWordMask_chain (f : Equiv.Perm Axis) (w : FaceWord L) :
    framedMaskChain f (faceWordMask w) = d 4 (recode (axisWordEquiv f.symm)
      (recode faceKey (faceWordChain w))) := by
  rw [framedMaskChain,faceWordMask_chain,axisWordEquiv_d]

end
end PaperA.Relay.Scan
-/
-- P1 END PaperA.RelayNativeMaskLift
