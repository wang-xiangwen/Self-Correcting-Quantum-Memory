module

public import PaperA.SectorMajorant

/-!
# G.8 · Sector majorant

Paper label: ae:lem:majorant.

Checked Lean declarations:
- `PaperA.SectorMajorant.sectorMajorant`
- `PaperA.SectorMajorant.referenceHeatBathEvolution_pairBlock`
- `PaperA.SectorMajorant.referenceHeatBathEvolution_kronecker`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FiniteBlockMajorant block
/-
module

public import PaperA.TraceNorm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Comparison of a block generator with a real jump-and-killing matrix.
Scalar shifts allow the complex diagonal to be dominated in the power series. -/

@[expose] public section
namespace PaperA.FiniteBlockMajorant
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator Nat Topology
open Matrix PaperA.TraceNorm
open Filter

set_option backward.isDefEq.respectTransparency false

variable {ι α m : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
  [Fintype m] [DecidableEq m]

/-- Endomorphisms of a complex matrix space, using the entrywise topology
of its finite function type. -/
abbrev MatrixEnd (m : Type*) := (m → m → ℂ) →L[ℂ] (m → m → ℂ)

local instance : NormedAlgebra ℚ (MatrixEnd m) :=
  NormedAlgebra.restrictScalars ℚ ℂ (MatrixEnd m)

/-- Row-oriented generator on functions of the starting state. -/
def rowGenerator (next : ι → α → ι) (rate : ι → α → ℝ) (loss : ι → ℝ) :
    Matrix ι ι ℝ :=
  fun s r => (∑ a, if next s a = r then rate s a else 0) - if s = r then loss s else 0

private theorem rowGenerator_shift_mulVec (next : ι → α → ι) (rate : ι → α → ℝ)
    (loss v : ι → ℝ) (k : ℝ) (s : ι) :
    ((rowGenerator next rate loss + k • (1 : Matrix ι ι ℝ)) *ᵥ v) s =
      (∑ a, rate s a * v (next s a)) + (k - loss s) * v s := by
  have h (r : ι) :
      ((rowGenerator next rate loss + k • (1 : Matrix ι ι ℝ)) s r) * v r =
        (∑ a, if next s a = r then rate s a * v r else 0) +
          if s = r then (k - loss s) * v r else 0 := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, rowGenerator, sub_add_eq_add_sub]
    rw [add_sub_assoc]
    by_cases hr : s = r
    · subst r
      simp [add_mul, Finset.sum_mul, ite_mul]
    · simp [hr, Finset.sum_mul, ite_mul]
  simp_rw [mulVec, dotProduct, h, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp

private theorem diagonal_norm_le {x p ε : ℝ} (hε : 0 < ε) (hx : p ^ 2 / (2 * ε) ≤ x) :
    ‖(x : ℂ) - Complex.I * (p : ℂ)‖ ≤ x + ε := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hp := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp hx
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, sub_zero, zero_sub,
    zero_add]
  nlinarith

omit [DecidableEq ι] in
private theorem exists_shift (loss phase : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, ∀ s, 0 ≤ k - loss s ∧
      ‖((k - loss s : ℝ) : ℂ) - Complex.I * (phase s : ℂ)‖ ≤ k + ε - loss s := by
  let b s := |loss s| + phase s ^ 2 / (2 * ε)
  refine ⟨∑ s, b s, fun s => ?_⟩
  have hb : b s ≤ ∑ r, b r :=
    Finset.single_le_sum (fun r _ => by dsimp [b]; positivity) (Finset.mem_univ s)
  have hs : phase s ^ 2 / (2 * ε) ≤ (∑ r, b r) - loss s := by
    dsimp [b] at hb
    linarith [le_abs_self (loss s)]
  exact ⟨le_trans (by positivity) hs, by
    convert diagonal_norm_le hε hs using 1
    ring⟩

/-- Every power of the shifted complex generator on a single input block
is bounded by the matching power of the nonnegative comparison matrix. -/
theorem shiftedPowers_majorized (next : ι → α → ι) (rate : ι → α → ℝ)
    (loss phase : ι → ℝ) (D : MatrixEnd m)
    (inBlock : ι → Matrix m m ℂ → Prop)
    (jump : ι → α → Matrix m m ℂ → Matrix m m ℂ)
    (hrate : ∀ s a, 0 ≤ rate s a)
    (hjump : ∀ s a X, inBlock s X →
      inBlock (next s a) (jump s a X) ∧ traceNorm (jump s a X) ≤ traceNorm X)
    (hD : ∀ s X, inBlock s X → D X =
      (∑ a, (rate s a : ℂ) • jump s a X) -
        ((loss s : ℂ) + Complex.I * (phase s : ℂ)) • X)
    (k ε : ℝ) (hk : ∀ s, 0 ≤ k + ε - loss s)
    (hdiag : ∀ s, ‖((k - loss s : ℝ) : ℂ) - Complex.I * (phase s : ℂ)‖ ≤ k + ε - loss s)
    (n : ℕ) :
    let B := rowGenerator next rate loss + (k + ε) • (1 : Matrix ι ι ℝ)
    let A := D + (k : ℂ) • 1
    let v := (B ^ n) *ᵥ (fun _ => 1)
    (∀ s, 0 ≤ v s) ∧ ∀ s X, inBlock s X → traceNorm ((A ^ n) X) ≤ v s * traceNorm X := by
  let B := rowGenerator next rate loss + (k + ε) • (1 : Matrix ι ι ℝ)
  let A := D + (k : ℂ) • 1
  let v (n : ℕ) := (B ^ n) *ᵥ (fun _ => 1)
  change (∀ s, 0 ≤ v n s) ∧ ∀ s X, inBlock s X → traceNorm ((A ^ n) X) ≤ v n s * traceNorm X
  have hv (n : ℕ) (s : ι) : v (n + 1) s =
      (∑ a, rate s a * v n (next s a)) + (k + ε - loss s) * v n s := by
    change ((B ^ (n + 1)) *ᵥ _) s = _
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact rowGenerator_shift_mulVec next rate loss (v n) (k + ε) s
  have ha (s : ι) (X : Matrix m m ℂ) (hX : inBlock s X) :
      A X = (∑ a, (rate s a : ℂ) • jump s a X) +
        (((k - loss s : ℝ) : ℂ) - Complex.I * (phase s : ℂ)) • X := by
    have hd : Matrix.of (D X) =
        (∑ a, (rate s a : ℂ) • jump s a X) -
          ((loss s : ℂ) + Complex.I * (phase s : ℂ)) • X := hD s X hX
    change Matrix.of (D X) + (k : ℂ) • X = _
    rw [hd, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
    push_cast
    congr 2
    ring
  induction n with
  | zero =>
    constructor
    · simp [v]
    · intro s X _
      rw [pow_zero]
      change traceNorm X ≤ v 0 s * traceNorm X
      simp [v]
  | succ n ih =>
    rcases ih with ⟨hn, ih⟩
    constructor
    · intro s
      rw [hv]
      exact add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hrate s a) (hn _))
        (mul_nonneg (hk s) (hn s))
    · intro s X hX
      rw [pow_succ]
      rw [show (A ^ n * A) X = (A ^ n) (A X) from rfl, ha s X hX, map_add, map_sum]
      simp only [map_smul]
      rw [hv, add_mul, Finset.sum_mul]
      apply (traceNorm_add_le _ _).trans
      apply add_le_add
      · apply (traceNorm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro a _
        obtain ⟨hblock, hnorm⟩ := hjump s a X hX
        have h := (ih _ _ hblock).trans (mul_le_mul_of_nonneg_left hnorm (hn _))
        rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrate s a), mul_assoc]
        exact mul_le_mul_of_nonneg_left h (hrate s a)
      · rw [traceNorm_smul, mul_assoc]
        exact mul_le_mul (hdiag s) (ih s X hX) (traceNorm_nonneg _) (hk s)

/-- The row sum of the matrix exponential, evaluated at the initial state. -/
def exponentialRowSum (B : Matrix ι ι ℝ) (t : ℝ) (s : ι) : ℝ :=
  ∑ r, NormedSpace.exp (t • B) s r

private def rowSumLinear (s : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => ∑ r, B s r
      map_add' := by intro A B; simp [Matrix.add_apply, Finset.sum_add_distrib]
      map_smul' := by intro c B; simp [Matrix.smul_apply, Finset.mul_sum] }

private def pairingLinear (V : Matrix m m ℂ) : (m → m → ℂ) →L[ℝ] ℝ where
  toLinearMap := Complex.reCLM.toLinearMap.comp
    (((Matrix.traceLinearMap m ℂ ℂ).comp (LinearMap.mulLeft ℂ Vᴴ)).restrictScalars ℝ)
  cont := by
    change Continuous fun B : Matrix m m ℂ => (Matrix.trace (Vᴴ * B)).re
    exact Complex.continuous_re.comp (continuous_const.matrix_mul continuous_id).matrix_trace

theorem exp_add_smul_one {K E : Type*} [NontriviallyNormedField K]
    [NormedAlgebra ℚ K] [CompleteSpace K] [NormedRing E] [NormedAlgebra K E]
    [NormedAlgebra ℚ E] [CompleteSpace E] (X : E) (c : K) :
    NormedSpace.exp (X + c • 1) = NormedSpace.exp c • NormedSpace.exp X := by
  rw [add_comm, ← Algebra.algebraMap_eq_smul_one,
    NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_left c X),
    ← NormedSpace.map_exp (algebraMap K E) (continuous_algebraMap K E)]
  exact (Algebra.smul_def _ _).symm

private theorem exp_series_majorized (A : MatrixEnd m)
    (B : Matrix ι ι ℝ) (t : ℝ) (ht : 0 ≤ t) (s : ι) (X : Matrix m m ℂ)
    (hnonneg : ∀ n : ℕ, 0 ≤ ((B ^ n) *ᵥ (fun _ => 1)) s)
    (hpow : ∀ n : ℕ, traceNorm ((A ^ n) X) ≤ ((B ^ n) *ᵥ (fun _ => 1)) s * traceNorm X) :
    0 ≤ exponentialRowSum B t s ∧
      traceNorm (NormedSpace.exp ((t : ℂ) • A) X) ≤ exponentialRowSum B t s * traceNorm X := by
  let c (n : ℕ) : ℝ := (n ! : ℝ)⁻¹ * t ^ n
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  let row := rowSumLinear s
  have hrow :
      HasSum (fun n : ℕ => c n * ((B ^ n) *ᵥ (fun _ => 1)) s) (exponentialRowSum B t s) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).mapL row
    convert h using 1
    · ext n
      rw [smul_pow, smul_smul, map_smul]
      simp [row, rowSumLinear, c, Matrix.mulVec, dotProduct]
    · rfl
  obtain ⟨V, hV, hVEq⟩ := exists_contraction_tracePairing (NormedSpace.exp ((t : ℂ) • A) X)
  let ev : MatrixEnd m →L[ℂ] (m → m → ℂ) :=
    ContinuousLinearMap.apply ℂ (m → m → ℂ) (show m → m → ℂ from X)
  have hleft :
      HasSum (fun n : ℕ => c n * tracePairing V ((A ^ n) X))
        (tracePairing V (NormedSpace.exp ((t : ℂ) • A) X)) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)).mapL
      ((pairingLinear V).comp (ev.restrictScalars ℝ))
    convert h using 1
    · ext n
      have hscale : ((t : ℂ) • A) ^ n = (t : ℂ) ^ n • A ^ n := by
        rw [Algebra.smul_def (t : ℂ) A, Algebra.smul_def ((t : ℂ) ^ n) (A ^ n),
          (Algebra.commute_algebraMap_left (t : ℂ) A).mul_pow, map_pow]
      rw [hscale, smul_smul]
      have cast_c : ((n ! : ℂ)⁻¹ * (t : ℂ) ^ n) = (c n : ℂ) := by
        simp [c, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
      rw [cast_c]
      change c n * tracePairing V ((A ^ n) X) =
        pairingLinear V (c n • ((A ^ n) (show m → m → ℂ from X)))
      rw [map_smul]
      rfl
    · rfl
  refine ⟨?_, ?_⟩
  · rw [← hrow.tsum_eq]
    exact tsum_nonneg fun n => mul_nonneg (hc n) (hnonneg n)
  · rw [← hVEq, ← hleft.tsum_eq, ← hrow.tsum_eq, ← tsum_mul_right]
    apply hleft.summable.tsum_le_tsum _ (hrow.summable.mul_right _)
    intro n
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left ((tracePairing_le_traceNorm _ _ hV).trans (hpow n)) (hc n)

/-- The loss of modulus from the coherent phase costs no factor in the
semigroup estimate. The positive diagonal allowance tends to zero. -/
theorem exponential_majorized (next : ι → α → ι) (rate : ι → α → ℝ)
    (loss phase : ι → ℝ) (D : MatrixEnd m)
    (inBlock : ι → Matrix m m ℂ → Prop)
    (jump : ι → α → Matrix m m ℂ → Matrix m m ℂ)
    (hrate : ∀ s a, 0 ≤ rate s a)
    (hjump : ∀ s a X, inBlock s X →
      inBlock (next s a) (jump s a X) ∧ traceNorm (jump s a X) ≤ traceNorm X)
    (hD : ∀ s X, inBlock s X → D X =
      (∑ a, (rate s a : ℂ) • jump s a X) -
        ((loss s : ℂ) + Complex.I * (phase s : ℂ)) • X)
    (t : ℝ) (ht : 0 ≤ t) (s : ι) (X : Matrix m m ℂ) (hX : inBlock s X) :
    let b := exponentialRowSum (rowGenerator next rate loss) t s
    0 ≤ b ∧ traceNorm (NormedSpace.exp ((t : ℂ) • D) X) ≤ b * traceNorm X := by
  let B := rowGenerator next rate loss
  let b := exponentialRowSum B t s
  let N := traceNorm (NormedSpace.exp ((t : ℂ) • D) X)
  have hεBound (ε : ℝ) (hε : 0 < ε) : 0 ≤ b ∧ N ≤ Real.exp (t * ε) * (b * traceNorm X) := by
    obtain ⟨k, hk⟩ := exists_shift loss phase hε
    let Bε := B + (k + ε) • (1 : Matrix ι ι ℝ)
    let A := D + (k : ℂ) • 1
    have hp (n : ℕ) := shiftedPowers_majorized next rate loss phase D inBlock jump hrate hjump hD
      k ε (fun s => by linarith [(hk s).1]) (fun s => (hk s).2) n
    obtain ⟨hn, hnorm⟩ := exp_series_majorized A Bε t ht s X
      (fun n => (hp n).1 s) (fun n => (hp n).2 s X hX)
    have hrow : exponentialRowSum Bε t s = Real.exp (t * (k + ε)) * b := by
      have he : NormedSpace.exp (t • Bε) = Real.exp (t * (k + ε)) • NormedSpace.exp (t • B) := by
        rw [show t • Bε = t • B + (t * (k + ε)) • (1 : Matrix ι ι ℝ) by
          dsimp [Bε]; rw [smul_add, smul_smul], Real.exp_eq_exp_ℝ]
        exact exp_add_smul_one (t • B) (t * (k + ε))
      simp [exponentialRowSum, he, b, Matrix.smul_apply, Finset.mul_sum]
    have hop : traceNorm (NormedSpace.exp ((t : ℂ) • A) X) = Real.exp (t * k) * N := by
      unfold A N
      rw [smul_add, smul_smul, ← Complex.ofReal_mul, exp_add_smul_one, ← Complex.exp_eq_exp_ℂ,
        ← Complex.ofReal_exp]
      change traceNorm ((Real.exp (t * k) : ℂ) •
        ((NormedSpace.exp ((t : ℂ) • D)) X : Matrix m m ℂ)) = _
      rw [traceNorm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hrow] at hn hnorm
    rw [hop, mul_add, Real.exp_add, mul_assoc, mul_assoc] at hnorm
    exact ⟨nonneg_of_mul_nonneg_right hn (Real.exp_pos _),
      le_of_mul_le_mul_left hnorm (Real.exp_pos _)⟩
  refine ⟨(hεBound 1 zero_lt_one).1, ?_⟩
  have hcont : Continuous fun ε : ℝ => Real.exp (t * ε) * (b * traceNorm X) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => Real.exp (t * ε) * (b * traceNorm X))
      (𝓝[Set.Ioi 0] 0) (𝓝 (b * traceNorm X)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  exact ge_of_tendsto hlim (Filter.Eventually.mono self_mem_nhdsWithin
    fun ε hε => (hεBound ε hε).2)

end
end PaperA.FiniteBlockMajorant
-/
-- P1 END PaperA.FiniteBlockMajorant

-- P1 SOURCE PaperA.NativeIncidence block
/-
module
public import PaperA.NativeChecks

/-! Convert the native cubical incidence identities to cardinalities of Pauli supports. -/

@[expose] public section
namespace PaperA.NativeIncidence

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.NativePauli PaperA.NativeChecks

/-- Recoding preserves a coefficient when the key is injective on the
support together with the queried cell. -/
theorem recode_apply_of_injective_on_insert_support
    {A B : Type*} (f : A → B) (c : Chain A) (a : A)
    (hinj : ∀ x ∈ insert a c.support, ∀ y ∈ insert a c.support,
      f x = f y → x = y) :
    (recode f c) (f a) = c a :=
  Finsupp.mapDomain_apply' (↑(insert a c.support) : Set A) c
    (fun _ hx => Finset.mem_insert_of_mem hx)
    (fun x hx y hy h => hinj x hx y hy h)
    (Finset.mem_insert_self a c.support)

theorem recode_mem_support_iff_of_injective_on_insert_support
    {A B : Type*} (f : A → B) (c : Chain A) (a : A)
    (hinj : ∀ x ∈ insert a c.support, ∀ y ∈ insert a c.support,
      f x = f y → x = y) :
    f a ∈ (recode f c).support ↔ a ∈ c.support := by
  simp only [Finsupp.mem_support_iff, recode_apply_of_injective_on_insert_support f c a hinj]

variable {L : ℕ} [NeZero L]

theorem dualEdgeCubeBoundary_support_iff (hL : 5 ≤ L)
    (e : Edge (Fin L)) (he : legalEdge e)
    (p : Face (Fin L)) (hp : legalFace p) :
    p ∈ (dualEdgeCubeBoundary e).support ↔
      e ∈ (boundaryFace ((PaperA.ThermalDynamics.dualToPhysicalFace hL).symm ⟨p, hp⟩).val).support := by
  simpa only [dualEdgeZSupport, Finset.mem_filter, Finset.mem_univ, true_and] using
    mem_dualEdgeZSupport_iff hL e he ⟨p, hp⟩

/-- The cube faces incident to the given primal edge. -/
def cubeBoundaryIncidentFaces (e : Edge (Fin L)) (c : FC L) : Finset (Face (Fin L)) :=
  c.support.filter fun p => e ∈ (boundaryFace p).support

omit [NeZero L] in
theorem edgeFaceIncidenceParity_eq_incident_card (e : Edge (Fin L)) (c : FC L) :
    edgeFaceIncidenceParity e c = (cubeBoundaryIncidentFaces e c).card := by
  unfold edgeFaceIncidenceParity cubeBoundaryIncidentFaces
  rw [← Finset.sum_filter]
  simp

/-- Forgetting the legality proof identifies the actual support intersection
with the cube faces incident to the primal edge. -/
def nativeCheckIntersectionEquiv (e d : Edge (Fin L)) :
    {p : PhysicalFace (L := L) // p ∈ primalEdgeXSupport e ∩ dualEdgeZSupport d} ≃
    {p : Face (Fin L) // p ∈ cubeBoundaryIncidentFaces e (dualEdgeCubeBoundary d)} where
  toFun p := ⟨p.val.val, by
    obtain ⟨hx, hz⟩ := Finset.mem_inter.mp p.property
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, (Finset.mem_filter.mp hx).2⟩⟩
  invFun p := by
    obtain ⟨hz, hx⟩ := Finset.mem_filter.mp p.property
    refine ⟨⟨p.val, dualEdgeCubeBoundary_valid d p.val hz⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

theorem nativeCheckIntersection_card (e d : Edge (Fin L)) :
    (primalEdgeXSupport e ∩ dualEdgeZSupport d).card =
      (cubeBoundaryIncidentFaces e (dualEdgeCubeBoundary d)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (nativeCheckIntersectionEquiv e d)

/-- The physical support intersection has even cardinality for every legal
cube label, as required by the Pauli-product commutation proof. -/
theorem nativeCheck_support_intersection_even (hL : 5 ≤ L)
    (e d : Edge (Fin L)) (hd : legalEdge d) :
    Even (primalEdgeXSupport e ∩ dualEdgeZSupport d).card := by
  rw [nativeCheckIntersection_card, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff,
    ← edgeFaceIncidenceParity_eq_incident_card]
  exact dualEdgeCube_overlap_even hL e d hd

end
end PaperA.NativeIncidence
-/
-- P1 END PaperA.NativeIncidence

-- P1 SOURCE PaperA.PairChain block
/-
module

public import PaperA.Incidence
public import PaperA.SyndromeTraceNorm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-! The physical pair-chain generator and its identification with the
coefficients of the Davies action on a fixed syndrome-difference block. -/

@[expose] public section
namespace PaperA.PairChain
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator symmDiff
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LocalAgreement
open PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.SyndromeSectors
open PaperA.SyndromeTraceNorm PaperA.TraceNorm

variable {L : ℕ} [NeZero L]

/-- The agreeing jump rate, including zero on the disagreeing labels. -/
def jumpRate (hL : 5 ≤ L) (w γ : ℝ) (δ s : Syndrome (L := L))
    (a : SingleFaceLabel L) : ℝ :=
  if agrees hL w a s δ then heatBathRate w γ (localCount hL a s) else 0

/-- The mean rate of a disagreeing label, including zero on agreeing labels. -/
def killingRate (hL : 5 ≤ L) (w γ : ℝ) (δ s : Syndrome (L := L))
    (a : SingleFaceLabel L) : ℝ :=
  if agrees hL w a s δ then 0 else
    (heatBathRate w γ (localCount hL a s) +
      heatBathRate w γ (localCount hL a (addSyndromes s δ))) / 2

/-- The total agreeing rate Γδ(s). -/
def jumpTotal (hL : 5 ≤ L) (w γ : ℝ) (δ s : Syndrome (L := L)) : ℝ :=
  ∑ a, jumpRate hL w γ δ s a

/-- The total killing rate κδ(s). -/
def killing (hL : 5 ≤ L) (w γ : ℝ) (δ s : Syndrome (L := L)) : ℝ :=
  ∑ a, killingRate hL w γ δ s a

/-- The coherent phase Δδ(s), including the scalar Lamb shift on each syndrome. -/
def phase (w : ℝ) (h : Syndrome (L := L) → ℝ) (δ s : Syndrome (L := L)) : ℝ :=
  w * ((syndromeChecks s).card - (syndromeChecks (addSyndromes s δ)).card) +
    h s - h (addSyndromes s δ)

/-- Off-diagonal transition rates in the row convention (source, target). -/
def transition (hL : 5 ≤ L) (w γ : ℝ) (δ s t : Syndrome (L := L)) : ℝ :=
  ∑ a : SingleFaceLabel L,
    if updateSyndrome hL a s = t then jumpRate hL w γ δ s a else 0

/-- The real matrix Gδ − diag(κδ), acting on functions of the starting state. -/
def killedGenerator (hL : 5 ≤ L) (w γ : ℝ) (δ : Syndrome (L := L)) :
    Matrix (Syndrome (L := L)) (Syndrome (L := L)) ℝ :=
  fun s t => transition hL w γ δ s t -
    if s = t then jumpTotal hL w γ δ s + killing hL w γ δ s else 0

/-- The matrix-exponential expression for the survival function in the paper. -/
def survival (hL : 5 ≤ L) (w γ : ℝ) (δ : Syndrome (L := L))
    (t : ℝ) (s : Syndrome (L := L)) : ℝ :=
  ∑ r, NormedSpace.exp (t • killedGenerator hL w γ δ) s r

theorem survival_zero (hL : 5 ≤ L) (w γ : ℝ) (δ s : Syndrome (L := L)) :
    survival hL w γ δ 0 s = 1 := by
  simp [survival, Matrix.one_apply]

theorem jumpRate_nonneg (hL : 5 ≤ L) (w γ : ℝ) (hγ : 0 ≤ γ)
    (δ s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    0 ≤ jumpRate hL w γ δ s a := by
  unfold jumpRate
  split
  · unfold heatBathRate
    positivity
  · exact le_rfl

theorem killing_nonneg (hL : 5 ≤ L) (w γ : ℝ) (hγ : 0 ≤ γ)
    (δ s : Syndrome (L := L)) : 0 ≤ killing hL w γ δ s := by
  apply Finset.sum_nonneg
  intro a _
  unfold killingRate
  split
  · exact le_rfl
  · unfold heatBathRate
    positivity

theorem update_ne_self (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    updateSyndrome hL a s ≠ s := by
  intro he
  have h := syndromeChecks_update hL a s
  rw [he, eq_comm, symmDiff_eq_left] at h
  have hc := couplingChecks_card hL a
  rw [h] at hc
  simp at hc

theorem update_injective_label (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    Function.Injective (fun a : SingleFaceLabel L => updateSyndrome hL a s) := by
  intro a b hab
  have he := congrArg syndromeChecks hab
  rw [syndromeChecks_update, syndromeChecks_update, symmDiff_right_inj,
    ← Incidence.nativeCoupling_boundary, ← Incidence.nativeCoupling_boundary,
    Finset.map_inj] at he
  apply (Incidence.nativeCouplingIndex_bijective hL).1
  by_contra hne
  have h := Incidence.couplingBoundary_inter_card_le_one (L := L) (by omega : 3 ≤ L) hne
  rw [he, Finset.inter_self, Incidence.couplingBoundary_card (by omega : 3 ≤ L)] at h
  omega

theorem transition_update (hL : 5 ≤ L) (w γ : ℝ) (δ s : Syndrome (L := L))
    (a : SingleFaceLabel L) :
    transition hL w γ δ s (updateSyndrome hL a s) = jumpRate hL w γ δ s a := by
  unfold transition
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    exact ite_eq_right ((update_injective_label hL s).ne hba)
  · simp

theorem killedGenerator_diagonal (hL : 5 ≤ L) (w γ : ℝ) (δ s : Syndrome (L := L)) :
    killedGenerator hL w γ δ s s = -(jumpTotal hL w γ δ s + killing hL w γ δ s) := by
  simp [killedGenerator, transition, update_ne_self]

theorem killedGenerator_offDiagonal_nonneg (hL : 5 ≤ L) (w γ : ℝ) (hγ : 0 ≤ γ)
    (δ s t : Syndrome (L := L)) (hst : s ≠ t) :
    0 ≤ killedGenerator hL w γ δ s t := by
  simp only [killedGenerator, hst, ite_false, sub_zero, transition]
  apply Finset.sum_nonneg
  intro a _
  split
  · exact jumpRate_nonneg hL w γ hγ δ s a
  · exact le_rfl

theorem killedGenerator_row_sum (hL : 5 ≤ L) (w γ : ℝ) (δ s : Syndrome (L := L)) :
    ∑ t, killedGenerator hL w γ δ s t = -killing hL w γ δ s := by
  have h : (∑ t, transition hL w γ δ s t) = jumpTotal hL w γ δ s := by
    unfold transition jumpTotal
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp
  simp [killedGenerator, Finset.sum_sub_distrib, h]

private theorem mean_eq_jump_add_killing (hL : 5 ≤ L) (w γ : ℝ)
    (δ s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    ((heatBathRate w γ (localCount hL a s) +
        heatBathRate w γ (localCount hL a (addSyndromes s δ))) / 2) =
      jumpRate hL w γ δ s a + killingRate hL w γ δ s a := by
  by_cases ha : agrees hL w a s δ
  · have he := congrArg (fun ω : ℝ => γ / (1 + Real.exp (-ω))) ha
    rw [nativeHeatBath_eq_localRate, nativeHeatBath_eq_localRate] at he
    rw [jumpRate, killingRate, ite_eq_left ha, ite_eq_left ha, ← he]
    ring
  · simp [jumpRate, killingRate, ha]

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The physical jump takes the entire input block to the pair-chain target. -/
theorem referenceCoupling_pairBlock (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (δ s : Syndrome (L := L)) (Y : RefOperator L R)
    (hl : referenceProjector R hL s * Y = Y)
    (hr : Y * referenceProjector R hL (addSyndromes s δ) = Y) :
    let C := referenceCoupling R a
    let Z := C * Y * Cᴴ
    let r := updateSyndrome hL a s
    referenceProjector R hL r * Z = Z ∧
      Z * referenceProjector R hL (addSyndromes r δ) = Z := by
  simpa only [update_preserves_difference hL a s δ] using
    coupling_block_supported hL a s (addSyndromes s δ) Y hl hr

/-- The first block identity in the proof of G.8, for all finite references. -/
theorem referenceDaviesGenerator_pairBlock (hL : 5 ≤ L) (w γ : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS) :
    ∃ h : Syndrome (L := L) → ℝ,
      (∀ s, HLS * nativeSyndromeProjector hL s = (h s : ℂ) • nativeSyndromeProjector hL s) ∧
      ∀ (δ s : Syndrome (L := L)) (Y : RefOperator L R),
        referenceProjector R hL s * Y * referenceProjector R hL (addSyndromes s δ) = Y →
        referenceDaviesGenerator hL (fun _ => w) (fun _ => w) HLS
            (fun _ ω => γ / (1 + Real.exp (-ω))) Y =
          (∑ a : SingleFaceLabel L, (jumpRate hL w γ δ s a : ℂ) •
            (referenceCoupling R a * Y * (referenceCoupling R a)ᴴ)) -
          ((↑(jumpTotal hL w γ δ s + killing hL w γ δ s) : ℂ) +
            Complex.I * (phase w h δ s : ℂ)) • Y := by
  obtain ⟨h, hLamb, hBlock, _⟩ :=
    daviesBlockReduction (R := R) hL (fun _ => w) (fun _ => w) HLS ha hs
      (fun _ ω => γ / (1 + Real.exp (-ω)))
  refine ⟨h, hLamb, fun δ s Y hY => ?_⟩
  rw [hBlock s (addSyndromes s δ) Y hY]
  have hphase : (syndromeEnergy (fun _ => w) (fun _ => w) s + h s) -
      (syndromeEnergy (fun _ => w) (fun _ => w) (addSyndromes s δ) + h (addSyndromes s δ)) =
      phase w h δ s := by
    rw [homogeneousEnergy, homogeneousEnergy, phase]
    ring
  unfold syndromeBlockAction
  dsimp only
  rw [hphase, Finset.sum_sub_distrib]
  have hjump (a : SingleFaceLabel L) :
      (if agrees hL w a s δ then
        ((γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a s)) : ℝ) : ℂ) •
          (referenceCoupling R a * Y * (referenceCoupling R a)ᴴ) else 0) =
        (jumpRate hL w γ δ s a : ℂ) • (referenceCoupling R a * Y * (referenceCoupling R a)ᴴ) := by
    rw [nativeHeatBath_eq_localRate, jumpRate]
    split <;> simp
  have hagrees (a : SingleFaceLabel L) :
      (bohrDrop hL (fun _ => w) (fun _ => w) a s =
        bohrDrop hL (fun _ => w) (fun _ => w) a (addSyndromes s δ)) =
      agrees hL w a s δ := rfl
  simp_rw [hagrees, hjump, nativeHeatBath_eq_localRate, mean_eq_jump_add_killing]
  simp only [jumpTotal, killing, ← Finset.sum_add_distrib, Complex.ofReal_sum,
    ← Finset.sum_smul, add_smul, neg_mul, neg_smul]
  abel

/-- The last step of G.8: a bound for each input block gives the same
bound for the full initial sector, with no factor from the block sum. -/
theorem sector_majorant_of_blockBounds (hL : 5 ≤ L) (δ : Syndrome (L := L))
    (F : RefOperator L R →ₗ[ℂ] RefOperator L R) (Y : RefOperator L R)
    (u : Syndrome (L := L) → ℝ) (M : ℝ) (hM : 0 ≤ M) (hu : ∀ s, u s ≤ M)
    (hF : ∀ s,
      let Z := referenceProjector R hL s * Y * referenceProjector R hL (addSyndromes s δ)
      traceNorm (F Z) ≤ u s * traceNorm Z) :
    traceNorm (F (sectorProjection hL δ Y)) ≤ M * traceNorm Y := by
  let Z (s : Syndrome (L := L)) :=
    referenceProjector R hL s * Y * referenceProjector R hL (addSyndromes s δ)
  change traceNorm (F (∑ s, Z s)) ≤ _
  rw [map_sum]
  calc
    traceNorm (∑ s, F (Z s)) ≤ ∑ s, traceNorm (F (Z s)) := traceNorm_sum_le _ _
    _ ≤ ∑ s, M * traceNorm (Z s) := by
      exact Finset.sum_le_sum fun s _ =>
        (hF s).trans (mul_le_mul_of_nonneg_right (hu s) (traceNorm_nonneg _))
    _ = M * ∑ s, traceNorm (Z s) := by rw [Finset.mul_sum]
    _ ≤ M * traceNorm Y :=
      mul_le_mul_of_nonneg_left (referenceSyndromeBlockTraceNorm_le hL δ Y) hM

end
end PaperA.PairChain
-/
-- P1 END PaperA.PairChain

-- P1 SOURCE PaperA.SectorMajorant block
/-
module

public import PaperA.PairChain
public import PaperA.FiniteBlockMajorant

/-! P1 Lemma G.8, for the physical Davies semigroup on every finite reference. -/

@[expose] public section
namespace PaperA.SectorMajorant
noncomputable section

open scoped BigOperators Classical Kronecker Matrix Matrix.Norms.Operator Nat
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LocalAgreement
open PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.SyndromeSectors
open PaperA.NativePauli
open PaperA.PairChain PaperA.FiniteBlockMajorant PaperA.TraceNorm

variable {L : ℕ} [NeZero L] {R : Type*} [Fintype R] [DecidableEq R]

set_option backward.isDefEq.respectTransparency false

def referenceHeatBathGenerator (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) :
    MatrixEnd (PhysicalConfig (L := L) × R) :=
  LinearMap.toContinuousLinearMap (show (PhysicalConfig (L := L) × R → _ → ℂ) →ₗ[ℂ] _ from
    referenceDaviesLinear hL (fun _ => w) (fun _ => w) HLS
      (fun _ ω => γ / (1 + Real.exp (-ω))))

def nativeHeatBathGenerator (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) :
    MatrixEnd (PhysicalConfig (L := L)) :=
  LinearMap.toContinuousLinearMap (show (PhysicalConfig (L := L) → _ → ℂ) →ₗ[ℂ] _ from
    nativeDaviesLinear hL (fun _ => w) (fun _ => w) HLS
      (fun _ ω => γ / (1 + Real.exp (-ω))))

/-- The time evolution of the reference extension of the heat-bath generator. -/
def referenceHeatBathEvolution (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (t : ℝ) :
    MatrixEnd (PhysicalConfig (L := L) × R) :=
  NormedSpace.exp ((t : ℂ) • referenceHeatBathGenerator hL w γ HLS)

/-- On each elementary tensor, the lifted semigroup acts on the system
matrix and leaves the reference matrix unchanged. -/
theorem referenceHeatBathEvolution_kronecker (hL : 5 ≤ L) (w γ : ℝ)
    (HLS : NativeOperator L) (t : ℝ) (A : NativeOperator L) (B : Matrix R R ℂ) :
    referenceHeatBathEvolution hL w γ HLS t (A ⊗ₖ B) =
      (Matrix.of (NormedSpace.exp ((t : ℂ) • nativeHeatBathGenerator hL w γ HLS) A)) ⊗ₖ B := by
  let T : (PhysicalConfig (L := L) → PhysicalConfig (L := L) → ℂ) →L[ℂ]
      (PhysicalConfig (L := L) × R → PhysicalConfig (L := L) × R → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => Matrix.of X ⊗ₖ B
        map_add' := fun X Y => Matrix.add_kronecker (Matrix.of X) (Matrix.of Y) B
        map_smul' := fun c X => Matrix.smul_kronecker c (Matrix.of X) B }
  let D := (t : ℂ) • nativeHeatBathGenerator hL w γ HLS
  let E := (t : ℂ) • referenceHeatBathGenerator (R := R) hL w γ HLS
  have hgen (X : PhysicalConfig (L := L) → _ → ℂ) :
      referenceHeatBathGenerator hL w γ HLS (T X) = T (nativeHeatBathGenerator hL w γ HLS X) := by
    change referenceDaviesLinear hL (fun _ => w) (fun _ => w) HLS
        (fun _ ω => γ / (1 + Real.exp (-ω))) (Matrix.of X ⊗ₖ B) =
      (nativeDaviesLinear hL (fun _ => w) (fun _ => w) HLS
        (fun _ ω => γ / (1 + Real.exp (-ω))) (Matrix.of X)) ⊗ₖ B
    rw [referenceDaviesLinear_apply, nativeDaviesLinear_apply]
    exact referenceDaviesGenerator_kronecker hL (fun _ => w) (fun _ => w) HLS _ _ B
  have hstep (X : PhysicalConfig (L := L) → _ → ℂ) : E (T X) = T (D X) := by
    simp only [E, D, smul_apply, hgen, map_smul]
  have hpow (n : ℕ) (X : PhysicalConfig (L := L) → _ → ℂ) :
      (E ^ n) (T X) = T ((D ^ n) X) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hstep]
  let evE : MatrixEnd (PhysicalConfig (L := L) × R) →L[ℂ] _ :=
    ContinuousLinearMap.apply ℂ _ (T A)
  let evD : MatrixEnd (PhysicalConfig (L := L)) →L[ℂ] _ :=
    ContinuousLinearMap.apply ℂ _ (show PhysicalConfig (L := L) → _ → ℂ from A)
  have he := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) E).mapL evE
  have hd := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) D).mapL (T.comp evD)
  change evE (NormedSpace.exp E) = (T.comp evD) (NormedSpace.exp D)
  apply he.unique
  convert hd using 1
  funext n
  change (((n ! : ℂ)⁻¹ • E ^ n) (T A)) = T (((n ! : ℂ)⁻¹ • D ^ n) A)
  simp only [smul_apply, hpow, map_smul]

theorem referenceHeatBathEvolution_pairBlock (hL : 5 ≤ L) (w γ : ℝ) (hγ : 0 ≤ γ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (δ s : Syndrome (L := L)) (t : ℝ) (ht : 0 ≤ t) (Y : RefOperator L R)
    (hl : referenceProjector R hL s * Y = Y)
    (hr : Y * referenceProjector R hL (addSyndromes s δ) = Y) :
    0 ≤ survival hL w γ δ t s ∧
      traceNorm (referenceHeatBathEvolution hL w γ HLS t Y) ≤
        survival hL w γ δ t s * traceNorm Y := by
  obtain ⟨h, _, hD⟩ := referenceDaviesGenerator_pairBlock (R := R) hL w γ HLS ha hs
  let inBlock (s : Syndrome (L := L)) (X : RefOperator L R) :=
    referenceProjector R hL s * X = X ∧
      X * referenceProjector R hL (addSyndromes s δ) = X
  let jump (_ : Syndrome (L := L)) (a : SingleFaceLabel L) (X : RefOperator L R) :=
    referenceCoupling R a * X * (referenceCoupling R a)ᴴ
  have hjump (r : Syndrome (L := L)) (a : SingleFaceLabel L) (X : RefOperator L R)
      (hX : inBlock r X) :
      inBlock (updateSyndrome hL a r) (jump r a X) ∧ traceNorm (jump r a X) ≤ traceNorm X := by
    refine ⟨referenceCoupling_pairBlock hL a δ r X hX.1 hX.2, ?_⟩
    let U : Matrix.unitaryGroup _ ℂ :=
      ⟨referenceCoupling R a, Matrix.mem_unitaryGroup_iff'.mpr (referenceCoupling_unitary a)⟩
    exact (traceNorm_unitary_conj U X).le
  let loss (r : Syndrome (L := L)) := jumpTotal hL w γ δ r + killing hL w γ δ r
  have hblock (r : Syndrome (L := L)) (X : RefOperator L R) (hX : inBlock r X) :
      referenceHeatBathGenerator hL w γ HLS X =
        (∑ a, (jumpRate hL w γ δ r a : ℂ) • jump r a X) -
        ((loss r : ℂ) + Complex.I * (phase w h δ r : ℂ)) • X := by
    change referenceDaviesLinear hL (fun _ => w) (fun _ => w) HLS
      (fun _ ω => γ / (1 + Real.exp (-ω))) X = _
    rw [referenceDaviesLinear_apply]
    exact hD δ r X (by rw [hX.1, hX.2])
  have hchain : rowGenerator (fun r a => updateSyndrome hL a r) (jumpRate hL w γ δ) loss =
      killedGenerator hL w γ δ := rfl
  have hbound := exponential_majorized (fun r a => updateSyndrome hL a r) (jumpRate hL w γ δ)
    loss (phase w h δ) (referenceHeatBathGenerator hL w γ HLS) inBlock jump
    (jumpRate_nonneg hL w γ hγ δ) hjump hblock t ht s Y ⟨hl, hr⟩
  dsimp only at hbound
  rw [hchain] at hbound
  exact hbound

/-- The initial-state maximum of the pair-chain survival function. -/
def maxSurvival (hL : 5 ≤ L) (w γ : ℝ) (δ : Syndrome (L := L)) (t : ℝ) : ℝ :=
  Finset.univ.sup' ⟨zeroSyndrome, Finset.mem_univ _⟩ (survival hL w γ δ t)

/-- The sector majorant of Lemma G.8 with the exact survival coefficient. -/
theorem sectorMajorant (hL : 5 ≤ L) (w γ : ℝ) (hγ : 0 ≤ γ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (δ : Syndrome (L := L)) (t : ℝ) (ht : 0 ≤ t) (Y : RefOperator L R) :
    traceNorm (referenceHeatBathEvolution hL w γ HLS t (sectorProjection hL δ Y)) ≤
      maxSurvival hL w γ δ t * traceNorm Y := by
  have hu (s : Syndrome (L := L)) : survival hL w γ δ t s ≤ maxSurvival hL w γ δ t :=
    Finset.le_sup' _ (Finset.mem_univ s)
  have h0 := (referenceHeatBathEvolution_pairBlock hL w γ hγ HLS ha hs δ zeroSyndrome
    t ht (0 : RefOperator L R) (by simp) (by simp)).1
  refine sector_majorant_of_blockBounds hL δ (referenceHeatBathEvolution hL w γ HLS t).toLinearMap
    Y (survival hL w γ δ t) (maxSurvival hL w γ δ t) (h0.trans (hu zeroSyndrome)) hu ?_
  intro s
  exact (referenceHeatBathEvolution_pairBlock hL w γ hγ HLS ha hs δ s t ht _
    (block_fixed hL s (addSyndromes s δ) Y).1 (block_fixed hL s (addSyndromes s δ) Y).2).2

end
end PaperA.SectorMajorant
-/
-- P1 END PaperA.SectorMajorant
