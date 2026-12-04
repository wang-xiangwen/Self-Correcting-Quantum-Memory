module

public import PaperA.NativeCriticalEncodingRowClosure

/-!
# O.2 · Critical loss for arbitrary encodings

Paper label: crit:cor:encoding.

Checked Lean declarations:
- `PaperA.NativeCriticalEncoding.native_critical_encoding_loss_cold_window`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.IsingCriticalFreeCubeRows block
/-
module

public import PaperA.IsingTorusInfraredBallEstimates
public import PaperA.NativeCriticalEncodingInfraredTransfer

/-! Transfer the two torus estimates into every free cube. The
subcritical periodic volume is allowed to grow first, and continuity
in each fixed free cube then permits the critical coupling. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.Ising.Xi PaperA.Cubical PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus
open PaperA.FK PaperA.FK.Torus PaperA.NativeCriticalEncoding

/-- Uniform amplitude for couplings in the upper half of the strictly
subcritical interval. -/
def criticalRowInfraredAmplitude : ℝ := plusCriticalCoupling⁻¹

theorem criticalRowInfraredAmplitude_pos : 0 < criticalRowInfraredAmplitude :=
  inv_pos.mpr plusCriticalCoupling_pos

private theorem box_difference_mem_supBall {R L : ℕ} [NeZero L]
    (hL : 5 ≤ L) (fit : 2*R+1 ≤ L) (u v : BoxVertex R) :
    (boxEmbedding hL fit).vertex v - (boxEmbedding hL fit).vertex u ∈ supBall 0 (2*R) := by
  apply mem_supBall.mpr
  intro j
  let a := (boxEmbedding hL fit).vertex u j
  let b := (boxEmbedding hL fit).vertex v j
  have ha : a.val < 2*R+1 := (u j).isLt
  have hb : b.val < 2*R+1 := (v j).isLt
  change cycleNorm ((b-a)-0) ≤ 2*R
  rw [sub_zero]
  by_cases order : a ≤ b
  · unfold cycleNorm
    refine (min_le_left _ _).trans ?_
    rw [Fin.sub_val_of_le order]
    omega
  · have eq : cycleNorm (b-a) = cycleNorm (a-b) := by
      rw [← neg_sub a b]
      simp [cycleNorm,min_comm]
    rw [eq]
    unfold cycleNorm
    refine (min_le_left _ _).trans ?_
    rw [Fin.sub_val_of_le (le_of_not_ge order)]
    omega

private theorem subcritical_free_cube_rows {K : ℝ}
    (hK : K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling)
    (R : ℕ) (hR : 0 < R) (u : BoxVertex R) :
    (∑ v, isingCorrelation (boxGraph R) (fun _ => K) u v) ≤
      infraredFirstRowConstant criticalRowInfraredAmplitude*(R : ℝ)^2 ∧
    (∑ v, isingCorrelation (boxGraph R) (fun _ => K) u v ^ 2) ≤
      infraredSquareRowConstant criticalRowInfraredAmplitude*Real.log ((R : ℝ)+1) := by
  let b := 2*R+1
  let tol : ℝ := 1/(b : ℝ)^2
  have bPos : 0 < (b : ℝ) := by dsimp [b]; positivity
  have tolPos : 0 < tol := by dsimp [tol]; positivity
  have Kpos : 0 < K := (div_nonneg plusCriticalCoupling_pos.le (by norm_num)).trans_lt hK.1
  obtain ⟨N₀,N₀_ready⟩ := eventually_atTop.mp (native_subcritical_normalized_zeroMode_eventually Kpos hK.2 tolPos)
  let m := N₀+1
  let N := 4*b*m
  let T := 2*N
  have hm : 0 < m := by dsimp [m]; omega
  have hNb : 4*b ≤ N := Nat.le_mul_of_pos_right _ hm
  have hNm : m ≤ N := Nat.le_mul_of_pos_left _ (by dsimp [b]; positivity)
  have size : 5 ≤ T := by dsimp [T,b] at *; omega
  let : NeZero T := ⟨by omega⟩
  have fit : 2*R+1 ≤ T := by dsimp [T,b] at *; omega
  have ready : N₀ ≤ N := by dsimp [m] at hNm; omega
  have mode : torusCorrelationFourier K (0 : AddChar (Vertex T) ℂ) /
      (Fintype.card (Vertex T) : ℝ) ≤ tol := (N₀_ready N ready size).2
  have mode' : torusFrequencyCorrelation K (0 : Vertex T) /
      (Fintype.card (Vertex T) : ℝ) ≤ tol := by
    simpa only [torusFrequencyCorrelation,torusFrequencyCharacter_zero] using mode
  have amp : (16*K)⁻¹ ≤ criticalRowInfraredAmplitude := by
    unfold criticalRowInfraredAmplitude
    apply (inv_le_inv₀ (show 0 < 16*K by positivity) plusCriticalCoupling_pos).mpr
    linarith only [hK.1,plusCriticalCoupling_pos]
  obtain ⟨first,square⟩ := native_auxiliary_torus_rows hR hm Kpos amp mode'
  let i := boxEmbedding size fit
  let move : BoxVertex R ↪ Vertex T := i.vertex.trans (translateVertex (-i.vertex u)).toEmbedding
  let g (v : BoxVertex R) := isingCorrelation (boxGraph R) (fun _ => K) u v
  have mapIn : (Finset.univ.map move) ⊆ supBall (0 : Vertex T) (2*R) := by
    intro w hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
    change i.vertex v + -i.vertex u ∈ supBall (0 : Vertex T) (2*R)
    rw [← sub_eq_add_neg]
    exact box_difference_mem_supBall size fit u v
  have g_nonneg (v : BoxVertex R) : 0 ≤ g v := by
    unfold g
    rw [isingCorrelation_eq_source _ _ (fun _ => Kpos.le)]
    exact sourceCorrelation_nonneg _ _ (fun _ => (native_xi_positive_tanh Kpos).le) _ _
  have compare (v : BoxVertex R) : g v ≤ torusSpatialCorrelation K (move v) := by
    unfold g torusSpatialCorrelation
    have mono : isingCorrelation (boxGraph R) (fun _ => K) u v ≤
        isingCorrelation (graph T) (fun _ => K) (i.vertex u) (i.vertex v) := by
      rw [isingCorrelation_eq_source _ _ (fun _ => Kpos.le),
        isingCorrelation_eq_source _ _ (fun _ => Kpos.le)]
      exact sourceCorrelation_le_embedding i (fun _ => Real.tanh K)
        (fun _ => ⟨(native_xi_positive_tanh Kpos).le,(Real.tanh_lt_one _).le⟩) _ _
    have shift := isingCorrelation_translation size Kpos.le (-i.vertex u) (i.vertex u) (i.vertex v)
    rw [add_neg_cancel] at shift
    exact mono.trans_eq shift.symm
  constructor
  · change (∑ v, g v) ≤ _
    exact (calc
      _ ≤ ∑ v, torusSpatialCorrelation K (move v) := Finset.sum_le_sum (fun v _ => compare v)
      _ = ∑ z ∈ Finset.univ.map move, torusSpatialCorrelation K z := (Finset.sum_map ..).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg mapIn
        (fun z _ _ => torusSpatialCorrelation_nonneg Kpos.le z)).trans first
  · change (∑ v, (g v)^2) ≤ _
    exact (calc
      _ ≤ ∑ v, (torusSpatialCorrelation K (move v))^2 := Finset.sum_le_sum (fun v _ =>
        pow_le_pow_left₀ (g_nonneg v) (compare v) 2)
      _ = ∑ z ∈ Finset.univ.map move, (torusSpatialCorrelation K z)^2 :=
        (Finset.sum_map Finset.univ move (fun z => (torusSpatialCorrelation K z)^2)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg mapIn (fun _ _ _ => sq_nonneg _)).trans square

/-- The uniform critical row estimates on the actual free boxes. They
are obtained from nonzero-mode infrared domination, suppression of the
subcritical zero mode, and finite-box continuity at criticality. -/
theorem native_critical_free_cube_rows (R : ℕ) (hR : 0 < R) (u : BoxVertex R) :
    (∑ v, cubeCorrelation (Real.tanh plusCriticalCoupling) R u v) ≤
      infraredFirstRowConstant criticalRowInfraredAmplitude*(R : ℝ)^2 ∧
    (∑ v, cubeCorrelation (Real.tanh plusCriticalCoupling) R u v ^ 2) ≤
      infraredSquareRowConstant criticalRowInfraredAmplitude*Real.log ((R : ℝ)+1) := by
  let G (K : ℝ) (v : BoxVertex R) := isingCorrelation (boxGraph R) (fun _ => K) u v
  let A := infraredFirstRowConstant criticalRowInfraredAmplitude*(R : ℝ)^2
  let B := infraredSquareRowConstant criticalRowInfraredAmplitude*Real.log ((R : ℝ)+1)
  have firstContinuous : Continuous (fun K : ℝ => ∑ v, G K v) :=
    continuous_finsetSum _ fun v _ => finite_isingCorrelation_continuous _ _ v
  have squareContinuous : Continuous (fun K : ℝ => ∑ v, (G K v)^2) :=
    continuous_finsetSum _ (fun v _ => (finite_isingCorrelation_continuous _ _ v).pow _)
  have half : plusCriticalCoupling/2 < plusCriticalCoupling := by
    linarith only [plusCriticalCoupling_pos]
  have near : ∀ᶠ K : ℝ in 𝓝[Set.Iio plusCriticalCoupling] plusCriticalCoupling,
      plusCriticalCoupling/2 < K :=
    (show 𝓝[Set.Iio plusCriticalCoupling] plusCriticalCoupling ≤ 𝓝 plusCriticalCoupling from
      nhdsWithin_le_nhds) (Ioi_mem_nhds half)
  have both : ∀ᶠ K : ℝ in 𝓝[Set.Iio plusCriticalCoupling] plusCriticalCoupling,
      (∑ v, G K v) ≤ A ∧ (∑ v, (G K v)^2) ≤ B := by
    filter_upwards [near,self_mem_nhdsWithin (a := plusCriticalCoupling)
      (s := Set.Iio plusCriticalCoupling)] with K K0 cold
    exact subcritical_free_cube_rows ⟨K0,cold⟩ R hR u
  have first := le_of_tendsto
    (firstContinuous.continuousWithinAt (x := plusCriticalCoupling) (s := Set.Iio plusCriticalCoupling))
    (both.mono fun _ h => h.1)
  have square := le_of_tendsto
    (squareContinuous.continuousWithinAt (x := plusCriticalCoupling) (s := Set.Iio plusCriticalCoupling))
    (both.mono fun _ h => h.2)
  have identify (v : BoxVertex R) : G plusCriticalCoupling v =
      cubeCorrelation (Real.tanh plusCriticalCoupling) R u v :=
    isingCorrelation_eq_source _ _ (fun _ => plusCriticalCoupling_pos.le) _ _
  exact ⟨by simpa only [identify] using first,by simpa only [identify] using square⟩

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingCriticalFreeCubeRows

-- P1 SOURCE PaperA.IsingFiniteFourierConvolution block
/-
module

public import PaperA.IsingFiniteFourierTransform

/-! Quadratic forms of translation-invariant kernels on a finite
abelian group. The formula includes the constant Fourier mode. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Fintype V]

private def finiteConvolution (g f : V → ℂ) (x : V) : ℂ :=
  ∑ y, g (x-y) * f y

private theorem finiteFourier_convolution (g f : V → ℂ) (ψ : AddChar V ℂ) :
    finiteFourier (finiteConvolution g f) ψ = finiteFourier g ψ * finiteFourier f ψ := by
  calc
    _ = ∑ y, ∑ x, g (x-y)*f y*conj (ψ x) := by
      simp only [finiteFourier,finiteConvolution,Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ y, finiteFourier g ψ * (f y * conj (ψ y)) := by
      apply Finset.sum_congr rfl
      intro y _
      have reindex := Equiv.sum_comp (Equiv.addRight y) (fun x => g (x-y)*f y*conj (ψ x))
      change (∑ x, g (x+y-y)*f y*conj (ψ (x+y))) = _ at reindex
      rw [← reindex,finiteFourier,Finset.sum_mul]
      simp only [add_sub_cancel_right,ψ.map_add_eq_mul,map_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [show finiteFourier f ψ = ∑ y, f y * conj (ψ y) from rfl,Finset.mul_sum]

/-- The diagonal Fourier formula for the real test quadratic form of a
possibly complex convolution kernel. -/
theorem finiteFourier_real_test_quadratic (g : V → ℂ) (f : V → ℝ) :
    (∑ x, ∑ y, (f x : ℂ) * (f y : ℂ) * g (x-y)) =
      (Fintype.card V : ℂ)⁻¹ * ∑ ψ,
        finiteFourier g ψ * (‖finiteFourier (fun v => (f v : ℂ)) ψ‖^2 : ℝ) := by
  let f' (x : V) : ℂ := f x
  have pair := finiteFourier_pairing (finiteConvolution g f') f'
  simp only [finiteFourier_convolution,mul_assoc,Complex.mul_conj'] at pair
  have cardNZ : (Fintype.card V : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  change _ = (Fintype.card V : ℂ)⁻¹ * ∑ ψ, finiteFourier g ψ * (‖finiteFourier f' ψ‖^2 : ℝ)
  simp only [Complex.ofReal_pow]
  rw [pair,← mul_assoc,inv_mul_cancel₀ cardNZ,one_mul]
  simp only [finiteConvolution,Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    simp only [f',Complex.conj_ofReal]
    ring

/-- The magnitude of a Fourier coefficient of a nonnegative test
function is bounded by the mass of the test function. -/
theorem finiteFourier_real_nonnegative_norm_le (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    (ψ : AddChar V ℂ) :
    ‖finiteFourier (fun v => (f v : ℂ)) ψ‖ ≤ ∑ v, f v := by
  unfold finiteFourier
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro v _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hf v),Complex.norm_conj,ψ.norm_apply,mul_one]

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingFiniteFourierConvolution

-- P1 SOURCE PaperA.IsingFiniteFourierTransform block
/-
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Unnormalized finite Fourier transform and normalized inversion.
The group is arbitrary because the estimates use the same transform on
the native periodic lattice and on spatial test functions. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- Fourier coefficients with the complex character conjugated. -/
def finiteFourier (f : V → ℂ) (ψ : AddChar V ℂ) : ℂ :=
  ∑ v, f v * conj (ψ v)

/-- Synthesis from unnormalized Fourier coefficients. -/
def finiteFourierInverse (a : AddChar V ℂ → ℂ) (v : V) : ℂ :=
  (Fintype.card V : ℂ)⁻¹ * ∑ ψ, a ψ * ψ v

private theorem finiteFourier_unscaled_inversion (f : V → ℂ) (v : V) :
    (∑ ψ, finiteFourier f ψ * ψ v) = (Fintype.card V : ℂ) * f v := by
  calc
    _ = ∑ ψ : AddChar V ℂ, ∑ u, f u * ψ (v-u) := by
      unfold finiteFourier
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun u _ => ?_
      rw [sub_eq_add_neg,ψ.map_add_eq_mul,ψ.map_neg_eq_conj]
      ring
    _ = ∑ u, f u * ∑ ψ : AddChar V ℂ, ψ (v-u) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [AddChar.sum_apply_eq_ite,sub_eq_zero,mul_ite,mul_zero]
      rw [Finset.sum_eq_single v]
      · simp [mul_comm]
      · intro u _ hu
        simp [Ne.symm hu]
      · simp

theorem finiteFourierInverse_apply_fourier (f : V → ℂ) (v : V) :
    finiteFourierInverse (finiteFourier f) v = f v := by
  unfold finiteFourierInverse
  rw [finiteFourier_unscaled_inversion,← mul_assoc,inv_mul_cancel₀,one_mul]
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)

private theorem character_pair_sum (ψ χ : AddChar V ℂ) :
    (∑ v, ψ v * conj (χ v)) = if ψ = χ then (Fintype.card V : ℂ) else 0 := by
  have values (v : V) : ψ v * conj (χ v) = (ψ-χ) v := by
    rw [AddChar.sub_apply,AddChar.map_neg_eq_conj]
  simp only [values,AddChar.sum_eq_ite,sub_eq_zero]

theorem finiteFourier_apply_inverse (a : AddChar V ℂ → ℂ) (χ : AddChar V ℂ) :
    finiteFourier (finiteFourierInverse a) χ = a χ := by
  have cardNZ : (Fintype.card V : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  calc
    _ = (Fintype.card V : ℂ)⁻¹ * ∑ v, ∑ ψ, a ψ * (ψ v * conj (χ v)) := by
      unfold finiteFourier finiteFourierInverse
      simp only [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ψ _ => by ring
    _ = (Fintype.card V : ℂ)⁻¹ * ∑ ψ, a ψ * ∑ v, ψ v * conj (χ v) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [character_pair_sum,mul_ite,mul_zero]
      rw [Finset.sum_eq_single χ]
      · simp only [ite_true, mul_left_comm _ (a χ), inv_mul_cancel₀ cardNZ,mul_one]
      · intro ψ _ hψ
        simp [hψ]
      · simp

theorem finiteFourier_pairing (f g : V → ℂ) :
    (∑ ψ, finiteFourier f ψ * conj (finiteFourier g ψ)) =
      (Fintype.card V : ℂ) * ∑ v, f v * conj (g v) := by
  calc
    _ = ∑ ψ : AddChar V ℂ, ∑ v, conj (g v) * (finiteFourier f ψ * ψ v) := by
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [show finiteFourier g ψ = ∑ v, g v * conj (ψ v) from rfl, map_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [map_mul,starRingEnd_self_apply]; ring
    _ = ∑ v, conj (g v) * ∑ ψ, finiteFourier f ψ * ψ v := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [finiteFourier_unscaled_inversion,Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring

/-- Parseval for this normalization, with no omission of the zero mode. -/
theorem finiteFourier_parseval (f : V → ℂ) :
    (∑ ψ, ‖finiteFourier f ψ‖ ^ 2) = (Fintype.card V : ℝ) * ∑ v, ‖f v‖ ^ 2 := by
  have h := finiteFourier_pairing f f
  simp only [Complex.mul_conj'] at h
  exact_mod_cast h

theorem finiteFourierInverse_parseval (a : AddChar V ℂ → ℂ) :
    (∑ v, ‖finiteFourierInverse a v‖ ^ 2) =
      (∑ ψ, ‖a ψ‖ ^ 2) / (Fintype.card V : ℝ) := by
  have equality := finiteFourier_parseval (finiteFourierInverse a)
  simp only [finiteFourier_apply_inverse] at equality
  have pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos (α := V))
  exact (eq_div_iff pos.ne').mpr (by rw [mul_comm]; exact equality.symm)

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingFiniteFourierTransform

-- P1 SOURCE PaperA.IsingGaussianDomination block
/-
module

public import PaperA.IsingGaussianReflectionCut

/-! Gaussian domination on finite Ising graphs that admit bond-plane
reflections. The maximization uses only the finite set of field values
already present in the input perturbation. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical
open PaperA.FK

variable {V E H B C : Type*} [Fintype V] [Fintype E]

private def unequalBonds (G : Graph V E) (h : V → ℝ) : ℕ :=
  ∑ e, if h (G.src e) = h (G.dst e) then 0 else 1

namespace ReflectionCut

variable {G : Graph V E} (D : ReflectionCut G H B C) [Fintype B] [Fintype C]

private def unequalHalf (h : H → ℝ) : ℕ :=
  ∑ b, if h (D.src b) = h (D.dst b) then 0 else 1

private def unequalCut (h : V → ℝ) : ℕ :=
  ∑ c, if D.left h (D.contact c) = D.right h (D.contact c) then 0 else 1

omit [Fintype V] in
private theorem unequalBonds_split (h : V → ℝ) :
    unequalBonds G h = D.unequalHalf (D.left h) + D.unequalHalf (D.right h) + D.unequalCut h := by
  unfold unequalBonds
  rw [← Equiv.sum_comp D.bond]
  simp only [Fintype.sum_sum_type,add_assoc]
  congr 1
  · unfold unequalHalf left
    apply Finset.sum_congr rfl
    intro b _
    rcases D.leftEnds b with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · rw [hs,hd]
    · rw [hs,hd]
      by_cases eq : h (D.vertex (.inl (D.src b))) = h (D.vertex (.inl (D.dst b)))
      · rw [ite_eq_left eq.symm,ite_eq_left eq]
      · rw [ite_eq_right (Ne.symm eq),ite_eq_right eq]
  · congr 1
    · unfold unequalHalf right
      apply Finset.sum_congr rfl
      intro b _
      rcases D.rightEnds b with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · rw [hs,hd]
      · rw [hs,hd]
        by_cases eq : h (D.vertex (.inr (D.src b))) = h (D.vertex (.inr (D.dst b)))
        · rw [ite_eq_left eq.symm,ite_eq_left eq]
        · rw [ite_eq_right (Ne.symm eq),ite_eq_right eq]
    · unfold unequalCut left right
      apply Finset.sum_congr rfl
      intro c _
      rcases D.crossEnds c with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · rw [hs,hd]
      · rw [hs,hd]
        by_cases eq : h (D.vertex (.inl (D.contact c))) = h (D.vertex (.inr (D.contact c)))
        · rw [ite_eq_left eq.symm,ite_eq_left eq]
        · rw [ite_eq_right (Ne.symm eq),ite_eq_right eq]

omit [Fintype V] in
private theorem unequalBonds_copy (h : H → ℝ) :
    unequalBonds G (D.copy h) = 2 * D.unequalHalf h := by
  rw [D.unequalBonds_split,D.left_copy,D.right_copy]
  have zero : D.unequalCut (D.copy h) = 0 := by
    simp [unequalCut]
  omega

omit [Fintype V] in
/-- If the perturbation differs across a cut bond, at least one reflected
field has strictly fewer unequal bonds. -/
private theorem one_copy_has_fewer_unequal (h : V → ℝ) (c : C)
    (diff : h (G.src (D.bond (.inr (.inr c)))) ≠ h (G.dst (D.bond (.inr (.inr c))))) :
    unequalBonds G (D.copy (D.left h)) < unequalBonds G h ∨
      unequalBonds G (D.copy (D.right h)) < unequalBonds G h := by
  have hd : D.left h (D.contact c) ≠ D.right h (D.contact c) := by
    intro eq
    apply diff
    rcases D.crossEnds c with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · rw [hs,ht]
      exact eq
    · rw [hs,ht]
      exact eq.symm
  have cutPos : 0 < D.unequalCut h := by
    unfold unequalCut
    apply lt_of_lt_of_le (Nat.zero_lt_succ 0)
    simpa only [ite_eq_right hd] using
      (Finset.single_le_sum (f := fun z => if D.left h (D.contact z) = D.right h (D.contact z)
        then (0 : ℕ) else 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
  rw [D.unequalBonds_copy,D.unequalBonds_copy,D.unequalBonds_split]
  omega

end ReflectionCut

private theorem partition_eq_zero_shift_of_equal_bonds (G : Graph V E) (k : ℝ) (h : V → ℝ)
    (same : ∀ e, h (G.src e) = h (G.dst e)) :
    perturbedIsingPartition G k h = perturbedIsingPartition G k 0 := by
  unfold perturbedIsingPartition
  apply Finset.sum_congr rfl
  intro s _
  congr 2
  unfold perturbedBondEnergy
  apply Finset.sum_congr rfl
  intro e _
  simp only [same e,Pi.zero_apply,add_zero]
  ring

/-- Gaussian domination when each bond can be placed in a reflection cut.
Both mirrored fields use values of the original field. Maximizing over
those values makes it possible to choose a maximizer with the fewest
unequal bonds, which must have zero perturbation on every bond. -/
theorem perturbedIsingPartition_le_zero_of_reflectable (G : Graph V E)
    {H B C : E → Type*} [∀ e, Fintype (H e)] [∀ e, Fintype (B e)] [∀ e, Fintype (C e)]
    (cut : ∀ e, ReflectionCut G (H e) (B e) (C e))
    (crosses : ∀ e, ∃ c : C e, (cut e).bond (.inr (.inr c)) = e)
    {k : ℝ} (hk : 0 ≤ k) (h : V → ℝ) :
    perturbedIsingPartition G k h ≤ perturbedIsingPartition G k 0 := by
  let values := Finset.univ.image h
  let value (x : V → ↥values) : V → ℝ := fun v => (x v).val
  let initial : V → ↥values := fun v => ⟨h v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  let score (x : V → ↥values) := perturbedIsingPartition G k (value x)
  let penalty (x : V → ↥values) := unequalBonds G (value x)
  obtain ⟨m,_,greatest⟩ := Finset.exists_max_image (Finset.univ : Finset (V → ↥values)) score
    ⟨initial,Finset.mem_univ _⟩
  let winners := (Finset.univ : Finset (V → ↥values)).filter (fun x => score x = score m)
  have mWins : m ∈ winners := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  obtain ⟨opt,hopt,least⟩ := Finset.exists_min_image winners penalty ⟨m,mWins⟩
  have bestEq : score opt = score m := (Finset.mem_filter.mp hopt).2
  have best (x : V → ↥values) : score x ≤ score opt := (greatest x (Finset.mem_univ _)).trans_eq bestEq.symm
  have holds (e : E) : value opt (G.src e) = value opt (G.dst e) := by
    by_contra diff
    obtain ⟨c,hc⟩ := crosses e
    let D := cut e
    let l := D.copy (D.left opt)
    let r := D.copy (D.right opt)
    have lVal : value l = D.copy (D.left (value opt)) := D.map_copy Subtype.val (D.left opt)
    have rVal : value r = D.copy (D.right (value opt)) := D.map_copy Subtype.val (D.right opt)
    have sq : (score opt)^2 ≤ score l * score r := by
      unfold score
      rw [lVal,rVal]
      exact D.partition_sq_le_reflected k hk (value opt)
    have p (x : V → ↥values) : 0 < score x := perturbedIsingPartition_pos _ _ _
    have lWins : score l = score opt := by
      apply le_antisymm (best l)
      by_contra! h
      have strict : score l * score r < score opt * score opt :=
        (mul_lt_mul_of_pos_right h (p r)).trans_le
          (mul_le_mul_of_nonneg_left (best r) (p opt).le)
      exact (not_lt_of_ge sq) (by simpa only [pow_two] using strict)
    have rWins : score r = score opt := by
      rw [lWins] at sq
      exact le_antisymm (best r) ((mul_le_mul_iff_right₀ (p opt)).mp (by simpa only [pow_two] using sq))
    have lessL := least l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lWins.trans bestEq⟩)
    have lessR := least r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rWins.trans bestEq⟩)
    have diff' : value opt (G.src (D.bond (.inr (.inr c)))) ≠
        value opt (G.dst (D.bond (.inr (.inr c)))) := by rw [show D.bond (.inr (.inr c)) = e from hc]; exact diff
    have smaller := D.one_copy_has_fewer_unequal (value opt) c diff'
    unfold penalty at lessL lessR
    rw [lVal] at lessL
    rw [rVal] at lessR
    exact smaller.elim (not_lt_of_ge lessL) (not_lt_of_ge lessR)
  have same := partition_eq_zero_shift_of_equal_bonds G k (value opt) holds
  exact (best initial).trans_eq same

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingGaussianDomination

-- P1 SOURCE PaperA.IsingGaussianReflectionCut block
/-
module

public import PaperA.IsingGaussianReflectionKernel
public import PaperA.IsingSpinBond

/-! Reflection across a cut of a finite Ising graph. Each cut bond
joins a site to its mirror image, with the original bond multiplicities
retained. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical
open PaperA.FK

variable {V E H B C : Type*}

/-- Orientation is irrelevant to the squared bond differences and to
the bond count used in the reflection argument. -/
def GraphBondEnds (G : Graph V E) (e : E) (u v : V) : Prop :=
  (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

/-- A cut identifies the two half graphs and indexes every cross bond
by its matched reflected site. -/
structure ReflectionCut (G : Graph V E) (H B C : Type*) where
  vertex : H ⊕ H ≃ V
  bond : B ⊕ (B ⊕ C) ≃ E
  src : B → H
  dst : B → H
  contact : C → H
  leftEnds : ∀ b, GraphBondEnds G (bond (.inl b))
    (vertex (.inl (src b))) (vertex (.inl (dst b)))
  rightEnds : ∀ b, GraphBondEnds G (bond (.inr (.inl b)))
    (vertex (.inr (src b))) (vertex (.inr (dst b)))
  crossEnds : ∀ c, GraphBondEnds G (bond (.inr (.inr c)))
    (vertex (.inl (contact c))) (vertex (.inr (contact c)))

/-- The squared differences of the perturbed spins, with every original
bond counted once. -/
def perturbedBondEnergy [Fintype E] (G : Graph V E) (x : V → ℝ) : ℝ :=
  ∑ e, (x (G.src e) - x (G.dst e))^2

/-- Ising partition function after adding a real field to each spin
before forming the squared gradients. At zero field the bond weights
are the standard Ising weights up to a common factor. -/
def perturbedIsingPartition [Fintype V] [Fintype E] (G : Graph V E) (k : ℝ) (h : V → ℝ) : ℝ :=
  ∑ s : Bits V, Real.exp (-k * perturbedBondEnergy G (fun v => spinSign (s v) + h v))

theorem perturbedIsingPartition_pos [Fintype V] [Fintype E] (G : Graph V E) (k : ℝ) (h : V → ℝ) :
    0 < perturbedIsingPartition G k h := by
  unfold perturbedIsingPartition
  apply Finset.sum_pos
  · intro s _
    exact Real.exp_pos _
  · exact ⟨0,Finset.mem_univ _⟩

namespace ReflectionCut

variable {G : Graph V E} (D : ReflectionCut G H B C)

def left {A : Type*} (h : V → A) : H → A := fun u => h (D.vertex (.inl u))

def right {A : Type*} (h : V → A) : H → A := fun u => h (D.vertex (.inr u))

/-- Copy the value at each site of one half to its mirror partner. -/
def copy {A : Type*} (h : H → A) : V → A := (Sum.elim h h) ∘ D.vertex.symm

@[simp] theorem left_copy {A : Type*} (h : H → A) : D.left (D.copy h) = h := by
  funext u
  simp [left,copy]

@[simp] theorem right_copy {A : Type*} (h : H → A) : D.right (D.copy h) = h := by
  funext u
  simp [right,copy]

theorem map_copy {A A' : Type*} (f : A → A') (h : H → A) :
    f ∘ D.copy h = D.copy (f ∘ h) := by
  funext v
  change f (Sum.elim h h (D.vertex.symm v)) = Sum.elim (f ∘ h) (f ∘ h) (D.vertex.symm v)
  cases D.vertex.symm v <;> rfl

def joinSpins (s t : Bits H) : Bits V := (Sum.elim s t) ∘ D.vertex.symm

@[simp] theorem joinSpins_left (s t : Bits H) (u : H) :
    D.joinSpins s t (D.vertex (.inl u)) = s u := by simp [joinSpins]

@[simp] theorem joinSpins_right (s t : Bits H) (u : H) :
    D.joinSpins s t (D.vertex (.inr u)) = t u := by simp [joinSpins]

private def spinEquiv : Bits H × Bits H ≃ Bits V where
  toFun p := D.joinSpins p.1 p.2
  invFun s := (fun u => s (D.vertex (.inl u)), fun u => s (D.vertex (.inr u)))
  left_inv p := by
    apply Prod.ext <;> funext u <;> simp
  right_inv s := by
    funext v
    obtain ⟨v,rfl⟩ := D.vertex.surjective v
    cases v <;> simp

variable [Fintype V] [Fintype E] [Fintype H] [Fintype B] [Fintype C]

private def halfEnergy (x : H → ℝ) : ℝ := ∑ b, (x (D.src b) - x (D.dst b))^2

omit [Fintype V] [Fintype H] in
private theorem bondEnergy_split (x : V → ℝ) :
    perturbedBondEnergy G x = D.halfEnergy (D.left x) + D.halfEnergy (D.right x) +
      (∑ c, (D.left x (D.contact c) - D.right x (D.contact c))^2) := by
  unfold perturbedBondEnergy
  rw [← Equiv.sum_comp D.bond]
  simp only [Fintype.sum_sum_type,add_assoc]
  congr 1
  · unfold halfEnergy left
    apply Finset.sum_congr rfl
    intro b _
    rcases D.leftEnds b with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · rw [hs,hd]
    · rw [hs,hd]; ring
  · congr 1
    · unfold halfEnergy right
      apply Finset.sum_congr rfl
      intro b _
      rcases D.rightEnds b with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · rw [hs,hd]
      · rw [hs,hd]; ring
    · unfold left right
      apply Finset.sum_congr rfl
      intro c _
      rcases D.crossEnds c with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · rw [hs,hd]
      · rw [hs,hd]; ring

private def halfWeight (k : ℝ) (h : H → ℝ) (s : Bits H) : ℝ :=
  Real.exp (-k * D.halfEnergy (fun u => spinSign (s u) + h u))

private def cutValues (h : H → ℝ) (s : Bits H) (c : C) : ℝ :=
  spinSign (s (D.contact c)) + h (D.contact c)

private theorem partition_split (k : ℝ) (h : V → ℝ) :
    perturbedIsingPartition G k h =
      cutSum k (D.cutValues (D.left h)) (D.cutValues (D.right h))
        (D.halfWeight k (D.left h)) (D.halfWeight k (D.right h)) := by
  unfold perturbedIsingPartition cutSum
  rw [← Equiv.sum_comp D.spinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  change Real.exp (-k * perturbedBondEnergy G (fun u => spinSign (D.joinSpins s t u) + h u)) = _
  rw [D.bondEnergy_split]
  have left_field :
      D.left (fun u => spinSign (D.joinSpins s t u) + h u) =
        (fun u => spinSign (s u) + D.left h u) := by
    funext u
    simp [left]
  have right_field :
      D.right (fun u => spinSign (D.joinSpins s t u) + h u) =
        (fun u => spinSign (t u) + D.right h u) := by
    funext u
    simp [right]
  rw [left_field,right_field]
  unfold cutValues halfWeight cutKernel
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

/-- Reflection inequality for the native graph partition, including
the weights of the internal bonds of both halves. -/
theorem partition_sq_le_reflected (k : ℝ) (hk : 0 ≤ k) (h : V → ℝ) :
    (perturbedIsingPartition G k h)^2 ≤
      perturbedIsingPartition G k (D.copy (D.left h)) *
        perturbedIsingPartition G k (D.copy (D.right h)) := by
  rw [D.partition_split k h,D.partition_split k (D.copy (D.left h)),
    D.partition_split k (D.copy (D.right h))]
  simp only [D.left_copy,D.right_copy]
  exact cutSum_sq_le hk _ _ _ _

end ReflectionCut
end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingGaussianReflectionCut

-- P1 SOURCE PaperA.IsingGaussianReflectionKernel block
/-
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-! The finite Gaussian reflection inequality used in the proof of
Gaussian domination. Spins and perturbations enter through the real
values at the two ends of each bond crossing the reflection plane. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical Nat

variable {I S T : Type*} [Fintype I] [Fintype S] [Fintype T]

private def dot (x y : I → ℝ) : ℝ := ∑ i, x i * y i

private theorem dot_moment_nonneg (v : S → I → ℝ) (f : S → ℝ) (n : ℕ) :
    0 ≤ ∑ s, ∑ t, (f s * f t) * (dot (v s) (v t))^n := by
  induction n generalizing f with
  | zero =>
    simpa only [pow_zero,mul_one,← Finset.mul_sum,← Finset.sum_mul] using
      (mul_self_nonneg (∑ s, f s))
  | succ n ih =>
    have step :
        (∑ s, ∑ t, (f s*f t) * (dot (v s) (v t))^(n+1)) =
          ∑ i : I, ∑ s, ∑ t,
            ((f s*v s i)*(f t*v t i)) * (dot (v s) (v t))^n := by
      calc
        _ = ∑ s, ∑ t, ∑ i : I, (f s*f t) * (dot (v s) (v t))^n * (v s i*v t i) := by
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          rw [pow_succ,← mul_assoc]
          change _ * (∑ i, v s i * v t i) = _
          rw [Finset.mul_sum]
        _ = ∑ i : I, ∑ s, ∑ t, (f s*f t) * (dot (v s) (v t))^n * (v s i*v t i) := by
          simp_rw [Finset.sum_comm (f := fun t i => (f _ * f t) * (dot (v _) (v t))^n * (v _ i*v t i))]
          rw [Finset.sum_comm]
        _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
          exact Finset.sum_congr rfl fun t _ => by ring
    rw [step]
    exact Finset.sum_nonneg fun i _ => ih (fun s => f s*v s i)

private theorem exponential_dot_quadratic_nonneg (v : S → I → ℝ)
    (f : S → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ ∑ s, ∑ t, (f s*f t) * Real.exp (k * dot (v s) (v t)) := by
  have series (s t : S) :
      HasSum (fun n : ℕ => (f s*f t) * (((n ! : ℝ)⁻¹ * k^n) * (dot (v s) (v t))^n))
        ((f s*f t) * Real.exp (k*dot (v s) (v t))) := by
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (k*dot (v s) (v t))
    rw [← Real.exp_eq_exp_ℝ] at hs
    simpa only [smul_eq_mul,mul_pow,mul_assoc] using hs.mul_left (f s*f t)
  have summation : HasSum
      (fun n : ℕ => ∑ s, ∑ t, (f s*f t) * (((n ! : ℝ)⁻¹ * k^n) * (dot (v s) (v t))^n))
      (∑ s, ∑ t, (f s*f t) * Real.exp (k * dot (v s) (v t))) :=
    hasSum_sum (fun s _ => hasSum_sum (fun t _ => series s t))
  rw [← summation.tsum_eq]
  apply tsum_nonneg
  intro n
  have expand : (∑ s, ∑ t, (f s*f t) * (((n ! : ℝ)⁻¹ * k^n) * (dot (v s) (v t))^n)) =
      ((n ! : ℝ)⁻¹*k^n) * (∑ s, ∑ t, (f s*f t) * (dot (v s) (v t))^n) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  rw [expand]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg hk _))
    (dot_moment_nonneg v f n)

/-- A cut bond contributes the Gaussian of the difference of the two
perturbed spin values. -/
def cutKernel (k : ℝ) (x y : I → ℝ) : ℝ :=
  Real.exp (-k * ∑ i, (x i - y i)^2)

private theorem cutKernel_symm (k : ℝ) (x y : I → ℝ) :
    cutKernel k x y = cutKernel k y x := by
  unfold cutKernel
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The finite bilinear partition sum for two half systems, with each
copy indexed by its own spin configurations. -/
def cutSum (k : ℝ) (v : S → I → ℝ) (u : T → I → ℝ)
    (f : S → ℝ) (g : T → ℝ) : ℝ :=
  ∑ s, ∑ t, (f s*g t) * cutKernel k (v s) (u t)

private theorem cutKernel_factor (k : ℝ) (x y : I → ℝ) :
    cutKernel k x y =
      (Real.exp (-k * ∑ i, (x i)^2) * Real.exp (-k * ∑ i, (y i)^2)) *
        Real.exp (2*k*dot x y) := by
  unfold cutKernel dot
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  have square :
      (∑ i, (x i - y i)^2) = (∑ i, (x i)^2) + (∑ i, (y i)^2) - 2 * ∑ i, x i*y i := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [square]
  ring

theorem cutSum_quadratic_nonneg {k : ℝ} (hk : 0 ≤ k) (v : S → I → ℝ) (f : S → ℝ) :
    0 ≤ cutSum k v v f f := by
  let g (s : S) := f s * Real.exp (-k * ∑ i, (v s i)^2)
  have h := exponential_dot_quadratic_nonneg v g (show 0 ≤ 2*k by positivity)
  have eq : cutSum k v v f f = ∑ s, ∑ t, (g s*g t) * Real.exp (2*k*dot (v s) (v t)) := by
    unfold cutSum
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [cutKernel_factor]
    dsimp only [g]
    ring
  exact eq ▸ h

theorem cutSum_comm (k : ℝ) (v : S → I → ℝ) (u : T → I → ℝ)
    (f : S → ℝ) (g : T → ℝ) : cutSum k v u f g = cutSum k u v g f := by
  unfold cutSum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by
    rw [mul_comm (f s),cutKernel_symm]

private theorem cutSum_scale_left (k a : ℝ) (v : S → I → ℝ) (u : T → I → ℝ)
    (f : S → ℝ) (g : T → ℝ) : cutSum k v u (fun s => a*f s) g = a * cutSum k v u f g := by
  simp only [cutSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

private theorem cutSum_scale_right (k a : ℝ) (v : S → I → ℝ) (u : T → I → ℝ)
    (f : S → ℝ) (g : T → ℝ) : cutSum k v u f (fun t => a*g t) = a * cutSum k v u f g := by
  rw [cutSum_comm,cutSum_scale_left,cutSum_comm k u v g f]

private theorem cutSum_join (k : ℝ) (v : S → I → ℝ) (u : T → I → ℝ)
    (f : S → ℝ) (g : T → ℝ) :
    cutSum k (Sum.elim v u) (Sum.elim v u) (Sum.elim f g) (Sum.elim f g) =
      cutSum k v v f f + cutSum k v u f g + (cutSum k u v g f + cutSum k u u g g) := by
  simp only [cutSum,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
  ac_rfl

/-- Reflection Cauchy–Schwarz for the cut-bond factor. The matched
internal weights can be arbitrary real functions of the half systems. -/
theorem cutSum_sq_le {k : ℝ} (hk : 0 ≤ k) (v : S → I → ℝ) (u : T → I → ℝ)
    (f : S → ℝ) (g : T → ℝ) :
    (cutSum k v u f g)^2 ≤ cutSum k v v f f * cutSum k u u g g := by
  have quadratic (r : ℝ) :
      0 ≤ cutSum k v v f f * (r*r) + (2*cutSum k v u f g)*r + cutSum k u u g g := by
    have q := cutSum_quadratic_nonneg hk (Sum.elim v u) (Sum.elim (fun s => r*f s) g)
    rw [cutSum_join,cutSum_scale_left,cutSum_scale_right,
      cutSum_scale_left,cutSum_scale_right,cutSum_comm k u v g f] at q
    linarith only [q]
  have discriminant := discrim_le_zero quadratic
  unfold discrim at discriminant
  nlinarith only [discriminant]

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingGaussianReflectionKernel

-- P1 SOURCE PaperA.IsingGaussianSecondMoment block
/-
module

public import PaperA.IsingTorusGaussianDomination
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The finite Ising second-moment inequality obtained from Gaussian
domination by varying an arbitrary real vertex field. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.FK PaperA.Cubical

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Pair the spin gradient with a test-field gradient on each actual bond. -/
def spinGradientPairing (G : Graph V E) (s : Bits V) (h : V → ℝ) : ℝ :=
  ∑ e, (spinSign (s (G.src e)) - spinSign (s (G.dst e))) * (h (G.src e) - h (G.dst e))

private def zeroFieldGradientWeight (G : Graph V E) (k : ℝ) (s : Bits V) : ℝ :=
  Real.exp (-k * perturbedBondEnergy G (fun v => spinSign (s v)))

private theorem partition_zero_eq_sum (G : Graph V E) (k : ℝ) :
    perturbedIsingPartition G k 0 = ∑ s, zeroFieldGradientWeight G k s := by
  simp only [perturbedIsingPartition,zeroFieldGradientWeight,Pi.zero_apply,add_zero]

private theorem partition_scale (G : Graph V E) (k t : ℝ) (h : V → ℝ) :
    perturbedIsingPartition G k (fun v => t*h v) =
      Real.exp (-(k*perturbedBondEnergy G h*t^2)) *
        ∑ s, zeroFieldGradientWeight G k s * Real.exp (2*k*t*spinGradientPairing G s h) := by
  have sq_expand (s : Bits V) :
      perturbedBondEnergy G (fun v => spinSign (s v) + t*h v) =
        perturbedBondEnergy G (fun v => spinSign (s v)) +
          (t^2*perturbedBondEnergy G h + 2*t*spinGradientPairing G s h) := by
    unfold perturbedBondEnergy spinGradientPairing
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  -- Apply the expansion to the field with the opposite spin label.
  have flip (s : Bits V) (v : V) : spinSign ((s+1) v) = -spinSign (s v) := by
    simp [spinSign_add]
  have flipEnergy (s : Bits V) :
      perturbedBondEnergy G (fun v => spinSign ((s+1) v)) =
        perturbedBondEnergy G (fun v => spinSign (s v)) := by
    unfold perturbedBondEnergy
    exact Finset.sum_congr rfl fun e _ => by simp only [flip]; ring
  have flipPairing (s : Bits V) :
      spinGradientPairing G (s+1) h = -spinGradientPairing G s h := by
    unfold spinGradientPairing
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by simp only [flip]; ring
  unfold perturbedIsingPartition
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Bits V)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change Real.exp (-k*perturbedBondEnergy G (fun v => spinSign ((s+1) v) + t*h v)) = _
  rw [sq_expand,flipEnergy,flipPairing]
  unfold zeroFieldGradientWeight
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

private theorem gradient_mgf_le (G : Graph V E) (k t : ℝ) (h : V → ℝ)
    (dominate : ∀ a, perturbedIsingPartition G k a ≤ perturbedIsingPartition G k 0) :
    (∑ s, zeroFieldGradientWeight G k s * Real.exp (2*k*t*spinGradientPairing G s h)) ≤
      Real.exp (k*perturbedBondEnergy G h*t^2) * perturbedIsingPartition G k 0 := by
  have hdom := dominate (fun v => t*h v)
  rw [partition_scale] at hdom
  calc
    _ = Real.exp (k*perturbedBondEnergy G h*t^2) *
        (Real.exp (-(k*perturbedBondEnergy G h*t^2)) *
          ∑ s, zeroFieldGradientWeight G k s * Real.exp (2*k*t*spinGradientPairing G s h)) := by
      rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdom (Real.exp_nonneg _)

private theorem cosh_lower (x : ℝ) : 1 + x^2/2 ≤ Real.cosh x := by
  let y := |x|/2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have h := pow_le_pow_left₀ hy (Real.self_le_sinh_iff.mpr hy) 2
  have same : 2*y = |x| := by dsimp [y]; ring
  have sq : (|x|)^2 = x^2 := sq_abs x
  rw [← Real.cosh_abs x,← same,Real.cosh_two_mul,Real.cosh_sq']
  have hx : x^2 = (2*y)^2 := by rw [same,sq]
  rw [hx]
  nlinarith only [h]

private theorem exp_diff_limit (d : ℝ) :
    Tendsto (fun u : ℝ => (Real.exp (d*u)-1)/u) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 d) := by
  have h : HasDerivAt (fun u : ℝ => Real.exp (d*u)) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul d).exp)
  have lim : Tendsto (fun u : ℝ => (Real.exp (d*u)-1)/u) (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
    simpa only [slope_fun_def_field,mul_zero,Real.exp_zero,sub_zero] using h.tendsto_slope
  exact lim.mono_left (nhdsWithin_mono _ (fun u hu => (Set.mem_Ioi.mp hu).ne'))

private theorem secondMoment_zeroGradientWeight (G : Graph V E) {k : ℝ} (hk : 0 < k)
    (h : V → ℝ) (dominate : ∀ a, perturbedIsingPartition G k a ≤ perturbedIsingPartition G k 0) :
    (∑ s, zeroFieldGradientWeight G k s * (spinGradientPairing G s h)^2) /
      perturbedIsingPartition G k 0 ≤ perturbedBondEnergy G h / (2*k) := by
  let Z := perturbedIsingPartition G k 0
  let D := perturbedBondEnergy G h
  let M := ∑ s, zeroFieldGradientWeight G k s * (spinGradientPairing G s h)^2
  have hz : 0 < Z := perturbedIsingPartition_pos _ _ _
  have estimate (t : ℝ) : Z + (2*k^2*t^2)*M ≤ Real.exp (k*D*t^2)*Z := by
    have lower :
        Z + (2*k^2*t^2)*M ≤
          ∑ s, zeroFieldGradientWeight G k s * Real.cosh (2*k*t*spinGradientPairing G s h) := by
      dsimp only [Z,M]
      rw [partition_zero_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro s _
      have w0 : 0 ≤ zeroFieldGradientWeight G k s := Real.exp_nonneg _
      calc
        _ = zeroFieldGradientWeight G k s * (1 + (2*k*t*spinGradientPairing G s h)^2/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (cosh_lower _) w0
    have upper :
        (∑ s, zeroFieldGradientWeight G k s * Real.cosh (2*k*t*spinGradientPairing G s h)) ≤
          Real.exp (k*D*t^2)*Z := by
      have positive := gradient_mgf_le G k t h dominate
      have negative := gradient_mgf_le G k (-t) h dominate
      have rearrange (s : Bits V) :
          zeroFieldGradientWeight G k s * Real.cosh (2*k*t*spinGradientPairing G s h) =
            (zeroFieldGradientWeight G k s * Real.exp (2*k*t*spinGradientPairing G s h) +
              zeroFieldGradientWeight G k s * Real.exp (2*k*(-t)*spinGradientPairing G s h))/2 := by
        rw [Real.cosh_eq, show -(2*k*t*spinGradientPairing G s h) = 2*k*(-t)*spinGradientPairing G s h by ring]
        ring
      simp only [rearrange,← Finset.sum_div,Finset.sum_add_distrib]
      simp only [neg_sq] at negative
      linarith only [positive,negative]
    exact lower.trans upper
  have pointwise (u : ℝ) (hu : 0 < u) : 2*k^2*M ≤ Z*((Real.exp ((k*D)*u)-1)/u) := by
    have atSqrt := estimate (Real.sqrt u)
    rw [Real.sq_sqrt hu.le] at atSqrt
    have hp : (2*k^2*M)*u ≤ Z*(Real.exp (k*D*u)-1) := by linarith only [atSqrt]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hu).mpr hp
  have eventually : ∀ᶠ u in 𝓝[Set.Ioi 0] (0 : ℝ),
      2*k^2*M ≤ Z*((Real.exp ((k*D)*u)-1)/u) :=
    by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with u hu
      exact pointwise u hu
  have final : 2*k^2*M ≤ Z*(k*D) :=
    ge_of_tendsto ((exp_diff_limit (k*D)).const_mul Z) eventually
  change M / Z ≤ D/(2*k)
  apply (div_le_div_iff₀ hz (by positivity : 0 < 2*k)).mpr
  apply (mul_le_mul_iff_right₀ hk).mp
  linarith only [final]

omit [Fintype V] in
private theorem zeroFieldGradientWeight_eq (G : Graph V E) (k : ℝ) (s : Bits V) :
    zeroFieldGradientWeight G k s =
      Real.exp (-2*k*Fintype.card E) * isingWeight G (fun _ => 2*k) s := by
  have square (b : Bit) : (spinSign b)^2 = 1 := by unfold spinSign; split <;> norm_num
  have edge (e : E) :
      -k*(spinSign (s (G.src e)) - spinSign (s (G.dst e)))^2 =
        -2*k + (2*k)*spinSign (s (G.src e) + s (G.dst e)) := by
    rw [spinSign_add]
    nlinarith only [congrArg (fun x : ℝ => k*x) (square (s (G.src e))),
      congrArg (fun x : ℝ => k*x) (square (s (G.dst e)))]
  unfold zeroFieldGradientWeight perturbedBondEnergy isingWeight
  rw [← Real.exp_add]
  congr 1
  simp only [Finset.mul_sum,edge,Finset.sum_add_distrib,Finset.sum_const,Fintype.card, nsmul_eq_mul]
  ring

/-- Gaussian domination bounds the second moment in the normalized
zero-field Ising law at coupling K. -/
theorem ising_gradient_secondMoment_of_gaussian_domination (G : Graph V E) {K : ℝ} (hK : 0 < K)
    (h : V → ℝ) (dominate : ∀ a,
      perturbedIsingPartition G (K/2) a ≤ perturbedIsingPartition G (K/2) 0) :
    (∑ s, isingWeight G (fun _ => K) s * (spinGradientPairing G s h)^2) /
        (∑ s, isingWeight G (fun _ => K) s) ≤ perturbedBondEnergy G h / K := by
  have bound := secondMoment_zeroGradientWeight G (by positivity : 0 < K/2) h dominate
  rw [partition_zero_eq_sum] at bound
  simp only [zeroFieldGradientWeight_eq,show 2*(K/2) = K by ring,mul_assoc,← Finset.mul_sum] at bound
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne'] at bound
  exact bound

set_option maxHeartbeats 1000000 in
/-- The bound on the actual native torus used for the Fourier step of the
infrared estimate. -/
theorem native_even_torus_gradient_secondMoment {N : ℕ} [NeZero (2*N)]
    (hL : 5 ≤ 2*N) {K : ℝ} (hK : 0 < K) (h : Vertex (2*N) → ℝ) :
    (∑ s, isingWeight (PaperA.FK.Torus.graph (2*N)) (fun _ => K) s *
      (spinGradientPairing (PaperA.FK.Torus.graph (2*N)) s h)^2) /
        (∑ s, isingWeight (PaperA.FK.Torus.graph (2*N)) (fun _ => K) s) ≤
          perturbedBondEnergy (PaperA.FK.Torus.graph (2*N)) h / K := by
  have bound := ising_gradient_secondMoment_of_gaussian_domination (PaperA.FK.Torus.graph (2*N)) hK h
    (fun a => native_even_torus_gaussian_domination (N := N) hL (k := K/2) (by positivity) a)
  have enumerations :
      (letI : DecidableEq (Vertex (2*N)) := Classical.decEq _
       (Finset.univ : Finset (Bits (Vertex (2*N))))) = Finset.univ :=
    congrArg (@Finset.univ (Bits (Vertex (2*N)))) (Subsingleton.elim _ _)
  rw [enumerations] at bound
  exact bound

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingGaussianSecondMoment

-- P1 SOURCE PaperA.IsingGraphReflectionCut block
/-
module

public import PaperA.IsingGaussianDomination
public import PaperA.IsingGraphRelabel

/-! Recover the typed half graphs of a reflection cut from an unoriented
graph relabeling and a vertex half-space predicate. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped Classical
open PaperA.FK

variable {V E : Type*} {G : Graph V E}

abbrev InternalEdge (G : Graph V E) (P : V → Prop) :=
  {e : E // P (G.src e) ∧ P (G.dst e)}

abbrev CrossingEdge (G : Graph V E) (P : V → Prop) :=
  {e : E // P (G.src e) ↔ ¬ P (G.dst e)}

abbrev HalfVertex (P : V → Prop) := {u : V // P u}

def negativeVertices (r : GraphRelabel G G) (P : V → Prop)
    (switch : ∀ v, P v ↔ ¬P (r.vertex v)) :
    HalfVertex P ≃ {v : V // ¬P v} := r.vertex.subtypeEquiv switch

def negativeEdges (r : GraphRelabel G G) (P : V → Prop)
    (switch : ∀ v, P v ↔ ¬P (r.vertex v)) :
    InternalEdge G P ≃ InternalEdge G (fun v => ¬P v) := by
  apply r.edge.subtypeEquiv
  intro e
  change (P (G.src e) ∧ P (G.dst e)) ↔ (¬P (G.src (r.edge e)) ∧ ¬P (G.dst (r.edge e)))
  rcases r.ends e with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · rw [hs,hd,← switch,← switch]
  · rw [hs,hd,← switch,← switch, and_comm]

def negativeEdgeIntoComplement (P : V → Prop) :
    InternalEdge G (fun v => ¬P v) ≃
      {e : {e : E // ¬(P (G.src e) ∧ P (G.dst e))} // ¬P (G.src e.val) ∧ ¬P (G.dst e.val)} :=
  (Equiv.subtypeSubtypeEquivSubtype (fun ne pos => ne.1 pos.1)).symm

def crossingEdgeIntoComplement (P : V → Prop) :
    CrossingEdge G P ≃
      {e : {e : E // ¬(P (G.src e) ∧ P (G.dst e))} // ¬(¬P (G.src e.val) ∧ ¬P (G.dst e.val))} where
  toFun e := ⟨⟨e.val,by have he := e.property; tauto⟩,by have he := e.property; tauto⟩
  invFun e := ⟨e.val.val,by have h₁ := e.val.property; have h₂ := e.property; tauto⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

def relabelHalfVertices (r : GraphRelabel G G) (P : V → Prop)
    (switch : ∀ v, P v ↔ ¬P (r.vertex v)) :
    HalfVertex P ⊕ HalfVertex P ≃ V :=
  ((Equiv.refl _).sumCongr (negativeVertices r P switch)).trans (Equiv.sumCompl P)

def complementEdges (r : GraphRelabel G G) (P : V → Prop)
    (switch : ∀ v, P v ↔ ¬P (r.vertex v)) :
    InternalEdge G P ⊕ CrossingEdge G P ≃ {e : E // ¬(P (G.src e) ∧ P (G.dst e))} :=
  (((negativeEdges r P switch).trans (negativeEdgeIntoComplement (G := G) P)).sumCongr
    (crossingEdgeIntoComplement P)).trans (Equiv.sumCompl
      (fun e : {e : E // ¬(P (G.src e) ∧ P (G.dst e))} =>
        ¬P (G.src e.val) ∧ ¬P (G.dst e.val)))

def relabelHalfEdges (r : GraphRelabel G G) (P : V → Prop)
    (switch : ∀ v, P v ↔ ¬P (r.vertex v)) :
    InternalEdge G P ⊕ (InternalEdge G P ⊕ CrossingEdge G P) ≃ E :=
  ((Equiv.refl _).sumCongr (complementEdges r P switch)).trans
    (Equiv.sumCompl (fun e => P (G.src e) ∧ P (G.dst e)))

def crossingSite (P : V → Prop) (e : CrossingEdge G P) : HalfVertex P :=
  if hs : P (G.src e.val) then ⟨G.src e.val,hs⟩
  else ⟨G.dst e.val,by by_contra ht; exact hs (e.property.mpr ht)⟩

/-- A graph involution that swaps the sides and pairs the two ends of
each crossing edge supplies the native partition reflection cut. -/
def reflectionCutOfRelabel (r : GraphRelabel G G) (P : V → Prop)
    (switch : ∀ v, P v ↔ ¬P (r.vertex v))
    (involutive : Function.Involutive r.vertex)
    (paired : ∀ e : CrossingEdge G P, r.vertex (G.src e.val) = G.dst e.val) :
    ReflectionCut G (HalfVertex P) (InternalEdge G P) (CrossingEdge G P) where
  vertex := relabelHalfVertices r P switch
  bond := relabelHalfEdges r P switch
  src e := ⟨G.src e.val,e.property.1⟩
  dst e := ⟨G.dst e.val,e.property.2⟩
  contact := crossingSite P
  leftEnds _ := Or.inl ⟨rfl,rfl⟩
  rightEnds e := r.ends e.val
  crossEnds e := by
    change GraphBondEnds G e.val ((crossingSite P e).val) (r.vertex (crossingSite P e).val)
    unfold crossingSite
    split
    · exact Or.inl ⟨rfl,(paired e).symm⟩
    · refine Or.inr ⟨?_,rfl⟩
      change G.src e.val = r.vertex (G.dst e.val)
      rw [← paired e,involutive]

theorem reflectionCutOfRelabel_cross_bond (r : GraphRelabel G G) (P : V → Prop)
    (switch : ∀ v, P v ↔ ¬P (r.vertex v))
    (involutive : Function.Involutive r.vertex)
    (paired : ∀ e : CrossingEdge G P, r.vertex (G.src e.val) = G.dst e.val)
    (e : CrossingEdge G P) :
    (reflectionCutOfRelabel r P switch involutive paired).bond (.inr (.inr e)) = e.val := rfl

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingGraphReflectionCut

-- P1 SOURCE PaperA.IsingTorusGaussianDomination block
/-
module

public import PaperA.IsingGraphReflectionCut
public import PaperA.IsingTorusIsometries

/-! Gaussian domination on the actual native four-dimensional torus
with an even period. The plane through a selected bond has its second
cut at the opposite seam, and every crossing bond joins reflected sites. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Cubical PaperA.Ising.Torus PaperA.Ising.Folded

variable {N : ℕ} [NeZero (2*N)]

private def composeRelabel {V E : Type*} {G : Graph V E} (a b : GraphRelabel G G) :
    GraphRelabel G G where
  vertex := a.vertex.trans b.vertex
  edge := a.edge.trans b.edge
  ends e := by
    change GraphBondEnds G (b.edge (a.edge e)) (b.vertex (a.vertex (G.src e)))
      (b.vertex (a.vertex (G.dst e)))
    have left := a.ends e
    have right := b.ends (a.edge e)
    unfold GraphBondEnds
    rcases left with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simpa only [h₁,h₂,or_comm] using right

/-- Move the selected cut to coordinate zero, reflect there and translate
back with a one-site offset. The plane is between sites. -/
private def bondPlaneRelabel (hL : 5 ≤ 2*N) (d : Axis) (o : Fin (2*N)) :
    GraphRelabel (graph (2*N)) (graph (2*N)) :=
  composeRelabel
    (composeRelabel (translationRelabel hL (Pi.single d (-o))) (reflectionRelabel hL d 0))
    (translationRelabel hL (Pi.single d (o-1)))

private def bondPlaneHalf (d : Axis) (o : Fin (2*N)) (v : Vertex (2*N)) : Prop :=
  (v d - o).val < N

private theorem bondPlane_at_normal (hL : 5 ≤ 2*N) (d : Axis) (o : Fin (2*N))
    (v : Vertex (2*N)) :
    (bondPlaneRelabel hL d o).vertex v d - o = -1 - (v d-o) := by
  change axisReflection d 0 (v + Pi.single d (-o)) d + (Pi.single d (o-1) : Vertex (2*N)) d - o = _
  rw [axisReflection_apply]
  simp only [Function.update_self,Pi.add_apply,Pi.single_eq_same,zero_add]
  abel

private theorem bondPlane_at_other (hL : 5 ≤ 2*N) (d i : Axis) (o : Fin (2*N))
    (v : Vertex (2*N)) (ne : i ≠ d) :
    (bondPlaneRelabel hL d o).vertex v i = v i := by
  change axisReflection d 0 (v + Pi.single d (-o)) i + (Pi.single d (o-1) : Vertex (2*N)) i = _
  rw [axisReflection_apply]
  simp [Function.update_of_ne ne,Pi.single_eq_of_ne ne]

private theorem bondPlane_involutive (hL : 5 ≤ 2*N) (d : Axis) (o : Fin (2*N)) :
    Function.Involutive (bondPlaneRelabel hL d o).vertex := by
  intro v
  funext i
  by_cases eq : i = d
  · subst i
    apply (sub_left_inj (G := Fin (2*N)) (a := o)).mp
    rw [bondPlane_at_normal,bondPlane_at_normal]
    abel
  · rw [bondPlane_at_other hL d i o _ eq,bondPlane_at_other hL d i o _ eq]

private theorem val_cycle_last (hL : 5 ≤ 2*N) : (-1 : Fin (2*N)).val = 2*N-1 := by
  have one : (1 : Fin (2*N)).val = 1 := by
    rw [Fin.val_one' (2*N),Nat.mod_eq_of_lt (by omega : 1 < 2*N)]
  rw [Fin.val_neg,one]
  simp

private theorem val_bondPlane (hL : 5 ≤ 2*N) (j : Fin (2*N)) :
    (-1-j).val = 2*N-1-j.val := by
  rw [Fin.sub_val_of_le (show j ≤ (-1 : Fin (2*N)) from by
    change j.val ≤ (-1 : Fin (2*N)).val
    rw [val_cycle_last hL]
    have := j.isLt
    omega),val_cycle_last hL]

private theorem bondPlane_switch (hL : 5 ≤ 2*N) (d : Axis) (o : Fin (2*N)) (v : Vertex (2*N)) :
    bondPlaneHalf d o v ↔ ¬bondPlaneHalf d o ((bondPlaneRelabel hL d o).vertex v) := by
  unfold bondPlaneHalf
  rw [bondPlane_at_normal,val_bondPlane hL]
  have := (v d-o).isLt
  omega

private theorem cycle_forward_of_crossing (hL : 5 ≤ 2*N) (j : Fin (2*N))
    (crossing : j.val < N ↔ ¬(j+1).val < N) : -1-j = j+1 := by
  apply Fin.ext
  rw [val_bondPlane hL]
  by_cases h : j.val + 1 < 2*N
  · rw [Fin.val_add_one_of_lt' h] at crossing ⊢
    have := j.isLt
    omega
  · have one : (1 : Fin (2*N)).val = 1 := by
      rw [Fin.val_one' (2*N),Nat.mod_eq_of_lt (by omega : 1 < 2*N)]
    have last : j.val+1 = 2*N := by have := j.isLt; omega
    rw [Fin.val_add,one,last,Nat.mod_self]
    omega

private theorem endpoint_order (hL : 5 ≤ 2*N) (a : Axis) (v : Vertex (2*N)) :
    GraphBondEnds (graph (2*N)) (bondOfAnchor hL a v) v (forwardVertex a v) :=
  ordered_or_swapped_of_pair_eq (graph_endpoints_bondOfAnchor hL a v)

private theorem plane_reflects_forward_of_crossing (hL : 5 ≤ 2*N) (d a : Axis)
    (o : Fin (2*N)) (v : Vertex (2*N))
    (different : bondPlaneHalf d o v ↔ ¬bondPlaneHalf d o (forwardVertex a v)) :
    (bondPlaneRelabel hL d o).vertex v = forwardVertex a v := by
  have same : a = d := by
    by_contra ne
    have unmoved : forwardVertex a v d = v d := by
      simp [forwardVertex,Function.update_of_ne (Ne.symm ne)]
    unfold bondPlaneHalf at different
    rw [unmoved] at different
    tauto
  subst a
  funext i
  by_cases eq : i = d
  · subst i
    have step : forwardVertex d v d - o = (v d-o)+1 := by
      simp [forwardVertex]
      abel
    unfold bondPlaneHalf at different
    rw [step] at different
    apply (sub_left_inj (G := Fin (2*N)) (a := o)).mp
    rw [bondPlane_at_normal,step]
    exact cycle_forward_of_crossing hL (v d-o) different
  · rw [bondPlane_at_other hL d i o _ eq]
    simp [forwardVertex,Function.update_of_ne eq]

private theorem bondPlane_cross_paired (hL : 5 ≤ 2*N) (d : Axis) (o : Fin (2*N))
    (e : CrossingEdge (graph (2*N)) (bondPlaneHalf d o)) :
    (bondPlaneRelabel hL d o).vertex ((graph (2*N)).src e.val) = (graph (2*N)).dst e.val := by
  obtain ⟨⟨a,v⟩,he⟩ := (bondAnchorEquiv hL).symm.surjective e.val
  change bondOfAnchor hL a v = e.val at he
  have ends := endpoint_order hL a v
  rw [he] at ends
  have cross := e.property
  rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · rw [hs,hd] at cross ⊢
    exact plane_reflects_forward_of_crossing hL d a o v cross
  · rw [hs,hd] at cross ⊢
    have reversed : bondPlaneHalf d o v ↔ ¬bondPlaneHalf d o (forwardVertex a v) := by tauto
    rw [← plane_reflects_forward_of_crossing hL d a o v reversed,bondPlane_involutive]

private def nativeBondPlane (hL : 5 ≤ 2*N) (d : Axis) (o : Fin (2*N)) :
    ReflectionCut (graph (2*N)) (HalfVertex (bondPlaneHalf d o))
      (InternalEdge (graph (2*N)) (bondPlaneHalf d o))
      (CrossingEdge (graph (2*N)) (bondPlaneHalf d o)) :=
  reflectionCutOfRelabel (bondPlaneRelabel hL d o) (bondPlaneHalf d o)
    (bondPlane_switch hL d o) (bondPlane_involutive hL d o) (bondPlane_cross_paired hL d o)

private theorem chosen_bond_crosses (hL : 5 ≤ 2*N) (a : Axis) (v : Vertex (2*N)) :
    bondPlaneHalf a (v a+1) ((graph (2*N)).src (bondOfAnchor hL a v)) ↔
      ¬bondPlaneHalf a (v a+1) ((graph (2*N)).dst (bondOfAnchor hL a v)) := by
  have out : ¬bondPlaneHalf a (v a+1) v := by
    unfold bondPlaneHalf
    rw [show v a-(v a+1) = -1 by abel,val_cycle_last hL]
    omega
  have inside : bondPlaneHalf a (v a+1) (forwardVertex a v) := by
    unfold bondPlaneHalf
    simp [forwardVertex,show 0<N by omega]
  rcases endpoint_order hL a v with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;> rw [hs,hd] <;> tauto

/-- Gaussian domination for the native physical even torus, with all
nearest-neighbor bonds and both periodic seams included. -/
theorem native_even_torus_gaussian_domination (hL : 5 ≤ 2*N) {k : ℝ} (hk : 0 ≤ k)
    (h : Vertex (2*N) → ℝ) :
    perturbedIsingPartition (graph (2*N)) k h ≤ perturbedIsingPartition (graph (2*N)) k 0 := by
  let axis (e : Bond (2*N)) := (bondAnchor e).1
  let origin (e : Bond (2*N)) := (bondAnchor e).2 (axis e) + 1
  let P (e : Bond (2*N)) := bondPlaneHalf (axis e) (origin e)
  let : ∀ e : Bond (2*N), Fintype (HalfVertex (P e)) := fun _ => Fintype.ofFinite _
  let : ∀ e : Bond (2*N), Fintype (InternalEdge (graph (2*N)) (P e)) := fun _ => Fintype.ofFinite _
  let : ∀ e : Bond (2*N), Fintype (CrossingEdge (graph (2*N)) (P e)) := fun _ => Fintype.ofFinite _
  apply perturbedIsingPartition_le_zero_of_reflectable (graph (2*N))
    (fun e => nativeBondPlane hL (axis e) (origin e)) ?_ hk h
  intro e
  have eCross : P e ((graph (2*N)).src e) ↔ ¬P e ((graph (2*N)).dst e) := by
    obtain ⟨⟨a,v⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
    change P (bondOfAnchor hL a v) ((graph (2*N)).src (bondOfAnchor hL a v)) ↔
      ¬P (bondOfAnchor hL a v) ((graph (2*N)).dst (bondOfAnchor hL a v))
    dsimp only [P,axis,origin]
    rw [bondAnchor_bondOfAnchor]
    exact chosen_bond_crosses hL a v
  exact ⟨⟨e,eCross⟩,rfl⟩

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusGaussianDomination

-- P1 SOURCE PaperA.IsingTorusInfraredBallEstimates block
/-
module

public import PaperA.IsingTorusInfraredModeEstimates

/-! The two spatial row bounds needed for the cold-window estimate.
The first moment uses an indicator on a double-radius ball, while the
second moment separates the low-frequency uniform bound from the
high-frequency Parseval estimate. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Ising.Torus

def infraredFirstRowConstant (A : ℝ) : ℝ :=
  144*(256*(1+80*A)+64*A)

def infraredSquareRowConstant (A : ℝ) : ℝ :=
  32*(1+80*A)^2/Real.log 2 + 800*A^2

private theorem log_ball_scale (R : ℕ) (hR : 0 < R) :
    Real.log (4*(2*(R : ℝ)+1)) ≤ 5*Real.log ((R : ℝ)+1) := by
  have large : (2 : ℝ) ≤ (R : ℝ)+1 := by exact_mod_cast (show 2 ≤ R+1 by omega)
  have p := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) large 4
  have p' : (12 : ℝ) ≤ ((R : ℝ)+1)^4 := (by norm_num : (12 : ℝ) ≤ 2^4).trans p
  have le : 4*(2*(R : ℝ)+1) ≤ ((R : ℝ)+1)^5 := by
    calc
      _ ≤ 12*((R : ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) R]
      _ ≤ ((R : ℝ)+1)^4*((R : ℝ)+1) :=
        mul_le_mul_of_nonneg_right p' (by positivity)
      _ = _ := by ring
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) le

variable {L : ℕ} [NeZero L]

private theorem ball_area_bounds {d : ℕ} (room : 4*d < L) :
    ((supBall (0 : Vertex L) d).card : ℝ) ≤ 16*((d : ℝ)+1)^4 ∧
    ((supBall (0 : Vertex L) (2*d)).card : ℝ) ≤ 256*((d : ℝ)+1)^4 ∧
    ((supBall (0 : Vertex L) (2*d)).card : ℝ) ≤ 16*((supBall (0 : Vertex L) d).card : ℝ) := by
  have c := supBall_card (0 : Vertex L) (show 2*d < L by omega)
  have cc := supBall_card (0 : Vertex L) (show 2*(2*d) < L by omega)
  rw [c,cc]
  push_cast
  constructor
  · have h : 2*(d : ℝ)+1 ≤ 2*((d : ℝ)+1) := by linarith
    have p := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(d : ℝ)+1) h 4
    nlinarith only [p]
  constructor
  · have h : 2*(2*(d : ℝ))+1 ≤ 4*((d : ℝ)+1) := by linarith
    have p := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(2*(d : ℝ))+1) h 4
    nlinarith only [p]
  · have h : 2*(2*(d : ℝ))+1 ≤ 2*(2*(d : ℝ)+1) := by linarith
    have p := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(2*(d : ℝ))+1) h 4
    nlinarith only [p]

set_option maxHeartbeats 1600000 in
/-- Uniform local first and second moments on an auxiliary torus with
period 8*(2*R+1)*m. Only the normalized zero mode needs to be small;
all nonzero modes use the proved infrared inequality. -/
theorem native_auxiliary_torus_rows {R m : ℕ} (hR : 0 < R) (hm : 0 < m)
    [NeZero (2*(4*(2*R+1)*m))] {K A : ℝ} (hK : 0 < K) (hA : (16*K)⁻¹ ≤ A)
    (zeroCap : torusFrequencyCorrelation K (0 : Vertex (2*(4*(2*R+1)*m))) /
      (Fintype.card (Vertex (2*(4*(2*R+1)*m))) : ℝ) ≤ 1/((2*R+1 : ℕ) : ℝ)^2) :
    let T := 2*(4*(2*R+1)*m)
    (∑ z ∈ supBall (0 : Vertex T) (2*R), torusSpatialCorrelation K z) ≤
      infraredFirstRowConstant A*(R : ℝ)^2 ∧
    (∑ z ∈ supBall (0 : Vertex T) (2*R), (torusSpatialCorrelation K z)^2) ≤
      infraredSquareRowConstant A*Real.log ((R : ℝ)+1) := by
  intro T
  let d := 2*R
  let b := d+1
  let B := supBall (0 : Vertex T) d
  let S := supBall (0 : Vertex T) (2*d)
  let D := 1+80*A
  let H := 64*A*(b : ℝ)^2
  have posA : 0 < A := (inv_pos.mpr (by positivity : 0 < 16*K)).trans_le hA
  have bPos : 0 < (b : ℝ) := by dsimp [b]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have base : 4*(2*R+1) ≤ 4*(2*R+1)*m := Nat.le_mul_of_pos_right _ hm
  have room : 4*d < T := by dsimp [d,T]; omega
  have ready : 5 ≤ T := by dsimp [T]; omega
  have ⟨lo,cap,hi⟩ := native_scaled_torus_spectral_estimates (b := b) (m := m)
    (by dsimp [b]; omega) hm hK hA zeroCap
  have bounds := ball_area_bounds room
  have boundB : (B.card : ℝ) ≤ 16*(b : ℝ)^4 := by
    simpa only [B,b,Nat.cast_add,Nat.cast_one] using bounds.1
  have boundS : (S.card : ℝ) ≤ 256*(b : ℝ)^4 := by
    simpa only [S,b,Nat.cast_add,Nat.cast_one] using bounds.2.1
  have ratio : (S.card : ℝ) ≤ 16*(B.card : ℝ) := bounds.2.2
  have Bpos : 0 < (B.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0,mem_supBall.mpr (by simp [coordDistance,cycleNorm])⟩ :
      0 < B.card)
  have bR : (b : ℝ)^2 ≤ 9*(R : ℝ)^2 := by
    have h : (b : ℝ) ≤ 3*(R : ℝ) := by
      have r : 1 ≤ (R : ℝ) := by exact_mod_cast hR
      dsimp [b,d]
      push_cast
      linarith
    calc
      _ ≤ (3*(R : ℝ))^2 := pow_le_pow_left₀ bPos.le h 2
      _ = _ := by ring
  constructor
  · change (∑ z ∈ B, torusSpatialCorrelation K z) ≤ _
    have throughTest := (torus_ball_row_sum_le_indicator_test (L := T) K hK.le d).trans
      (torus_indicator_test_of_spectrum ready hK.le m S (show 0 ≤ H by dsimp [H]; positivity) cap)
    have Dterm : 0 ≤ (S.card : ℝ)*(D/(b : ℝ)^2)+H := by
      dsimp [H]
      positivity
    have boxed :
        (B.card : ℝ)*(∑ z ∈ B, torusSpatialCorrelation K z) ≤
          (B.card : ℝ)*(16*(256*D+64*A)*(b : ℝ)^2) := by
      calc
        _ ≤ (S.card : ℝ)^2*lowSpectralMass T K m + H*(S.card : ℝ) := throughTest
        _ ≤ (S.card : ℝ)^2*(D/(b : ℝ)^2) + H*(S.card : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left lo (sq_nonneg _)) le_rfl
        _ = (S.card : ℝ)*((S.card : ℝ)*(D/(b : ℝ)^2)+H) := by ring
        _ ≤ (16*(B.card : ℝ))*((S.card : ℝ)*(D/(b : ℝ)^2)+H) :=
          mul_le_mul_of_nonneg_right ratio Dterm
        _ ≤ (16*(B.card : ℝ))*((256*(b : ℝ)^4)*(D/(b : ℝ)^2)+H) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right boundS (show 0 ≤ D/(b : ℝ)^2 by positivity))
              le_rfl) (by positivity)
        _ = _ := by dsimp [H]; field_simp [bPos.ne']
    have row := (mul_le_mul_iff_right₀ Bpos).mp (by simpa only [mul_comm (B.card : ℝ)] using boxed)
    exact row.trans ((mul_le_mul_of_nonneg_left bR (by positivity : 0 ≤ 16*(256*D+64*A))).trans_eq
      (by dsimp [infraredFirstRowConstant,D]; ring))
  · change (∑ z ∈ B, (torusSpatialCorrelation K z)^2) ≤ _
    have low0 : 0 ≤ lowSpectralMass T K m := by
      unfold lowSpectralMass
      exact div_nonneg
        (Finset.sum_nonneg fun a _ => torusFrequencyCorrelation_nonneg ready hK.le a) (by positivity)
    have lowSq := pow_le_pow_left₀ low0 lo 2
    have logCap : Real.log (4*(b : ℝ)) ≤ 5*Real.log ((R : ℝ)+1) := by
      dsimp [b,d]
      push_cast
      exact log_ball_scale R hR
    have logLower : Real.log 2 ≤ Real.log ((R : ℝ)+1) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast (show 2 ≤ R+1 by omega)
    have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ ≤ 2*(B.card : ℝ)*(lowSpectralMass T K m)^2 + 2*highSpectralSquareMass T K m :=
        torus_spatial_square_sum_of_spectrum ready hK.le m B
      _ ≤ 2*(B.card : ℝ)*(D/(b : ℝ)^2)^2 + 2*(80*A^2*Real.log (4*(b : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left lowSq (by positivity)) (mul_le_mul_of_nonneg_left hi (by norm_num))
      _ ≤ 2*(16*(b : ℝ)^4)*(D/(b : ℝ)^2)^2 + 2*(80*A^2*Real.log (4*(b : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left boundB (show 0 ≤ (2 : ℝ) by norm_num))
          (sq_nonneg (D/(b : ℝ)^2))) le_rfl
      _ = 32*D^2+160*A^2*Real.log (4*(b : ℝ)) := by field_simp [bPos.ne']; ring
      _ ≤ (32*D^2/Real.log 2)*Real.log ((R : ℝ)+1) + 160*A^2*(5*Real.log ((R : ℝ)+1)) := by
        apply add_le_add
        · calc
            _ = (32*D^2/Real.log 2)*Real.log 2 := by field_simp [logPos.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left logLower (by positivity)
        · exact mul_le_mul_of_nonneg_left logCap (by positivity)
      _ = _ := by dsimp [infraredSquareRowConstant,D]; ring

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusInfraredBallEstimates

-- P1 SOURCE PaperA.IsingTorusInfraredCorrelation block
/-
module

public import PaperA.IsingTorusInfraredFourier

/-! Identification of the finite spin-wave moment with the Fourier
transform of the physical torus two-point function. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical ComplexConjugate Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.Cubical PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

private theorem coordinate_steps_generate (v : Vertex L) :
    (∑ d : Axis, (v d).val • torusCoordinateStep d) = v := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · have oneMultiple (n : ℕ) : n • (1 : Fin L) = (n : Fin L) := by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul,ih,Nat.cast_succ]
    simp only [Pi.smul_apply,torusCoordinateStep,Pi.single_eq_same,oneMultiple]
    exact Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt (v j).isLt])
  · intro d _ hd
    simp [torusCoordinateStep,Pi.single_eq_of_ne (Ne.symm hd)]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Only the trivial character has zero energy. -/
theorem torusCharEigenvalue_pos_of_nontrivial (ψ : AddChar (Vertex L) ℂ)
    (nontrivial : ψ ≠ 0) : 0 < torusCharEigenvalue ψ := by
  by_contra! h
  have zero := le_antisymm h (torusCharEigenvalue_nonneg ψ)
  have terms (d : Axis) : 0 ≤ 2-2*(ψ (torusCoordinateStep d)).re := by
    have leOne := (Complex.re_le_norm (ψ (torusCoordinateStep d))).trans_eq (ψ.norm_apply _)
    linarith
  have stepOne (d : Axis) : ψ (torusCoordinateStep d) = 1 := by
    have ub := Finset.single_le_sum (f := fun i : Axis => 2-2*(ψ (torusCoordinateStep i)).re)
      (fun i _ => terms i) (Finset.mem_univ d)
    change 2-2*(ψ (torusCoordinateStep d)).re ≤ torusCharEigenvalue ψ at ub
    rw [zero] at ub
    have re : (ψ (torusCoordinateStep d)).re = 1 := by linarith only [ub,terms d]
    have imSq := Complex.sq_norm_sub_sq_re (ψ (torusCoordinateStep d))
    rw [ψ.norm_apply,re,sub_self] at imSq
    have im : (ψ (torusCoordinateStep d)).im = 0 := sq_eq_zero_iff.mp imSq.symm
    exact Complex.ext (by simpa using re) (by simpa using im)
  have all (v : Vertex L) (S : Finset Axis) : ψ (∑ d ∈ S, (v d).val • torusCoordinateStep d) = 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert d T hd ih =>
      rw [Finset.sum_insert hd,ψ.map_add_eq_mul,ψ.map_nsmul_eq_pow,ih,stepOne,one_pow,mul_one]
  apply nontrivial
  ext v
  change ψ v = 1
  rw [← coordinate_steps_generate v]
  exact all v Finset.univ

private theorem mode_norm_sq (ψ : AddChar (Vertex L) ℂ) (s : Bits (Vertex L)) :
    ‖torusSpinMode ψ s‖^2 =
      ∑ u, ∑ v, spinSign (s u) * spinSign (s v) * (ψ (u-v)).re := by
  unfold torusSpinMode
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  rw [Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [sub_eq_add_neg u v,ψ.map_add_eq_mul,ψ.map_neg_eq_conj]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- The real Fourier transform of the two-point function based at the
origin, with the same finite Gibbs law as the chamber estimates. -/
def torusCorrelationFourier (K : ℝ) (ψ : AddChar (Vertex L) ℂ) : ℝ :=
  ∑ z, (ψ z).re * isingCorrelation (graph L) (fun _ => K) 0 z

set_option maxHeartbeats 1300000 in
theorem torus_spinMode_secondMoment_eq_fourier (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K)
    (ψ : AddChar (Vertex L) ℂ) :
    (∑ s, isingWeight (graph L) (fun _ => K) s * ‖torusSpinMode ψ s‖^2) /
      (∑ s, isingWeight (graph L) (fun _ => K) s) =
        (Fintype.card (Vertex L) : ℝ) * torusCorrelationFourier K ψ := by
  let G := graph L
  let W := isingWeight G (fun _ => K)
  let Z := ∑ s, W s
  let A (u v : Vertex L) := ∑ s, W s * (spinSign (s u)*spinSign (s v))
  let p (u v : Vertex L) := (ψ (u-v)).re
  let corr := isingCorrelation G (fun _ => K)
  let term (s : Bits (Vertex L)) (u v : Vertex L) :=
    p u v * (W s * (spinSign (s u)*spinSign (s v)))
  have factor : (∑ s, W s * ‖torusSpinMode ψ s‖^2) = ∑ u, ∑ v, p u v * A u v := by
    calc
      _ = ∑ s, ∑ u, ∑ v, term s u v := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [mode_norm_sq,Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          unfold term p
          ring
      _ = ∑ u, ∑ s, ∑ v, term s u v := Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ s, term s u v := Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := by simp only [term,A,Finset.mul_sum]
  have enumerate :
      (letI : DecidableEq (Vertex L) := Classical.decEq _
       (Finset.univ : Finset (Bits (Vertex L)))) = Finset.univ :=
    congrArg (@Finset.univ (Bits (Vertex L))) (Subsingleton.elim _ _)
  have normalize (u v : Vertex L) : A u v/Z = corr u v := by
    unfold A Z corr isingCorrelation
    simp only [spinSign_add]
    rw [enumerate]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by change W s * _ = _ * W s; ring
  have corr_rel (u v : Vertex L) : corr u v = corr 0 (u-v) := by
    calc
      _ = corr (u-v) 0 := by
        simpa only [corr,G,sub_eq_add_neg,add_neg_cancel] using
          (isingCorrelation_translation hL hK (-v) u v).symm
      _ = _ := isingCorrelation_swap _ _ _
  have row (v : Vertex L) :
      (∑ u, p u v * corr u v) = torusCorrelationFourier K ψ := by
    calc
      _ = ∑ u, (ψ (u-v)).re * corr 0 (u-v) := by
        exact Finset.sum_congr rfl fun u _ => by rw [corr_rel u v]
      _ = _ := by
        have shift := Equiv.sum_comp (Equiv.addRight (-v)) (fun z => (ψ z).re * corr 0 z)
        change (∑ u, (ψ (u + -v)).re * corr 0 (u + -v)) = _ at shift
        simpa only [sub_eq_add_neg,torusCorrelationFourier,corr,G] using shift
  change (∑ s, W s * ‖torusSpinMode ψ s‖^2)/Z = _
  rw [factor,Finset.sum_div]
  simp only [Finset.sum_div,mul_div_assoc,normalize]
  rw [Finset.sum_comm]
  simp [row,nsmul_eq_mul]

theorem torusCorrelationFourier_nonneg (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K)
    (ψ : AddChar (Vertex L) ℂ) : 0 ≤ torusCorrelationFourier K ψ := by
  have numerator : 0 ≤ ∑ s, isingWeight (graph L) (fun _ => K) s * ‖torusSpinMode ψ s‖^2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have denominator : 0 ≤ ∑ s, isingWeight (graph L) (fun _ => K) s :=
    Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  have bound := div_nonneg numerator denominator
  rw [torus_spinMode_secondMoment_eq_fourier hL hK] at bound
  have cardPos : 0 < (Fintype.card (Vertex L) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Vertex L))
  by_contra! h
  exact (not_lt_of_ge bound) (mul_neg_of_pos_of_neg cardPos h)

set_option maxHeartbeats 1000000 in
/-- The original Fourier two-point infrared bound on each nontrivial
character of the physical even torus. -/
theorem native_even_torus_fourier_correlation_le {N : ℕ} [NeZero (2*N)]
    (hL : 5 ≤ 2*N) {K : ℝ} (hK : 0 < K) (ψ : AddChar (Vertex (2*N)) ℂ)
    (nontrivial : ψ ≠ 0) :
    torusCorrelationFourier K ψ ≤ 1 / (K * torusCharEigenvalue ψ) := by
  have positive := torusCharEigenvalue_pos_of_nontrivial ψ nontrivial
  have moment := native_even_torus_infrared_mode hL hK ψ positive
  have cardPos : 0 < (Fintype.card (Vertex (2*N)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Vertex (2*N)))
  rw [torus_spinMode_secondMoment_eq_fourier hL hK.le] at moment
  apply (mul_le_mul_iff_right₀ cardPos).mp
  calc
    _ ≤ _ := moment
    _ = _ := by ring

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusInfraredCorrelation

-- P1 SOURCE PaperA.IsingTorusInfraredFourier block
/-
module

public import PaperA.IsingTorusLaplacian
public import PaperA.IsingGaussianSecondMoment
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-! The finite Fourier-mode infrared bound for the homogeneous native
periodic Ising law. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical ComplexConjugate Fin.NatCast
open PaperA.FK PaperA.FK.Torus PaperA.Cubical

variable {L : ℕ} [NeZero L]

/-- The Laplacian energy of an additive character of the physical torus. -/
def torusCharEigenvalue (ψ : AddChar (Vertex L) ℂ) : ℝ :=
  ∑ d : Axis, (2 - 2 * (ψ (torusCoordinateStep d)).re)

theorem torusCharEigenvalue_nonneg (ψ : AddChar (Vertex L) ℂ) :
    0 ≤ torusCharEigenvalue ψ := by
  unfold torusCharEigenvalue
  apply Finset.sum_nonneg
  intro d _
  have re : (ψ (torusCoordinateStep d)).re ≤ 1 :=
    (Complex.re_le_norm _).trans_eq (ψ.norm_apply _)
  linarith

theorem torusLaplacian_char_re (ψ : AddChar (Vertex L) ℂ) (v : Vertex L) :
    torusLaplacian (fun u => (ψ u).re) v = torusCharEigenvalue ψ * (ψ v).re := by
  unfold torusLaplacian torusCharEigenvalue
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  dsimp only
  rw [ψ.map_add_eq_mul,sub_eq_add_neg v (torusCoordinateStep d),ψ.map_add_eq_mul,ψ.map_neg_eq_conj]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem torusLaplacian_char_im (ψ : AddChar (Vertex L) ℂ) (v : Vertex L) :
    torusLaplacian (fun u => (ψ u).im) v = torusCharEigenvalue ψ * (ψ v).im := by
  unfold torusLaplacian torusCharEigenvalue
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  dsimp only
  rw [ψ.map_add_eq_mul,sub_eq_add_neg v (torusCoordinateStep d),ψ.map_add_eq_mul,ψ.map_neg_eq_conj]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

/-- The unnormalized Fourier amplitude of one spin configuration. -/
def torusSpinMode (ψ : AddChar (Vertex L) ℂ) (s : Bits (Vertex L)) : ℂ :=
  ∑ v, (spinSign (s v) : ℂ) * ψ v

set_option maxHeartbeats 1200000 in
private theorem torus_eigenfunction_secondMoment {N : ℕ} [NeZero (2*N)]
    (hL : 5 ≤ 2*N) {K ell : ℝ} (hK : 0 < K) (hell : 0 < ell) (h : Vertex (2*N) → ℝ)
    (eigen : ∀ v, torusLaplacian h v = ell*h v) :
    ell * (∑ s, isingWeight (graph (2*N)) (fun _ => K) s * (∑ v, spinSign (s v)*h v)^2) ≤
      (∑ s, isingWeight (graph (2*N)) (fun _ => K) s) * (∑ v, (h v)^2) / K := by
  let G := graph (2*N)
  let W := isingWeight G (fun _ => K)
  let Z := ∑ s, W s
  let M := ∑ s, W s * (∑ v, spinSign (s v) * h v)^2
  let Q := ∑ v, (h v)^2
  have zPos : 0 < Z := by
    apply Finset.sum_pos
    · intro s _
      exact Real.exp_pos _
    · exact ⟨0,Finset.mem_univ _⟩
  have energy : perturbedBondEnergy G h = ell*Q := by
    rw [native_bond_energy_eq_laplacian hL h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [eigen]; ring
  have pairing (s : Bits (Vertex (2*N))) :
      spinGradientPairing G s h = ell*(∑ v, spinSign (s v)*h v) := by
    dsimp only [spinGradientPairing,G]
    rw [native_bond_pairing_eq_laplacian hL (fun v => spinSign (s v)) h,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [eigen]; ring
  have numerator :
      (∑ s, W s * (spinGradientPairing G s h)^2) = ell^2*M := by
    unfold M
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [pairing]; ring
  have bound := native_even_torus_gradient_secondMoment hL hK h
  change (∑ s, W s * (spinGradientPairing G s h)^2)/Z ≤ perturbedBondEnergy G h/K at bound
  rw [numerator,energy] at bound
  have reduced := (div_le_div_iff₀ zPos hK).mp bound
  change ell*M ≤ Z*Q/K
  apply (le_div_iff₀ hK).mpr
  apply (mul_le_mul_iff_right₀ hell).mp
  linarith only [reduced]

set_option maxHeartbeats 1500000 in
/-- The finite normalized spin-wave moment at an arbitrary nonzero
Laplacian eigenvalue. The volume factor converts the unnormalized mode
to the conventional Fourier transform of the two-point function. -/
theorem native_even_torus_infrared_mode {N : ℕ} [NeZero (2*N)]
    (hL : 5 ≤ 2*N) {K : ℝ} (hK : 0 < K) (ψ : AddChar (Vertex (2*N)) ℂ)
    (hψ : 0 < torusCharEigenvalue ψ) :
    (∑ s, isingWeight (graph (2*N)) (fun _ => K) s * ‖torusSpinMode ψ s‖^2) /
      (∑ s, isingWeight (graph (2*N)) (fun _ => K) s) ≤
        (Fintype.card (Vertex (2*N)) : ℝ) / (K*torusCharEigenvalue ψ) := by
  let G := graph (2*N)
  let W := isingWeight G (fun _ => K)
  let Z := ∑ s, W s
  let ell := torusCharEigenvalue ψ
  let f (v : Vertex (2*N)) := (ψ v).re
  let g (v : Vertex (2*N)) := (ψ v).im
  have zPos : 0 < Z := by
    apply Finset.sum_pos
    · intro s _
      exact Real.exp_pos _
    · exact ⟨0,Finset.mem_univ _⟩
  have re := torus_eigenfunction_secondMoment hL hK hψ f (torusLaplacian_char_re ψ)
  have im := torus_eigenfunction_secondMoment hL hK hψ g (torusLaplacian_char_im ψ)
  have mode (s : Bits (Vertex (2*N))) :
      ‖torusSpinMode ψ s‖^2 = (∑ v, spinSign (s v)*f v)^2 + (∑ v, spinSign (s v)*g v)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [torusSpinMode,Complex.mul_re,Complex.mul_im,f,g,pow_two]
  have total : (∑ v, (f v)^2) + (∑ v, (g v)^2) = (Fintype.card (Vertex (2*N)) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Vertex (2*N), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro v _
        have normOne : ‖ψ v‖^2 = (1:ℝ) := by rw [ψ.norm_apply]; norm_num
        rw [Complex.sq_norm,Complex.normSq_apply] at normOne
        simpa only [f,g,pow_two] using normOne
      _ = _ := by simp
  have combined : ell*(∑ s, W s * ‖torusSpinMode ψ s‖^2) ≤
      Z * (Fintype.card (Vertex (2*N)) : ℝ) / K := by
    simp only [mode,mul_add,Finset.sum_add_distrib]
    rw [← total]
    rw [mul_add Z,add_div]
    exact add_le_add re im
  change (∑ s, W s * ‖torusSpinMode ψ s‖^2)/Z ≤
    (Fintype.card (Vertex (2*N)) : ℝ)/(K*ell)
  apply (div_le_div_iff₀ zPos (mul_pos hK hψ)).mpr
  have h := (le_div_iff₀ hK).mp combined
  linarith only [h]

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusInfraredFourier

-- P1 SOURCE PaperA.IsingTorusInfraredFrequencies block
/-
module

public import PaperA.IsingTorusInfraredCorrelation
public import PaperA.IsingFiniteFourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Explicit frequencies on the physical torus. The Fourier
Laplacian eigenvalue controls the square of the maximum cyclic
coordinate of the frequency. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical ComplexConjugate Fin.NatCast
open PaperA.Cubical PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

def cyclicCoordinateToZMod : Fin L →+ ZMod L where
  toFun := ZMod.finEquiv L
  map_zero' := map_zero (ZMod.finEquiv L)
  map_add' := map_add (ZMod.finEquiv L)

/-- The character of the cyclic coordinate with frequency a. -/
def coordinateCharacter (a : Fin L) : AddChar (Fin L) ℂ :=
  (AddChar.zmodAddEquiv ((ZMod.finEquiv L) a)).compAddMonoidHom cyclicCoordinateToZMod

/-- Product character indexed by four cyclic frequencies. -/
def torusFrequencyCharacter (a : Vertex L) : AddChar (Vertex L) ℂ where
  toFun v := ∏ d : Axis, coordinateCharacter (a d) (v d)
  map_zero_eq_one' := by
    simp [AddChar.map_zero_eq_one]
  map_add_eq_mul' u v := by
    simp only [Pi.add_apply,AddChar.map_add_eq_mul,Finset.prod_mul_distrib]

theorem torusFrequencyCharacter_step (a : Vertex L) (d : Axis) :
    torusFrequencyCharacter a (torusCoordinateStep d) = coordinateCharacter (a d) 1 := by
  change (∏ i : Axis, coordinateCharacter (a i) (torusCoordinateStep d i)) =
    coordinateCharacter (a d) 1
  rw [Finset.prod_eq_single d]
  · simp [torusCoordinateStep]
  · intro j _ hj
    simp [torusCoordinateStep,Pi.single_eq_of_ne hj]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem coordinate_eq_nsmul_one (b : Fin L) : b.val • (1 : Fin L) = b := by
  have multiple (n : ℕ) : n • (1 : Fin L) = (n : Fin L) := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,ih,Nat.cast_succ]
  rw [multiple]
  exact Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt b.isLt])

private theorem coordinateCharacter_injective_at_one :
    Function.Injective (fun a : Fin L => coordinateCharacter a 1) := by
  intro a b eq
  change coordinateCharacter a 1 = coordinateCharacter b 1 at eq
  apply (ZMod.finEquiv L).injective
  apply AddChar.zmodAddEquiv.injective
  ext x
  obtain ⟨y,rfl⟩ := (ZMod.finEquiv L).surjective x
  change coordinateCharacter a y = coordinateCharacter b y
  conv_lhs => rw [← coordinate_eq_nsmul_one y,AddChar.map_nsmul_eq_pow,eq]
  rw [← AddChar.map_nsmul_eq_pow,coordinate_eq_nsmul_one]

theorem torusFrequencyCharacter_injective :
    Function.Injective (torusFrequencyCharacter (L := L)) := by
  intro a b eq
  funext d
  apply coordinateCharacter_injective_at_one
  have step := congrArg (fun ψ : AddChar (Vertex L) ℂ => ψ (torusCoordinateStep d)) eq
  simpa only [torusFrequencyCharacter_step] using step

def torusFrequencyEquiv : Vertex L ≃ AddChar (Vertex L) ℂ :=
  Equiv.ofBijective torusFrequencyCharacter
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨torusFrequencyCharacter_injective,AddChar.card_eq.symm⟩)

@[simp] theorem torusFrequencyEquiv_apply (a : Vertex L) :
    torusFrequencyEquiv a = torusFrequencyCharacter a := rfl

@[simp] theorem torusFrequencyCharacter_zero : torusFrequencyCharacter (0 : Vertex L) = 0 := by
  ext v
  change (∏ d : Axis, coordinateCharacter 0 (v d)) = 1
  have oneEq : AddChar.circleEquivComplex (1 : AddChar (ZMod L) Circle) =
      (1 : AddChar (ZMod L) ℂ) := by
    change AddChar.circleEquivComplex (0 : AddChar (ZMod L) Circle) = (0 : AddChar (ZMod L) ℂ)
    exact map_zero _
  simp [coordinateCharacter,cyclicCoordinateToZMod,oneEq]

/-- The maximum folded cyclic frequency. -/
def frequencyRadius (a : Vertex L) : ℕ :=
  Finset.univ.sup fun d : Axis => cycleNorm (a d)

theorem frequencyRadius_le_iff (a : Vertex L) (r : ℕ) :
    frequencyRadius a ≤ r ↔ a ∈ supBall (0 : Vertex L) r := by
  rw [mem_supBall,frequencyRadius,Finset.sup_le_iff]
  simp [coordDistance]

private theorem cycleNorm_double_le (a : Fin L) : 2*cycleNorm a ≤ L := by
  unfold cycleNorm
  by_cases az : a = 0
  · simp [az]
  · rw [Fin.val_neg,ite_eq_right az]
    have := a.isLt
    omega

theorem frequencyRadius_double_le (a : Vertex L) : 2*frequencyRadius a ≤ L := by
  obtain ⟨d,_,eq⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset Axis) Finset.univ_nonempty (fun d => cycleNorm (a d))
  unfold frequencyRadius
  rw [eq]
  exact cycleNorm_double_le _

theorem frequencyRadius_eq_zero_iff (a : Vertex L) :
    frequencyRadius a = 0 ↔ a = 0 := by
  constructor
  · intro zero
    have mem := (frequencyRadius_le_iff a 0).mp zero.le
    have dist := mem_supBall.mp mem
    funext d
    have dn := dist d
    change cycleNorm (a d - 0) ≤ 0 at dn
    rw [sub_zero] at dn
    by_contra ne
    change a d ≠ (0 : Fin L) at ne
    have valNZ : (a d).val ≠ 0 := fun h => ne (Fin.ext h)
    unfold cycleNorm at dn
    rw [Fin.val_neg,ite_eq_right ne] at dn
    have := (a d).isLt
    omega
  · rintro rfl
    simp [frequencyRadius,cycleNorm]

private theorem coordinateCharacter_re_one (a : Fin L) :
    (coordinateCharacter a 1).re = Real.cos (2*Real.pi*(a.val : ℝ)/L) := by
  have castEq : ZMod.finEquiv L a = ((a.val : ℤ) : ZMod L) := by
    rw [Int.cast_natCast]
    cases L with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      change a = (a.val : Fin (n+1))
      exact Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt a.isLt])
  have oneEq : cyclicCoordinateToZMod (L := L) 1 = 1 := by
    cases L with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [coordinateCharacter,AddChar.compAddMonoidHom_apply,oneEq,castEq,AddChar.zmodAddEquiv_apply]
  change ((AddChar.zmod L ((a.val : ℤ) : ZMod L) (1 : ZMod L) : Circle) : ℂ).re = _
  rw [show (1 : ZMod L) = ((1 : ℤ) : ZMod L) from Int.cast_one.symm,AddChar.zmod_intCast, Circle.coe_exp]
  simp only [Int.cast_natCast,Int.cast_one,mul_one,Complex.exp_mul_I,Complex.add_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.cos_ofReal_re,Complex.sin_ofReal_im,sub_zero,mul_zero,add_zero]
  rw [← mul_div_assoc]

private theorem cos_cycleNorm (a : Fin L) :
    Real.cos (2*Real.pi*(cycleNorm a : ℝ)/L) = Real.cos (2*Real.pi*(a.val : ℝ)/L) := by
  by_cases h : a.val ≤ (-a).val
  · simp [cycleNorm,min_eq_left h]
  · have ne : a ≠ 0 := by rintro rfl; exact h (by simp)
    unfold cycleNorm
    rw [min_eq_right (le_of_not_ge h),Fin.val_neg,ite_eq_right ne]
    rw [Nat.cast_sub (le_of_lt a.isLt)]
    have Lpos : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
    rw [show 2*Real.pi*((L : ℝ)-(a.val : ℝ))/L =
      2*Real.pi-2*Real.pi*(a.val : ℝ)/L by field_simp [Lpos.ne']]
    exact Real.cos_two_pi_sub _

private theorem coordinate_energy_lower (a : Fin L) :
    16*(cycleNorm a : ℝ)^2/(L : ℝ)^2 ≤ 2-2*(coordinateCharacter a 1).re := by
  have Lpos : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
  let t := (cycleNorm a : ℝ)/L
  have t0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) Lpos.le
  have tHalf : t ≤ 1/2 := by
    apply (div_le_iff₀ Lpos).mpr
    have h : (2 : ℝ)*(cycleNorm a : ℝ) ≤ L := by exact_mod_cast cycleNorm_double_le a
    linarith
  have bound : 2*t ≤ Real.sin (Real.pi*t) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le t0)
      (by linarith only [mul_le_mul_of_nonneg_left tHalf Real.pi_pos.le])
    convert h using 1
    field_simp [Real.pi_ne_zero]
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*t) bound 2
  rw [coordinateCharacter_re_one,← cos_cycleNorm,
    show 2*Real.pi*(cycleNorm a : ℝ)/L = 2*(Real.pi*t) by dsimp [t]; ring,
    Real.cos_two_mul_eq_one_sub]
  rw [show 16*(cycleNorm a : ℝ)^2/(L : ℝ)^2 = 4*(2*t)^2 by dsimp [t]; ring]
  linarith only [sq]

/-- The cosine dispersion relation bounds the inverse Laplacian on each
frequency shell by a constant times the reciprocal square of the shell. -/
theorem torusFrequency_eigenvalue_lower (a : Vertex L) :
    16*(frequencyRadius a : ℝ)^2 / (L : ℝ)^2 ≤ torusCharEigenvalue (torusFrequencyCharacter a) := by
  obtain ⟨d,_,eq⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset Axis) Finset.univ_nonempty (fun d => cycleNorm (a d))
  change frequencyRadius a = cycleNorm (a d) at eq
  rw [eq]
  refine (coordinate_energy_lower (a d)).trans ?_
  unfold torusCharEigenvalue
  have termNonneg (i : Axis) :
      0 ≤ 2-2*(torusFrequencyCharacter a (torusCoordinateStep i)).re := by
    rw [torusFrequencyCharacter_step]
    exact (by positivity : 0 ≤ 16*(cycleNorm (a i):ℝ)^2/(L:ℝ)^2).trans (coordinate_energy_lower _)
  simpa only [torusFrequencyCharacter_step] using
    Finset.single_le_sum (f := fun i : Axis => 2-2*(torusFrequencyCharacter a (torusCoordinateStep i)).re)
      (fun i _ => termNonneg i) (Finset.mem_univ d)

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusInfraredFrequencies

-- P1 SOURCE PaperA.IsingTorusInfraredModeEstimates block
/-
module

public import PaperA.IsingTorusInfraredSpatialRows
public import PaperA.IsingTorusInfraredZeroMode

/-! Uniform spectral estimates for a torus period that is a multiple of
the spatial scale. The zero mode is handled separately by the
subcritical limit. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

theorem torusFrequencyCorrelation_ir_upper {N : ℕ} [NeZero (2*N)]
    (hL : 5 ≤ 2*N) {K A : ℝ} (hK : 0 < K) (hA : (16*K)⁻¹ ≤ A)
    (a : Vertex (2*N)) (ne : a ≠ 0) :
    torusFrequencyCorrelation K a ≤ A*(2*N : ℝ)^2/(frequencyRadius a : ℝ)^2 := by
  let r := (frequencyRadius a : ℝ)
  let ell := torusCharEigenvalue (torusFrequencyCharacter a)
  have size : 0 < (2*N : ℝ) := by exact_mod_cast (show 0 < 2*N by omega)
  have rPos : 0 < r := by
    dsimp [r]
    exact_mod_cast (Nat.pos_of_ne_zero (fun eq => ne ((frequencyRadius_eq_zero_iff a).mp eq)))
  have eig : 16*r^2/(2*N : ℝ)^2 ≤ ell := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using torusFrequency_eigenvalue_lower a
  have legit : torusFrequencyCharacter a ≠ 0 := by
    intro eq
    exact ne (torusFrequencyCharacter_injective (eq.trans torusFrequencyCharacter_zero.symm))
  calc
    _ ≤ 1/(K*ell) := native_even_torus_fourier_correlation_le hL hK _ legit
    _ ≤ 1/(K*(16*r^2/(2*N : ℝ)^2)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left eig hK.le)
    _ = (16*K)⁻¹*(2*N : ℝ)^2/r^2 := by field_simp [hK.ne',rPos.ne',size.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (sq_nonneg _)) (sq_nonneg _)

private theorem torusVolume_eq_period_pow (L : ℕ) [NeZero L] :
    (Fintype.card (Vertex L) : ℝ) = (L : ℝ)^4 := by
  simp [Vertex,Axis]

private theorem lowMass_split (K : ℝ) (m : ℕ) :
    lowSpectralMass L K m =
      (torusFrequencyCorrelation K (0 : Vertex L) +
        ∑ a ∈ Finset.univ.filter (fun a : Vertex L => frequencyRadius a ∈ Finset.Icc 1 m),
          torusFrequencyCorrelation K a) / (Fintype.card (Vertex L) : ℝ) := by
  let S := Finset.univ.filter (fun a : Vertex L => frequencyRadius a ∈ Finset.Icc 1 m)
  have noZero : (0 : Vertex L) ∉ S := by
    have rz := (frequencyRadius_eq_zero_iff (0 : Vertex L)).mpr rfl
    simp [S,rz]
  have eq :
      Finset.univ.filter (fun a : Vertex L => frequencyRadius a ≤ m) = insert 0 S := by
    ext a
    by_cases zero : a = 0
    · subst a
      simp [(frequencyRadius_eq_zero_iff (0 : Vertex L)).mpr rfl]
    · have pos := Nat.pos_of_ne_zero (fun h => zero ((frequencyRadius_eq_zero_iff a).mp h))
      simp [S,zero,Nat.one_le_iff_ne_zero.mpr pos.ne']
  unfold lowSpectralMass
  rw [eq,Finset.sum_insert noZero]

theorem lowSpectralMass_le_of_ir_envelope {K A Z : ℝ} (hA : 0 ≤ A) (m : ℕ)
    (zeroCap : torusFrequencyCorrelation K (0 : Vertex L)/(Fintype.card (Vertex L) : ℝ) ≤ Z)
    (bound : ∀ a : Vertex L, a ≠ 0 →
      torusFrequencyCorrelation K a ≤ A*(L : ℝ)^2/(frequencyRadius a : ℝ)^2) :
    lowSpectralMass L K m ≤ Z + 80*A*(m : ℝ)^2/(L : ℝ)^2 := by
  rw [lowMass_split,add_div]
  apply add_le_add zeroCap
  have estimate := frequency_low_sum_bound (L := L) hA bound m
  rw [torusVolume_eq_period_pow]
  calc
    _ ≤ (80*A*(L : ℝ)^2*(m : ℝ)^2)/(L : ℝ)^4 :=
      div_le_div_of_nonneg_right estimate (by positivity)
    _ = _ := by
      have pos : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
      field_simp [pos.ne']

theorem highSpectralSquareMass_le_of_ir_envelope {K A : ℝ} (m : ℕ)
    (hm : 0 < m) (fit : m ≤ L/2) (nonneg : ∀ a : Vertex L, 0 ≤ torusFrequencyCorrelation K a)
    (bound : ∀ a : Vertex L, a ≠ 0 →
      torusFrequencyCorrelation K a ≤ A*(L : ℝ)^2/(frequencyRadius a : ℝ)^2) :
    highSpectralSquareMass L K m ≤
      80*A^2*(Real.log ((L/2 : ℕ) : ℝ)-Real.log (m : ℝ)) := by
  have estimate := frequency_high_square_sum_bound (L := L) nonneg bound m hm fit
  unfold highSpectralSquareMass
  rw [torusVolume_eq_period_pow]
  calc
    _ ≤ (80*A^2*(L : ℝ)^4*(Real.log ((L/2 : ℕ) : ℝ)-Real.log (m : ℝ)))/(L : ℝ)^4 :=
      div_le_div_of_nonneg_right estimate (by positivity)
    _ = _ := by
      have pos : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
      field_simp [pos.ne']

/-- Uniform spectral data on the period L = 8*b*m when the constant
mode is at most b^(-2), with cutoff m. -/
theorem native_scaled_torus_spectral_estimates {b m : ℕ} (hb : 0 < b) (hm : 0 < m)
    [NeZero (2*(4*b*m))] {K A : ℝ} (hK : 0 < K) (hA : (16*K)⁻¹ ≤ A)
    (zeroCap : torusFrequencyCorrelation K (0 : Vertex (2*(4*b*m))) /
      (Fintype.card (Vertex (2*(4*b*m))) : ℝ) ≤ 1/(b : ℝ)^2) :
    lowSpectralMass (2*(4*b*m)) K m ≤ (1+80*A)/(b : ℝ)^2 ∧
    (∀ a : Vertex (2*(4*b*m)), m < frequencyRadius a →
      torusFrequencyCorrelation K a ≤ 64*A*(b : ℝ)^2) ∧
    highSpectralSquareMass (2*(4*b*m)) K m ≤ 80*A^2*Real.log (4*(b : ℝ)) := by
  let N := 4*b*m
  have bPos : (0 : ℝ) < b := by exact_mod_cast hb
  have mPos : (0 : ℝ) < m := by exact_mod_cast hm
  have apos : 0 < A := (inv_pos.mpr (by positivity : 0 < 16*K)).trans_le hA
  have bm : b*m ≥ 1 := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hb.ne' hm.ne')
  have enough : 5 ≤ 2*N := by
    have nLower : 4 ≤ N := by
      simpa only [N, mul_assoc, mul_one] using Nat.mul_le_mul_left 4 bm
    omega
  have fit : m ≤ (2*N)/2 := by
    dsimp [N]
    rw [Nat.mul_div_right _ (by norm_num : 0 < 2)]
    exact Nat.le_mul_of_pos_left m (by positivity)
  have size : ((2*N : ℕ) : ℝ) = 8*(b : ℝ)*(m : ℝ) := by dsimp [N]; push_cast; ring
  have bound (a : Vertex (2*N)) (ne : a ≠ 0) :
      torusFrequencyCorrelation K a ≤ A*((2*N : ℕ) : ℝ)^2/(frequencyRadius a : ℝ)^2 := by
    push_cast
    exact torusFrequencyCorrelation_ir_upper enough hK hA a ne
  refine ⟨?_,?_,?_⟩
  · have hlo := lowSpectralMass_le_of_ir_envelope (L := 2*N) apos.le m zeroCap bound
    rw [size] at hlo
    have loose : 80*A*(m : ℝ)^2/(8*(b : ℝ)*(m : ℝ))^2 ≤ 80*A/(b : ℝ)^2 := by
      have eq : 80*A*(m : ℝ)^2/(8*(b : ℝ)*(m : ℝ))^2 = (80*A/(b : ℝ)^2)/64 := by
        field_simp [bPos.ne',mPos.ne']; ring
      rw [eq]
      exact div_le_self (by positivity) (by norm_num)
    exact hlo.trans ((add_le_add_right loose (1/(b : ℝ)^2)).trans_eq (by ring))
  · intro a large
    have ne : a ≠ 0 := by
      intro z
      have := (frequencyRadius_eq_zero_iff a).mpr z
      omega
    have m_le : (m : ℝ) ≤ frequencyRadius a := by exact_mod_cast large.le
    calc
      _ ≤ A*((2*N : ℕ) : ℝ)^2/(frequencyRadius a : ℝ)^2 := bound a ne
      _ ≤ A*((2*N : ℕ) : ℝ)^2/(m : ℝ)^2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos mPos _) (pow_le_pow_left₀ mPos.le m_le _)
      _ = _ := by rw [size]; field_simp [mPos.ne']; ring
  · have hi := highSpectralSquareMass_le_of_ir_envelope (L := 2*N) m hm fit
      (torusFrequencyCorrelation_nonneg enough hK.le) bound
    have logRatio : Real.log (((2*N)/2 : ℕ) : ℝ)-Real.log (m : ℝ) = Real.log (4*(b : ℝ)) := by
      rw [Nat.mul_div_right _ (by norm_num : 0 < 2)]
      dsimp [N]
      push_cast
      rw [Real.log_mul (by positivity) mPos.ne']
      ring
    rwa [logRatio] at hi

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusInfraredModeEstimates

-- P1 SOURCE PaperA.IsingTorusInfraredShellSums block
/-
module

public import PaperA.IsingTorusInfraredFrequencies
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Four-dimensional mode counting for the first and square infrared
sums. The outermost Nyquist shell is included. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

def frequencyShell (L : ℕ) [NeZero L] (r : ℕ) : Finset (Vertex L) :=
  Finset.univ.filter fun a => frequencyRadius a = r

theorem mem_frequencyShell {a : Vertex L} {r : ℕ} :
    a ∈ frequencyShell L r ↔ frequencyRadius a = r := by
  simp [frequencyShell]

theorem frequencyShell_eq_supShell {r : ℕ} (hr : 0 < r) :
    frequencyShell L r = supShell (0 : Vertex L) r := by
  ext a
  rw [mem_frequencyShell,supShell,Finset.mem_sdiff,
    ← frequencyRadius_le_iff,← frequencyRadius_le_iff]
  omega

/-- A cubic cardinality bound, valid also on the last shell of an even
period where the two sides of the coordinate interval touch. -/
theorem frequencyShell_card_le (r : ℕ) (hr : 0 < r) :
    ((frequencyShell L r).card : ℝ) ≤ 80*(r : ℝ)^3 := by
  by_cases within : 2*r ≤ L
  · have sub : supBall (0 : Vertex L) (r-1) ⊆ supBall 0 r := by
      intro a ha
      apply (frequencyRadius_le_iff a r).mp
      exact ((frequencyRadius_le_iff a (r-1)).mpr ha).trans (Nat.sub_le _ _)
    have outer : (supBall (0 : Vertex L) r).card ≤ (2*r+1)^4 := by
      by_cases proper : 2*r < L
      · exact (supBall_card 0 proper).le
      · have equal : 2*r = L := by omega
        have total : Fintype.card (Vertex L) = L^4 := by simp [Vertex,Axis]
        calc
          _ ≤ Fintype.card (Vertex L) := Finset.card_le_univ _
          _ = L^4 := total
          _ ≤ _ := by rw [← equal]; exact Nat.pow_le_pow_left (by omega) _
    have inner := supBall_card (0 : Vertex L) (show 2*(r-1) < L by omega)
    rw [frequencyShell_eq_supShell hr,supShell,Finset.card_sdiff_of_subset sub,
      Nat.cast_sub (Finset.card_le_card sub),inner]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    have outer' : ((supBall (0 : Vertex L) r).card : ℝ) ≤ (2*(r : ℝ)+1)^4 := by
      exact_mod_cast outer
    have rone : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have rp : (r : ℝ) ≤ (r : ℝ)^3 := le_self_pow₀ rone (by norm_num : 3 ≠ 0)
    simp only [Nat.cast_one]
    calc
      _ ≤ (2*(r : ℝ)+1)^4 - (2*((r : ℝ)-1)+1)^4 := sub_le_sub_right outer' _
      _ = 64*(r : ℝ)^3+16*(r : ℝ) := by ring
      _ ≤ _ := by linarith only [rp]
  · have empty : frequencyShell L r = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have ha' := mem_frequencyShell.mp ha
      have bound := frequencyRadius_double_le a
      omega
    rw [empty,Finset.card_empty,Nat.cast_zero]
    positivity

private theorem sum_grouped_frequencyRadius (S : Finset ℕ) (f : Vertex L → ℝ) :
    (∑ a ∈ Finset.univ.filter (fun a : Vertex L => frequencyRadius a ∈ S), f a) =
      ∑ r ∈ S, ∑ a ∈ frequencyShell L r, f a := by
  let T := Finset.univ.filter fun a : Vertex L => frequencyRadius a ∈ S
  have maps (a : Vertex L) (ha : a ∈ T) : frequencyRadius a ∈ S :=
    (Finset.mem_filter.mp ha).2
  calc
    _ = ∑ r ∈ S, ∑ a ∈ T.filter (fun a => frequencyRadius a = r), f a :=
      (Finset.sum_fiberwise_of_maps_to maps f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      have eq : T.filter (fun a => frequencyRadius a = r) = frequencyShell L r := by
        ext a
        simp only [T,frequencyShell,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨And.right,fun eq => ⟨eq.symm ▸ hr,eq⟩⟩
      rw [eq]

private theorem harmonic_Ioc_le_log (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    (∑ r ∈ Finset.Ioc m n, ((r : ℝ)⁻¹)) ≤ Real.log (n : ℝ)-Real.log (m : ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [Finset.sum_Ioc_succ_top h]
    have hn : (0 : ℝ) < n := by exact_mod_cast hm.trans_le h
    have hn' : 0 < (n : ℝ)+1 := by positivity
    have step := Real.log_le_sub_one_of_pos (div_pos hn hn')
    rw [Real.log_div hn.ne' hn'.ne'] at step
    have rearrange : (n : ℝ)/((n : ℝ)+1)-1 = -((n : ℝ)+1)⁻¹ := by
      field_simp [hn'.ne']
      ring
    rw [rearrange] at step
    push_cast
    linarith only [ih,step]

section Quantitative

variable {g : Vertex L → ℝ} {A : ℝ}
variable (hA : 0 ≤ A) (nonneg : ∀ a, 0 ≤ g a)
variable (infrared : ∀ a : Vertex L, a ≠ 0 →
  g a ≤ A*(L : ℝ)^2/(frequencyRadius a : ℝ)^2)

include hA infrared in
/-- Uniform envelope for inverse-square coefficients below a positive
cutoff, excluding the constant mode. -/
theorem frequency_low_sum_bound (m : ℕ) :
    (∑ a ∈ Finset.univ.filter (fun a : Vertex L => frequencyRadius a ∈ Finset.Icc 1 m), g a) ≤
      80*A*(L : ℝ)^2*(m : ℝ)^2 := by
  rw [sum_grouped_frequencyRadius]
  have shell (r : ℕ) (hr : r ∈ Finset.Icc 1 m) :
      (∑ a ∈ frequencyShell L r, g a) ≤ 80*A*(L : ℝ)^2*(r : ℝ) := by
    have rPos : (0 : ℝ) < r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    have denom := pow_pos rPos 2
    calc
      _ ≤ ∑ _a ∈ frequencyShell L r, A*(L : ℝ)^2/(r : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro a ha
        have rad := mem_frequencyShell.mp ha
        have ne : a ≠ 0 := by
          intro z
          have rz := (frequencyRadius_eq_zero_iff a).mpr z
          exact rPos.ne' (by exact_mod_cast rad.symm.trans rz)
        simpa only [rad] using infrared a ne
      _ = ((frequencyShell L r).card : ℝ) * (A*(L : ℝ)^2/(r : ℝ)^2) := by
        simp [nsmul_eq_mul]
      _ ≤ (80*(r : ℝ)^3) * (A*(L : ℝ)^2/(r : ℝ)^2) :=
        mul_le_mul_of_nonneg_right (frequencyShell_card_le r (by exact_mod_cast rPos)) (by positivity)
      _ = _ := by field_simp [rPos.ne']
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 m, 80*A*(L : ℝ)^2*(r : ℝ) := Finset.sum_le_sum shell
    _ ≤ ∑ _r ∈ Finset.Icc 1 m, 80*A*(L : ℝ)^2*(m : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hr).2) (by positivity)
    _ = _ := by simp [nsmul_eq_mul,Nat.card_Icc,pow_two]; ring

include nonneg infrared in
/-- The squared high-frequency envelope in four dimensions grows only
logarithmically in the ratio of the maximum radius to the cutoff. -/
theorem frequency_high_square_sum_bound (m : ℕ) (hm : 0 < m) (fit : m ≤ L/2) :
    (∑ a ∈ Finset.univ.filter (fun a : Vertex L => m < frequencyRadius a), (g a)^2) ≤
      80*A^2*(L : ℝ)^4*(Real.log ((L/2 : ℕ) : ℝ)-Real.log (m : ℝ)) := by
  have support : (Finset.univ.filter fun a : Vertex L => m < frequencyRadius a) =
      (Finset.univ.filter fun a : Vertex L => frequencyRadius a ∈ Finset.Ioc m (L/2)) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioc]
    exact ⟨fun h => ⟨h,by have := frequencyRadius_double_le a; omega⟩,And.left⟩
  rw [support,sum_grouped_frequencyRadius]
  have shell (r : ℕ) (hr : r ∈ Finset.Ioc m (L/2)) :
      (∑ a ∈ frequencyShell L r, (g a)^2) ≤ 80*A^2*(L : ℝ)^4*(r : ℝ)⁻¹ := by
    have hr' : 0 < r := hm.trans (Finset.mem_Ioc.mp hr).1
    have rPos : (0 : ℝ) < r := by exact_mod_cast hr'
    calc
      _ ≤ ∑ _a ∈ frequencyShell L r, (A*(L : ℝ)^2/(r : ℝ)^2)^2 := by
        apply Finset.sum_le_sum
        intro a ha
        have rad := mem_frequencyShell.mp ha
        have ne : a ≠ 0 := by
          intro z
          exact hr'.ne' (rad.symm.trans ((frequencyRadius_eq_zero_iff a).mpr z))
        exact pow_le_pow_left₀ (nonneg a) (by simpa only [rad] using infrared a ne) 2
      _ = ((frequencyShell L r).card : ℝ) * (A*(L : ℝ)^2/(r : ℝ)^2)^2 := by
        simp [nsmul_eq_mul]
      _ ≤ (80*(r : ℝ)^3) * (A*(L : ℝ)^2/(r : ℝ)^2)^2 :=
        mul_le_mul_of_nonneg_right (frequencyShell_card_le r hr') (by positivity)
      _ = _ := by field_simp [rPos.ne']
  calc
    _ ≤ ∑ r ∈ Finset.Ioc m (L/2), 80*A^2*(L : ℝ)^4*(r : ℝ)⁻¹ := Finset.sum_le_sum shell
    _ = 80*A^2*(L : ℝ)^4*(∑ r ∈ Finset.Ioc m (L/2), (r : ℝ)⁻¹) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_Ioc_le_log m (L/2) hm fit) (by positivity)

end Quantitative
end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusInfraredShellSums

-- P1 SOURCE PaperA.IsingTorusInfraredSpatialFourier block
/-
module

public import PaperA.IsingFiniteFourierConvolution
public import PaperA.IsingTorusInfraredCorrelation
import PaperA.NativeXiPaperCertificate
import PaperA.IsingFiniteSet

/-! Fourier inversion and spatial test functions for the native torus
two-point kernel. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical ComplexConjugate
open PaperA.FK PaperA.FK.Torus PaperA.Cubical PaperA.Ising.Torus PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

/-- Covariance based at the origin on the native four-dimensional torus. -/
def torusSpatialCorrelation (K : ℝ) (z : Vertex L) : ℝ :=
  isingCorrelation (graph L) (fun _ => K) 0 z

theorem torusSpatialCorrelation_nonneg {K : ℝ} (hK : 0 ≤ K) (z : Vertex L) :
    0 ≤ torusSpatialCorrelation K z := by
  unfold torusSpatialCorrelation
  rw [isingCorrelation_eq_source _ _ (fun _ => hK)]
  have activity : 0 ≤ Real.tanh K := by
    rcases hK.eq_or_lt with rfl | pos
    · simp
    · exact (native_xi_positive_tanh pos).le
  exact sourceCorrelation_nonneg _ _ (fun _ => activity) _ _

theorem torusSpatialCorrelation_even (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K) (z : Vertex L) :
    torusSpatialCorrelation K (-z) = torusSpatialCorrelation K z := by
  unfold torusSpatialCorrelation
  have shift := isingCorrelation_translation hL hK z (0 : Vertex L) (-z)
  simp only [zero_add,neg_add_cancel] at shift
  exact shift.symm.trans (isingCorrelation_swap _ _ _)

theorem finiteFourier_torusSpatialCorrelation (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K)
    (ψ : AddChar (Vertex L) ℂ) :
    finiteFourier (fun z => (torusSpatialCorrelation K z : ℂ)) ψ =
      (torusCorrelationFourier K ψ : ℂ) := by
  unfold finiteFourier torusCorrelationFourier
  have star :
      conj (∑ z, (torusSpatialCorrelation K z : ℂ)*conj (ψ z)) =
        ∑ z, (torusSpatialCorrelation K z : ℂ)*conj (ψ z) := by
    rw [map_sum]
    simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    have shift := Equiv.sum_comp (Equiv.neg (Vertex L))
      (fun z => (torusSpatialCorrelation K z : ℂ)*ψ z)
    change (∑ z, (torusSpatialCorrelation K (-z) : ℂ)*ψ (-z)) = _ at shift
    simp only [torusSpatialCorrelation_even hL hK,ψ.map_neg_eq_conj] at shift
    exact shift.symm
  have imZero : (∑ z, (torusSpatialCorrelation K z : ℂ)*conj (ψ z)).im = 0 := by
    have him := congrArg Complex.im star
    rw [Complex.conj_im] at him
    linarith
  apply Complex.ext
  · simp [Complex.re_sum,Complex.mul_re,torusSpatialCorrelation,mul_comm]
  · simpa only [Complex.ofReal_im] using imZero

theorem torusSpatialCorrelation_fourier_inversion (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K)
    (v : Vertex L) :
    finiteFourierInverse (fun ψ => (torusCorrelationFourier K ψ : ℂ)) v =
      (torusSpatialCorrelation K v : ℂ) := by
  have transform := funext (finiteFourier_torusSpatialCorrelation hL hK)
  rw [← transform,finiteFourierInverse_apply_fourier]

/-- A finite real spatial test of the covariance is weighted in Fourier
space by the squared modulus of its transform. -/
theorem torusSpatialCorrelation_test_quadratic (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K)
    (f : Vertex L → ℝ) :
    (∑ x, ∑ y, f x*f y*torusSpatialCorrelation K (x-y)) =
      (Fintype.card (Vertex L) : ℝ)⁻¹ *
        ∑ ψ, torusCorrelationFourier K ψ * ‖finiteFourier (fun v => (f v : ℂ)) ψ‖^2 := by
  have eq := finiteFourier_real_test_quadratic (fun z => (torusSpatialCorrelation K z : ℂ)) f
  simp only [finiteFourier_torusSpatialCorrelation hL hK] at eq
  apply Complex.ofReal_injective
  push_cast
  push_cast at eq
  exact eq

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusInfraredSpatialFourier

-- P1 SOURCE PaperA.IsingTorusInfraredSpatialRows block
/-
module

public import PaperA.IsingTorusInfraredSpatialFourier
public import PaperA.IsingTorusInfraredShellSums

/-! Local spatial sums from the low and high parts of the discrete
Fourier transform. These are the two norms used by the critical
window comparison. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical ComplexConjugate
open PaperA.Cubical PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

def torusFrequencyCorrelation (K : ℝ) (a : Vertex L) : ℝ :=
  torusCorrelationFourier K (torusFrequencyCharacter a)

def lowSpectralMass (L : ℕ) [NeZero L] (K : ℝ) (m : ℕ) : ℝ :=
  (∑ a ∈ Finset.univ.filter (fun a : Vertex L => frequencyRadius a ≤ m),
    torusFrequencyCorrelation K a) / (Fintype.card (Vertex L) : ℝ)

def highSpectralSquareMass (L : ℕ) [NeZero L] (K : ℝ) (m : ℕ) : ℝ :=
  (∑ a ∈ Finset.univ.filter (fun a : Vertex L => m < frequencyRadius a),
    (torusFrequencyCorrelation K a)^2) / (Fintype.card (Vertex L) : ℝ)

private theorem sum_torusFrequency {R : Type*} [AddCommMonoid R]
    (f : AddChar (Vertex L) ℂ → R) :
    (∑ ψ, f ψ) = ∑ a, f (torusFrequencyCharacter a) := by
  simpa only [torusFrequencyEquiv_apply] using (Equiv.sum_comp (torusFrequencyEquiv (L := L)) f).symm

private theorem torusVolume_pos (L : ℕ) [NeZero L] : 0 < (Fintype.card (Vertex L) : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := Vertex L))

theorem torusFrequencyCorrelation_nonneg (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K) (a : Vertex L) :
    0 ≤ torusFrequencyCorrelation K a := torusCorrelationFourier_nonneg hL hK _

private def lowCoefficients (K : ℝ) (m : ℕ) (ψ : AddChar (Vertex L) ℂ) : ℂ :=
  if frequencyRadius (torusFrequencyEquiv.symm ψ) ≤ m then (torusCorrelationFourier K ψ : ℂ) else 0

private def highCoefficients (K : ℝ) (m : ℕ) (ψ : AddChar (Vertex L) ℂ) : ℂ :=
  if m < frequencyRadius (torusFrequencyEquiv.symm ψ) then (torusCorrelationFourier K ψ : ℂ) else 0

private theorem lowCoefficients_frequency (K : ℝ) (m : ℕ) (a : Vertex L) :
    lowCoefficients K m (torusFrequencyCharacter a) =
      if frequencyRadius a ≤ m then (torusFrequencyCorrelation K a : ℂ) else 0 := by
  have inv : torusFrequencyEquiv.symm (torusFrequencyCharacter a) = a :=
    (torusFrequencyEquiv (L := L)).symm_apply_apply a
  simp only [lowCoefficients,torusFrequencyCorrelation,inv]

private theorem highCoefficients_frequency (K : ℝ) (m : ℕ) (a : Vertex L) :
    highCoefficients K m (torusFrequencyCharacter a) =
      if m < frequencyRadius a then (torusFrequencyCorrelation K a : ℂ) else 0 := by
  have inv : torusFrequencyEquiv.symm (torusFrequencyCharacter a) = a :=
    (torusFrequencyEquiv (L := L)).symm_apply_apply a
  simp only [highCoefficients,torusFrequencyCorrelation,inv]

private theorem coefficient_split (K : ℝ) (m : ℕ) (ψ : AddChar (Vertex L) ℂ) :
    (torusCorrelationFourier K ψ : ℂ) = lowCoefficients K m ψ + highCoefficients K m ψ := by
  by_cases hm : frequencyRadius (torusFrequencyEquiv.symm ψ) ≤ m
  · rw [lowCoefficients,highCoefficients,ite_eq_left hm,ite_eq_right (not_lt_of_ge hm),add_zero]
  · rw [lowCoefficients,highCoefficients,ite_eq_right hm,ite_eq_left (lt_of_not_ge hm),zero_add]

private theorem low_inverse_norm_le (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K) (m : ℕ) (v : Vertex L) :
    ‖finiteFourierInverse (lowCoefficients K m) v‖ ≤ lowSpectralMass L K m := by
  let V := (Fintype.card (Vertex L) : ℝ)
  have size : 0 < V := torusVolume_pos L
  have mass : (∑ ψ : AddChar (Vertex L) ℂ, ‖lowCoefficients K m ψ‖) =
      ∑ a ∈ Finset.univ.filter (fun a : Vertex L => frequencyRadius a ≤ m),
        torusFrequencyCorrelation K a := by
    rw [sum_torusFrequency,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    rw [lowCoefficients_frequency]
    split
    · simp [Complex.norm_real,Real.norm_of_nonneg (torusFrequencyCorrelation_nonneg hL hK a)]
    · simp
  unfold finiteFourierInverse lowSpectralMass
  rw [norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul,← mass]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr size.le)
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,AddChar.norm_apply,mul_one]

private theorem high_inverse_square_sum (K : ℝ) (m : ℕ) :
    (∑ v : Vertex L, ‖finiteFourierInverse (highCoefficients K m) v‖^2) = highSpectralSquareMass L K m := by
  rw [finiteFourierInverse_parseval]
  unfold highSpectralSquareMass
  congr 1
  rw [sum_torusFrequency,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rw [highCoefficients_frequency]
  split <;> simp [Complex.norm_real,sq_abs]

/-- Local square-sum estimate from the low-mode mass and the global
high-mode square sum. -/
theorem torus_spatial_square_sum_of_spectrum (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K)
    (m : ℕ) (S : Finset (Vertex L)) :
    (∑ v ∈ S, (torusSpatialCorrelation K v)^2) ≤
      2*(S.card : ℝ)*(lowSpectralMass L K m)^2 + 2*highSpectralSquareMass L K m := by
  let lo := finiteFourierInverse (V := Vertex L) (lowCoefficients K m)
  let hi := finiteFourierInverse (V := Vertex L) (highCoefficients K m)
  have split (v : Vertex L) : (torusSpatialCorrelation K v : ℂ) = lo v + hi v := by
    rw [← torusSpatialCorrelation_fourier_inversion hL hK v]
    unfold lo hi finiteFourierInverse
    simp only [coefficient_split K m,add_mul,Finset.sum_add_distrib,mul_add]
  have localBound (v : Vertex L) :
      (torusSpatialCorrelation K v)^2 ≤ 2*(lowSpectralMass L K m)^2 + 2*‖hi v‖^2 := by
    have low := low_inverse_norm_le hL hK m v
    have hs := norm_add_le (lo v) (hi v)
    rw [← split,Complex.norm_real] at hs
    have hg : (torusSpatialCorrelation K v)^2 = ‖torusSpatialCorrelation K v‖^2 := by
      rw [Real.norm_eq_abs,sq_abs]
    have hg' := pow_le_pow_left₀ (norm_nonneg _) hs 2
    have loSq := pow_le_pow_left₀ (norm_nonneg _) low 2
    rw [hg]
    calc
      _ ≤ (‖lo v‖ + ‖hi v‖)^2 := hg'
      _ ≤ 2*(‖lo v‖^2) + 2*(‖hi v‖^2) := by nlinarith only [sq_nonneg (‖lo v‖-‖hi v‖)]
      _ ≤ _ := by linarith only [loSq]
  have subset :
      (∑ v ∈ S, ‖hi v‖^2) ≤ highSpectralSquareMass L K m := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (f := fun v => ‖hi v‖^2) (fun v _ _ => sq_nonneg _)
    exact h.trans_eq (high_inverse_square_sum K m)
  calc
    _ ≤ ∑ v ∈ S, (2*(lowSpectralMass L K m)^2 + 2*‖hi v‖^2) := Finset.sum_le_sum (fun v _ => localBound v)
    _ = 2*(S.card : ℝ)*(lowSpectralMass L K m)^2 + 2*(∑ v ∈ S, ‖hi v‖^2) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      simp [nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left subset (show 0 ≤ (2 : ℝ) by norm_num))

private def indicator (S : Finset (Vertex L)) (v : Vertex L) : ℝ := if v ∈ S then 1 else 0

omit [NeZero L] in
private theorem indicator_sum (S : Finset (Vertex L)) :
    (∑ v, indicator S v) = (S.card : ℝ) := by
  unfold indicator
  rw [← Finset.sum_filter]
  simp [show Finset.univ.filter (fun v => v ∈ S) = S from by ext v; simp]

omit [NeZero L] in
private theorem indicator_square_sum (S : Finset (Vertex L)) :
    (∑ v, (indicator S v)^2) = (S.card : ℝ) := by
  rw [← indicator_sum]
  exact Finset.sum_congr rfl fun v _ => by unfold indicator; split <;> norm_num

private theorem indicator_test_eq (K : ℝ) (S : Finset (Vertex L)) :
    (∑ x, ∑ y, indicator S x*indicator S y*torusSpatialCorrelation K (x-y)) =
      ∑ x ∈ S, ∑ y ∈ S, torusSpatialCorrelation K (x-y) := by
  have filter_eq : Finset.univ.filter (fun v => v ∈ S) = S := by ext v; simp
  rw [← filter_eq,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx,filter_eq,← filter_eq,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ S <;> simp [indicator,hx,hy]
  · rw [ite_eq_right hx]
    simp [indicator,hx]

/-- Bound the covariance quadratic form of an indicator using the low
spectral mass and a uniform bound above the frequency cutoff. -/
theorem torus_indicator_test_of_spectrum (hL : 5 ≤ L) {K : ℝ} (hK : 0 ≤ K)
    (m : ℕ) (S : Finset (Vertex L)) {H : ℝ} (hH : 0 ≤ H)
    (high : ∀ a : Vertex L, m < frequencyRadius a → torusFrequencyCorrelation K a ≤ H) :
    (∑ x ∈ S, ∑ y ∈ S, torusSpatialCorrelation K (x-y)) ≤
      (S.card : ℝ)^2*lowSpectralMass L K m + H*(S.card : ℝ) := by
  let f := indicator S
  let V := (Fintype.card (Vertex L) : ℝ)
  let W (a : Vertex L) := ‖finiteFourier (fun v => (f v : ℂ)) (torusFrequencyCharacter a)‖^2
  have Vpos : 0 < V := torusVolume_pos L
  have Wnonneg (a : Vertex L) : 0 ≤ W a := sq_nonneg _
  have cap (a : Vertex L) : W a ≤ (S.card : ℝ)^2 := by
    have le := finiteFourier_real_nonnegative_norm_le f (fun v => by unfold f indicator; split <;> norm_num)
      (torusFrequencyCharacter a)
    rw [indicator_sum S] at le
    exact pow_le_pow_left₀ (norm_nonneg _) le 2
  have squareMass : (∑ a, W a) = V*(S.card : ℝ) := by
    unfold W
    rw [← sum_torusFrequency (fun ψ => ‖finiteFourier (fun v => (f v : ℂ)) ψ‖^2),finiteFourier_parseval]
    congr 1
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,f,indicator_square_sum]
  rw [← indicator_test_eq K S,torusSpatialCorrelation_test_quadratic hL hK,sum_torusFrequency]
  change V⁻¹*(∑ a, torusFrequencyCorrelation K a*W a) ≤ _
  have pointwise (a : Vertex L) :
      torusFrequencyCorrelation K a*W a ≤
        (if frequencyRadius a ≤ m then (S.card : ℝ)^2*torusFrequencyCorrelation K a else 0) +
          H*W a := by
    by_cases h : frequencyRadius a ≤ m
    · rw [ite_eq_left h]
      have nonnegative := torusFrequencyCorrelation_nonneg hL hK a
      have q := mul_le_mul_of_nonneg_left (cap a) nonnegative
      have extra := mul_nonneg hH (Wnonneg a)
      linarith only [q,extra]
    · rw [ite_eq_right h,zero_add]
      exact mul_le_mul_of_nonneg_right (high a (lt_of_not_ge h)) (Wnonneg a)
  calc
    _ ≤ V⁻¹*(∑ a, ((if frequencyRadius a ≤ m then (S.card : ℝ)^2*torusFrequencyCorrelation K a else 0)
          + H*W a)) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => pointwise a))
            (inv_nonneg.mpr Vpos.le)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.mul_sum,← Finset.mul_sum,squareMass]
      unfold lowSpectralMass
      change V⁻¹ * _ = (S.card : ℝ)^2 * ((_ : ℝ)/V) + _
      field_simp [Vpos.ne']

private theorem torus_supBall_sub_mem_double {d : ℕ} {u z : Vertex L}
    (hu : u ∈ supBall 0 d) (hz : z ∈ supBall 0 d) : u-z ∈ supBall 0 (2*d) := by
  apply mem_supBall.mpr
  intro j
  have a := (mem_supBall.mp hu j)
  have b := (mem_supBall.mp hz j)
  simp only [coordDistance,Pi.zero_apply,sub_zero] at a b ⊢
  change cycleNorm (u j-z j) ≤ 2*d
  rw [sub_eq_add_neg]
  refine (cycleNorm_add _ _).trans ?_
  have eq : cycleNorm (-z j) = cycleNorm (z j) := by simp [cycleNorm,min_comm]
  rw [eq]
  omega

/-- Positivity and translation reduce a local covariance row sum to the
indicator quadratic form on the double-radius ball. -/
theorem torus_ball_row_sum_le_indicator_test (K : ℝ) (hK : 0 ≤ K) (d : ℕ) :
    (((supBall (0 : Vertex L) d).card : ℝ) *
      ∑ z ∈ supBall (0 : Vertex L) d, torusSpatialCorrelation K z) ≤
    ∑ x ∈ supBall (0 : Vertex L) (2*d), ∑ y ∈ supBall (0 : Vertex L) (2*d),
      torusSpatialCorrelation K (x-y) := by
  let B := supBall (0 : Vertex L) d
  let S := supBall (0 : Vertex L) (2*d)
  let g := torusSpatialCorrelation (L := L) K
  have sub : B ⊆ S := by
    intro v hv
    exact mem_supBall.mpr fun j => (mem_supBall.mp hv j).trans (by omega)
  have row (x : Vertex L) (hx : x ∈ B) :
      (∑ z ∈ B,g z) ≤ ∑ y ∈ S,g (x-y) := by
    let move : Vertex L ≃ Vertex L := (show Function.Involutive (fun z : Vertex L => x-z) from
      fun z => sub_sub_cancel x z).toPerm _
    have mapped : B.map move.toEmbedding ⊆ S := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      exact torus_supBall_sub_mem_double hx hz
    calc
      _ = ∑ y ∈ B.map move.toEmbedding,g (x-y) := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro z _
        change g z = g (x-(x-z))
        exact congrArg g (sub_sub_cancel x z).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg mapped (fun y _ _ => torusSpatialCorrelation_nonneg hK _)
  calc
    _ = ∑ _x ∈ B, ∑ z ∈ B,g z := by simp [nsmul_eq_mul,B,g]
    _ ≤ ∑ x ∈ B, ∑ y ∈ S,g (x-y) := Finset.sum_le_sum row
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun x _ _ => Finset.sum_nonneg fun y _ => torusSpatialCorrelation_nonneg hK _)

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusInfraredSpatialRows

-- P1 SOURCE PaperA.IsingTorusInfraredZeroMode block
/-
module

public import PaperA.IsingTorusInfraredCorrelation
public import PaperA.RelayLatticePlusSharpness
public import PaperA.IsingFiniteLatticeCertificate
import PaperA.NativeXiPaperCertificate

/-! The normalized zero Fourier mode of the periodic Ising two-point
function vanishes at each strictly subcritical coupling. This eliminates
the mode that Gaussian domination does not bound. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.Ising.Xi PaperA.Ising.Torus PaperA.Ising.FreeLatticeBox PaperA.Cubical
open PaperA.FK PaperA.FK.Torus

/-- At fixed strictly subcritical coupling the spatial mean of the
actual periodic two-point function is arbitrarily small for all
sufficiently large even periods. -/
theorem native_subcritical_normalized_zeroMode_eventually {K : ℝ} (hK : 0 < K)
    (cold : K < plusCriticalCoupling) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ _ : 5 ≤ 2*N, ∀ [NeZero (2*N)],
      0 ≤ torusCorrelationFourier K (0 : AddChar (Vertex (2*N)) ℂ) /
        (Fintype.card (Vertex (2*N)) : ℝ) ∧
      torusCorrelationFourier K (0 : AddChar (Vertex (2*N)) ℂ) /
        (Fintype.card (Vertex (2*N)) : ℝ) ≤ ε := by
  obtain ⟨R,a,hR,ha,ha1,⟨certificate⟩⟩ := latticeSharpnessInput_of_lt_plusCriticalCoupling hK cold
  have fall : Tendsto (fun n : ℕ => a^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1
  obtain ⟨m,hm⟩ := (fall.eventually (Iio_mem_nhds (show (0 : ℝ) < ε/2 by positivity))).exists
  let k := m*R
  let B : ℝ := ((2*k+1)^4 : ℕ)
  have sizeReady : ∀ᶠ N : ℕ in atTop, (B/(ε/2)) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [sizeReady,eventually_ge_atTop (4*R+4+2*k+1)] with N big geometry hN nz
  let S := supBall (0 : Vertex (2*N)) k
  let corr (v : Vertex (2*N)) := isingCorrelation (graph (2*N)) (fun _ => K) 0 v
  let size : ℝ := Fintype.card (Vertex (2*N))
  have cardPos : 0 < size := by
    dsimp only [size]
    exact_mod_cast (Fintype.card_pos (α := Vertex (2*N)))
  have sizeVal : size = ((2*N : ℕ) : ℝ)^4 := by
    simp [size,Vertex,Axis]
  have sizeLower : (N : ℝ) ≤ size := by
    have N1 : 1 ≤ ((2*N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*N by omega)
    rw [sizeVal]
    calc
      (N : ℝ) ≤ ((2*N : ℕ) : ℝ) := by
        push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) N]
      _ ≤ _ := le_self_pow₀ N1 (by norm_num : 4 ≠ 0)
  have hcard : (S.card : ℝ) = B := by
    rw [supBall_card (0 : Vertex (2*N)) (show 2*k < 2*N by omega)]
  have card_small : B ≤ (ε/2)*size := by
    have h := (div_le_iff₀ (show 0 < ε/2 by positivity)).mp (big.trans sizeLower)
    linarith only [h]
  have geom : 4*R+4 ≤ 2*N := by omega
  have nonneg (v : Vertex (2*N)) : 0 ≤ corr v := by
    unfold corr
    rw [isingCorrelation_eq_source _ _ (fun _ => hK.le)]
    exact sourceCorrelation_nonneg _ _ (fun _ => (native_xi_positive_tanh hK).le) _ _
  have smallOutside (v : Vertex (2*N)) (hv : v ∉ S) : corr v ≤ ε/2 := by
    have far : k ≤ distance (0 : Vertex (2*N)) v := by
      by_contra! h
      apply hv
      apply mem_supBall.mpr
      intro i
      exact (Finset.single_le_sum (f := fun j : Axis => coordDistance ((0 : Vertex (2*N)) j) (v j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h.le
    have m_le : m ≤ distance (0 : Vertex (2*N)) v / R := (Nat.le_div_iff_mul_le hR).mpr far
    exact ((ising_torus_correlation_of_free_certificate hN geom certificate hR ha ha1
      (fun _ => K) (fun _ => hK.le) (fun _ => le_rfl) 0 v).1.trans
      (pow_le_pow_of_le_one ha.le ha1.le m_le)).trans hm.le
  have oneBound (v : Vertex (2*N)) : corr v ≤ 1 := by
    unfold corr
    rw [isingCorrelation_eq_source _ _ (fun _ => hK.le)]
    exact sourceCorrelation_le_one _ _ (fun _ => ⟨(native_xi_positive_tanh hK).le,(Real.tanh_lt_one _).le⟩) _ _
  have sumBound : (∑ v, corr v) ≤ B + (ε/2)*size := by
    calc
      _ ≤ ∑ v, ((if v ∈ S then (1:ℝ) else 0)+ε/2) := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : v ∈ S
        · rw [ite_eq_left hv]
          linarith only [oneBound v,hε]
        · simpa only [ite_eq_right hv,zero_add] using smallOutside v hv
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        have filter_eq : (Finset.univ.filter fun v => v ∈ S) = S := by ext v; simp
        rw [filter_eq]
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one,hcard,size]
        ring
  change 0 ≤ torusCorrelationFourier K (0 : AddChar (Vertex (2*N)) ℂ)/size ∧
    torusCorrelationFourier K (0 : AddChar (Vertex (2*N)) ℂ)/size ≤ ε
  have zeroMode : torusCorrelationFourier K (0 : AddChar (Vertex (2*N)) ℂ) = ∑ v, corr v := by
    simp [torusCorrelationFourier,corr]
  rw [zeroMode]
  refine ⟨div_nonneg (Finset.sum_nonneg fun v _ => nonneg v) cardPos.le,(div_le_iff₀ cardPos).mpr ?_⟩
  linarith only [sumBound,card_small]

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusInfraredZeroMode

-- P1 SOURCE PaperA.IsingTorusLaplacian block
/-
module

public import PaperA.IsingTorusGaussianDomination

/-! Discrete summation by parts on the native unoriented torus bonds,
using the existing positive cyclic anchors, including seam bonds. -/

@[expose] public section
namespace PaperA.Ising.GaussianReflection

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

def torusCoordinateStep (d : Axis) : Vertex L := Pi.single d 1

theorem forwardVertex_eq_add_step (d : Axis) (v : Vertex L) :
    forwardVertex d v = v + torusCoordinateStep d := by
  funext i
  by_cases eq : i = d
  · subst i; simp [forwardVertex,torusCoordinateStep]
  · simp [forwardVertex,torusCoordinateStep,Function.update_of_ne eq,Pi.single_eq_of_ne eq]

/-- The nonnegative discrete Laplacian with one forward and one backward
neighbor in each lattice direction. -/
def torusLaplacian {A : Type*} [AddCommGroup A] (h : Vertex L → A) (v : Vertex L) : A :=
  ∑ d : Axis, (h v + h v - h (v + torusCoordinateStep d) - h (v - torusCoordinateStep d))

private theorem sum_axis_diff (d : Axis) (f h : Vertex L → ℝ) :
    (∑ v, (f v-f (v+torusCoordinateStep d)) * (h v-h (v+torusCoordinateStep d))) =
      ∑ v, f v * (h v+h v-h (v+torusCoordinateStep d)-h (v-torusCoordinateStep d)) := by
  let e : Vertex L := torusCoordinateStep d
  let a (v : Vertex L) := f v * (h v - h (v+e))
  let b (v : Vertex L) := f v * (h v - h (v-e))
  have translate : (∑ v, b (v+e)) = ∑ v, b v := Equiv.sum_comp (Equiv.addRight e) b
  calc
    _ = ∑ v, (a v + b (v+e)) := by
      exact Finset.sum_congr rfl fun v _ => by
        dsimp only [a,b]
        rw [add_sub_cancel_right]
        change (f v-f (v+e)) * (h v-h (v+e)) = _
        ring
    _ = ∑ v, (a v + b v) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,translate]
    _ = _ := Finset.sum_congr rfl fun v _ => by dsimp only [a,b,e]; ring

/-- Summation by parts holds with the native sorted-endpoint convention,
even across the periodic seams. -/
theorem native_bond_pairing_eq_laplacian (hL : 5 ≤ L) (f h : Vertex L → ℝ) :
    (∑ e : Bond L, (f ((graph L).src e)-f ((graph L).dst e)) *
        (h ((graph L).src e)-h ((graph L).dst e))) =
      ∑ v, f v * torusLaplacian h v := by
  rw [← Equiv.sum_comp (bondAnchorEquiv hL).symm,Fintype.sum_prod_type]
  calc
    _ = ∑ d : Axis, ∑ v, (f v-f (v+torusCoordinateStep d)) * (h v-h (v+torusCoordinateStep d)) := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro v _
      change (f ((graph L).src (bondOfAnchor hL d v))-f ((graph L).dst (bondOfAnchor hL d v))) *
        (h ((graph L).src (bondOfAnchor hL d v))-h ((graph L).dst (bondOfAnchor hL d v))) = _
      rw [← forwardVertex_eq_add_step]
      have order := ordered_or_swapped_of_pair_eq (graph_endpoints_bondOfAnchor hL d v)
      rcases order with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · rw [hs,hd]; rfl
      · simp only [hs,hd,← forwardVertex_eq]
        ring
    _ = ∑ d : Axis, ∑ v, f v * (h v+h v-h (v+torusCoordinateStep d)-h (v-torusCoordinateStep d)) :=
      Finset.sum_congr rfl fun d _ => sum_axis_diff d f h
    _ = _ := by
      rw [Finset.sum_comm]
      unfold torusLaplacian
      simp only [Finset.mul_sum]

theorem native_bond_energy_eq_laplacian (hL : 5 ≤ L) (h : Vertex L → ℝ) :
    perturbedBondEnergy (graph L) h = ∑ v, h v * torusLaplacian h v := by
  simpa only [perturbedBondEnergy,pow_two] using native_bond_pairing_eq_laplacian hL h h

end
end PaperA.Ising.GaussianReflection
-/
-- P1 END PaperA.IsingTorusLaplacian

-- P1 SOURCE PaperA.NativeCriticalEncodingInfraredTransfer block
/-
module

public import PaperA.NativeCriticalEncodingPaper
public import PaperA.IsingTorusIsometries
public import PaperA.IsingXiFreeVolume
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Transfer a spatial infrared bound on the actual subcritical
periodic boxes to the critical free-volume input of Appendix O.2.
Only continuity of finite-volume expectations is used at the critical
endpoint. -/

@[expose] public section
namespace PaperA.NativeCriticalEncoding

noncomputable section
open scoped BigOperators Classical Topology Matrix
open Filter PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus
open PaperA.FK PaperA.FK.Torus PaperA.Relay.Tube PaperA.Cubical
open PaperA.NativePauli PaperA.NativeDavies

/-- Spatial input for the transfer. Arbitrarily large even tori are
used at couplings just below the critical point. The test vertex and its distance
are those of the embedded free cube. The error allowance tends to zero
at fixed displacement as the period grows. -/
def SubcriticalTorusSpatialInfrared4 (C : ℝ) : Prop :=
  ∀ K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling, ∀ (R : ℕ) (u : BoxVertex R),
    cubeLatticePoint R u ≠ 0 → ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ hN : 5 ≤ 2*N, ∀ [NeZero (2*N)], ∀ fit : 2*R+1 ≤ 2*N,
        let i := boxEmbedding hN fit
        isingCorrelation (graph (2*N)) (fun _ => K) (i.vertex (center R)) (i.vertex u) ≤
          C/(latticeSupSeparation (cubeLatticePoint R u) 0 : ℝ)^2 + ε

theorem finite_isingCorrelation_continuous {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (u v : V) :
    Continuous (fun K : ℝ => isingCorrelation G (fun _ => K) u v) := by
  have hw (s : Bits V) : Continuous (fun K : ℝ => isingWeight G (fun _ => K) s) := by
    unfold isingWeight
    exact Real.continuous_exp.comp (continuous_finsetSum _ fun _ _ => continuous_id.mul continuous_const)
  unfold isingCorrelation
  apply Continuous.div
  · exact continuous_finsetSum _ fun s _ => continuous_const.mul (hw s)
  · exact continuous_finsetSum _ fun s _ => hw s
  · intro K
    have pos : 0 < ∑ s, isingWeight G (fun _ => K) s :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0,Finset.mem_univ _⟩
    exact pos.ne'

private theorem freeCube_subcritical_ir_of_torus {C K : ℝ}
    (input : SubcriticalTorusSpatialInfrared4 C) (hK : K ∈ Set.Ioo (plusCriticalCoupling/2) plusCriticalCoupling)
    (R : ℕ) (u : BoxVertex R) (ne : cubeLatticePoint R u ≠ 0) :
    isingCorrelation (boxGraph R) (fun _ => K) (center R) u ≤
      C/(latticeSupSeparation (cubeLatticePoint R u) 0 : ℝ)^2 := by
  by_contra! bad
  let ε :=
    (isingCorrelation (boxGraph R) (fun _ => K) (center R) u -
      C/(latticeSupSeparation (cubeLatticePoint R u) 0 : ℝ)^2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [bad]
  have hs : ∀ᶠ N : ℕ in atTop, R+3 ≤ N := eventually_ge_atTop _
  obtain ⟨N,large,est⟩ := (hs.and (input K hK R u ne ε hε)).exists
  have hN : 5 ≤ 2*N := by omega
  let : NeZero (2*N) := ⟨by omega⟩
  have fit : 2*R+1 ≤ 2*N := by omega
  let i := boxEmbedding hN fit
  have Kpos : 0 < K := (div_nonneg plusCriticalCoupling_pos.le (by norm_num)).trans_lt hK.1
  have monotone :
      isingCorrelation (boxGraph R) (fun _ => K) (center R) u ≤
        isingCorrelation (graph (2*N)) (fun _ => K) (i.vertex (center R)) (i.vertex u) := by
    rw [isingCorrelation_eq_source _ _ (fun _ => Kpos.le),
      isingCorrelation_eq_source _ _ (fun _ => Kpos.le)]
    exact sourceCorrelation_le_embedding i (fun _ => Real.tanh K)
      (fun _ => ⟨(native_xi_positive_tanh Kpos).le, (Real.tanh_lt_one _).le⟩) _ _
  have tooSmall := monotone.trans (est hN fit)
  dsimp only [ε] at tooSmall
  linarith only [bad,tooSmall]

private theorem freeCube_critical_ir_of_torus {C : ℝ}
    (input : SubcriticalTorusSpatialInfrared4 C) (R : ℕ) (u : BoxVertex R)
    (ne : cubeLatticePoint R u ≠ 0) :
    isingCorrelation (boxGraph R) (fun _ => plusCriticalCoupling) (center R) u ≤
      C/(latticeSupSeparation (cubeLatticePoint R u) 0 : ℝ)^2 := by
  have continuous := (finite_isingCorrelation_continuous (boxGraph R) (center R) u).continuousAt
    (x := plusCriticalCoupling)
  have lim := continuous.continuousWithinAt (s := Set.Iio plusCriticalCoupling)
  apply le_of_tendsto lim
  have half : plusCriticalCoupling/2 < plusCriticalCoupling := by
    linarith only [plusCriticalCoupling_pos]
  have nearPos : ∀ᶠ K : ℝ in 𝓝[Set.Iio plusCriticalCoupling] plusCriticalCoupling,
      plusCriticalCoupling/2 < K :=
    (show 𝓝[Set.Iio plusCriticalCoupling] plusCriticalCoupling ≤ 𝓝 plusCriticalCoupling from
      nhdsWithin_le_nhds) (Ioi_mem_nhds half)
  filter_upwards [nearPos,self_mem_nhdsWithin (a := plusCriticalCoupling)
    (s := Set.Iio plusCriticalCoupling)] with K pos cold
  exact freeCube_subcritical_ir_of_torus input ⟨pos,cold⟩ R u ne

/-- Uniform subcritical spatial estimates on the actual even tori give
the critical infinite-volume free estimate, including every displacement. -/
theorem criticalInfraredAtOrigin4_of_subcritical_torus {C : ℝ} (hC : 0 ≤ C)
    (input : SubcriticalTorusSpatialInfrared4 C) : CriticalInfraredAtOrigin4 C := by
  intro z nz
  unfold freeLimitCorrelation freeLimitPair
  apply ciSup_le
  intro R
  have zero : InFreeCube R (0 : LatticeVertex) := by intro i; simp
  by_cases inBox : InFreeCube R z
  · have hc : vertexOfLatticePoint zero = center R := by
      apply cubeLatticePoint_injective R
      rw [cubeLatticePoint_vertexOfLatticePoint,cubeLatticePoint_center]
    rw [freeVolumePair_eq zero inBox,hc]
    have displacement := cubeLatticePoint_vertexOfLatticePoint inBox
    have estimate := freeCube_critical_ir_of_torus input R (vertexOfLatticePoint inBox)
      (fun eq => nz (displacement.symm.trans eq))
    rw [isingCorrelation_eq_source _ _ (fun _ => plusCriticalCoupling_pos.le),displacement] at estimate
    exact estimate
  · unfold freeVolumePair
    rw [dite_eq_right (fun hs => inBox hs.2)]
    positivity

set_option maxHeartbeats 1000000 in
/-- O.2 in the cold window from the subcritical finite-torus spatial
estimate. No separate critical finite-torus limit is required. -/
theorem native_critical_encoding_loss_of_subcritical_torus {I : ℝ}
    (hI : 0 ≤ I) (input : SubcriticalTorusSpatialInfrared4 I) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ hL : 5 ≤ L,
      ∀ w ∈ Set.Icc plusCriticalPenalty (plusCriticalPenalty+c/((L : ℝ)*Real.log L)),
      ∀ γ > 0, ∀ (HLS : NativeOperator L), HLS ∈ nativeStabilizerAlgebra hL →
        HLSᴴ = HLS → ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ t ≥ criticalEncodingDeadline L γ C δ,
          nativeEncodingLossAt hL w γ HLS t δ :=
  native_critical_encoding_loss_in_cold_window hI (criticalInfraredAtOrigin4_of_subcritical_torus hI input)

end
end PaperA.NativeCriticalEncoding
-/
-- P1 END PaperA.NativeCriticalEncodingInfraredTransfer

-- P1 SOURCE PaperA.NativeCriticalEncodingRowClosure block
/-
module

public import PaperA.IsingCriticalFreeCubeRows
public import PaperA.NativeCriticalEncodingPaper

/-! Appendix O.2 at the critical penalty and throughout the cold
window, using the proved critical free-cube row bounds. -/

@[expose] public section
namespace PaperA.NativeCriticalEncoding

noncomputable section
open scoped Matrix BigOperators Topology
open Filter PaperA.Ising.Xi PaperA.Relay PaperA.Relay.Tube PaperA.PauliSlabScan
open PaperA.Ising.GaussianReflection PaperA.NativeDavies

set_option maxHeartbeats 1300000 in
/-- The four-dimensional fiber gap on the full cold window. All
analytic row inputs in the window comparison are proved on the
canonical critical free Ising boxes. -/
theorem native_four_dimensional_fiber_gap_in_cold_window {γ : ℝ} (hγ : 0 < γ) :
    ∃ c > (0 : ℝ), ∃ g > (0 : ℝ), ∃ exponent > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ hN : 5 ≤ n, ∀ [NeZero n],
        ∀ w ∈ Set.Icc plusCriticalPenalty (plusCriticalPenalty+c/((n : ℝ)*Real.log n)),
          g*Real.exp (-(exponent*Real.sqrt ((n : ℝ)*Real.log n))) ≤ nativeLogicalFiberGap hN w γ := by
  let K₀ := plusCriticalCoupling/2
  let W := nativeXiPaperPenalty K₀
  let D := 1-Real.tanh plusCriticalCoupling
  let A := infraredFirstRowConstant criticalRowInfraredAmplitude
  let B := infraredSquareRowConstant criticalRowInfraredAmplitude
  let M := chamberPhysicalWindowFactor K₀
  let c := D/(128*A*M)
  let g := referenceRateFloor (plusCriticalPenalty+c) γ
  let exponent := 6*(20850+639*W+6*(162+648*(2*B))*(M*(c/D))^2)
  have h₀ : 0 < K₀ := div_pos plusCriticalCoupling_pos (by norm_num)
  have h₀c : K₀ < plusCriticalCoupling := by
    unfold K₀
    linarith only [plusCriticalCoupling_pos]
  have hA : 0 < A := by
    unfold A infraredFirstRowConstant
    positivity [criticalRowInfraredAmplitude_pos]
  have hB : 0 ≤ B := by
    unfold B infraredSquareRowConstant
    positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hW : 0 < W := nativeXiPaperPenalty_pos h₀
  have hD : 0 < D := sub_pos.mpr (Real.tanh_lt_one _)
  have hM : 0 < M := by
    have e : 0 < Real.exp (2*K₀)-1 := sub_pos.mpr
      (by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show 0 < 2*K₀ by positivity))
    unfold M chamberPhysicalWindowFactor
    positivity
  have hc : 0 < c := div_pos hD (by positivity)
  have hg : 0 < g := mul_pos hγ (PaperA.PairChainSurvival.gw_bounds _).1
  have hExponent : 0 < exponent := by unfold exponent; positivity
  have width : 64*A*(M*(c/D)) ≤ 1 := by
    have half : 64*A*(M*(c/D)) = (1 : ℝ)/2 := by
      unfold c
      field_simp [hA.ne',hM.ne',hD.ne']
      ring
    rw [half]
    norm_num
  have gap := nativeLogicalFiberGap_ge_coldWindow_of_uniform_centerRows_eventually
    h₀ h₀c hA hB hγ width
    (fun R hR u => (native_critical_free_cube_rows R hR u).1)
    (fun R hR u => (native_critical_free_cube_rows R hR u).2)
  have large : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine ⟨c,hc,g,hg,exponent,hExponent,?_⟩
  filter_upwards [large,gap] with n big bound hN nz w hw
  have nOne : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have logLarge : 1 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) big
  have ell : 1 ≤ (n : ℝ)*Real.log n := one_le_mul_of_one_le_of_one_le nOne logLarge
  have wCap : w ≤ plusCriticalPenalty+c :=
    hw.2.trans (add_le_add le_rfl (div_le_self hc.le ell))
  have floor : g ≤ referenceRateFloor w γ := by
    unfold g referenceRateFloor PaperA.PairChainSurvival.gw
    apply mul_le_mul_of_nonneg_left _ hγ.le
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith only [wCap]))
  have actual := bound hN w hw
  exact (mul_le_mul_of_nonneg_right floor (Real.exp_pos _).le).trans actual

set_option maxHeartbeats 1300000 in
/-- Appendix O.2: critical loss for arbitrary encodings. The interval
includes the exact critical point and the entire cold window. The
deadline is uniform over sizes, attempt rates and accuracies, with the
paper's Hermitian stabilizer-algebra coherent term. -/
theorem native_critical_encoding_loss_cold_window :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ hL : 5 ≤ L,
      ∀ w ∈ Set.Icc plusCriticalPenalty (plusCriticalPenalty+c/((L : ℝ)*Real.log L)),
      ∀ γ > 0, ∀ (HLS : NativeOperator L), HLS ∈ nativeStabilizerAlgebra hL →
        HLSᴴ = HLS → ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ t ≥ criticalEncodingDeadline L γ C δ,
          nativeEncodingLossAt hL w γ HLS t δ := by
  obtain ⟨c,hc,a,ha,B,hB,gap⟩ := native_four_dimensional_fiber_gap_in_cold_window zero_lt_one
  obtain ⟨C,hC,time⟩ := native_critical_encoding_loss_of_unit_gap
    (W := plusCriticalPenalty+c) ha hB.le
  have logReady : ∀ᶠ L : ℕ in atTop, Real.exp 1 ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [gap,logReady] with L unit large nz hL w hw
  have hL₁ : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hLog₁ : 1 ≤ Real.log (L : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) large
  have size : 1 ≤ (L : ℝ)*Real.log L := one_le_mul_of_one_le_of_one_le hL₁ hLog₁
  have compact : w ≤ plusCriticalPenalty+c :=
    hw.2.trans (add_le_add_right (div_le_self hc.le size) _)
  have wPos : 0 < w := (nativeXiPaperPenalty_pos plusCriticalCoupling_pos).trans_le hw.1
  exact time hL wPos compact (unit hL w hw)

end
end PaperA.NativeCriticalEncoding
-/
-- P1 END PaperA.NativeCriticalEncodingRowClosure

-- P1 SOURCE PaperA.RelayChamberAnchoredPrefixes block
/-
module

public import PaperA.IsingStaticCoverSection
public import PaperA.RelayCavityNullLaw

/-! Across the completed pieces of one bridge job the intermediate
attachments telescope. At an active piece only its local excess and
the attachments at three endpoints can add edges outside the support. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay.Current

variable {I E : Type*}

def chamberAnchoredPieceBits (attach : I → List E) (reference : I → Bits E)
    (u v : I) (piece : List E) : Bits E :=
  walkBits piece + walkBits (attach u) + walkBits (attach v) + (reference u + reference v)

inductive ChamberAnchoredPieces (attach : I → List E) (reference : I → Bits E) :
    I → I → List (List E) → List (Bits E) → Prop
  | nil (u) : ChamberAnchoredPieces attach reference u u [] []
  | cons {u z v piece pieces masks} : ChamberAnchoredPieces attach reference z v pieces masks →
      ChamberAnchoredPieces attach reference u v (piece::pieces) (chamberAnchoredPieceBits attach reference u z piece::masks)

theorem ChamberAnchoredPieces.sum_eq {attach : I → List E} {reference : I → Bits E}
    {u v : I} {pieces : List (List E)} {masks : List (Bits E)}
    (h : ChamberAnchoredPieces attach reference u v pieces masks) :
    masks.sum = chamberAnchoredPieceBits attach reference u v pieces.flatten := by
  induction h with
  | nil u =>
    change 0 = chamberAnchoredPieceBits attach reference u u []
    simp only [chamberAnchoredPieceBits,walkBits,List.map_nil,List.sum_nil,
      zero_add,ZModModule.add_self]
  | @cons u z v piece pieces masks tail ih =>
    simp only [List.sum_cons,List.flatten_cons,walkBits_append,ih,chamberAnchoredPieceBits]
    calc
      _ = ((walkBits piece + walkBits pieces.flatten + walkBits (attach u) + walkBits (attach v)) +
          (reference u + reference v)) +
          ((walkBits (attach z) + walkBits (attach z)) + (reference z + reference z)) := by abel
      _ = _ := by simp only [ZModModule.add_self,add_zero]

theorem ChamberAnchoredPieces.closed_sum_eq {attach : I → List E} {reference : I → Bits E}
    {u : I} {pieces : List (List E)} {masks : List (Bits E)}
    (h : ChamberAnchoredPieces attach reference u u pieces masks) : masks.sum = walkBits pieces.flatten := by
  rw [h.sum_eq,chamberAnchoredPieceBits,add_assoc (walkBits pieces.flatten),
    ZModModule.add_self,ZModModule.add_self,add_zero,add_zero]

private theorem chamberAnchoredPieceBits_zero_outside {attach : I → List E} {reference : I → Bits E}
    {u v : I} {piece : List E} {e : E} (h₀ : e ∉ piece)
    (h₁ : e ∉ attach u) (h₂ : e ∉ attach v) (ref : reference u e = reference v e) :
    chamberAnchoredPieceBits attach reference u v piece e = 0 := by
  simp only [chamberAnchoredPieceBits,Pi.add_apply,walkBits_eq_zero_of_notMem h₀,
    walkBits_eq_zero_of_notMem h₁,walkBits_eq_zero_of_notMem h₂,ref,ZModModule.add_self]

theorem chamberAnchored_active_prefix_outside [Fintype E] [DecidableEq E] {attach : I → List E} {reference : I → Bits E}
    {u v w : I} {pieces : List (List E)} {masks : List (Bits E)}
    (done : ChamberAnchoredPieces attach reference u v pieces masks) (piece : List E)
    (ω active full : Finset E) (completedOpen : ∀ e ∈ pieces.flatten, e ∈ ω) (activeOpen : ∀ e ∈ piece, e ∈ ω)
    (rail : ∀ i j e, e ∉ ω → reference i e = reference j e)
    (endMask : edgeBits full = chamberAnchoredPieceBits attach reference v w piece) :
    ∀ e ∈ edgeSupport (masks.sum+edgeBits active) \ ω,
      e ∈ active \ full ∨ e ∈ attach u ∨ e ∈ attach v ∨ e ∈ attach w := by
  intro e he
  obtain ⟨step,absent⟩ := Finset.mem_sdiff.mp he
  by_contra! h
  rcases h with ⟨excess,first,current,next⟩
  have finished : masks.sum e = 0 := by
    rw [done.sum_eq]
    exact chamberAnchoredPieceBits_zero_outside (fun h => absent (completedOpen e h)) first current (rail u v e absent)
  have fullZero : edgeBits full e = 0 := by
    rw [endMask]
    exact chamberAnchoredPieceBits_zero_outside (fun h => absent (activeOpen e h)) current next (rail v w e absent)
  have activeZero : edgeBits active e = 0 := by
    by_cases included : e ∈ active
    · have hnot : e ∉ full := fun hf => by simp [edgeBits,hf] at fullZero
      exact (excess (Finset.mem_sdiff.mpr ⟨included,hnot⟩)).elim
    · simp [edgeBits,included]
  exact (mem_edgeSupport.mp step) (by simp only [Pi.add_apply,finished,activeZero,add_zero])

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberAnchoredPrefixes

-- P1 SOURCE PaperA.RelayChamberAugmentedSlots block
/-
module

public import PaperA.FKAffineJoint
public import PaperA.RelayDensity

/-! At a bridge slot, keep a record of precisely the added occupied
edges. The record reconstructs the old support even if the exterior
syndrome coordinates changed during the word. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.FK

variable {A E : Type*}

def chamberBridgeAdded (mask : Finset E → Finset E) (ω : Finset E) : Finset E := mask ω \ ω

def chamberBridgeSlot (mask : Finset E → Finset E) (move : Finset E → A → A)
    (p : A × Finset E) : A × Finset E :=
  (move (mask p.2) p.1, p.2 ∪ mask p.2)

theorem chamberBridgeSlot_recover_support (mask : Finset E → Finset E) (move : Finset E → A → A)
    (p : A × Finset E) :
    (chamberBridgeSlot mask move p).2 \ chamberBridgeAdded mask p.2 = p.2 := by
  ext e
  simp only [chamberBridgeSlot,chamberBridgeAdded,Finset.mem_sdiff,Finset.mem_union]
  tauto

theorem chamberBridgeSlot_injective_with_record (mask : Finset E → Finset E)
    (move : Finset E → A → A) (fixed : ∀ D, Function.Injective (move D)) :
    Function.Injective (fun p => (chamberBridgeSlot mask move p, chamberBridgeAdded mask p.2)) := by
  intro p q eq
  have record : chamberBridgeAdded mask p.2 = chamberBridgeAdded mask q.2 := congrArg Prod.snd eq
  have step : chamberBridgeSlot mask move p = chamberBridgeSlot mask move q := congrArg Prod.fst eq
  have support : p.2 = q.2 := by
    rw [← chamberBridgeSlot_recover_support mask move p, ← chamberBridgeSlot_recover_support mask move q,
      step,record]
  have state := congrArg Prod.fst step
  change move (mask p.2) p.1 = move (mask q.2) q.1 at state
  rw [← support] at state
  exact Prod.ext (fixed _ state) support

variable [Fintype E]

theorem chamberBridgeSlot_bernoulli_balance (x : ℝ) (ω D : Finset E) :
    x ^ (D \ ω).card * bernoulliMass x ω =
      (1-x) ^ (D \ ω).card * bernoulliMass x (ω ∪ D) := by
  have size := Finset.card_union_add_card_inter ω D
  have extra := Finset.card_sdiff_add_card_inter D ω
  rw [Finset.inter_comm D ω] at extra
  have add : (ω ∪ D).card = ω.card + (D \ ω).card := by omega
  have top : (ω ∪ D).card ≤ Fintype.card E := Finset.card_le_univ _
  have vacant : Fintype.card E - ω.card = (Fintype.card E-(ω∪D).card) + (D \ ω).card := by omega
  rw [bernoulliMass_eq_pow,bernoulliMass_eq_pow,vacant,pow_add,add,pow_add]
  ring

variable [Fintype A] [Nonempty A]

/-- In the actual affine joint law, adding r previously vacant edges
costs at most `x⁻ʳ`. This form avoids division by a vacancy probability. -/
theorem chamberBridgeSlot_joint_lower (x : ℝ) (hx : 0 < x) (hx₁ : x ≤ 1) (S : A → Finset E)
    (mask : Finset E → Finset E) (move : Finset E → A → A) (p : A × Finset E)
    (movesMask : S (move (mask p.2) p.1) = S p.1 ∆ mask p.2) :
    x ^ (chamberBridgeAdded mask p.2).card * affineJoint x S p.1 p.2 ≤
      affineJoint x S (chamberBridgeSlot mask move p).1 (chamberBridgeSlot mask move p).2 := by
  let q := chamberBridgeSlot mask move p
  have nonneg := affineJoint_nonneg x hx hx₁ S q.1 q.2
  by_cases covered : S p.1 ⊆ p.2
  · have still : S q.1 ⊆ q.2 := by
      change S (move (mask p.2) p.1) ⊆ p.2 ∪ mask p.2
      rw [movesMask]
      intro e he
      rcases Finset.mem_symmDiff.mp he with h | h
      · exact Finset.mem_union_left _ (covered h.1)
      · exact Finset.mem_union_right _ h.1
    have balance : x ^ (chamberBridgeAdded mask p.2).card * affineJoint x S p.1 p.2 =
        (1-x) ^ (chamberBridgeAdded mask p.2).card * affineJoint x S q.1 q.2 := by
      simp only [affineJoint,coveringWeight,covered,still,ite_true,← mul_div_assoc]
      exact congrArg (· / affinePartition x S) (chamberBridgeSlot_bernoulli_balance x p.2 (mask p.2))
    rw [balance]
    exact mul_le_of_le_one_left nonneg (pow_le_one₀ (sub_nonneg.mpr hx₁) (by linarith))
  · have zero : affineJoint x S p.1 p.2 = 0 := by simp [affineJoint,coveringWeight,covered]
    simpa only [zero,mul_zero] using nonneg

/-- A finite family of admissible records yields the global slot density
bound. The family and its size can be obtained from the geometric cover. -/
theorem chamberBridgeSlot_marginal_le (x : ℝ) (hx : 0 < x) (hx₁ : x ≤ 1) (S : A → Finset E)
    (mask : Finset E → Finset E) (move : Finset E → A → A)
    (fixed : ∀ D, Function.Injective (move D))
    (inputs : Finset (A × Finset E)) (records : Finset (Finset E)) (k : ℕ)
    (movesMask : ∀ p ∈ inputs, S (move (mask p.2) p.1) = S p.1 ∆ mask p.2)
    (allowed : ∀ p ∈ inputs, chamberBridgeAdded mask p.2 ∈ records)
    (size : ∀ p ∈ inputs, (chamberBridgeAdded mask p.2).card ≤ k)
    (mass : A × Finset E → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (inputDensity : ∀ p ∈ inputs, mass p ≤ H * affineJoint x S p.1 p.2)
    (q : A × Finset E) :
    (∑ p ∈ inputs.filter (fun p => chamberBridgeSlot mask move p = q), mass p) ≤
      (records.card : ℝ) * (H/x^k) * affineJoint x S q.1 q.2 := by
  let fiber := inputs.filter (fun p => chamberBridgeSlot mask move p = q)
  let record (p : A × Finset E) := chamberBridgeAdded mask p.2
  have rc : fiber.card ≤ records.card := by
    apply Finset.card_le_card_of_injOn record
    · exact fun p hp => allowed p (Finset.mem_filter.mp hp).1
    · intro p hp z hz same
      apply chamberBridgeSlot_injective_with_record mask move fixed
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hz).2.symm) same
  have bound (p : A × Finset E) (hp : p ∈ fiber) : mass p ≤ (H/x^k)*affineJoint x S q.1 q.2 := by
    obtain ⟨sel,target⟩ := Finset.mem_filter.mp hp
    have lower := chamberBridgeSlot_joint_lower x hx hx₁ S mask move p (movesMask p sel)
    rw [target] at lower
    have pow : x^k ≤ x^(record p).card :=
      pow_le_pow_of_le_one hx.le hx₁ (size p sel)
    have weight := affineJoint_nonneg x hx hx₁ S p.1 p.2
    have lhs := (mul_le_mul_of_nonneg_right pow weight).trans lower
    have ratio : affineJoint x S p.1 p.2 ≤ affineJoint x S q.1 q.2 / x^k :=
      (le_div_iff₀ (pow_pos hx _)).mpr (by simpa only [mul_comm] using lhs)
    calc
      _ ≤ H * affineJoint x S p.1 p.2 := inputDensity p sel
      _ ≤ H * (affineJoint x S q.1 q.2 / x^k) := mul_le_mul_of_nonneg_left ratio hH
      _ = _ := by ring
  have nonneg : 0 ≤ (H/x^k)*affineJoint x S q.1 q.2 :=
    mul_nonneg (div_nonneg hH (pow_nonneg hx.le _)) (affineJoint_nonneg x hx hx₁ S q.1 q.2)
  calc
    _ ≤ ∑ _p ∈ fiber, (H/x^k)*affineJoint x S q.1 q.2 := Finset.sum_le_sum bound
    _ = (fiber.card : ℝ) * ((H/x^k)*affineJoint x S q.1 q.2) := by simp
    _ ≤ (records.card : ℝ) * ((H/x^k)*affineJoint x S q.1 q.2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast rc) nonneg
    _ = _ := by ring

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberAugmentedSlots

-- P1 SOURCE PaperA.RelayChamberBridgeFilling block
/-
module

public import PaperA.RelayChamberNativeWinding
public import PaperA.RelayChamberConeWords
public import PaperA.ProductChainRetraction
public import PaperA.RelayNativeMaskLift

/-! The mod-two edge set of a native integer winding has the same
winding bit. Two parallel winding words therefore admit a native
filling in the pair cylinder whenever their boundary is supported there. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay.Current PaperA.Relay.Scan PaperA.PauliQuotient

variable {L : ℕ} [NeZero L]

private theorem chamber_bond_loop_single_wind (A : Finset (Bond L)) (k : Axis) :
    h (edgeBits A) k = ∑ e ∈ A, cutValue k e.val := by
  change winding k (edgeEncoding (edgeBits A)) = _
  simp [edgeEncoding,Fintype.linearCombination_apply,edgeBits,winding,atom]

private theorem chamber_positiveSheetJump_bit (hL : 5 ≤ L) (e : Bond L) (k : Axis) :
    (positiveSheetJump e k : Bit) = cutValue k e.val := by
  let i := (bondAnchor e).1
  let a := (bondAnchor e).2
  have rebuild : bondOfAnchor hL i a = e := bondOfAnchor_bondAnchor hL e
  have nonwrap := anchor_bond_cut_zero_iff_nonwrap hL i a
  rw [rebuild] at nonwrap
  by_cases axis : k = i
  · subst k
    by_cases last : (a i).val+1 = L
    · have nonzero : cutValue i e.val ≠ 0 := fun h => (Nat.ne_of_lt (nonwrap.mp h)) last
      have one : cutValue i e.val = 1 :=
        ((show ∀ z : Bit, z = 0 ∨ z = 1 by decide) _).resolve_left nonzero
      simp [positiveSheetJump,i,a,last,one]
    · have lt : (a i).val+1 < L := by
        have h := (a i).isLt
        omega
      rw [nonwrap.mpr lt]
      simp [positiveSheetJump,i,a,last]
  · have ne : k ≠ e.val.axis := axis
    simp [positiveSheetJump,cutValue,i,axis,Ne.symm ne]

private theorem chamber_bondSheetJump_bit (hL : 5 ≤ L) (e : Bond L) (u : Vertex L) (k : Axis) :
    (bondSheetJump e u k : Bit) = cutValue k e.val := by
  by_cases place : u = (bondAnchor e).2
  · simpa only [bondSheetJump,ite_eq_left place] using chamber_positiveSheetJump_bit hL e k
  · rw [bondSheetJump,ite_eq_right place,Pi.neg_apply,Int.cast_neg,ZModModule.neg_eq_self]
    exact chamber_positiveSheetJump_bit hL e k

theorem chamberSheetBondWalk_winding_bits (hL : 5 ≤ L) {A : Finset (Bond L)}
    {u v : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ}
    (walk : SheetBondWalk A u v word δ) (k : Axis) :
    h (walkBits word) k = (δ k : Bit) := by
  induction walk with
  | nil u =>
    change h 0 k = (0 : ℤ)
    rw [map_zero]
    rfl
  | @cons u z v e word δ mem ends tail ih =>
    rw [walkBits_cons,map_add,Pi.add_apply,ih,Pi.add_apply,Int.cast_add,
      chamber_bond_loop_single_wind,Finset.sum_singleton,chamber_bondSheetJump_bit hL]

theorem chamberSheetBondWalk_support {A : Finset (Bond L)} {u v : Vertex L}
    {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v word δ) :
    edgeSupport (walkBits word) ⊆ A := by
  have support : ∀ e ∈ word, e ∈ A := by
    induction walk with
    | nil u => simp
    | cons hold _ _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hold
      · exact ih e he
  intro e he
  by_contra absent
  exact (mem_edgeSupport.mp he) (walkBits_eq_zero_of_notMem (fun hm => absent (support e hm)))

private theorem chamberSheetBondWalk_modTwo {A : Finset (Bond L)} {u v : Vertex L}
    {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v word δ) :
    BondWalk (graph L) u v word := by
  induction walk with
  | nil u => exact .nil u
  | cons _ ends _ ih => exact .cons ends ih

def chamberBridgeWalkMask (w₀ w₁ : List (Bond L)) : Finset (Bond L) :=
  edgeSupport (walkBits w₀ + walkBits w₁)

theorem chamberBridgeWalkMask_physical (hL : 5 ≤ L) {A₀ A₁ : Finset (Bond L)}
    {u v : Vertex L} {w₀ w₁ : List (Bond L)} {δ : Axis → ℤ}
    (p : SheetBondWalk A₀ u u w₀ δ) (q : SheetBondWalk A₁ v v w₁ δ) :
    physical (edgeBits (chamberBridgeWalkMask w₀ w₁)) := by
  rw [chamberBridgeWalkMask,edgeBits_edgeSupport,physical_iff hL]
  constructor
  · have ends₀ := (chamberSheetBondWalk_modTwo p).boundary
    have ends₁ := (chamberSheetBondWalk_modTwo q).boundary
    rw [even,map_add,ends₀,ends₁]
    simp [twoSource,ZModModule.add_self]
  · funext i
    rw [map_add,Pi.add_apply,chamberSheetBondWalk_winding_bits hL p i,chamberSheetBondWalk_winding_bits hL q i,
      ZModModule.add_self]
    rfl

/-- This deterministic witness selector needs only the occupied support and
its prescribed axial direction. -/
def chamberSelectWindingWalk (d : Axis) (A : Finset (Bond L))
    (witness : ∃ (u : Vertex L) (w : List (Bond L)), SheetBondWalk A u u w (Pi.single d 1)) :
    List (Bond L) := witness.choose_spec.choose

theorem chamberSelectWindingWalk_spec (d : Axis) (A : Finset (Bond L))
    (witness : ∃ (u : Vertex L) (w : List (Bond L)), SheetBondWalk A u u w (Pi.single d 1)) :
    ∃ u, SheetBondWalk A u u (chamberSelectWindingWalk d A witness) (Pi.single d 1) :=
  ⟨witness.choose,witness.choose_spec.choose_spec⟩

/-- The native bridge exists inside the indicated cylinder and all its
faces stay there. This existence result leaves the short prefix cover
to the more precise lifted-piece construction. -/
theorem chamberBridgeWalkMask_native_filling (hL : 5 ≤ L) (B : Axis → Option (Arc L)) (origin : Vertex L)
    {A₀ A₁ : Finset (Bond L)} {u v : Vertex L} {w₀ w₁ : List (Bond L)} {δ : Axis → ℤ}
    (p : SheetBondWalk A₀ u u w₀ δ) (q : SheetBondWalk A₁ v v w₁ δ)
    (inside : bondMaskChain (chamberBridgeWalkMask w₀ w₁) ∈ productChains B 1) :
    ∃ word : FaceWord L, faceWordMask word = chamberBridgeWalkMask w₀ w₁ ∧
      ∀ t, (faceWordTwoChain hL (word.take t)).val ∈ productChains B 2 := by
  let E := chamberBridgeWalkMask w₀ w₁
  obtain ⟨c,legalC,fill⟩ := chamberBridgeWalkMask_physical hL p q
  let F := recode faceKey c
  have gradeTwo : F ∈ grade 2 := recode_faces_grade hL c legalC
  have boundary : d 4 F = bondMaskChain E := by
    change d 4 (recode faceKey c) = recode edgeKey (edgeEncoding (edgeBits E))
    rw [d_faces c legalC,fill]
  obtain ⟨C,localC,hC⟩ := exists_product_filling B inside gradeTwo boundary
  have gradeC : C ∈ grade 2 := fun z hz => (localC hz).2
  let word := batchFaceWord origin C
  refine ⟨word,?_,?_⟩
  · apply framedMaskChain_injective hL (Equiv.refl Axis)
    change recode (axisWordEquiv (Equiv.refl Axis).symm) (bondMaskChain (faceWordMask word)) =
      recode (axisWordEquiv (Equiv.refl Axis).symm) (bondMaskChain E)
    rw [faceWordMask_chain]
    unfold word
    rw [batchFaceWord_lift hL origin C gradeC,hC]
  · intro t
    change recode faceKey (faceWordChain ((batchFaceWord origin C).take t)) ∈ productChains B 2
    obtain ⟨F,sub,eq⟩ := batchFaceWord_prefix_lift hL origin C gradeC t
    rw [eq]
    intro z hz
    exact localC (sub hz)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberBridgeFilling

-- P1 SOURCE PaperA.RelayChamberBridgeJobPlan block
/-
module

public import PaperA.RelayChamberPairFrontier
public import PaperA.RelayChamberCylinderTrailJobs

/-! The selected bridge jobs retain source information at every cutoff.
Closed trails that miss the slice can be appended without introducing
additional root paths. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay

variable {L : ℕ} [NeZero L]

structure ChamberBridgeJobPlan {A : Finset (Bond L)} {U : Set (Vertex L)} {d : Axis} {root : Vertex L} {S : ℕ}
    (paths : ChamberSliceRootPaths A U d root S) (occupied E : Finset (Bond L)) where
  jobs : List (ChamberClosedJob A)
  bits : (jobs.map (fun p => walkBits p.word)).sum = edgeBits E
  size : (jobs.map (fun p => p.word.length)).sum ≤ E.card*(2*S+1)
  completed : ∀ n : ℕ, ∃ residual : Fin 4 → ChamberSlicePoint U d, ∀ e ∉ occupied,
    (((jobs.take n).map (fun p => walkBits p.word)).sum) e ≠ 0 → ∃ i, e ∈ paths.word (residual i)
  active : ∀ job ∈ jobs, ∃ residual : Fin 4 → ChamberSlicePoint U d, ∀ e ∈ job.word, e ∉ occupied →
    ∃ i, e ∈ paths.word (residual i)

private theorem chamberBridgePlan_trace (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) (occupied : Finset (Bond L)) (lists : List (List (Bond L)))
    (closed : ∀ word ∈ lists, ∃ (x : Vertex L) (δ : Axis → ℤ), SheetBondWalk (chamberPairCylinderBonds d B) x x word δ)
    (opened : ∀ word ∈ lists, ∀ e ∈ word, e ∈ occupied) :
    ∃ (words : List (List (Bond L)))
      (parts : List (ChamberRootedPiece (chamberPairCylinderBonds d B) d (chamberPairSliceRoot d B)))
      (localJobs : List (ChamberClosedJob (chamberPairCylinderBonds d B))),
      ChamberSlicedTrails (chamberPairCylinder_rootPaths hL d B) occupied words parts ∧
      (∀ j ∈ localJobs, ∀ e ∈ j.word, e ∈ occupied) ∧
      walkBits words.flatten + (localJobs.map (fun j => walkBits j.word)).sum = walkBits lists.flatten ∧
      words.flatten.length + (localJobs.map (fun j => j.word.length)).sum = lists.flatten.length := by
  induction lists with
  | nil => exact ⟨[],[],[],.nil,by simp,by simp [walkBits],by simp⟩
  | cons word lists ih =>
    obtain ⟨tail,parts,jobs,trace,localOpen,bits,len⟩ :=
      ih (fun w hw => closed w (List.mem_cons_of_mem _ hw)) (fun w hw => opened w (List.mem_cons_of_mem _ hw))
    have old := opened word List.mem_cons_self
    by_cases empty : word=[]
    · subst word
      exact ⟨tail,parts,jobs,trace,localOpen,by simpa using bits,by simpa using len⟩
    obtain ⟨x,δ,w⟩ := closed word List.mem_cons_self
    by_cases slice : chamberWalkVisits (fun p => p d=0) x x word
    · obtain ⟨z,a,b,α,β,level,eq,_,front,back⟩ :=
        chamberSheetBondWalk_split_at_visit w (fun p => p d=0) slice
      let turned := back.append front
      have openedTurn (e : Bond L) (he : e ∈ b++a) : e ∈ occupied := by
        apply old e
        rw [eq]
        exact List.mem_append.mpr (List.mem_append.mp he).symm
      have nonempty : b++a ≠ [] := by
        intro h
        apply empty
        apply List.length_eq_zero_iff.mp
        have hh := congrArg List.length h
        rw [eq,List.length_append]
        simp only [List.length_append,List.length_nil] at hh
        omega
      let point : ChamberSlicePoint (chamberPairCylinder d B) d :=
        ⟨z,level,chamberPairCylinder_trail_start d B turned nonempty⟩
      obtain ⟨start,one⟩ := chamberSliceCut_record (paths := chamberPairCylinder_rootPaths hL d B)
        hL (chamberPairCylinder_bond_endpoints d B) (chamberSlice_cut d turned level level)
        (u := point) (v := point) occupied openedTurn
      refine ⟨(b++a)::tail,start++parts,jobs,.cons one trace,localOpen,?_,?_⟩
      · simp only [List.flatten_cons,walkBits_append,eq]
        rw [← bits]
        abel
      · simp only [List.flatten_cons,List.length_append,eq]
        omega
    · have δzero : δ=0 := by
        funext i
        by_cases axial : i=d
        · subst i
          exact chamberSheetBondWalk_axial_zero_away_from_slice hL w d slice
        · simpa only [sub_self,Pi.zero_apply] using chamberPairCylinder_sheet_transverse hL d B room w i axial
      let job : ChamberClosedJob (chamberPairCylinderBonds d B) := ⟨x,word,δzero ▸ w⟩
      refine ⟨tail,parts,job::jobs,trace,?_,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact old
        · exact localOpen j hj
      · simp only [List.map_cons,List.sum_cons,job,List.flatten_cons,walkBits_append]
        rw [← bits]
        abel
      · simp only [List.map_cons,List.sum_cons,job,List.flatten_cons,List.length_append]
        omega

private theorem chamberClosedJobs_bits_off {C occupied : Finset (Bond L)} (jobs : List (ChamberClosedJob C))
    (opened : ∀ j ∈ jobs, ∀ e ∈ j.word, e ∈ occupied) (e : Bond L) (outside : e ∉ occupied) :
    ((jobs.map (fun p => walkBits p.word)).sum) e=0 := by
  induction jobs with
  | nil => rfl
  | cons p jobs ih =>
    have here : walkBits p.word e = 0 := walkBits_eq_zero_of_notMem (fun hm => outside (opened p List.mem_cons_self e hm))
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,here,zero_add]
    exact ih (fun j hj => opened j (List.mem_cons_of_mem _ hj))

theorem chamberBridgeJobPlan_exists (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    (room : ∀ i ≠ d, (B i).width+1 < L) (occupied E : Finset (Bond L))
    (inside : E ⊆ chamberPairCylinderBonds d B) (opened : E ⊆ occupied)
    (evenE : even (graph L) (edgeBits E)) (axialZero : h (edgeBits E) d=0) :
    Nonempty (ChamberBridgeJobPlan (chamberPairCylinder_rootPaths hL d B) occupied E) := by
  let C := chamberPairCylinderBonds d B
  let root := chamberPairSliceRoot d B
  let paths := chamberPairCylinder_rootPaths hL d B
  let seed : ChamberSlicePoint (chamberPairCylinder d B) d :=
    ⟨root,by simp [root,chamberPairSliceRoot],chamberPairSliceRoot_mem d B⟩
  let lists := chamberEvenTrailLists (graph L) E evenE
  have info := chamberEvenTrailLists_spec (graph L) E evenE
  have es (l : List (Bond L)) (hl : l ∈ lists) (e : Bond L) (he : e ∈ l) : e ∈ E :=
    (chamberEvenTrailLists_mem (graph L) E evenE e).mp (List.mem_flatten.mpr ⟨l,hl,he⟩)
  have closed (l : List (Bond L)) (hl : l ∈ lists) : ∃ (x : Vertex L) (δ : Axis → ℤ), SheetBondWalk C x x l δ := by
    obtain ⟨x,w⟩ := info.1 l hl
    obtain ⟨δ,w'⟩ := SheetBondWalk.of_bondWalk w (fun e he => inside (es l hl e he))
    exact ⟨x,δ,w'⟩
  obtain ⟨words,parts,localJobs,trace,localOpen,bits,len⟩ :=
    chamberBridgePlan_trace hL d B room occupied lists closed (fun l hl e he => opened (es l hl e he))
  have mask : lists.flatten.toFinset = E := by
    ext e
    exact List.mem_toFinset.trans (chamberEvenTrailLists_mem (graph L) E evenE e)
  have sumBits : (parts.map (fun p => walkBits p.word)).sum + (localJobs.map (fun p => walkBits p.word)).sum = edgeBits E := by
    rw [trace.bits_closed,bits,chamberCylinder_nodup_walkBits info.2.1,mask]
  have parity : Even (parts.countP (fun p => p.wind d ≠ 0)) := by
    have eq := congrFun (congrArg (fun s => h s) sumBits) d
    rw [map_add,Pi.add_apply,chamberPairCylinder_localJobs_parity hL localJobs d,add_zero,axialZero] at eq
    rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff,chamberPairCylinder_rooted_parity hL parts,eq]
  obtain ⟨paired,order⟩ := chamberPairSchedule_exists hL none parts (by simp) (by simpa using parity)
  have loc := chamberPairCylinder_bondMask_local hL d B room C (fun _ h => h)
  let finish (p : ChamberZeroAxialPiece C d root) : ChamberClosedJob C :=
    ⟨root,p.val.word,by simpa only [chamberCylinder_job_zeroWinding hL d B C loc p] using p.val.walk⟩
  refine ⟨⟨paired.map finish ++ localJobs,?_,?_,?_,?_⟩⟩
  · simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,finish]
    have eq := order.bits
    rw [Option.map_none,Option.getD_none,zero_add] at eq
    rw [eq,sumBits]
  · simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,finish]
    have eq := order.length_sum
    rw [Option.map_none,Option.getD_none,zero_add] at eq
    rw [eq]
    have count' : lists.flatten.length=E.card := by
      rw [← List.toFinset_card_of_nodup info.2.1,mask]
    rw [← count',← len,Nat.add_mul]
    exact Nat.add_le_add trace.length_control (Nat.le_mul_of_pos_right _ (by omega))
  · intro n
    obtain ⟨res,cover⟩ := chamberPairFrontier_completed trace order seed n
    refine ⟨res,?_⟩
    intro e he nonzero
    rw [List.take_append,List.map_append,List.sum_append,Pi.add_apply,
      chamberClosedJobs_bits_off _ (fun j hj => localOpen j (List.mem_of_mem_take hj)) e he,add_zero] at nonzero
    rw [← List.map_take,List.map_map] at nonzero
    exact cover e he nonzero
  · intro job hj
    rcases List.mem_append.mp hj with left | right
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp left
      exact chamberPairFrontier_active trace order p hp
    · exact ⟨fun _ => seed,fun e hm no => (no (localOpen job right e hm)).elim⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberBridgeJobPlan

-- P1 SOURCE PaperA.RelayChamberCanonicalCriticalGap block
/-
module

public import PaperA.RelayChamberCriticalMass
public import PaperA.RelayChamberOpenVarianceWindowScale
public import PaperA.RelayChamberGapSublinear

/-! Discharge the zero-mass inputs of the four-dimensional chamber
bounds at the actual plus critical coupling. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open PaperA.Ising.StaticWinding

theorem nativeAxialMass_at_plusCriticalNatural_eq_zero :
    nativeAxialMass (naturalActivity_pos (isingNaturalParameter plusCriticalCoupling))
      (naturalActivity_lt_one (isingNaturalParameter plusCriticalCoupling)).le = 0 :=
  nativeAxialMass_eq_zero_of_plusCritical_activity _ _
    (naturalActivity_isingNaturalParameter plusCriticalCoupling_pos)

end
end PaperA.Ising.Xi

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.Ising.StaticWinding PaperA.Relay PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber

theorem chamberNativeMass_at_plusCriticalPenalty_eq_zero :
    chamberNativeMass plusCriticalPenalty (nativeXiPaperPenalty_pos plusCriticalCoupling_pos).le = 0 :=
  nativeAxialMass_eq_zero_of_plusCritical_activity _ _ (nativeXiPaperPenalty_activity plusCriticalCoupling_pos)

theorem chamberNativeMass_eq_zero_through_plusCriticalPenalty {w : ℝ} (hw : 0 ≤ w)
    (hot : w ≤ plusCriticalPenalty) :
    chamberNativeMass w hw = 0 := by
  have monotone := chamberNativeMass_mono hw (nativeXiPaperPenalty_pos plusCriticalCoupling_pos).le hot
  exact le_antisymm (monotone.trans_eq chamberNativeMass_at_plusCriticalPenalty_eq_zero)
    (nativeAxialMass_nonnegative _ _)

theorem chamberNativeMass_eq_zero_iff_plusCritical_le {K : ℝ} (hK : 0 < K) :
    chamberNativeMass (nativeXiPaperPenalty K) (nativeXiPaperPenalty_pos hK).le = 0 ↔
      plusCriticalCoupling ≤ K := by
  constructor
  · intro mass
    by_contra! cold
    have inverse := chamberNativeMass_eq_paper_inverse_length hK cold
    have positive : 0 < (nativeXiPaperLength hK cold)⁻¹ :=
      inv_pos.mpr (native_xi_paper_axial_limit hK cold).1
    exact positive.ne' (inverse.symm.trans mass)
  · intro hot
    have activity : Real.tanh plusCriticalCoupling ≤ Real.tanh K := by
      simpa only [nativeXiPaperPenalty_activity hK] using
        native_xi_paper_activity_lower plusCriticalCoupling_pos hot
    have penalty : nativeXiPaperPenalty K ≤ plusCriticalPenalty :=
      neg_le_neg (Real.log_le_log (native_xi_positive_tanh plusCriticalCoupling_pos) activity)
    exact chamberNativeMass_eq_zero_through_plusCriticalPenalty
      (nativeXiPaperPenalty_pos hK).le penalty

/-- The paper's axial inverse length on the cold side, with its zero
extension at and above the actual plus critical coupling. -/
def plusCriticalInverseAxialLength (K : ℝ) (hK : 0 < K) : ℝ :=
  if cold : K < plusCriticalCoupling then (nativeXiPaperLength hK cold)⁻¹ else 0

theorem chamberNativeMass_eq_plusCriticalInverseAxialLength {K : ℝ} (hK : 0 < K) :
    chamberNativeMass (nativeXiPaperPenalty K) (nativeXiPaperPenalty_pos hK).le =
      plusCriticalInverseAxialLength K hK := by
  by_cases cold : K < plusCriticalCoupling
  · rw [plusCriticalInverseAxialLength,dite_eq_left cold]
    exact chamberNativeMass_eq_paper_inverse_length hK cold
  · rw [plusCriticalInverseAxialLength,dite_eq_right cold]
    exact (chamberNativeMass_eq_zero_iff_plusCritical_le hK).mpr (le_of_not_gt cold)

variable {L R : ℕ} [NeZero L]

theorem nativePinched_signed_gap_at_coupling
    (hL : 5 ≤ L) (hR : 0 < R) (room : 10*R+2<L)
    {K W g : ℝ} (hK : 0 < K) (hW : nativeXiPaperPenalty K ≤ W) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => nativeXiPaperPenalty K)
      (fun _ => nativeXiPaperPenalty K) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let w := nativeXiPaperPenalty K
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    let cost := criticalChamberCost L R + plusCriticalInverseAxialLength K hK*(L : ℝ)
    (g*Real.exp (-((20790+639*W)*cost))) * (∑ s, sys.π s * (f s)^2) ≤ sys.energy f := by
  have bound := nativePinched_signed_gap_with_mass hL hR room (nativeXiPaperPenalty_pos hK)
    hW hg base χ nonzero rates floor f
  simpa only [chamberNativeMass_eq_plusCriticalInverseAxialLength hK] using bound

theorem nativePinched_signed_gap_through_plusCriticalPenalty
    (hL : 5 ≤ L) (hR : 0 < R) (room : 10*R+2<L)
    {w g : ℝ} (hw : 0 < w) (hot : w ≤ plusCriticalPenalty) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    (g*Real.exp (-((20790+639*plusCriticalPenalty)*criticalChamberCost L R))) *
      (∑ s, sys.π s * (f s)^2) ≤ sys.energy f :=
  nativePinched_signed_gap_at_or_above_critical hL hR room hw hot hot hg
    chamberNativeMass_at_plusCriticalPenalty_eq_zero base χ nonzero rates floor f

theorem nativePinched_signed_gap_through_plusCriticalPenalty_at_radius
    (hL : 5 ≤ L) (logLarge : 1 ≤ Real.log (L : ℝ)) (room : 10*criticalChamberRadius L+2<L)
    {w g : ℝ} (hw : 0 < w) (hot : w ≤ plusCriticalPenalty) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    (g*Real.exp (-((6*(20790+639*plusCriticalPenalty))*Real.sqrt ((L : ℝ)*Real.log L)))) *
      (∑ s, sys.π s * (f s)^2) ≤ sys.energy f :=
  nativePinched_signed_gap_at_critical_radius hL logLarge room hw hot hot hg
    chamberNativeMass_at_plusCriticalPenalty_eq_zero base χ nonzero rates floor f

theorem nativePinched_signed_gap_cold_plusCriticalWindow_at_radius
    (hL : 5 ≤ L) (logLarge : 1 ≤ Real.log (L : ℝ)) (room : 10*criticalChamberRadius L+2<L)
    {K₀ K A c W g : ℝ} (h₀ : 0 < K₀) (low : K₀ ≤ K) (high : K ≤ plusCriticalCoupling) (hA : 0 ≤ A)
    (window : (nativeXiPaperPenalty K-plusCriticalPenalty)*((L : ℝ)*Real.log L) ≤ c)
    (rows : let R := criticalChamberRadius L
      ∀ t ∈ Set.Icc (isingNaturalParameter K) (2*isingNaturalParameter plusCriticalCoupling-isingNaturalParameter K),
        ∀ s : BoxVertex R, ∑ z : BoxVertex R, cubeCorrelation (naturalActivity t) R s z ^ 2 ≤ A*Real.log ((R : ℝ)+1))
    (hW : nativeXiPaperPenalty K ≤ W) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => nativeXiPaperPenalty K)
      (fun _ => nativeXiPaperPenalty K) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let w := nativeXiPaperPenalty K
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    let C₀ := 20850+639*W+6*(162+648*A)*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh plusCriticalCoupling)))^2
    (g*Real.exp (-((6*C₀)*Real.sqrt ((L : ℝ)*Real.log L)))) *
      (∑ s, sys.π s * (f s)^2) ≤ sys.energy f :=
  nativePinched_signed_gap_cold_penalty_at_critical_radius hL logLarge room h₀ low high hA window
    nativeAxialMass_at_plusCriticalNatural_eq_zero rows hW hg base χ nonzero rates floor f

omit [NeZero L] in
theorem pinchedChamberCost_div_tendsto_zero_at_plusCriticalPenalty
    {w : ℕ → ℝ} (nonneg : ∀ L, 0 ≤ w L) (lim : Tendsto w atTop (𝓝 plusCriticalPenalty)) :
    Tendsto (fun L : ℕ => (criticalChamberCost L (criticalChamberRadius L) +
      chamberNativeMass (w L) (nonneg L)*(L : ℝ))/(L : ℝ)) atTop (𝓝 0) :=
  pinchedChamberCost_div_tendsto_zero nonneg lim (nativeXiPaperPenalty_pos plusCriticalCoupling_pos).le
    chamberNativeMass_at_plusCriticalPenalty_eq_zero

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberCanonicalCriticalGap

-- P1 SOURCE PaperA.RelayChamberConeTracks block
/-
module

public import PaperA.RelayChamberConeWords
public import PaperA.RelayChamberNativeRecords

/-! The vertices of a coordinate cone lie on coordinate tracks from the
corners of the original cell. In four dimensions a track is a connected
native vertex set with size linear in the box width. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

def chamberTileCorner (x : Fin L) : Tile L → Prop
  | vertex a => x = a
  | edge a => x = a ∨ x = a+1

def chamberWordCorner : {n : ℕ} → Grid.Word L n → (Fin n → Fin L) → Prop
  | 0, _, _ => True
  | _+1, (a,w), p => chamberTileCorner (p 0) a ∧ chamberWordCorner w (Fin.tail p)

def chamberTrackLine {n : ℕ} (B : Fin (n+1) → Arc L) (x : Fin (n+1) → Fin L)
    (t : ℕ) : Fin (n+1) → Fin L := Fin.cons ((B 0).start+(t : Fin L)) (Fin.tail x)

def chamberConeTrack : {n : ℕ} → (Fin n → Arc L) → (Fin n → Fin L) → Finset (Fin n → Fin L)
  | 0, _, x => {x}
  | _+1, B, x =>
    ((Finset.range ((x 0-(B 0).start).val+1)).image (chamberTrackLine B x)) ∪
    ((chamberConeTrack (Fin.tail B) (Fin.tail x)).image (Fin.cons (B 0).start))

private theorem chamberTrackLine_mem {n : ℕ} (B : Fin (n+1) → Arc L) (x : Fin (n+1) → Fin L)
    (t : ℕ) (ht : t ≤ (x 0-(B 0).start).val) : chamberTrackLine B x t ∈ chamberConeTrack B x := by
  rw [chamberConeTrack]
  exact Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))

private theorem chamberTrack_tail_mem {n : ℕ} (B : Fin (n+1) → Arc L) (x : Fin (n+1) → Fin L)
    {y : Fin n → Fin L} (hy : y ∈ chamberConeTrack (Fin.tail B) (Fin.tail x)) :
    Fin.cons (B 0).start y ∈ chamberConeTrack B x := by
  rw [chamberConeTrack]
  exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hy))

private theorem chamberTrackLine_end {n : ℕ} (B : Fin (n+1) → Arc L) (x : Fin (n+1) → Fin L) :
    chamberTrackLine B x (x 0-(B 0).start).val = x := by
  simp [chamberTrackLine]

theorem chamberConeTrack_self {n : ℕ} (B : Fin n → Arc L) (x : Fin n → Fin L) : x ∈ chamberConeTrack B x := by
  cases n with
  | zero => simp [chamberConeTrack]
  | succ n => simpa only [chamberTrackLine_end] using chamberTrackLine_mem B x _ le_rfl

theorem chamberConeTrack_card_le {n : ℕ} (B : Fin n → Arc L) (x : Fin n → Fin L)
    (R : ℕ) (offset : ∀ i, (x i-(B i).start).val ≤ R) : (chamberConeTrack B x).card ≤ n*(R+1)+1 := by
  induction n with
  | zero => simp [chamberConeTrack]
  | succ n ih =>
    rw [chamberConeTrack]
    refine (Finset.card_union_le _ _).trans ?_
    let extend (p : Fin n → Fin L) : Fin (n+1) → Fin L := Fin.cons (B 0).start p
    have a := (Finset.card_image_le (f := chamberTrackLine B x)
      (s := Finset.range ((x 0-(B 0).start).val+1))).trans (by
        simpa only [Finset.card_range] using Nat.succ_le_succ (offset 0))
    have b : ((chamberConeTrack (Fin.tail B) (Fin.tail x)).image extend).card ≤
        (chamberConeTrack (Fin.tail B) (Fin.tail x)).card := Finset.card_image_le
    have bound := b.trans (ih (Fin.tail B) (Fin.tail x) (fun i => offset i.succ))
    change ((_ : Finset _).card + ((chamberConeTrack (Fin.tail B) (Fin.tail x)).image extend).card) ≤ _
    rw [Nat.succ_mul]
    omega

def chamberTrackAdjacent {n : ℕ} (u v : Fin n → Fin L) : Prop :=
  ∃ i, (∀ j ≠ i, v j = u j) ∧ (v i = u i+1 ∨ u i = v i+1)

private theorem chamberTrackAdjacent_symm {n : ℕ} {u v : Fin n → Fin L}
    (step : chamberTrackAdjacent u v) : chamberTrackAdjacent v u := by
  obtain ⟨i,same,ahead⟩ := step
  exact ⟨i,fun j hj => (same j hj).symm,ahead.symm⟩

private theorem chamberTrackAdjacent_cons {n : ℕ} (a : Fin L) {u v : Fin n → Fin L}
    (step : chamberTrackAdjacent u v) : chamberTrackAdjacent (Fin.cons a u) (Fin.cons a v) := by
  obtain ⟨i,same,walk⟩ := step
  refine ⟨i.succ,?_,by simpa using walk⟩
  intro j hj
  refine Fin.cases (by simp) (fun k => ?_) j hj
  intro different
  simpa using same k (fun h => different (congrArg Fin.succ h))

private theorem chamberTrackConnected_symm {n : ℕ} (S : Finset (Fin n → Fin L)) {u v : Fin n → Fin L}
    (p : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ chamberTrackAdjacent a b) u v) :
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ chamberTrackAdjacent a b) v u := by
  induction p with
  | refl => exact .refl
  | tail _ step ih => exact ih.head ⟨step.2.1,step.1,chamberTrackAdjacent_symm step.2.2⟩

theorem chamberConeTrack_connected {n : ℕ} (B : Fin n → Arc L) (x : Fin n → Fin L)
    (p : Fin n → Fin L) (inTrack : p ∈ chamberConeTrack B x) :
    Relation.ReflTransGen (fun a b => a ∈ chamberConeTrack B x ∧ b ∈ chamberConeTrack B x ∧
      chamberTrackAdjacent a b) x p := by
  induction n with
  | zero =>
    have eq : p = x := Finset.mem_singleton.mp inTrack
    subst p
    exact .refl
  | succ n ih =>
    let S := chamberConeTrack B x
    let q := chamberTrackLine B x
    let K := (x 0-(B 0).start).val
    have forward (t : ℕ) (ht : t ≤ K) :
        Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ chamberTrackAdjacent a b) (q 0) (q t) := by
      induction t with
      | zero => exact .refl
      | succ t ih =>
        apply (ih (by omega)).tail
        refine ⟨chamberTrackLine_mem B x t (by omega),chamberTrackLine_mem B x (t+1) ht,0,?_,?_⟩
        · intro i
          refine Fin.cases (by simp) (fun j _ => by simp [q,chamberTrackLine]) i
        · left
          simp [q,chamberTrackLine,Nat.cast_succ,add_assoc]
    have toBase : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ chamberTrackAdjacent a b) x (q 0) := by
      simpa only [q,K,chamberTrackLine_end] using chamberTrackConnected_symm S (forward K le_rfl)
    rw [chamberConeTrack] at inTrack
    rcases Finset.mem_union.mp inTrack with line | later
    · obtain ⟨t,mt,rfl⟩ := Finset.mem_image.mp line
      exact toBase.trans (forward t (by have := Finset.mem_range.mp mt; omega))
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp later
      have tail := ih (Fin.tail B) (Fin.tail x) y hy
      refine toBase.trans ?_
      change Relation.ReflTransGen _ (Fin.cons ((B 0).start+(0 : ℕ)) (Fin.tail x)) _
      rw [Nat.cast_zero,add_zero]
      have take (a b : Fin n → Fin L)
          (step : a ∈ chamberConeTrack (Fin.tail B) (Fin.tail x) ∧
            b ∈ chamberConeTrack (Fin.tail B) (Fin.tail x) ∧ chamberTrackAdjacent a b) :
          Fin.cons (B 0).start a ∈ S ∧ Fin.cons (B 0).start b ∈ S ∧
            chamberTrackAdjacent (Fin.cons (B 0).start a) (Fin.cons (B 0).start b) :=
        ⟨chamberTrack_tail_mem B x step.1,chamberTrack_tail_mem B x step.2.1,
          chamberTrackAdjacent_cons _ step.2.2⟩
      have mapped {a b : Fin n → Fin L} (p : Relation.ReflTransGen (fun s t =>
          s ∈ chamberConeTrack (Fin.tail B) (Fin.tail x) ∧ t ∈ chamberConeTrack (Fin.tail B) (Fin.tail x) ∧
            chamberTrackAdjacent s t) a b) : Relation.ReflTransGen (fun s t =>
          s ∈ S ∧ t ∈ S ∧ chamberTrackAdjacent s t) (Fin.cons (B 0).start a) (Fin.cons (B 0).start b) := by
        induction p with
        | refl => exact .refl
        | tail _ step ih => exact ih.tail (take _ _ step)
      exact mapped tail

theorem chamberConeCells_corners_in_tracks {n : ℕ} (B : Fin n → Arc L) {w z : Grid.Word L n}
    (mem : z ∈ chamberConeCells B w) {p : Fin n → Fin L} (hp : chamberWordCorner z p) :
    ∃ x, chamberWordCorner w x ∧ p ∈ chamberConeTrack B x := by
  induction n with
  | zero => simp [chamberConeCells] at mem
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a with
    | edge a => simp [chamberConeCells] at mem
    | vertex a =>
      simp only [chamberConeCells,List.mem_append,List.mem_map,List.mem_range] at mem
      let x₀ (s : Fin n → Fin L) : Fin (n+1) → Fin L := Fin.cons a s
      rcases mem with ⟨t,ht,rfl⟩ | ⟨z,hz,rfl⟩
      · rcases hp.1 with h | h
        · refine ⟨x₀ (Fin.tail p),⟨by simp [x₀,chamberTileCorner],hp.2⟩,?_⟩
          have eq : p = chamberTrackLine B (x₀ (Fin.tail p)) t := by
            funext i
            refine Fin.cases (by simpa [chamberTrackLine,x₀] using h)
              (fun _ => by simp [chamberTrackLine,x₀,Fin.tail]) i
          have hm := chamberTrackLine_mem B (x₀ (Fin.tail p)) t (by simpa [x₀] using ht.le)
          simpa only [← eq] using hm
        · refine ⟨x₀ (Fin.tail p),⟨by simp [x₀,chamberTileCorner],hp.2⟩,?_⟩
          have eq : p = chamberTrackLine B (x₀ (Fin.tail p)) (t+1) := by
            funext i
            refine Fin.cases (by simpa [chamberTrackLine,x₀,Nat.cast_succ,add_assoc] using h)
              (fun _ => by simp [chamberTrackLine,x₀,Fin.tail]) i
          have hm := chamberTrackLine_mem B (x₀ (Fin.tail p)) (t+1) (by simpa [x₀] using ht)
          simpa only [← eq] using hm
      · obtain ⟨x,hx,ht⟩ := ih (Fin.tail B) hz hp.2
        refine ⟨x₀ x,⟨by simp [x₀,chamberTileCorner],hx⟩,?_⟩
        have eq : p = Fin.cons (B 0).start (Fin.tail p) := by
          funext i
          refine Fin.cases (by simpa [chamberTileCorner] using hp.1) (fun _ => by simp [Fin.tail]) i
        rw [eq]
        exact chamberTrack_tail_mem B (x₀ x) ht

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberConeTracks

-- P1 SOURCE PaperA.RelayChamberConeWords block
/-
module

public import PaperA.RelayBatchFaceWord
public import PaperA.RelayWordMembranePhase

/-! Serialize the box contraction on one edge in coordinate order.
The same construction on a vertex gives its path to the box root. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.Relay.Scan PaperA.PauliQuotient

variable {L : ℕ} [NeZero L]

def chamberCellSum {n : ℕ} : List (Grid.Word L n) → Chain (Grid.Word L n)
  | [] => 0
  | w :: rest => atom w + chamberCellSum rest

omit [NeZero L] in
theorem chamberCellSum_append {n : ℕ} (a b : List (Grid.Word L n)) :
    chamberCellSum (a ++ b) = chamberCellSum a + chamberCellSum b := by
  induction a with
  | nil => simp [chamberCellSum]
  | cons w a ih => simp [chamberCellSum, ih, add_assoc]

omit [NeZero L] in
private theorem chamberCellSum_cons_tile {n : ℕ} (a : Tile L) (ws : List (Grid.Word L n)) :
    chamberCellSum (ws.map fun w => (a,w)) = cons a (chamberCellSum ws) := by
  induction ws with
  | nil => simp [chamberCellSum]
  | cons w ws ih => simp only [List.map_cons, chamberCellSum, ih, map_add, cons_atom (n := n)]

private theorem chamberCellSum_sweep {n : ℕ} (a : Fin L) (r : ℕ) (w : Grid.Word L n) :
    chamberCellSum ((List.range r).map fun t : ℕ => (edge (a+(t : Fin L)),w)) = sweep a r (atom w) := by
  induction r with
  | zero => simp [chamberCellSum, sweep]
  | succ r ih =>
    rw [List.range_succ, List.map_append, chamberCellSum_append, ih, sweep_succ]
    simp only [List.map_cons, List.map_nil, chamberCellSum, add_zero, cons_atom (n := n)]

def chamberConeCells : {n : ℕ} → (Fin n → Arc L) → Grid.Word L n → List (Grid.Word L n)
  | 0, _, _ => []
  | _+1, B, (vertex x,w) =>
    ((List.range (x-(B 0).start).val).map fun k : ℕ => (edge ((B 0).start+(k : Fin L)),w)) ++
      ((chamberConeCells (Fin.tail B) w).map fun z => (vertex (B 0).start,z))
  | _+1, _, (edge _,_) => []

theorem chamberConeCells_sum {n : ℕ} (B : Fin n → Arc L) (w : Grid.Word L n) :
    chamberCellSum (chamberConeCells B w) = cone B (atom w) := by
  induction n with
  | zero => simp [chamberConeCells, chamberCellSum, cone]
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    rw [← cons_atom (n := n) a w]
    cases a with
    | edge x => rw [cone_edge]; rfl
    | vertex x =>
      rw [cone_vertex, chamberConeCells, chamberCellSum_append,
        chamberCellSum_sweep, chamberCellSum_cons_tile, ih]

theorem chamberConeCells_length_le {n : ℕ} (B : Fin n → Arc L) {w : Grid.Word L n}
    (inside : insideWord B w) (R : ℕ) (width : ∀ i, (B i).width ≤ R) :
    (chamberConeCells B w).length ≤ n*R := by
  induction n with
  | zero => simp [chamberConeCells]
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    obtain ⟨h,hw⟩ := inside
    cases a with
    | edge x => simp [chamberConeCells]
    | vertex x =>
      simp only [chamberConeCells, List.length_append, List.length_map, List.length_range, Nat.succ_mul]
      have hlen : (x-(B 0).start).val ≤ R := (show _ ≤ (B 0).width from h).trans (width 0)
      have ht := ih (Fin.tail B) hw (fun i => width i.succ)
      omega

theorem chamberConeCells_inside {n : ℕ} (B : Fin n → Arc L) {w z : Grid.Word L n}
    (inside : insideWord B w) (hz : z ∈ chamberConeCells B w) :
    insideWord B z ∧ degree z = degree w+1 := by
  induction n with
  | zero => simp [chamberConeCells] at hz
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    obtain ⟨h,hw⟩ := inside
    cases a with
    | edge x => simp [chamberConeCells] at hz
    | vertex x =>
      simp only [chamberConeCells, List.mem_append, List.mem_map, List.mem_range] at hz
      rcases hz with ⟨t,ht,rfl⟩ | ⟨v,hv,rfl⟩
      · refine ⟨⟨?_,hw⟩,rfl⟩
        change (((B 0).start+(t : Fin L))-(B 0).start).val+1 ≤ (B 0).width
        rw [add_sub_cancel_left,Fin.val_natCast]
        have hi : (x-(B 0).start).val ≤ (B 0).width := h
        have ht' := Nat.mod_le t L
        omega
      · obtain ⟨hi,rank⟩ := ih (Fin.tail B) hw hv
        exact ⟨⟨by simp [insideTile, Arc.contains],hi⟩, rank⟩

omit [NeZero L] in
theorem chamberCellSum_support {n : ℕ} (ws : List (Grid.Word L n)) :
    (chamberCellSum ws).support ⊆ ws.toFinset := by
  induction ws with
  | nil => simp [chamberCellSum]
  | cons w ws ih =>
    intro x hx
    rw [chamberCellSum] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with ha | hb
    · have eq := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
      subst x
      simp
    · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (ih hb)))

omit [NeZero L] in
theorem chamberCellSum_mem_list {n : ℕ} {ws : List (Grid.Word L n)} {w : Grid.Word L n}
    (mem : w ∈ (chamberCellSum ws).support) : w ∈ ws :=
  List.mem_toFinset.mp (chamberCellSum_support ws mem)

omit [NeZero L] in
theorem chamberCellSum_card_le {n : ℕ} (ws : List (Grid.Word L n)) :
    (chamberCellSum ws).support.card ≤ ws.length :=
  (Finset.card_le_card (chamberCellSum_support ws)).trans (List.toFinset_card_le _)

theorem chamberChain_add_card_le {X : Type*} (A C : Chain X) :
    (A+C).support.card ≤ A.support.card+C.support.card :=
  (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

omit [NeZero L] in
private theorem chamberCons_card_le {n : ℕ} (a : Tile L) (C : Chain (Grid.Word L n)) :
    (cons a C).support.card ≤ C.support.card :=
  (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le

theorem chamberBoundaryAtom_card_le {n : ℕ} (w : Grid.Word L n) :
    (d n (atom w)).support.card ≤ 2*degree w := by
  induction n with
  | zero => simp [d,degree]
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    rw [← cons_atom (n := n) a w]
    cases a with
    | vertex x =>
      rw [d_vertex]
      exact (chamberCons_card_le _ _).trans (ih w)
    | edge x =>
      rw [d_edge]
      have sum₀ := chamberChain_add_card_le (cons (edge x) (d n (atom w))) (cons (vertex x) (atom w))
      have sum₁ := chamberChain_add_card_le
        (cons (edge x) (d n (atom w)) + cons (vertex x) (atom w)) (cons (vertex (x+1)) (atom w))
      have a := (chamberCons_card_le (edge x) (d n (atom w))).trans (ih w)
      have b : (cons (vertex x) (atom w)).support.card ≤ 1 :=
        (chamberCons_card_le _ _).trans (by simp [atom])
      have c : (cons (vertex (x+1)) (atom w)).support.card ≤ 1 :=
        (chamberCons_card_le _ _).trans (by simp [atom])
      simp only [degree]
      omega

theorem chamberCellSum_boundary_card_le {n : ℕ} (ws : List (Grid.Word L n)) (q : ℕ)
    (rank : ∀ w ∈ ws, degree w = q) :
    (d n (chamberCellSum ws)).support.card ≤ 2*q*ws.length := by
  induction ws with
  | nil => simp [chamberCellSum]
  | cons w ws ih =>
    simp only [chamberCellSum, map_add, List.length_cons, Nat.mul_succ]
    have a := chamberBoundaryAtom_card_le w
    rw [rank w List.mem_cons_self] at a
    have b := ih (fun z hz => rank z (List.mem_cons_of_mem _ hz))
    have h := chamberChain_add_card_le (d n (atom w)) (d n (chamberCellSum ws))
    omega

/-- Every partial single-edge strip has at most `4nR` boundary edges.
The same serialization will be concatenated along disjoint trails. -/
theorem chamberConeCells_edge_prefix_card_le {n : ℕ} (B : Fin n → Arc L) {w : Grid.Word L n}
    (inside : insideWord B w) (edgeRank : degree w = 1) (R t : ℕ) (width : ∀ i, (B i).width ≤ R) :
    (d n (chamberCellSum ((chamberConeCells B w).take t))).support.card ≤ 4*(n*R) := by
  have localRank (z : Grid.Word L n) (hz : z ∈ (chamberConeCells B w).take t) : degree z = 2 := by
    have h := (chamberConeCells_inside B inside (List.mem_of_mem_take hz)).2
    rw [h,edgeRank]
  have card := chamberCellSum_boundary_card_le _ 2 localRank
  have short : ((chamberConeCells B w).take t).length ≤ (chamberConeCells B w).length := by
    simp [List.length_take]
  have size := short.trans (chamberConeCells_length_le B inside R width)
  exact card.trans (Nat.mul_le_mul_left 4 size)

omit [NeZero L] in
theorem chamberCellSum_four (ws : List (Grid.Word L 4)) : chamberCellSum ws = cubicalAtomSum ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [chamberCellSum, cubicalAtomSum, ih, List.map_cons, List.sum_cons]

def chamberConeNativeWord (B : Axis → Arc L) (w : Grid.Word L 4) : FaceWord L :=
  (chamberConeCells B w).map decodeBatchFace

theorem chamberConeNativeWord_prefix_chain (hL : 5 ≤ L) (B : Axis → Arc L) {w : Grid.Word L 4}
    (inside : insideWord B w) (edgeRank : degree w = 1) (t : ℕ) :
    (faceWordTwoChain hL ((chamberConeNativeWord B w).take t)).val =
      chamberCellSum ((chamberConeCells B w).take t) := by
  rw [chamberConeNativeWord, ← List.map_take, chamberCellSum_four]
  change recode faceKey (faceWordChain (((chamberConeCells B w).take t).map decodeBatchFace)) = _
  apply decodeBatchFace_chain hL
  intro z hz
  have h := (chamberConeCells_inside B inside (List.mem_of_mem_take hz)).2
  rwa [edgeRank] at h

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberConeWords

-- P1 SOURCE PaperA.RelayChamberCriticalMass block
/-
module

public import PaperA.RelayChamberWiredExit
public import PaperA.RelayChamberNativeGapPhysical
public import PaperA.OrderedCriticalPlusExistence
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Strict contraction is stable under a change of temperature and
forces zero plus magnetization. At the plus critical coupling it would
therefore contradict positivity at a nearby, larger coupling. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators Topology NNReal
open Filter PaperA.Cubical PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.CompletePauliLift PaperA.FK.LocalArmDensity

private theorem homogeneousSourceSum_continuous {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (ξ : Bits V) : Continuous (fun x : ℝ => sourceSum G (fun _ => x) ξ) := by
  unfold sourceSum
  refine continuous_finsetSum Finset.univ ?_
  intro F _
  by_cases permitted : (incident G).mulVecLin (edgeBits F) = ξ
  · simp only [permitted,ite_true,sourceWeight,Finset.prod_const]
    exact continuous_id.pow F.card
  · simp only [permitted,ite_false]
    exact continuous_const

theorem cubeCoefficient_continuousAt {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    ContinuousAt (fun y => cubeCoefficient y r) x := by
  have corr (u : BoxVertex r) : ContinuousAt (fun y => cubeCorrelation y r (center r) u) x := by
    change ContinuousAt (fun y => sourceSum (boxGraph r) (fun _ => y) (twoSource (center r) u) /
      sourceSum (boxGraph r) (fun _ => y) 0) x
    exact (homogeneousSourceSum_continuous (boxGraph r) _).continuousAt.div
      (homogeneousSourceSum_continuous (boxGraph r) 0).continuousAt
      (sourceSum_zero_pos (boxGraph r) _ (fun _ => hx)).ne'
  have finite (S : Finset (CubeExit r)) :
      ContinuousAt (fun y => ∑ a ∈ S, y * cubeCorrelation y r (center r) a.2.2.val) x := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) x from continuousAt_const)
    | @insert a S absent ih =>
      simp only [Finset.sum_insert absent]
      exact (continuousAt_id.mul (corr a.2.2.val)).add ih
  exact finite Finset.univ

theorem cubeCoefficient_tendsto_zero_of_freeLimitDecay {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (decay : FreeLimitSubcriticalDecay x) :
    Tendsto (cubeCoefficient x) atTop (𝓝 0) := by
  let D := canonicalFreeIsingLimit hx hx₁ decay
  let ξ := D.correlationLength
  have ξpos : 0 < ξ := D.correlationLength_pos
  let t (r : ℕ) := (r : ℝ)/ξ
  have scale : Tendsto t atTop atTop :=
    Tendsto.atTop_div_const ξpos tendsto_natCast_atTop_atTop
  have term (k : ℕ) :
      Tendsto (fun r : ℕ => t r^k*Real.exp (-(t r))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp scale
  have combined :=
    ((((term 3).const_mul (8*x*(2*ξ)^3)).add ((term 2).const_mul (8*x*3*(2*ξ)^2))).add
      ((term 1).const_mul (8*x*3*(2*ξ)))).add ((term 0).const_mul (8*x))
  simp only [mul_zero,add_zero] at combined
  have envelope : Tendsto (fun r : ℕ =>
      8*x*(2*(r : ℝ)+1)^3*Real.exp (-((r : ℝ)/ξ))) atTop (𝓝 0) := by
    apply combined.congr
    intro r
    have mulCancel : 2*ξ*t r = 2*(r : ℝ) := by
      unfold t
      field_simp [ξpos.ne']
    change _ = 8*x*(2*(r : ℝ)+1)^3*Real.exp (-(t r))
    rw [← mulCancel]
    simp only [pow_zero]
    ring
  have coefficientNonneg (r : ℕ) : 0 ≤ cubeCoefficient x r := by
    unfold cubeCoefficient cubeCorrelation
    exact Finset.sum_nonneg fun _ _ => mul_nonneg hx.le (sourceCorrelation_nonneg _ _ (fun _ => hx.le) _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds envelope coefficientNonneg
    (cube_coefficient_upper hx.le D.cube_boundary_envelope)

theorem latticePlusInf_eq_zero_of_freeLimitDecay (K : ℝ≥0) (hK : 0 < (K : ℝ))
    (decay : FreeLimitSubcriticalDecay (Real.tanh (K : ℝ))) :
    (⨅ r : ℕ, latticeBoxPlus K r) = 0 := by
  let x := Real.tanh (K : ℝ)
  have xPos : 0 < x := native_xi_positive_tanh hK
  have xLe : x ≤ 1 := (Real.tanh_lt_one _).le
  have pEq : (fun _ : Unit => isingBondIntens (K : ℝ)) = bondFromActivity (fun _ => x) :=
    (funext (fk_parameter_tanh (fun _ : Unit => (K : ℝ)))).symm
  have pMem : 0 ≤ isingBondIntens (K : ℝ) ∧ isingBondIntens (K : ℝ) ≤ 1 := by
    rw [show isingBondIntens (K : ℝ) = bondFromActivity (fun _ : Unit => x) () from congrFun pEq ()]
    exact bondFromActivity_mem _ (fun _ => ⟨xPos.le,xLe⟩) ()
  have plusNonneg (r : ℕ) : 0 ≤ latticeBoxPlus K r := by
    rw [← wiredCubeConnection_eq_latticeBoxPlus K r]
    unfold wiredCubeConnection graphEvent
    apply Finset.sum_nonneg
    intro ω _
    split
    · exact graphLaw_nonneg _ (fun _ => pMem) _
    · exact le_rfl
  have bdd : BddBelow (Set.range (latticeBoxPlus K)) := ⟨0, by
    rintro _ ⟨r,rfl⟩
    exact plusNonneg r⟩
  apply le_antisymm _ (le_ciInf plusNonneg)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (cubeCoefficient_tendsto_zero_of_freeLimitDecay xPos xLe decay)
    (fun r => (ciInf_le bdd (r+1)).trans (latticeBoxPlus_le_cubeCoefficient K r))

theorem cubeCoefficient_at_plusCritical_ge_one (r : ℕ) :
    1 ≤ cubeCoefficient (Real.tanh plusCriticalCoupling) r := by
  by_contra! small
  let Kc := plusCriticalCoupling
  have hKc : 0 < Kc := plusCriticalCoupling_pos
  have tanhContinuous : Continuous Real.tanh := by
    change Continuous (fun t => Real.tanh t)
    simp_rw [Real.tanh_eq]
    exact (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div
      (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg))
      (fun t => (add_pos (Real.exp_pos t) (Real.exp_pos (-t))).ne')
  have continuous : ContinuousAt (fun K => cubeCoefficient (Real.tanh K) r) Kc :=
    ContinuousAt.comp' (f := Real.tanh) (g := fun x => cubeCoefficient x r)
      (cubeCoefficient_continuousAt (native_xi_positive_tanh hKc).le r) tanhContinuous.continuousAt
  have near : {K : ℝ | cubeCoefficient (Real.tanh K) r < 1} ∈ 𝓝 Kc :=
    continuous.eventually (gt_mem_nhds small)
  obtain ⟨δ,positive,inside⟩ := Metric.mem_nhds_iff.mp near
  let β := Kc+δ/2
  have above : Kc < β := by unfold β; linarith
  obtain ⟨J,hJpos,hJβ,plus⟩ :=
    exists_positive_latticePlusInf_below above positivePlusCouplings_nonempty
  have ordered : Kc ≤ (J : ℝ) :=
    csInf_le ⟨0,fun _ h => h.choose⟩ ⟨J.property,plus⟩
  have Jnear : (J : ℝ) ∈ Metric.ball Kc δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ordered)]
    unfold β at hJβ
    linarith
  have Jstrict := inside Jnear
  have decay := freeLimitSubcriticalDecay_of_cube_contraction (native_xi_positive_tanh hJpos)
    (Real.tanh_lt_one (J : ℝ)).le r Jstrict
  exact plus.ne' (latticePlusInf_eq_zero_of_freeLimitDecay J hJpos decay)

theorem nativeAxialMass_at_plusCritical_eq_zero :
    nativeAxialMass (native_xi_positive_tanh plusCriticalCoupling_pos)
      (Real.tanh_lt_one plusCriticalCoupling).le = 0 :=
  (PaperA.Relay.Tube.nativeAxialMass_zero_iff_no_cube_contraction
    (native_xi_positive_tanh plusCriticalCoupling_pos) (Real.tanh_lt_one plusCriticalCoupling).le).mpr
    cubeCoefficient_at_plusCritical_ge_one

theorem nativeAxialMass_eq_zero_of_plusCritical_activity {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (activity : x = Real.tanh plusCriticalCoupling) :
    nativeAxialMass hx hx₁ = 0 := by
  subst x
  exact nativeAxialMass_at_plusCritical_eq_zero

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.RelayChamberCriticalMass

-- P1 SOURCE PaperA.RelayChamberFixedCutScanSupport block
/-
module

public import PaperA.RelayChamberPinchedWords
public import PaperA.RelayPhysicalLayerSections
public import PaperA.ContractibleCellGeometry

/-! Each chamber prefix changes only its rectangular internal bonds.
In particular, its path never changes an inter-chamber cut. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.Relay.Scan PaperA.Relay.Marked PaperA.NativeCellGap PaperA.ContractibleCell PaperA.PauliSlabFilling

variable {L R : ℕ} [NeZero L]

theorem pinchedNativeChamberEdge_of_insideWord (hL : 5 ≤ L) (d : Axis) (room : 4*R+1 < L)
    (u v : PaperA.Ising.FreeLatticeBox.BoxVertex R) (hv : (v d).val = 2*R)
    (j : PinchedIndex L R) (e : Bond L)
    (inside : insideWord (pinchedNativeChamberBox d room j) (edgeKey e.val)) :
    e ∈ pinchedNativeChamberEdges hL d room u v hv j := by
  let B := pinchedNativeChamberBox d room j
  let k := (bondAnchor e).1
  let a := (bondAnchor e).2
  have fits (i : Axis) : (a i-(B i).start).val + (if i=k then 1 else 0) ≤ pinchedChamberTop d j i := by
    change (a i-(B i).start).val + (if i=k then 1 else 0) ≤ (B i).width
    have tile := (insideWord_fin4_iff_tiles B (edgeKey e.val)).mp inside i
    rw [edgeKey_bond_anchor hL,native,tiles_four] at tile
    by_cases ki : i=k
    · simpa only [k,a,Finset.mem_singleton,ki,ite_true,insideTile] using tile
    · simpa only [k,a,Finset.mem_singleton,ki,ite_false,insideTile,Nat.add_zero,Arc.contains] using tile
  let z : RectVertex (pinchedChamberTop d j) :=
    fun i => ⟨(a i-(B i).start).val,by have hi := fits i; split at hi <;> omega⟩
  let b : RectBond (pinchedChamberTop d j) := ⟨(k,z),by
    change (a k-(B k).start).val < pinchedChamberTop d j k
    have hk := fits k
    simp only [ite_true] at hk
    omega⟩
  have anchor : pinchedNativeVertex hL d (by omega) ⟨j,z⟩ = a := by
    funext i
    let c := pinchedNativeVertex hL d (by omega : 2*R+1 < L) ⟨j,z⟩ i
    have read := pinchedNativeVertex_val hL d (by omega : 2*R+1 < L) ⟨j,z⟩ i
    change c.val = (z i).val+pinchedOffset d j i+tubeChannelOffset L R d i at read
    have off : ((z i).val : Fin L) = a i-(B i).start := Fin.cast_val_eq_self _
    change c = a i
    calc
      c = (c.val : Fin L) := (Fin.cast_val_eq_self _).symm
      _ = a i := by
        rw [read,Nat.cast_add,Nat.cast_add,off]
        change a i-(((pinchedOffset d j i+tubeChannelOffset L R d i : ℕ) : Fin L)) +
          (pinchedOffset d j i : Fin L) + (tubeChannelOffset L R d i : Fin L) = a i
        rw [Nat.cast_add]
        abel
  apply Finset.mem_map.mpr
  refine ⟨b,Finset.mem_univ _,?_⟩
  change bondOfAnchor hL k (pinchedNativeVertex hL d (by omega) ⟨j,z⟩) = e
  rw [anchor]
  exact bondOfAnchor_bondAnchor hL e

theorem chamberLocalNativeWord_face_inside (hL : 5 ≤ L) (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (room : ∀ i, (B i).width+1 < L)
    (localBond : ∀ e ∈ A, Inside (graph L) {x | ∀ i, (B i).contains (x i)} e)
    {f : {p : Face (Fin L) // legalFace p}} (mem : some f ∈ chamberLocalNativeWord B A closed) :
    insideWord B (faceKey f.val) := by
  obtain ⟨z,his,eq⟩ := List.mem_map.mp mem
  obtain ⟨e,he,hz⟩ := List.mem_flatMap.mp his
  have on := (chamberEvenTrailLists_mem (graph L) A closed e).mp he
  have inside := (chamberConeCells_inside B ((chamber_cells_of_bond_local hL B room e (localBond e on)).1) hz).1
  unfold decodeBatchFace at eq
  split at eq
  · rename_i fLegal
    have same := Option.some.inj eq
    change (⟨fLegal.choose,fLegal.choose_spec.1⟩ : {p : Face (Fin L) // legalFace p}) = f at same
    rw [← same]
    exact fLegal.choose_spec.2.symm ▸ inside
  · simp at eq

theorem chamberFaceWordMask_inside_box (hL : 5 ≤ L) (B : Axis → Arc L) (w : FaceWord L)
    (faces : ∀ f, some f ∈ w → insideWord B (faceKey f.val)) {e : Bond L}
    (he : e ∈ faceWordMask w) :
    Inside (graph L) {x | ∀ i, (B i).contains (x i)} e := by
  apply faceWordMask_inside w _ _ e he
  intro f hf x hx i
  have inside := faces f hf
  have product : insideProduct (boxProduct B) (faceKey f.val) := by
    rw [← four_tiles (faceKey f.val),insideProduct_four_iff]
    exact (insideWord_fin4_iff_tiles B _).mp inside
  have legal : legal (· ∈ ({f.val.first,f.val.second} : Finset Axis)) f.val.shape := by
    simpa [legalFace] using f.property
  have shape := shapeInCell_of_inside_word hL B {f.val.first,f.val.second} f.val.shape legal product
  rcases hx i with left | right
  · exact left.symm ▸ (shape i).1
  · exact right.symm ▸ (shape i).2

theorem pinchedChamberPrefixMask_subset (hL : 5 ≤ L) (d : Axis) (room : 4*R+1 < L)
    (u v : PaperA.Ising.FreeLatticeBox.BoxVertex R) (hu : (u d).val = 0) (hv : (v d).val = 2*R)
    (same : ∀ i, i ≠ d → u i = v i) (j : PinchedIndex L R) (E : Finset (Bond L))
    (inside : E ⊆ pinchedNativeChamberEdges hL d room u v hv j) (t : ℕ) :
    chamberLocalPrefixMask (pinchedNativeChamberBox d room j) t E ⊆ pinchedNativeChamberEdges hL d room u v hv j := by
  let B := pinchedNativeChamberBox d room j
  by_cases closed : even (graph L) (edgeBits E)
  · rw [chamberLocalPrefixMask,dite_eq_left closed]
    intro e he
    have free := pinchedNativeChamberBox_room d room j
    have localB (b : Bond L) (hb : b ∈ E) := pinchedNativeChamberEdges_inside hL d room u v hu hv same j b (inside hb)
    have on := chamberFaceWordMask_inside_box hL B ((chamberLocalNativeWord B E closed).take t)
      (fun f hf => chamberLocalNativeWord_face_inside hL B E closed free localB (List.mem_of_mem_take hf)) he
    exact pinchedNativeChamberEdge_of_insideWord hL d room u v hv j e
      (chamber_cells_of_bond_local hL B free e on).1
  · rw [chamberLocalPrefixMask,dite_eq_right closed]
    exact Finset.empty_subset _

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutScanSupport

-- P1 SOURCE PaperA.RelayChamberFixedCuts block
/-
module

public import PaperA.RelayChamberPinchedChartWinding
public import PaperA.RelayScanPhase

/-! Appendix O.1, the fixed-cut decomposition used in the chamber variance.
The single retained axial bond at each cut has the same bit on every
even increment. A zero-tag increment consists of independent closed
increments in the rectangular chambers. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox
open PaperA.Relay.Scan PaperA.Relay.Current

variable {L R : ℕ} {d : Axis} {u v : BoxVertex R}

private theorem pinchedInitialCut_crosses (hn : 0 < pinchedChamberCount L R)
    {j : PinchedIndex L R} (earlier : j.val < (pinchedLast hn).val)
    (e : PinchedBond (L := L) (R := R) d) :
    let G := pinchedGraph (L := L) d u v
    let side := (Finset.univ : Finset (PinchedVertex (L := L) (R := R) d)).filter
      fun z => z.1.val ≤ j.val
    (G.src e ∈ side ∧ G.dst e ∉ side ∨ G.dst e ∈ side ∧ G.src e ∉ side) ↔
      e = .inl j ∨ e = .inl (pinchedLast hn) := by
  intro G side
  have on (z : PinchedVertex (L := L) (R := R) d) : z ∈ side ↔ z.1.val ≤ j.val := by simp [side]
  simp only [on]
  rcases e with k | ⟨k,e⟩
  · change ((k.val ≤ j.val ∧ ¬(pinchedNext k).val ≤ j.val) ∨
      ((pinchedNext k).val ≤ j.val ∧ ¬k.val ≤ j.val)) ↔
        Sum.inl k = Sum.inl j ∨ Sum.inl k = Sum.inl (pinchedLast hn)
    simp only [Sum.inl.injEq,Fin.ext_iff]
    have n : (pinchedLast hn).val = pinchedChamberCount L R - 1 := rfl
    have below := k.isLt
    by_cases next : k.val+1 < pinchedChamberCount L R
    · have step : (pinchedNext k).val = k.val+1 := by simp [pinchedNext,next]
      rw [step]
      omega
    · have step : (pinchedNext k).val = 0 := by simp [pinchedNext,next]
      rw [step]
      omega
  · change ((k.val ≤ j.val ∧ ¬k.val ≤ j.val) ∨ (k.val ≤ j.val ∧ ¬k.val ≤ j.val)) ↔
        ((.inr ⟨k,e⟩ : PinchedBond (L := L) (R := R) d) = .inl j ∨
          (.inr ⟨k,e⟩ : PinchedBond (L := L) (R := R) d) = .inl (pinchedLast hn))
    simp

theorem pinchedCycle_cut_eq_tag (hn : 0 < pinchedChamberCount L R)
    (q : cycles (pinchedGraph (L := L) d u v) Finset.univ) (j : PinchedIndex L R) :
    q.val (.inl j) = pinchedWind d u v hn q := by
  let last := pinchedLast hn
  change q.val (.inl j) = q.val (.inl last)
  by_cases same : j=last
  · rw [same]
  have jBound := j.isLt
  have lastVal : last.val = pinchedChamberCount L R - 1 := rfl
  have different : j.val ≠ last.val := fun eq => same (Fin.ext eq)
  have before : j.val < last.val := by omega
  let G := pinchedGraph (L := L) d u v
  let side := (Finset.univ : Finset (PinchedVertex (L := L) (R := R) d)).filter fun z => z.1.val ≤ j.val
  let A := edgeSupport q.val
  let cuts : Finset (PinchedBond (L := L) (R := R) d) := {.inl j,.inl last}
  have restricted : cutEdges G A side = cuts.filter (· ∈ A) := by
    ext e
    simp only [cutEdges,Finset.mem_filter]
    have crossing : (G.src e ∈ side ∧ G.dst e ∉ side ∨ G.dst e ∈ side ∧ G.src e ∉ side) ↔
        e = .inl j ∨ e = .inl last := pinchedInitialCut_crosses (u := u) (v := v) hn before e
    rw [crossing]
    simp [cuts,and_comm]
  have parity := cut_crossing_parity G A side
  have evenQ : (incident G).mulVecLin q.val = 0 := q.property.1
  rw [show edgeBits A = q.val from edgeBits_edgeSupport _,evenQ,restricted] at parity
  have sum : (∑ e ∈ cuts, q.val e) = 0 := by
    conv_lhs => rw [← edgeBits_edgeSupport q.val]
    change (∑ e ∈ cuts, edgeBits A e) = _
    have read : (∑ e ∈ cuts, edgeBits A e) = ((cuts.filter (· ∈ A)).card : Bit) := by
      rw [show ((cuts.filter (· ∈ A)).card : Bit) = ∑ _e ∈ cuts.filter (· ∈ A), (1 : Bit) by simp]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hit : e ∈ A <;> simp [edgeBits,hit]
    rw [read,← parity]
    simp
  change (∑ e ∈ ({.inl j,.inl last} : Finset (PinchedBond (L := L) (R := R) d)), q.val e) = 0 at sum
  rw [Finset.sum_pair (fun eq => same (Sum.inl.inj eq)),add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self] at sum
  exact sum

theorem pinchedCycle_tag_eq_cutBits (hn : 0 < pinchedChamberCount L R)
    (q : cycles (pinchedGraph (L := L) d u v) Finset.univ) :
    (fun j => q.val (.inl j)) = fun _ => pinchedWind d u v hn q :=
  funext (pinchedCycle_cut_eq_tag hn q)

abbrev PinchedLocalCycle (d : Axis) (j : PinchedIndex L R) :=
  ↥(cycles (rectGraph (pinchedChamberTop d j)) Finset.univ)

private theorem pinchedZeroShiftedSources (j : PinchedIndex L R) :
    shiftedChamberSource (pinchedCuts d u v) 0 0 j = 0 := by
  funext z
  simp [shiftedChamberSource,chamberCutContribution]

theorem pinchedCycle_zeroTag_closed_parts (hn : 0 < pinchedChamberCount L R)
    (q : cycles (pinchedGraph (L := L) d u v) Finset.univ) (tagZero : pinchedWind d u v hn q = 0)
    (j : PinchedIndex L R) :
    even (rectGraph (pinchedChamberTop d j)) (fun e => q.val (.inr ⟨j,e⟩)) := by
  let chunks (k : PinchedIndex L R) (e : RectBond (pinchedChamberTop d k)) := q.val (.inr ⟨k,e⟩)
  have cuts : (fun k => q.val (.inl k)) = 0 := by rw [pinchedCycle_tag_eq_cutBits hn q,tagZero]; rfl
  have glue : chamberChain 0 chunks = q.val := by
    funext e
    cases e with
    | inl k =>
      change 0 = q.val (.inl k)
      exact (congrFun cuts k).symm
    | inr e => rfl
  have closed : (incident (pinchedGraph (L := L) d u v)).mulVecLin (chamberChain 0 chunks) = 0 := by
    rw [glue]
    exact q.property.1
  have localClosed := (chamber_assembly_sources_iff
    (fun k => rectGraph (pinchedChamberTop d k)) (pinchedCuts d u v) 0 chunks 0).mp closed j
  rw [pinchedZeroShiftedSources] at localClosed
  exact localClosed

def pinchedAssembleCycles (d : Axis) (u v : BoxVertex R) (chunks : ∀ j : PinchedIndex L R, PinchedLocalCycle d j) :
    ↥(cycles (pinchedGraph (L := L) d u v) Finset.univ) :=
  ⟨chamberChain 0 (fun j => (chunks j).val),by
    refine ⟨?_,fun e off => (off (Finset.mem_univ e)).elim⟩
    apply (chamber_assembly_sources_iff
      (fun j => rectGraph (pinchedChamberTop d j)) (pinchedCuts d u v) 0 (fun j => (chunks j).val) 0).mpr
    intro j
    have closed : (incident (rectGraph (pinchedChamberTop d j))).mulVecLin (chunks j).val = 0 :=
      (chunks j).property.1
    rw [pinchedZeroShiftedSources]
    exact closed⟩

def pinchedZeroTagEquiv (d : Axis) (u v : BoxVertex R) (hn : 0 < pinchedChamberCount L R) :
    {q : cycles (pinchedGraph (L := L) d u v) Finset.univ // pinchedWind d u v hn q = 0} ≃
      ∀ j : PinchedIndex L R, PinchedLocalCycle d j where
  toFun q j := ⟨fun e => q.val.val (.inr ⟨j,e⟩),
    pinchedCycle_zeroTag_closed_parts hn q.val q.property j,fun e off => (off (Finset.mem_univ e)).elim⟩
  invFun chunks := ⟨pinchedAssembleCycles d u v chunks,rfl⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    funext e
    cases e with
    | inl j => exact ((pinchedCycle_cut_eq_tag hn q.val j).trans q.property).symm
    | inr e => rfl
  right_inv chunks := by
    funext j
    exact Subtype.ext rfl

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCuts

-- P1 SOURCE PaperA.RelayChamberGapSublinear block
/-
module

public import PaperA.RelayChamberNativeGapPhysical

/-! Continuity from a finite free-box witness at zero axial mass, and
the sublinear cost of the optimized four-dimensional chamber estimate. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi

private theorem homogeneousSourceSum_continuous {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (ξ : Bits V) : Continuous (fun x : ℝ => sourceSum G (fun _ => x) ξ) := by
  unfold sourceSum
  refine continuous_finsetSum Finset.univ ?_
  intro F _
  by_cases permitted : (incident G).mulVecLin (edgeBits F) = ξ
  · simp only [permitted,ite_true,sourceWeight,Finset.prod_const]
    exact continuous_id.pow F.card
  · simp only [permitted,ite_false]
    exact continuous_const

set_option maxHeartbeats 600000 in
private theorem axisBoxCost_continuousAt (n r : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ContinuousAt (fun v => -Real.log (axisBoxConnection (Real.exp (-v)) 0 n r)/(n : ℝ)) w := by
  let G := rectGraph (axisBoxTop 0 n r)
  let a := axisBoxStart 0 n r
  let b := axisBoxFinish 0 n r
  let x := Real.exp (-w)
  have xPos : 0 < x := Real.exp_pos _
  have xLe : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  have connPos : 0 < axisBoxConnection x 0 n r :=
    (pow_pos xPos _).trans_le (axisBoxConnection_ge_power xPos.le xLe 0 n r)
  have conn : ContinuousAt (fun x : ℝ => axisBoxConnection x 0 n r) x := by
    change ContinuousAt (fun x => sourceSum G (fun _ => x) (twoSource a b) /
      sourceSum G (fun _ => x) 0) x
    exact (homogeneousSourceSum_continuous G (twoSource a b)).continuousAt.div
      (homogeneousSourceSum_continuous G 0).continuousAt (sourceSum_zero_pos G _ (fun _ => xPos.le)).ne'
  have act : ContinuousAt (fun v : ℝ => Real.exp (-v)) w := (Real.continuous_exp.comp continuous_neg).continuousAt
  have comp : ContinuousAt (fun v => axisBoxConnection (Real.exp (-v)) 0 n r) w :=
    ContinuousAt.comp' (f := fun v : ℝ => Real.exp (-v)) (g := fun a : ℝ => axisBoxConnection a 0 n r) conn act
  have logarithm : ContinuousAt Real.log (axisBoxConnection x 0 n r) := Real.continuousAt_log connPos.ne'
  have logComp : ContinuousAt (fun v => Real.log (axisBoxConnection (Real.exp (-v)) 0 n r)) w :=
    ContinuousAt.comp' (f := fun v : ℝ => axisBoxConnection (Real.exp (-v)) 0 n r) (g := Real.log) logarithm comp
  exact logComp.neg.div_const _

private theorem chamberFiniteBoxCosts_nonnegative {w : ℝ} (hw : 0 ≤ w) :
    BddBelow (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)) := by
  let D := nativeFreeAxialData (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw))
  refine ⟨0,?_⟩
  rintro a ⟨n,r,hn,hr,rfl⟩
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (D.t_pos n r hn hr).le
    ((D.t_le_g n r hn hr).trans (D.g_le_one n)))) (Nat.cast_nonneg _)

theorem chamberNativeMass_tendsto_zero_of_mass_zero {ι : Type*} {l : Filter ι}
    {w : ι → ℝ} {wc : ℝ} (nonneg : ∀ i, 0 ≤ w i) (hlim : Tendsto w l (𝓝 wc))
    (hwc : 0 ≤ wc) (massZero : chamberNativeMass wc hwc = 0) :
    Tendsto (fun i => chamberNativeMass (w i) (nonneg i)) l (𝓝 0) := by
  have infBox (v : ℝ) (hv : 0 ≤ v) :
      chamberNativeMass v hv = sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-v)) 0)) :=
    axialMass_eq_inf_finite_box_cost (nativeFreeAxialData (Real.exp_pos (-v))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)))
  apply tendsto_order.mpr
  constructor
  · intro ε negative
    exact Eventually.of_forall fun i => negative.trans_le (nativeAxialMass_nonnegative
      (Real.exp_pos (-(w i))) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nonneg i))))
  · intro ε positive
    have low : sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-wc)) 0)) < ε := by
      rwa [← infBox wc hwc,massZero]
    have inhabited : (finiteBoxCosts (axisBoxConnection (Real.exp (-wc)) 0)).Nonempty :=
      ⟨_,1,1,Nat.one_pos,Nat.one_pos,rfl⟩
    obtain ⟨_,⟨n,r,hn,hr,rfl⟩,small⟩ := exists_lt_of_csInf_lt inhabited low
    have close := ((axisBoxCost_continuousAt n r hwc).tendsto.comp hlim).eventually (gt_mem_nhds small)
    filter_upwards [close] with i hi
    have absolute : chamberNativeMass (w i) (nonneg i) ≤
        -Real.log (axisBoxConnection (Real.exp (-(w i))) 0 n r)/(n : ℝ) := by
      rw [infBox]
      exact csInf_le (chamberFiniteBoxCosts_nonnegative (nonneg i)) ⟨n,r,hn,hr,rfl⟩
    exact absolute.trans_lt hi

theorem criticalChamberCost_div_tendsto_zero :
    Tendsto (fun L : ℕ => criticalChamberCost L (criticalChamberRadius L)/(L : ℝ)) atTop (𝓝 0) := by
  have logOver : Tendsto (fun v : ℝ => Real.log v/v) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have logL := logOver.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have small : Tendsto (fun L : ℕ => 6*Real.sqrt (Real.log (L : ℝ)/(L : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using
      ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp logL).const_mul 6
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
  · exact Eventually.of_forall fun L => by
      unfold criticalChamberCost
      have lnonneg : 0 ≤ Real.log (L : ℝ) := by
        cases L with
        | zero => simp
        | succ L => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos L)
      exact div_nonneg
        (add_nonneg (add_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))))) lnonneg)
        (Nat.cast_nonneg _)
  · have large : ∀ᶠ L : ℕ in atTop, Real.exp 1 ≤ (L : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [large,eventually_ge_atTop (4 : ℕ)] with L big size
    have lpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have logLarge : 1 ≤ Real.log (L : ℝ) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) big
    have upper := (criticalChamberRadius_cost size logLarge).2.2
    have sq :
        Real.sqrt ((L : ℝ)*Real.log L)/(L : ℝ) = Real.sqrt (Real.log (L : ℝ)/(L : ℝ)) := by
      rw [Real.sqrt_div (by linarith),Real.sqrt_mul lpos.le,mul_comm (Real.sqrt (L : ℝ)),
        mul_div_assoc,Real.sqrt_div_self,div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right upper lpos.le).trans_eq (by rw [mul_div_assoc,sq])

theorem pinchedChamberCost_div_tendsto_zero {w : ℕ → ℝ} {wc : ℝ} (nonneg : ∀ L, 0 ≤ w L)
    (hlim : Tendsto w atTop (𝓝 wc)) (hwc : 0 ≤ wc) (massZero : chamberNativeMass wc hwc = 0) :
    Tendsto (fun L : ℕ => (criticalChamberCost L (criticalChamberRadius L) +
      chamberNativeMass (w L) (nonneg L)*(L : ℝ))/(L : ℝ)) atTop (𝓝 0) := by
  have mass := chamberNativeMass_tendsto_zero_of_mass_zero nonneg hlim hwc massZero
  have direct := criticalChamberCost_div_tendsto_zero.add mass
  simp only [add_zero] at direct
  apply direct.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L large
  have lpos : (0 : ℝ) < L := by exact_mod_cast large
  rw [add_div, mul_div_cancel_right₀ _ lpos.ne']

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGapSublinear

-- P1 SOURCE PaperA.RelayChamberGaugeBridgeMeans block
/-
module

public import PaperA.RelayChamberGaugeAveragedRing
public import PaperA.RelayChamberGaugeBridgeLabels

/-! Compare the signed step of the conditional mean to the actual bridge.
Both endpoint errors are measured against the global Gibbs residual. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient
open PaperA.Relay.Current PaperA.Relay.Scan

variable {L R M : ℕ} [NeZero L] [NeZero M] {axis station : Axis}

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

omit [NeZero M] in
private theorem drawAt_zero_of_inactive (hL : 5 ≤ L) {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness) (i : Fin M)
    (p : PhysicalSector L × Finset (Bond L)) (notActive : ¬ P.activeAt hL i p.2) :
    P.drawAt hL (Real.exp (-w)) i p.1 p.2 = 0 :=
  (P.pair i).draw_zero_of_inactive hL hw positive free
    (chamberTranslateSector hL (-P.offset i) p.1) notActive

theorem averagedTagDifference_eq_bridgeMean (hL : 5 ≤ L) (hR : 0 < R)
    {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness) {k : ℕ} (inRing : k < M)
    (kind : PauliKind) (f : Syndrome (L := L) → ℝ) :
    let i := chamberGaugeStation M k
    let m := P.stateTagMean hL w kind f
    P.averagedTagDifference hL w kind f k =
      ∑ p : ChamberBridgeSample L, P.bridgeWeightAt hL w i p *
        (m p.1 p.2.1 - chamberGaugeStepSign M k * m p.1 (P.endAt hL hR i p.2).1)^2 := by
  intro i m
  let T := P.tubes hL
  let π := Ising.Torus.sectorLaw (L := L) (fun _ => w)
  unfold averagedTagDifference
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro other _
  let F (s : PhysicalSector L) := P.tagMeanStepSquare hL w kind f other (T.exterior s) (T.tagState hL s) k
  have respect (s t : PhysicalSector L) (outside : T.exterior s = T.exterior t)
      (tags : T.tagState hL s = T.tagState hL t) : F s = F t := by
    unfold F
    rw [outside,tags]
  change π other * (∑ s, π s*F s) = _
  rw [← P.drawAt_label_expectation hL hw positive free i F respect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change π other * (P.drawAt hL (Real.exp (-w)) i p.1 p.2 * F p.1) =
    (π other * P.drawAt hL (Real.exp (-w)) i p.1 p.2) *
      (m other p.1 - chamberGaugeStepSign M k * m other (P.endAt hL hR i p).1)^2
  by_cases active : P.activeAt hL i p.2
  · have eq := P.endAt_label hL hR inRing p active
    have read : m other (P.endAt hL hR i p).1 =
        P.tagMeanAt hL w kind f other (T.exterior p.1)
          (chamberTagRingMove 0 (chamberGaugeStation M) k (T.tagState hL p.1)).val := by
      unfold m stateTagMean
      change P.tagMeanAt hL w kind f other (T.exterior (P.endAt hL hR i p).1)
        (T.tagState hL (P.endAt hL hR i p).1).val = _
      rw [eq.1,eq.2]
    rw [read,mul_assoc]
    rfl
  · rw [P.drawAt_zero_of_inactive hL hw positive free i p active,zero_mul,mul_zero,zero_mul]

omit [NeZero M] in
private theorem bridgeEndpoint_expectation_le (hL : 5 ≤ L) {w : ℝ} (H : ℝ)
    (i : Fin M) (endpoint : Equiv.Perm (PhysicalSector L × Finset (Bond L)))
    (density : ∀ p : PhysicalSector L × Finset (Bond L),
      let q := endpoint.symm p
      P.drawAt hL (Real.exp (-w)) i q.1 q.2 ≤ H * chamberPhysicalJoint (Real.exp (-w)) p.1 p.2)
    (F : PhysicalSector L → PhysicalSector L → ℝ) (nonneg : ∀ other s, 0 ≤ F other s) :
    (∑ p : ChamberBridgeSample L, P.bridgeWeightAt hL w i p * F p.1 (endpoint p.2).1) ≤
      H * ∑ other : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) other *
        ∑ s : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) s * F other s := by
  let x := Real.exp (-w)
  let π := Ising.Torus.sectorLaw (L := L) (fun _ => w)
  change _ ≤ H * ∑ other, π other * ∑ s, π s * F other s
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro other _
  change (∑ p : PhysicalSector L × Finset (Bond L), (π other * P.drawAt hL x i p.1 p.2) * F other (endpoint p).1) ≤
    H * (π other * ∑ s, π s * F other s)
  simp only [mul_assoc,← Finset.mul_sum]
  rw [mul_left_comm H (π other)]
  apply mul_le_mul_of_nonneg_left _ (Ising.Torus.sectorLaw_nonneg _ _)
  let G (p : PhysicalSector L × Finset (Bond L)) := P.drawAt hL x i p.1 p.2 * F other (endpoint p).1
  change (∑ p, G p) ≤ _
  rw [← Equiv.sum_comp endpoint.symm G]
  calc
    _ ≤ ∑ p : PhysicalSector L × Finset (Bond L), (H * chamberPhysicalJoint x p.1 p.2) * F other p.1 := by
      apply Finset.sum_le_sum
      intro p _
      unfold G
      rw [Equiv.apply_symm_apply]
      exact mul_le_mul_of_nonneg_right (density p) (nonneg other p.1)
    _ = _ := by
      simp only [mul_assoc,← Finset.mul_sum]
      rw [chamberPhysicalJoint_expectation]

theorem averagedTagDifference_le_bridge (hL : 5 ≤ L) (hR : 0 < R)
    {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness) {k : ℕ} (inRing : k < M)
    (kind : PauliKind) (f : Syndrome (L := L) → ℝ) :
    P.averagedTagDifference hL w kind f k ≤
      3 * P.bridgeDifferenceAt hL hR kind w (chamberGaugeStation M k) f +
        6 * (2/pStar)^2 * P.averagedChamberVariance hL w kind f := by
  let i := chamberGaugeStation M k
  let H := (2/pStar)^2
  let weight := P.bridgeWeightAt hL w i
  let V := P.averagedChamberVariance hL w kind f
  let m := P.stateTagMean hL w kind f
  let obs (other s : PhysicalSector L) := f (syndromeWithActiveMask kind s other)
  let error (other s : PhysicalSector L) := (obs other s-m other s)^2
  let z := P.endAt hL hR i
  let sign := chamberGaugeStepSign M k
  have square : sign^2 = 1 := by
    unfold sign chamberGaugeStepSign
    split <;> norm_num
  have signEq : chamberGaugeStepSign M i.val = sign := by
    unfold sign i
    rw [chamberGaugeStation_val inRing]
  have first : (∑ p : ChamberBridgeSample L, weight p * error p.1 p.2.1) ≤ H*V := by
    rw [show V = P.averagedChamberVariance hL w kind f from rfl, P.averagedChamberVariance_eq_residual hL w kind f]
    exact P.bridgeEndpoint_expectation_le hL H i (Equiv.refl _) (fun p =>
      P.drawAt_density hL hw positive free i p.1 p.2) error (fun _ _ => sq_nonneg _)
  have last : (∑ p : ChamberBridgeSample L, weight p * error p.1 (z p.2).1) ≤ H*V := by
    rw [show V = P.averagedChamberVariance hL w kind f from rfl, P.averagedChamberVariance_eq_residual hL w kind f]
    exact P.bridgeEndpoint_expectation_le hL H i z
      (P.outputAt_density hL hR hw positive free i) error (fun _ _ => sq_nonneg _)
  let D (p : ChamberBridgeSample L) :=
    (obs p.1 p.2.1 - sign * obs p.1 (z p.2).1)^2
  have each (p : ChamberBridgeSample L) :
      (m p.1 p.2.1 - sign * m p.1 (z p.2).1)^2 ≤
        3*(error p.1 p.2.1 + D p + error p.1 (z p.2).1) := by
    have step := signed_bridge_mean_square_le (m p.1 p.2.1) (obs p.1 p.2.1)
      (obs p.1 (z p.2).1) (m p.1 (z p.2).1) sign square
    have same : (m p.1 p.2.1-obs p.1 p.2.1)^2 = error p.1 p.2.1 := by unfold error; ring
    rw [same] at step
    exact step
  have weighted (p : ChamberBridgeSample L) : 0 ≤ weight p :=
    mul_nonneg (Ising.Torus.sectorLaw_nonneg _ _) (P.drawAt_nonneg hL hw positive free i p.2.1 p.2.2)
  calc
    _ = ∑ p : ChamberBridgeSample L, weight p * (m p.1 p.2.1 - sign * m p.1 (z p.2).1)^2 :=
      P.averagedTagDifference_eq_bridgeMean hL hR hw positive free inRing kind f
    _ ≤ ∑ p : ChamberBridgeSample L, weight p * (3*(error p.1 p.2.1 + D p + error p.1 (z p.2).1)) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (each p) (weighted p)
    _ = 3*(∑ p : ChamberBridgeSample L, weight p*error p.1 p.2.1) +
        3*P.bridgeDifferenceAt hL hR kind w i f +
        3*(∑ p : ChamberBridgeSample L, weight p*error p.1 (z p.2).1) := by
      unfold bridgeDifferenceAt
      rw [signEq]
      simp only [← Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by unfold D obs; ring
    _ ≤ _ := by
      change _ ≤ 3*P.bridgeDifferenceAt hL hR kind w i f + 6*H*V
      linarith only [first,last]

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeBridgeMeans

-- P1 SOURCE PaperA.RelayChamberGaugeBridgeSlots block
/-
module

public import PaperA.RelayChamberGaugeTranslatedDraw
public import PaperA.RelayChamberBridgeScaling

/-! Transport the augmented prefix map to every actual station, including the seam.
The estimate is taken in the global physical law at each slot. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Scan

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

private theorem chamberPhysicalSupport_injective :
    Function.Injective (chamberPhysicalSupport (L := L)) := by
  intro s q eq
  apply Subtype.ext
  exact (edgeBits_edgeSupport s.val).symm.trans
    ((congrArg edgeBits eq).trans (edgeBits_edgeSupport q.val))

def chamberTranslateSectorEquiv (hL : 5 ≤ L) (z : Vertex L) : Equiv.Perm (PhysicalSector L) where
  toFun := chamberTranslateSector hL z
  invFun := chamberTranslateSector hL (-z)
  left_inv s := by
    apply chamberPhysicalSupport_injective
    rw [chamberTranslateSector_support, chamberTranslateSector_support, translated_cancel]
  right_inv s := by
    apply chamberPhysicalSupport_injective
    rw [chamberTranslateSector_support, chamberTranslateSector_support]
    simpa only [neg_neg] using translated_cancel hL (-z) (chamberPhysicalSupport s)

theorem chamberTranslateSector_law (hL : 5 ≤ L) (z : Vertex L) (w : ℝ) (s : PhysicalSector L) :
    Ising.Torus.sectorLaw (fun _ => w) (chamberTranslateSector hL z s) =
      Ising.Torus.sectorLaw (fun _ => w) s := by
  rw [← chamberPhysicalJoint_firstMarginal w (chamberTranslateSector hL z s),
    ← chamberPhysicalJoint_firstMarginal w s,
    ← Equiv.sum_comp (translatedEquiv hL z)
      (chamberPhysicalJoint (Real.exp (-w)) (chamberTranslateSector hL z s))]
  exact Finset.sum_congr rfl fun ω _ => chamberTranslateSector_joint hL _ z s ω

theorem chamberTranslateSector_move (hL : 5 ≤ L) (z : Vertex L) (D : Finset (Bond L))
    (allowed : physical (edgeBits D)) (translatedAllowed : physical (edgeBits (translated hL z D)))
    (s : PhysicalSector L) :
    chamberTranslateSector hL z (chamberBridgePhysicalMove hL D s) =
      chamberBridgePhysicalMove hL (translated hL z D) (chamberTranslateSector hL z s) := by
  apply chamberPhysicalSupport_injective
  rw [chamberTranslateSector_support, chamberBridgePhysicalMove_support hL _ s allowed,
    chamberBridgePhysicalMove_support hL _ _ translatedAllowed, chamberTranslateSector_support]
  ext e
  simp only [translated, Finset.mem_map_equiv, Finset.mem_symmDiff]

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

def slotAt (hL : 5 ≤ L) (hR : 0 < R) (i : Fin M) (t : ℕ) :
    PhysicalSector L × Finset (Bond L) → PhysicalSector L × Finset (Bond L) :=
  chamberBridgeSlot (fun ω => faceWordMask ((P.wordAt hL hR i ω).take t)) (chamberBridgePhysicalMove hL)

theorem wordAt_length (hL : 5 ≤ L) (hR : 0 < R) (i : Fin M) (ω : Finset (Bond L)) :
    (P.wordAt hL hR i ω).length ≤ 448*L^10 := by
  unfold wordAt chamberTranslateFaceWord
  rw [List.length_map]
  exact chamberGlobalBridgeWord_length hL hR _ _ _

theorem slotAt_of_local (hL : 5 ≤ L) (hR : 0 < R) (i : Fin M) (t : ℕ)
    (s : PhysicalSector L) (ω : Finset (Bond L)) :
    let Q := P.pair i
    let z := P.offset i
    let mask := fun A => faceWordMask ((chamberGlobalBridgeWord hR (Q.activeSupports hL) (Q.bridge hL) A).take t)
    let p := chamberBridgeSlot mask (chamberBridgePhysicalMove hL) (s,ω)
    P.slotAt hL hR i t (chamberTranslateSector hL z s,translated hL z ω) =
      (chamberTranslateSector hL z p.1,translated hL z p.2) := by
  intro Q z mask p
  let word := chamberGlobalBridgeWord hR (Q.activeSupports hL) (Q.bridge hL) ω
  have prefixEq : (P.wordAt hL hR i (translated hL z ω)).take t =
      chamberTranslateFaceWord z (word.take t) := by
    unfold wordAt
    change (chamberTranslateFaceWord z
      (chamberGlobalBridgeWord hR (Q.activeSupports hL) (Q.bridge hL)
        (translated hL (-z) (translated hL z ω)))).take t = _
    rw [translated_cancel, chamberTranslateFaceWord_take]
  have maskEq : faceWordMask ((P.wordAt hL hR i (translated hL z ω)).take t) =
      translated hL z (mask ω) := by
    rw [prefixEq, chamberTranslateFaceWord_mask]
  simp only [slotAt, p, chamberBridgeSlot]
  rw [maskEq]
  apply Prod.ext
  · have physicalShift : physical (edgeBits (translated hL z (mask ω))) := by
      rw [← maskEq]
      exact faceWordMask_physical _
    exact (chamberTranslateSector_move hL z (mask ω) (faceWordMask_physical _) physicalShift s).symm
  · ext e
    simp only [translated, Finset.mem_map_equiv, Finset.mem_union]

theorem drawAt_nonneg (hL : 5 ≤ L) {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness) (i : Fin M) (s : PhysicalSector L)
    (ω : Finset (Bond L)) :
    0 ≤ P.drawAt hL (Real.exp (-w)) i s ω :=
  (P.pair i).draw_nonneg hL hw positive free _ _

theorem drawAt_of_local (hL : 5 ≤ L) (x : ℝ) (i : Fin M) (s : PhysicalSector L)
    (ω : Finset (Bond L)) :
    P.drawAt hL x i (chamberTranslateSector hL (P.offset i) s) (translated hL (P.offset i) ω) =
      (P.pair i).draw hL x s ω := by
  unfold drawAt
  rw [translated_cancel]
  exact congrArg (fun q => (P.pair i).draw hL x q ω)
    ((chamberTranslateSectorEquiv hL (P.offset i)).left_inv s)

theorem drawAt_slot_marginal (hL : 5 ≤ L) (hR : 0 < R)
    {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness) (i : Fin M) (t : ℕ) (s : PhysicalSector L) :
    let r := 10*R+1
    let S := chamberSliceLengthBound axis (P.pair i).pairBox
    let cap := (chamberNativeRecordBound L (max (8*r+10) (S+1)) 14 : ℝ) *
      ((2/pStar)^2/(Real.exp (-w))^(24*r+11*S))
    (∑ p : PhysicalSector L × Finset (Bond L), if (P.slotAt hL hR i t p).1 = s
      then P.drawAt hL (Real.exp (-w)) i p.1 p.2 else 0) ≤ cap * Ising.Torus.sectorLaw (fun _ => w) s := by
  intro r S cap
  let Q := P.pair i
  let z := P.offset i
  let x := Real.exp (-w)
  let A := Q.activeSupports hL
  let e := chamberTranslateSectorEquiv hL z
  let φ := e.prodCongr (translatedEquiv hL z)
  let mask := fun ω => faceWordMask ((chamberGlobalBridgeWord hR A (Q.bridge hL) ω).take t)
  let dest := chamberBridgeSlot mask (chamberBridgePhysicalMove hL)
  let inputs := (Finset.univ : Finset (PhysicalSector L × Finset (Bond L))).filter (fun p => p.2 ∈ A)
  let mass := fun p : PhysicalSector L × Finset (Bond L) => Q.draw hL x p.1 p.2
  obtain ⟨s₀, rfl⟩ := e.surjective s
  rw [← Equiv.sum_comp φ (fun p => if (P.slotAt hL hR i t p).1 = e s₀
    then P.drawAt hL x i p.1 p.2 else 0)]
  have sumEq :
      (∑ p, if (P.slotAt hL hR i t (φ p)).1 = e s₀ then P.drawAt hL x i (φ p).1 (φ p).2 else 0) =
        ∑ p ∈ inputs.filter (fun p => (dest p).1 = s₀), mass p := by
    simp only [inputs, Finset.sum_filter]
    apply Finset.sum_congr rfl
    rintro ⟨a, ω⟩ _
    change (if (P.slotAt hL hR i t (chamberTranslateSector hL z a, translated hL z ω)).1 = e s₀
      then P.drawAt hL x i (chamberTranslateSector hL z a) (translated hL z ω) else 0) = _
    rw [P.slotAt_of_local hL hR i t, P.drawAt_of_local]
    have stateEq : chamberTranslateSector hL z (dest (a,ω)).1 = e s₀ ↔ (dest (a,ω)).1 = s₀ :=
      e.injective.eq_iff
    change (if chamberTranslateSector hL z (dest (a,ω)).1 = e s₀ then mass (a,ω) else 0) = _
    simp only [stateEq]
    by_cases active : ω ∈ A
    · simp [active]
    · have zero : mass (a,ω) = 0 := Q.draw_zero_of_inactive hL hw positive free a active
      simp [active,zero]
  rw [sumEq]
  have capLocal := chamberBridgeSector_slot_marginal hL hR hw.le A (Q.bridge hL) inputs
    (fun p used => (Finset.mem_filter.mp used).2) mass ((2/pStar)^2) (sq_nonneg _)
    (fun p _ => Q.draw_density hL hw positive free p.1 p.2) t s₀
  change _ ≤ cap * Ising.Torus.sectorLaw (fun _ => w) (chamberTranslateSector hL z s₀)
  rw [chamberTranslateSector_law]
  exact capLocal

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeBridgeSlots

-- P1 SOURCE PaperA.RelayChamberGaugeGlobalFiber block
/-
module

public import PaperA.RelayChamberGaugeTubes
public import PaperA.RelayChamberTagRing

/-! For a fixed exterior, the physical sector is the product of the
tube cycle spaces with one constraint on the sum of the axial tags.
Fixing all the tags removes the product constraint. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay.Current
open PaperA.Relay

variable {L M : ℕ} [NeZero L] {axis : Axis}

namespace ChamberGaugeTubes

variable (T : ChamberGaugeTubes L M axis)

def tagState (hL : 5 ≤ L) (s : PhysicalSector L) : ChamberTags (I := Fin M) 0 :=
  ⟨T.tag s,T.sum_tags hL s⟩

abbrev Cycle (i : Fin M) :=
  {p : Bits (Bond L) // p ∈ openSpace (T.tube i).edges ∧ even (graph L) p}

abbrev ParityParts :=
  {p : ∀ i, T.Cycle i // ∑ i, h (p i).val axis = 0}

abbrev ExteriorFiber (base : PhysicalSector L) :=
  {s : PhysicalSector L // T.exterior s = T.exterior base}

abbrev TagFiber (base : PhysicalSector L) (tags : Bits (Fin M)) :=
  {s : T.ExteriorFiber base // T.tag s.val = tags}

abbrev TaggedCycle (i : Fin M) (tag : Bit) :=
  {p : T.Cycle i // h p.val axis = tag}

theorem sum_cycles_value (parts : ∀ i, T.Cycle i) {i : Fin M} {e : Bond L} (hit : e ∈ (T.tube i).edges) :
    (∑ j, (parts j).val) e = (parts i).val e := by
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · intro j _ diff
    have disjoint := ChamberTubeRegion.disjoint_edges (T.apart j i diff)
    exact (parts j).property.1 e (fun on => Finset.disjoint_left.mp disjoint on hit)
  · simp

theorem sum_cycles_outside (parts : ∀ i, T.Cycle i) {e : Bond L} (off : e ∉ T.allEdges) :
    (∑ j, (parts j).val) e = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => (parts j).property.1 e (fun hit => off (T.mem_allEdges.mpr ⟨j,hit⟩))

theorem sum_cycles_physical (hL : 5 ≤ L) (p : T.ParityParts) :
    physical (∑ i, (p.val i).val) := by
  refine (physical_iff hL _).2 ⟨?_,?_⟩
  · change (incident (graph L)).mulVecLin _ = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => (p.val i).property.2
  · rw [map_sum]
    funext j
    rw [Finset.sum_apply]
    by_cases atAxis : j=axis
    · subst j
      exact p.property
    · exact Finset.sum_eq_zero fun i _ =>
        (T.tube i).winding_transverse hL (p.val i).property.1 (p.val i).property.2 j atAxis

def assemble (hL : 5 ≤ L) (base : PhysicalSector L) (p : T.ParityParts) : T.ExteriorFiber base :=
  ⟨⟨(T.anchor base).val + ∑ i, (p.val i).val,
    chamberPhysical_add hL (T.anchor base).property (T.sum_cycles_physical hL p)⟩,
    T.exterior_eq_iff.mpr (fun e off => by
      change ((T.anchor base).val + ∑ i, (p.val i).val) e = base.val e
      rw [Pi.add_apply,T.sum_cycles_outside _ off,add_zero]
      exact T.exterior_eq_iff.mp (T.exterior_anchor base) e off)⟩

def splitParts (hL : 5 ≤ L) (s : PhysicalSector L) : T.ParityParts :=
  ⟨fun i => ⟨T.part s i,T.part_supported s i,T.part_closed hL s i⟩,T.sum_tags hL s⟩

theorem splitParts_assemble (hL : 5 ≤ L) (base : PhysicalSector L) (p : T.ParityParts) :
    T.splitParts hL (T.assemble hL base p).val = p := by
  have anchor := T.anchor_eq (T.assemble hL base p).property
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext e
  have delta : (T.assemble hL base p).val.val - (T.anchor (T.assemble hL base p).val).val =
      ∑ i, (p.val i).val := by
    rw [anchor]
    change (T.anchor base).val + (∑ i, (p.val i).val) - (T.anchor base).val = _
    abel
  change chamberSyndromeMask (T.tube i).edges
    ((T.assemble hL base p).val.val - (T.anchor (T.assemble hL base p).val).val) e = (p.val i).val e
  rw [delta]
  by_cases hit : e ∈ (T.tube i).edges
  · rw [chamberSyndromeMask,ite_eq_left hit,T.sum_cycles_value _ hit]
  · rw [chamberSyndromeMask,ite_eq_right hit,(p.val i).property.1 e hit]

theorem assemble_splitParts (hL : 5 ≤ L) (base : PhysicalSector L) (s : T.ExteriorFiber base) :
    T.assemble hL base (T.splitParts hL s.val) = s := by
  apply Subtype.ext
  apply Subtype.ext
  change (T.anchor base).val + (∑ i, T.part s.val i) = s.val.val
  rw [T.sum_parts,← T.anchor_eq s.property]
  abel

def exteriorEquiv (hL : 5 ≤ L) (base : PhysicalSector L) : T.ExteriorFiber base ≃ T.ParityParts where
  toFun s := T.splitParts hL s.val
  invFun := T.assemble hL base
  left_inv := T.assemble_splitParts hL base
  right_inv := T.splitParts_assemble hL base

def tagFiberEquiv (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
    (parity : ∑ i, tags i = 0) : T.TagFiber base tags ≃ ∀ i, T.TaggedCycle i (tags i) where
  toFun s i := ⟨(T.splitParts hL s.val.val).val i,congrFun s.property i⟩
  invFun p :=
    let q : T.ParityParts := ⟨fun i => (p i).val,by simp only [(p _).property,parity]⟩
    ⟨T.assemble hL base q,by
      funext i
      have eq := congrArg (fun r : T.ParityParts => h (r.val i).val axis) (T.splitParts_assemble hL base q)
      exact eq.trans (p i).property⟩
  left_inv s := by
    apply Subtype.ext
    exact T.assemble_splitParts hL base s.val
  right_inv p := by
    funext i
    apply Subtype.ext
    exact congrArg (fun r : T.ParityParts => r.val i) (T.splitParts_assemble hL base _)

end ChamberGaugeTubes
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeGlobalFiber

-- P1 SOURCE PaperA.RelayChamberGaugePhysicalTagRing block
/-
module

public import PaperA.RelayChamberGaugeTagMass
public import PaperA.RelayChamberGaugeTagReadout

/-! Appendix O's tag-ring inequality on the actual conditioned physical
law. The finite pinched-graph witness probability is the quantitative input. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox PaperA.Relay PaperA.Relay.Current

variable {L R M : ℕ} [NeZero L] [NeZero M] {axis station : Axis}

def ChamberGaugeTubes.conditionalTagMass (T : ChamberGaugeTubes L M axis) (w : Bond L → ℝ)
    (base : PhysicalSector L) (t : ChamberTags (I := Fin M) 0) : ℝ :=
  T.tagMass w base t.val / ∑ s : T.ExteriorFiber base, Ising.Torus.sectorLaw w s.val

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

omit [NeZero M] in
theorem tagProbability_bounds (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness) (base : PhysicalSector L) (i : Fin M) (t : Bit) :
    pStar/2 ≤ (P.tubes hL).tagProbability (fun _ => w) base i t ∧
      (P.tubes hL).tagProbability (fun _ => w) base i t ≤ 1 := by
  let C := P.template.chart hL (P.offset i)
  apply (P.tubes hL).tagProbability_bounds i C hw base P.template.witness
    (fun _ _ sub => P.template.witness_mono sub) _ positive free t
  intro ω witness
  obtain ⟨q,opened,wind⟩ := pinchedWitness_supplies_odd_cycle witness
  exact ⟨q,opened,(chamberPinchedChart_wind hL axis P.template.shortRoom P.template.left_axial
    P.template.right_axial P.template.ports_agree P.template.count (P.offset i) q).trans wind⟩

theorem conditional_tagRing (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness) (base : PhysicalSector L)
    (f : ChamberTags (I := Fin M) 0 → ℝ) :
    letI : DecidableEq (Fin M) := Classical.decEq _
    let μ := (P.tubes hL).conditionalTagMass (fun _ => w) base
    4 * ∑ t, μ t * f t ^ 2 ≤ ((M : ℝ) * (2/pStar)^2) * ∑ k ∈ Finset.range M,
      ∑ t, μ t * (f t - chamberGaugeStepSign M k * f (chamberTagRingMove 0 (chamberGaugeStation M) k t)) ^ 2 := by
  intro μ
  let T := P.tubes hL
  let a := T.tagProbability (fun _ => w) base
  have pair (i : Fin M) (t : Bit) : pStar/2 ≤ a i t ∧ a i t ≤ 1 :=
    P.tagProbability_bounds hL hw positive free base i t
  have cost : 1 ≤ 2/pStar := by
    have bound := (pair 0 0).1.trans (pair 0 0).2
    apply (le_div_iff₀ positive).mpr
    linarith
  have inverse : (2/pStar)⁻¹ = pStar/2 := by rw [inv_div]
  have law (t : ChamberTags (I := Fin M) 0) : μ t = chamberTagLaw 0 a t := by
    exact (T.exterior_tagLaw hL (fun _ => w) base t).trans (T.tagLaw_normalized (fun _ => w) base t).symm
  simp_rw [law]
  have lower (i : Fin M) (t : Bit) : (2/pStar)⁻¹ ≤ a i t := by
    rw [inverse]
    exact (pair i t).1
  exact chamberGauge_tagRing a cost lower (fun i t => (pair i t).2) f

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugePhysicalTagRing

-- P1 SOURCE PaperA.RelayChamberGaugePinchedBridge block
/-
module

public import PaperA.RelayChamberGaugePairSupport
public import PaperA.RelayChamberGaugeWordTranslation

/-! Apply the common gauge to the occupied native bridge at each
translated pair of consecutive pinched stations. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay.Current PaperA.Relay.Scan PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

theorem chamberGaugeTags_of_two_cycles (T : ChamberGaugeTubes L M axis) {i j : Fin M} (different : i ≠ j)
    {s t : PhysicalSector L} {word : FaceWord L} {X Y : Finset (Bond L)}
    (update : t.val = s.val + edgeBits (faceWordMask word))
    (left : X ⊆ (T.tube i).edges) (right : Y ⊆ (T.tube j).edges)
    (windX : h (edgeBits X) axis = 1) (windY : h (edgeBits Y) axis = 1)
    (split : edgeBits (faceWordMask word) = edgeBits X + edgeBits Y) :
    faceWordMask word ⊆ T.tubeEdges {i,j} ∧ T.tag t i = T.tag s i + 1 ∧ T.tag t j = T.tag s j + 1 := by
  have localX : edgeBits X ∈ openSpace (T.tube i).edges := fun e off => by
    simp [edgeBits,show e ∉ X from fun yes => off (left yes)]
  have localY : edgeBits Y ∈ openSpace (T.tube j).edges := fun e off => by
    simp [edgeBits,show e ∉ Y from fun yes => off (right yes)]
  have support : faceWordMask word ⊆ T.tubeEdges {i,j} := by
    intro e hit
    by_contra outside
    have offI : e ∉ (T.tube i).edges :=
      fun yes => outside (Finset.mem_biUnion.mpr ⟨i,by simp,yes⟩)
    have offJ : e ∉ (T.tube j).edges :=
      fun yes => outside (Finset.mem_biUnion.mpr ⟨j,by simp,yes⟩)
    have atBond := congrFun split e
    rw [Pi.add_apply,localX e offI,localY e offJ] at atBond
    simp [edgeBits,hit] at atBond
  have anchor := T.anchor_eq ((T.unchanged_of_tubeMask update support).1)
  have delta : t.val - (T.anchor t).val = (s.val - (T.anchor s).val) + (edgeBits X + edgeBits Y) := by
    rw [← anchor,update,split]
    abel
  have apart := ChamberTubeRegion.disjoint_edges (T.apart i j different)
  refine ⟨support,?_,?_⟩
  · unfold ChamberGaugeTubes.tag ChamberGaugeTubes.part
    rw [delta,chamberSyndromeMask_add,chamberSyndromeMask_add_disjoint apart localX localY,map_add,Pi.add_apply,windX]
  · unfold ChamberGaugeTubes.tag ChamberGaugeTubes.part
    rw [delta,add_comm (edgeBits X) (edgeBits Y),chamberSyndromeMask_add,
      chamberSyndromeMask_add_disjoint apart.symm localY localX,map_add,Pi.add_apply,windY]

theorem chamberTranslateBond_add (hL : 5 ≤ L) (a b : Vertex L) (e : Bond L) :
    translateBond hL a (translateBond hL b e) = translateBond hL (b+a) e := by
  let k := (bondAnchor e).1
  let x := (bondAnchor e).2
  have rebuild : bondOfAnchor hL k x = e := bondOfAnchor_bondAnchor hL e
  rw [← rebuild,translateBond_ofAnchor,translateBond_ofAnchor,translateBond_ofAnchor]
  simp [add_assoc]

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

theorem region_edges_translate_first (hL : 5 ≤ L) (i : Fin M) :
    translated hL (P.offset i) (((P.pair i).region hL 0).edges) = (P.region hL i).edges := by
  unfold translated
  simp only [region,ChamberPinchedPair.region,chamberPinchedStationRegion,Finset.map_map,chamberPinchedChartEdge_zero]
  rfl

variable [NeZero M]

theorem region_edges_translate_last (hL : 5 ≤ L) (i : Fin M) :
    translated hL (P.offset i) (((P.pair i).region hL (P.pair i).offset).edges) =
      (P.region hL (chamberGaugeNext i)).edges := by
  unfold translated
  simp only [region,ChamberPinchedPair.region,chamberPinchedStationRegion,Finset.map_map,chamberPinchedChartEdge]
  rw [P.offset_next]
  congr 1
  ext e
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  rw [chamberTranslateBond_add,add_comm (P.pair i).offset]
  rfl

def bridgeWord (hL : 5 ≤ L) (hR : 0 < R) (i : Fin M)
    (ω : Finset (Bond L)) (active : ω ∈ (P.pair i).activeSupports hL) : FaceWord L :=
  chamberTranslateFaceWord (P.offset i) (((P.pair i).bridge hL ω active).nativeWord hR).word

omit [NeZero M] in
theorem bridgeWord_local (hL : 5 ≤ L) (hR : 0 < R) (i : Fin M)
    (ω : Finset (Bond L)) (active : ω ∈ (P.pair i).activeSupports hL) :
    chamberBridgeWordLocal hL axis (P.pairBox i) (P.bridgeWord hL hR i ω active) := by
  intro k
  unfold bridgeWord
  rw [chamberTranslateFaceWord_take,← P.pairBox_product]
  apply chamberTranslateFaceWord_local
  exact (((P.pair i).bridge hL ω active).nativeWord hR).confined k

theorem bridgeWord_two_cycles (hL : 5 ≤ L) (hR : 0 < R) (i : Fin M)
    (ω : Finset (Bond L)) (active : ω ∈ (P.pair i).activeSupports hL) :
    ∃ X Y : Finset (Bond L), X ⊆ (P.region hL i).edges ∧
      Y ⊆ (P.region hL (chamberGaugeNext i)).edges ∧
      h (edgeBits X) axis = 1 ∧ h (edgeBits Y) axis = 1 ∧
      edgeBits (faceWordMask (P.bridgeWord hL hR i ω active)) = edgeBits X + edgeBits Y := by
  let Q := P.pair i
  let native := (Q.bridge hL ω active).nativeWord hR
  obtain ⟨X,Y,left,right,xWind,yWind,split⟩ := Q.target_two_cycles hL ω active
  have whole := (Q.bridge hL ω active).target_even
  rw [split] at whole
  have localX : edgeBits X ∈ openSpace (Q.region hL 0).edges := fun e off => by
    simp [edgeBits,show e ∉ X from fun yes => off (left yes)]
  have localY : edgeBits Y ∈ openSpace (Q.region hL Q.offset).edges := fun e off => by
    simp [edgeBits,show e ∉ Y from fun yes => off (right yes)]
  have xEven := chamberTube_even_left (Q.disjoint hL) localX localY whole
  have yEven := chamberTube_even_left (Q.disjoint hL).symm localY localX (by rwa [add_comm])
  refine ⟨translated hL (P.offset i) X,translated hL (P.offset i) Y,?_,?_,?_,?_,?_⟩
  · rw [← P.region_edges_translate_first hL i]
    exact chamberTranslated_mask_subset hL _ left
  · rw [← P.region_edges_translate_last hL i]
    exact chamberTranslated_mask_subset hL _ right
  · rw [winding_translate_even hL _ _ xEven,xWind]
  · rw [winding_translate_even hL _ _ yEven,yWind]
  · rw [bridgeWord,chamberTranslateFaceWord_mask hL]
    exact chamberTranslated_mask_add hL _ (native.bits.trans split)

theorem bridgeWord_increment (hL : 5 ≤ L) (hR : 0 < R) (kind : PauliKind) (i : Fin M)
    (s other : PhysicalSector L) (ω : Finset (Bond L)) (active : ω ∈ (P.pair i).activeSupports hL) :
    totalIncrement hL ((P.reference hL).gaugeSection hL kind) (syndromeWithActiveMask kind s other)
      (nativeFaceWord hL kind (P.bridgeWord hL hR i ω active)) =
      if i.val+1=M then chamberRingLogicalSheet hL kind P.frame P.refShift else 0 := by
  let word := P.bridgeWord hL hR i ω active
  let t := chamberBridgePhysicalMove hL (faceWordMask word) s
  have update : t.val = s.val + edgeBits (faceWordMask word) := by
    simp only [t,chamberBridgePhysicalMove,dite_eq_left (faceWordMask_physical word)]
  obtain ⟨X,Y,left,right,windX,windY,split⟩ := P.bridgeWord_two_cycles hL hR i ω active
  obtain ⟨support,first,last⟩ := chamberGaugeTags_of_two_cycles (P.tubes hL)
    (chamberGaugeNext_ne P.multiple i).symm update left right windX windY split
  exact (P.reference hL).chamberAdjacent_increment hL kind P.multiple i other word update support first last
    (chamberPairCylinderRegion axis (P.pairBox i)) (chamberPairCylinderRegion_periodic axis _)
    (by
      intro j member
      rcases Finset.mem_insert.mp member with firstSite | lastSite
      · rw [firstSite]
        exact P.tube_left_local hL i 2
      · rw [Finset.mem_singleton.mp lastSite]
        exact P.tube_right_local hL i 2)
    (chamberBridgeWordLocal_full (P.bridgeWord_local hL hR i ω active)) (P.strip_local hL i)

theorem bridgeWord_sign (hL : 5 ≤ L) (hR : 0 < R) (kind : PauliKind)
    (χ : logicalKernel hL →ₗ[Bit] Bit)
    (detected : χ (chamberRingLogicalSheet hL kind P.frame P.refShift) = 1)
    (i : Fin M) (s other : PhysicalSector L) (ω : Finset (Bond L)) (active : ω ∈ (P.pair i).activeSupports hL) :
    signProduct hL ((P.reference hL).gaugeSection hL kind) χ (syndromeWithActiveMask kind s other)
      (nativeFaceWord hL kind (P.bridgeWord hL hR i ω active)) = if i.val+1=M then -1 else 1 := by
  rw [signProduct_eq_character,P.bridgeWord_increment hL hR kind i s other ω active]
  split
  · simp [detected,spinSign]
  · simp [spinSign]

theorem bridgeRing_sign (hL : 5 ≤ L) (hR : 0 < R) (kind : PauliKind)
    (χ : logicalKernel hL →ₗ[Bit] Bit)
    (detected : χ (chamberRingLogicalSheet hL kind P.frame P.refShift) = 1)
    (s : Fin M → PhysicalSector L) (other : PhysicalSector L)
    (ω : Fin M → Finset (Bond L)) (active : ∀ i, ω i ∈ (P.pair i).activeSupports hL) :
    (∏ i, signProduct hL ((P.reference hL).gaugeSection hL kind) χ
      (syndromeWithActiveMask kind (s i) other)
      (nativeFaceWord hL kind (P.bridgeWord hL hR i (ω i) (active i)))) = -1 := by
  simp only [P.bridgeWord_sign hL hR kind χ detected]
  have size := P.multiple
  let seam : Fin M := ⟨M-1,by omega⟩
  rw [Finset.prod_eq_single seam]
  · exact ite_eq_left (by change M-1+1=M; omega)
  · intro j _ different
    apply ite_eq_right
    intro eq
    apply different
    apply Fin.ext
    change j.val=M-1
    omega
  · simp

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugePinchedBridge

-- P1 SOURCE PaperA.RelayChamberGaugeTagReadout block
/-
module

public import PaperA.RelayChamberGaugePinchedBridge
public import PaperA.RelayChamberGaugeGlobalFiber

/-! The native pinched bridge projects to the parity-constrained tag
transition. The sign of this transition is fixed by the seam. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay PaperA.Relay.Scan PaperA.Relay.Current

variable {L R M : ℕ} [NeZero L] [NeZero M] {axis station : Axis}

def chamberGaugeStation (M : ℕ) [NeZero M] (j : ℕ) : Fin M :=
  if bound : j < M then ⟨j,bound⟩ else 0

theorem chamberGaugeStation_closed (M : ℕ) [NeZero M] :
    chamberGaugeStation M M = chamberGaugeStation M 0 := by
  have size := NeZero.pos M
  simp [chamberGaugeStation,size]

theorem chamberGaugeStation_val {j : ℕ} (bound : j < M) :
    (chamberGaugeStation M j).val = j := by simp [chamberGaugeStation,bound]

theorem chamberGaugeStation_next {j : ℕ} (bound : j < M) :
    chamberGaugeStation M (j+1) = chamberGaugeNext (chamberGaugeStation M j) := by
  by_cases next : j+1 < M <;> simp [chamberGaugeStation,chamberGaugeNext,bound,next]

def chamberGaugeStepSign (M j : ℕ) : ℝ := if j+1=M then -1 else 1

omit [NeZero M] in
private theorem chamberGaugeStepSign_holonomy (move : ℕ → Equiv.Perm α)
    (positive : 0 < M) (t : α) :
    signedRingSign move (fun k _ => chamberGaugeStepSign M k) t M = -1 := by
  have earlier : ∀ k < M, signedRingSign move (fun j _ => chamberGaugeStepSign M j) t k = 1 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro before
      rw [signedRingSign,ih (by omega),chamberGaugeStepSign,ite_eq_right (by omega),mul_one]
  have split : M - 1 + 1 = M := by omega
  calc
    _ = signedRingSign move (fun k _ => chamberGaugeStepSign M k) t (M-1+1) :=
      congrArg (signedRingSign move (fun k _ => chamberGaugeStepSign M k) t) split.symm
    _ = _ := by
      rw [signedRingSign,earlier _ (by omega),chamberGaugeStepSign,one_mul,ite_eq_left split]

theorem chamberGauge_tagRing (a : Fin M → Bit → ℝ) {B : ℝ}
    (one : 1 ≤ B) (lo : ∀ i t, B⁻¹ ≤ a i t) (hi : ∀ i t, a i t ≤ 1)
    (f : ChamberTags (I := Fin M) 0 → ℝ) :
    letI : DecidableEq (Fin M) := Classical.decEq _
    4 * ∑ t, chamberTagLaw 0 a t * f t ^ 2 ≤ (M * B^2) * ∑ k ∈ Finset.range M,
      ∑ t, chamberTagLaw 0 a t *
        (f t - chamberGaugeStepSign M k * f (chamberTagRingMove 0 (chamberGaugeStation M) k t)) ^ 2 := by
  let stations := chamberGaugeStation M
  let sign (k : ℕ) (_ : ChamberTags (I := Fin M) 0) := chamberGaugeStepSign M k
  have signSq (j : ℕ) (t : ChamberTags (I := Fin M) 0) : sign j t ^ 2 = 1 := by
    unfold sign chamberGaugeStepSign
    split <;> norm_num
  exact chamberTagRing_comparison 0 a one lo hi stations M (chamberGaugeStation_closed M)
    sign signSq (chamberGaugeStepSign_holonomy _ (NeZero.pos M)) f

omit [NeZero M] in
theorem ChamberGaugeTubes.tagState_update (T : ChamberGaugeTubes L M axis) (hL : 5 ≤ L)
    (i j : Fin M) (different : i ≠ j) {s t : PhysicalSector L} {word : FaceWord L}
    (update : t.val = s.val + edgeBits (faceWordMask word))
    (support : faceWordMask word ⊆ T.tubeEdges {i,j})
    (left : T.tag t i = T.tag s i + 1) (right : T.tag t j = T.tag s j + 1) :
    T.tagState hL t = chamberTagTranslate 0 (chamberPairToggle i j) (chamberPairToggle_even i j)
      (T.tagState hL s) := by
  have stay := (T.unchanged_of_tubeMask update support).2
  apply Subtype.ext
  funext k
  change T.tag t k = T.tag s k + chamberPairToggle i j k
  by_cases first : k=i
  · subst k
    simpa [chamberPairToggle,different] using left
  · by_cases last : k=j
    · subst k
      simpa [chamberPairToggle,different.symm] using right
    · have eq : T.tag t k = T.tag s k :=
        congrArg (fun q => h q axis) (stay k (by simp [first,last])).symm
      simp [chamberPairToggle,first,last,eq]

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

theorem bridgeWord_tagMove (hL : 5 ≤ L) (hR : 0 < R) {k : ℕ} (inRing : k < M)
    (s : PhysicalSector L) (ω : Finset (Bond L))
    (active : ω ∈ (P.pair (chamberGaugeStation M k)).activeSupports hL) :
    let i := chamberGaugeStation M k
    let word := P.bridgeWord hL hR i ω active
    (P.tubes hL).tagState hL (chamberBridgePhysicalMove hL (faceWordMask word) s) =
      chamberTagRingMove 0 (chamberGaugeStation M) k ((P.tubes hL).tagState hL s) := by
  intro i word
  let t := chamberBridgePhysicalMove hL (faceWordMask word) s
  have update : t.val = s.val + edgeBits (faceWordMask word) := by
    simp only [t,chamberBridgePhysicalMove,dite_eq_left (faceWordMask_physical word)]
  obtain ⟨X,Y,left,right,xWind,yWind,split⟩ := P.bridgeWord_two_cycles hL hR i ω active
  have diff := (chamberGaugeNext_ne P.multiple i).symm
  obtain ⟨support,tagLeft,tagRight⟩ := chamberGaugeTags_of_two_cycles (P.tubes hL) diff update
    left right xWind yWind split
  have equality := (P.tubes hL).tagState_update hL i (chamberGaugeNext i) diff update support tagLeft tagRight
  apply Subtype.ext
  change ((P.tubes hL).tagState hL t).val = (P.tubes hL).tag s +
    chamberPairToggle (chamberGaugeStation M k) (chamberGaugeStation M (k+1))
  rw [chamberGaugeStation_next inRing]
  exact congrArg Subtype.val equality

theorem bridgeWord_stepSign (hL : 5 ≤ L) (hR : 0 < R) (kind : PauliKind)
    (χ : logicalKernel hL →ₗ[Bit] Bit)
    (detected : χ (chamberRingLogicalSheet hL kind P.frame P.refShift) = 1)
    {k : ℕ} (inRing : k < M) (s other : PhysicalSector L) (ω : Finset (Bond L))
    (active : ω ∈ (P.pair (chamberGaugeStation M k)).activeSupports hL) :
    signProduct hL ((P.reference hL).gaugeSection hL kind) χ (syndromeWithActiveMask kind s other)
      (nativeFaceWord hL kind (P.bridgeWord hL hR (chamberGaugeStation M k) ω active)) =
      chamberGaugeStepSign M k := by
  rw [P.bridgeWord_sign hL hR kind χ detected,chamberGaugeStation_val inRing]
  rfl

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeTagReadout

-- P1 SOURCE PaperA.RelayChamberGaugeTranslatedDraw block
/-
module

public import PaperA.RelayChamberGaugeTagReadout
public import PaperA.RelayChamberPinchedEndpointErrors

/-! Transport the two-tube draw and endpoint density from its local
chart to the same global station at which the bridge sign is computed. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding PaperA.Relay.Current PaperA.Relay.Scan
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

def chamberTranslateSector (hL : 5 ≤ L) (z : Vertex L) (s : PhysicalSector L) : PhysicalSector L :=
  let A := edgeSupport s.val
  ⟨edgeBits (translated hL z A),by
    have props := (physical_iff hL s.val).1 s.property
    have cycle : even (graph L) (edgeBits A) := by simpa [A,edgeBits_edgeSupport] using props.1
    have wind : h (edgeBits A) = 0 := by simpa [A,edgeBits_edgeSupport] using props.2
    exact (physical_iff hL _).2 ⟨(translated_even_iff hL z A).2 cycle,
      (winding_translate_even hL z A cycle).trans wind⟩⟩

theorem chamberTranslateSector_support (hL : 5 ≤ L) (z : Vertex L) (s : PhysicalSector L) :
    chamberPhysicalSupport (chamberTranslateSector hL z s) =
      translated hL z (chamberPhysicalSupport s) := by
  simp [chamberPhysicalSupport,chamberTranslateSector,edgeSupport_edgeBits]

theorem chamberTranslateSector_joint (hL : 5 ≤ L) (x : ℝ) (z : Vertex L)
    (s : PhysicalSector L) (ω : Finset (Bond L)) :
    chamberPhysicalJoint x (chamberTranslateSector hL z s) (translated hL z ω) =
      chamberPhysicalJoint x s ω := by
  unfold chamberPhysicalJoint affineJoint
  rw [chamberTranslateSector_support hL]
  unfold translated
  rw [chamberCoveringWeight_map_equiv]

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

def activeAt (hL : 5 ≤ L) (i : Fin M) (ω : Finset (Bond L)) : Prop :=
  translated hL (-P.offset i) ω ∈ (P.pair i).activeSupports hL

def wordAt (hL : 5 ≤ L) (hR : 0 < R) (i : Fin M) (ω : Finset (Bond L)) : FaceWord L :=
  let Q := P.pair i
  chamberTranslateFaceWord (P.offset i)
    (chamberGlobalBridgeWord hR (Q.activeSupports hL) (Q.bridge hL) (translated hL (-P.offset i) ω))

theorem wordAt_eq (hL : 5 ≤ L) (hR : 0 < R) (i : Fin M) (ω : Finset (Bond L))
    (active : P.activeAt hL i ω) :
    P.wordAt hL hR i ω = P.bridgeWord hL hR i (translated hL (-P.offset i) ω) active := by
  unfold wordAt ChamberPinchedGaugeLayout.bridgeWord chamberGlobalBridgeWord
  exact congrArg (chamberTranslateFaceWord (P.offset i)) (dite_eq_left active)

theorem wordAt_mask_open (hL : 5 ≤ L) (hR : 0 < R) (i : Fin M) (ω : Finset (Bond L)) :
    faceWordMask (P.wordAt hL hR i ω) ⊆ ω := by
  unfold wordAt
  rw [chamberTranslateFaceWord_mask hL]
  have undo : translated hL (P.offset i) (translated hL (-P.offset i) ω) = ω := by
    simpa only [neg_neg] using translated_cancel hL (-P.offset i) ω
  conv_rhs => rw [← undo]
  apply chamberTranslated_mask_subset hL
  exact (P.pair i).endMask_open hL hR (translated hL (-P.offset i) ω)

def drawAt (hL : 5 ≤ L) (x : ℝ) (i : Fin M) (s : PhysicalSector L) (ω : Finset (Bond L)) : ℝ :=
  (P.pair i).draw hL x (chamberTranslateSector hL (-P.offset i) s) (translated hL (-P.offset i) ω)

theorem drawAt_density (hL : 5 ≤ L) {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness) (i : Fin M) (s : PhysicalSector L) (ω : Finset (Bond L)) :
    P.drawAt hL (Real.exp (-w)) i s ω ≤ (2/pStar)^2 * chamberPhysicalJoint (Real.exp (-w)) s ω := by
  have bound := (P.pair i).draw_density hL hw positive free
    (chamberTranslateSector hL (-P.offset i) s) (translated hL (-P.offset i) ω)
  rw [chamberTranslateSector_joint hL] at bound
  exact bound

def endAt (hL : 5 ≤ L) (hR : 0 < R) (i : Fin M) :
    Equiv.Perm (PhysicalSector L × Finset (Bond L)) :=
  Function.Involutive.toPerm
    (fun p => (chamberBridgePhysicalMove hL (faceWordMask (P.wordAt hL hR i p.2)) p.1,p.2))
    (fun p => Prod.ext (chamberBridgePhysicalMove_involutive hL _ p.1) rfl)

theorem endAt_joint (hL : 5 ≤ L) (hR : 0 < R) (x : ℝ) (i : Fin M)
    (p : PhysicalSector L × Finset (Bond L)) :
    chamberPhysicalJoint x (P.endAt hL hR i p).1 (P.endAt hL hR i p).2 =
      chamberPhysicalJoint x p.1 p.2 :=
  chamberPhysicalJoint_move_on_support hL x (P.wordAt_mask_open hL hR i p.2) (faceWordMask_physical _) p.1

theorem endAt_native (hL : 5 ≤ L) (hR : 0 < R) (kind : PauliKind) (i : Fin M)
    (p : PhysicalSector L × Finset (Bond L)) (other : PhysicalSector L) :
    endState hL (syndromeWithActiveMask kind p.1 other) (nativeFaceWord hL kind (P.wordAt hL hR i p.2)) =
      syndromeWithActiveMask kind (P.endAt hL hR i p).1 other :=
  chamberBridge_nativeEndState hL kind p.1 other _

def outputAt (hL : 5 ≤ L) (hR : 0 < R) (x : ℝ) (i : Fin M) (p : PhysicalSector L × Finset (Bond L)) : ℝ :=
  let q := (P.endAt hL hR i).symm p
  P.drawAt hL x i q.1 q.2

theorem outputAt_density (hL : 5 ≤ L) (hR : 0 < R) {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness)
    (i : Fin M) (p : PhysicalSector L × Finset (Bond L)) :
    P.outputAt hL hR (Real.exp (-w)) i p ≤ (2/pStar)^2 * chamberPhysicalJoint (Real.exp (-w)) p.1 p.2 := by
  let q := (P.endAt hL hR i).symm p
  have eq := P.endAt_joint hL hR (Real.exp (-w)) i q
  have undo : P.endAt hL hR i q = p := (P.endAt hL hR i).apply_symm_apply p
  rw [undo] at eq
  unfold outputAt
  rw [eq]
  exact P.drawAt_density hL hw positive free i q.1 q.2

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeTranslatedDraw

-- P1 SOURCE PaperA.RelayChamberGaugeTubes block
/-
module

public import PaperA.RelayChamberGaugeFilling

/-! One choice of exterior anchor and local corrections for all syndromes
on a finite family of disjoint tubes. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.PauliQuotient PaperA.Relay.Current

variable {L M : ℕ} [NeZero L] {axis : Axis}

structure ChamberGaugeTubes (L M : ℕ) [NeZero L] (axis : Axis) where
  tube : Fin M → ChamberTubeRegion L axis
  apart : ∀ i j, i ≠ j →
    Disjoint (chamberPairCylinder axis (tube i).box) (chamberPairCylinder axis (tube j).box)
  circle : Fin M → Bits (Bond L)
  circle_supported : ∀ i, circle i ∈ openSpace (tube i).full.edges
  circle_closed : ∀ i, even (graph L) (circle i)
  circle_tag : ∀ i, h (circle i) axis = 1

namespace ChamberGaugeTubes

variable (T : ChamberGaugeTubes L M axis)

def allEdges : Finset (Bond L) := Finset.univ.biUnion fun i => (T.tube i).edges

theorem mem_allEdges {e : Bond L} : e ∈ T.allEdges ↔ ∃ i, e ∈ (T.tube i).edges := by
  simp [allEdges]

def exterior (s : PhysicalSector L) : Bits (Bond L) :=
  chamberSyndromeMask (Finset.univ \ T.allEdges) s.val

def anchorOn (key : Set.range T.exterior) : PhysicalSector L :=
  key.property.choose

def anchor (s : PhysicalSector L) : PhysicalSector L :=
  T.anchorOn ⟨T.exterior s,⟨s,rfl⟩⟩

theorem exterior_anchor (s : PhysicalSector L) : T.exterior (T.anchor s) = T.exterior s :=
  (show ∃ r, T.exterior r = T.exterior s from ⟨s,rfl⟩).choose_spec

theorem anchor_eq {s t : PhysicalSector L} (same : T.exterior s = T.exterior t) :
    T.anchor s = T.anchor t :=
  congrArg T.anchorOn (Subtype.ext same)

theorem exterior_eq_iff {s t : PhysicalSector L} :
    T.exterior s = T.exterior t ↔ ∀ e ∉ T.allEdges, s.val e = t.val e := by
  constructor
  · intro eq e off
    simpa [exterior,chamberSyndromeMask,off] using congrFun eq e
  · intro eq
    funext e
    by_cases inside : e ∈ T.allEdges
    · simp [exterior,chamberSyndromeMask,inside]
    · simp [exterior,chamberSyndromeMask,inside,eq e inside]

def part (s : PhysicalSector L) (i : Fin M) : Bits (Bond L) :=
  chamberSyndromeMask (T.tube i).edges (s.val - (T.anchor s).val)

theorem part_supported (s : PhysicalSector L) (i : Fin M) :
    T.part s i ∈ openSpace (T.tube i).edges :=
  chamberSyndromeMask_supported _ _

theorem part_eq_of_agree {s t : PhysicalSector L} (same : T.exterior s = T.exterior t)
    {i : Fin M} (agree : ∀ e ∈ (T.tube i).edges, s.val e = t.val e) :
    T.part s i = T.part t i := by
  funext e
  by_cases inside : e ∈ (T.tube i).edges
  · simp [part,chamberSyndromeMask,inside,agree e inside,T.anchor_eq same]
  · simp [part,chamberSyndromeMask,inside]

theorem sum_parts (s : PhysicalSector L) : ∑ i, T.part s i = s.val - (T.anchor s).val := by
  funext e
  rw [Finset.sum_apply]
  by_cases inside : e ∈ T.allEdges
  · obtain ⟨i,hit⟩ := T.mem_allEdges.mp inside
    rw [Finset.sum_eq_single i]
    · simp [part,chamberSyndromeMask,hit]
    · intro j _ different
      have apart := ChamberTubeRegion.disjoint_edges (T := T.tube j) (U := T.tube i)
        (T.apart j i different)
      exact T.part_supported s j e (fun yes => Finset.disjoint_left.mp apart yes hit)
    · simp
  · rw [show (s.val - (T.anchor s).val) e = 0 from
      sub_eq_zero.mpr (T.exterior_eq_iff.mp (T.exterior_anchor s).symm e inside)]
    exact Finset.sum_eq_zero fun i _ =>
      T.part_supported s i e (fun hit => inside (T.mem_allEdges.mpr ⟨i,hit⟩))

theorem part_closed (hL : 5 ≤ L) (s : PhysicalSector L) (i : Fin M) :
    even (graph L) (T.part s i) := by
  have sClosed := ((physical_iff hL _).mp s.property).1
  have aClosed := ((physical_iff hL _).mp (T.anchor s).property).1
  have whole : (incident (graph L)).mulVecLin (∑ j, T.part s j) = 0 := by
    rw [T.sum_parts,map_sub,sClosed,aClosed,sub_self]
  funext v
  by_cases inside : v ∈ chamberPairCylinder axis (T.tube i).box
  · have atVertex := congrFun whole v
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single i] at atVertex
    · exact atVertex
    · intro j _ different
      exact (T.tube j).boundary_zero_off (T.part_supported s j) (fun hit =>
        Set.disjoint_left.mp (T.apart j i different) hit inside)
    · simp
  · exact (T.tube i).boundary_zero_off (T.part_supported s i) inside

def tag (s : PhysicalSector L) (i : Fin M) : Bit := h (T.part s i) axis

theorem sum_tags (hL : 5 ≤ L) (s : PhysicalSector L) : ∑ i, T.tag s i = 0 := by
  have windS := ((physical_iff hL _).mp s.property).2
  have windA := ((physical_iff hL _).mp (T.anchor s).property).2
  unfold tag
  rw [← Finset.sum_apply,← map_sum,T.sum_parts,map_sub,windS,windA,sub_self]
  rfl

def residual (s : PhysicalSector L) (i : Fin M) : Bits (Bond L) :=
  T.part s i + T.tag s i • T.circle i

theorem residual_supported (s : PhysicalSector L) (i : Fin M) :
    T.residual s i ∈ openSpace (T.tube i).full.edges := by
  intro e off
  simp [residual,T.part_supported s i e (fun mem => off ((T.tube i).inside mem)),
    T.circle_supported i e off]

theorem residual_closed (hL : 5 ≤ L) (s : PhysicalSector L) (i : Fin M) :
    even (graph L) (T.residual s i) := by
  change (incident (graph L)).mulVecLin _ = 0
  rw [residual,map_add,map_smul,T.part_closed hL s i,T.circle_closed i,smul_zero,add_zero]

theorem residual_tag_zero (s : PhysicalSector L) (i : Fin M) :
    h (T.residual s i) axis = 0 := by
  rw [residual,map_add,map_smul,Pi.add_apply,Pi.smul_apply,T.circle_tag,smul_eq_mul,mul_one,← tag,
    ZModModule.add_self]

def fillOf (hL : 5 ≤ L) (i : Fin M)
    (q : {q : Bits (Bond L) // q ∈ openSpace (T.tube i).full.edges ∧
      even (graph L) q ∧ h q axis = 0}) : TwoChain L :=
  (chamberTubeCorrection_exists hL (T.tube i) q.property.1 q.property.2.1 q.property.2.2).choose

def correction (hL : 5 ≤ L) (s : PhysicalSector L) (i : Fin M) : TwoChain L :=
  T.fillOf hL i ⟨T.residual s i,T.residual_supported s i,T.residual_closed hL s i,T.residual_tag_zero s i⟩

theorem correction_spec (hL : 5 ≤ L) (s : PhysicalSector L) (i : Fin M) :
    (T.correction hL s i).val ∈ productChains (chamberPairCylinderRegion axis (T.tube i).box) 2 ∧
    d 4 (T.correction hL s i).val = chamberBondChain (T.residual s i) :=
  (chamberTubeCorrection_exists hL (T.tube i) (T.residual_supported s i)
    (T.residual_closed hL s i) (T.residual_tag_zero s i)).choose_spec

theorem correction_eq_of_part (hL : 5 ≤ L) {s t : PhysicalSector L} {i : Fin M}
    (equal : T.part s i = T.part t i) :
    T.correction hL s i = T.correction hL t i := by
  apply congrArg (T.fillOf hL i)
  exact Subtype.ext (by simp [residual,tag,equal])

end ChamberGaugeTubes
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeTubes

-- P1 SOURCE PaperA.RelayChamberGaugeWordTranslation block
/-
module

public import PaperA.RelayChamberGaugeSection
public import PaperA.RelayLiftedComponentChain
public import PaperA.RelayPhysicalLayerSections
public import PaperA.RelayChamberPinchedEndpointTags

/-! Translate a native bridge slot by slot. Its face chain, terminal
mask, and every prefix support are translated by the same torus shift. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.PauliQuotient PaperA.Relay.Scan PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def chamberTranslateFaceWord (z : Vertex L) (word : FaceWord L) : FaceWord L :=
  word.map fun slot => slot.bind fun f => decodeBatchFace (shiftWordEquiv z (faceKey f.val))

theorem chamberTranslateFaceWord_chain (hL : 5 ≤ L) (z : Vertex L) (word : FaceWord L) :
    (faceWordTwoChain hL (chamberTranslateFaceWord z word)).val =
      recode (shiftWordEquiv z) (faceWordTwoChain hL word).val := by
  change recode faceKey (faceWordChain (chamberTranslateFaceWord z word)) =
    recode (shiftWordEquiv z) (recode faceKey (faceWordChain word))
  induction word with
  | nil => simp [chamberTranslateFaceWord,faceWordChain]
  | cons slot word ih =>
    cases slot with
    | none => exact ih
    | some f =>
      let a := shiftWordEquiv z (faceKey f.val)
      have two : degree a = 2 := by
        unfold a
        rw [shiftWordEquiv_degree]
        have legal : ∀ p ∈ (atom f.val).support, legalFace p := by
          intro p hp
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hp)]
          exact f.property
        exact (recode_faces_grade hL (atom f.val) legal) (by
          rw [recode_atom]
          exact Finsupp.mem_support_iff.mpr (by simp [atom]))
      have decoded := every_face hL a two
      change recode faceKey (faceWordChain (decodeBatchFace a :: chamberTranslateFaceWord z word)) =
        recode (shiftWordEquiv z) (recode faceKey (atom f.val + faceWordChain word))
      rw [decodeBatchFace,dite_eq_left decoded,faceWordChain,map_add,map_add,map_add,recode_atom,
        recode_atom,recode_atom,decoded.choose_spec.2,ih]

private theorem chamberTranslateBond_key (hL : 5 ≤ L) (z : Vertex L) (b : Bond L) :
    edgeKey (translateBond hL z b).val = shiftWordEquiv z (edgeKey b.val) := by
  let k := (bondAnchor b).1
  let x := (bondAnchor b).2
  have rebuild : bondOfAnchor hL k x = b := bondOfAnchor_bondAnchor hL b
  rw [← rebuild,translateBond_ofAnchor,edgeKey_bond_anchor hL,edgeKey_bond_anchor hL,
    bondAnchor_bondOfAnchor,bondAnchor_bondOfAnchor]
  rw [← four_tiles (native _ _),← four_tiles (shiftWordEquiv z _)]
  apply congrArg four
  funext j
  rw [shiftWordEquiv_tiles,native,tiles_four,native,tiles_four,translateVertex_apply]
  simp only [Finset.mem_singleton,Pi.add_apply]
  split <;> rfl

theorem chamberTranslated_mask_chain (hL : 5 ≤ L) (z : Vertex L) (A : Finset (Bond L)) :
    bondMaskChain (translated hL z A) = recode (shiftWordEquiv z) (bondMaskChain A) := by
  rw [bondMaskChain_sum,bondMaskChain_sum,translated,Finset.sum_map,map_sum]
  simp only [recode_atom,Equiv.toEmbedding_apply,chamberTranslateBond_key hL]

theorem chamberTranslateFaceWord_mask (hL : 5 ≤ L) (z : Vertex L) (word : FaceWord L) :
    faceWordMask (chamberTranslateFaceWord z word) = translated hL z (faceWordMask word) := by
  apply framedMaskChain_injective hL (Equiv.refl Axis)
  unfold framedMaskChain
  apply congrArg (recode (axisWordEquiv (Equiv.refl Axis).symm))
  rw [chamberTranslated_mask_chain hL,faceWordMask_chain,faceWordMask_chain]
  change d 4 (faceWordTwoChain hL (chamberTranslateFaceWord z word)).val =
    recode (shiftWordEquiv z) (d 4 (faceWordTwoChain hL word).val)
  rw [chamberTranslateFaceWord_chain,shiftWordEquiv_d]

theorem chamberTranslateFaceWord_local (hL : 5 ≤ L) (z : Vertex L) (word : FaceWord L)
    {B : Axis → Option (Arc L)} (inside : (faceWordTwoChain hL word).val ∈ productChains B 2) :
    (faceWordTwoChain hL (chamberTranslateFaceWord z word)).val ∈ productChains (shiftProduct z B) 2 := by
  rw [chamberTranslateFaceWord_chain]
  exact (productChains_shift_iff z B 2 _).2 inside

theorem chamberTranslated_edgeBits (hL : 5 ≤ L) (z : Vertex L) (A : Finset (Bond L)) (e : Bond L) :
    edgeBits (translated hL z A) e = edgeBits A ((translateBond hL z).symm e) := by
  have hit : e ∈ translated hL z A ↔ (translateBond hL z).symm e ∈ A := by
    simp [translated]
  simp [edgeBits,hit]

theorem chamberTranslated_mask_add (hL : 5 ≤ L) (z : Vertex L) {A X Y : Finset (Bond L)}
    (split : edgeBits A = edgeBits X + edgeBits Y) :
    edgeBits (translated hL z A) = edgeBits (translated hL z X) + edgeBits (translated hL z Y) := by
  funext e
  simp only [Pi.add_apply,chamberTranslated_edgeBits]
  exact congrFun split _

theorem chamberTranslated_mask_subset (hL : 5 ≤ L) (z : Vertex L) {X Y : Finset (Bond L)}
    (inside : X ⊆ Y) : translated hL z X ⊆ translated hL z Y :=
  Finset.map_subset_map.mpr inside

theorem chamberTranslateFaceWord_take (z : Vertex L) (word : FaceWord L) (n : ℕ) :
    (chamberTranslateFaceWord z word).take n = chamberTranslateFaceWord z (word.take n) := by
  exact List.map_take.symm

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeWordTranslation

-- P1 SOURCE PaperA.RelayChamberGlobalSlot block
/-
module

public import PaperA.RelayChamberGlobalWord
public import PaperA.IsingSyndromeMass

/-! The selected bridge word acts within the physical homology sector.
Its prefix gives a reconstruction record and a density bound in the global joint law. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {hL : 5 ≤ L} {d : Axis} {B : Axis → Arc L}

def chamberPhysicalSupport (s : PhysicalSector L) : Finset (Bond L) :=
  edgeSupport s.val

def chamberPhysicalJoint (x : ℝ) (s : PhysicalSector L) (ω : Finset (Bond L)) : ℝ :=
  affineJoint x chamberPhysicalSupport s ω

theorem chamberPhysicalJoint_firstMarginal (w : ℝ) (s : PhysicalSector L) :
    (∑ ω : Finset (Bond L), chamberPhysicalJoint (Real.exp (-w)) s ω) =
      Ising.Torus.sectorLaw (fun _ => w) s := by
  have normalizer : affinePartition (Real.exp (-w)) (chamberPhysicalSupport (L := L)) =
      physicalMass (L := L) (fun _ => w) (fun _ => True) := by
    unfold affinePartition physicalMass
    let F := (Finset.univ : Finset (Bits (Bond L))).filter physical
    calc
      _ = ∑ σ : PhysicalSector L, FK.gibbsWeight (fun _ => w) σ.val := by
        apply Finset.sum_congr rfl
        intro σ _
        exact (gibbsWeight_const_pow w σ.val).symm
      _ = ∑ σ ∈ F, FK.gibbsWeight (fun _ => w) σ := (Finset.sum_subtype (p := physical) F (by simp [F]) _).symm
      _ = _ := by simp [F,Finset.sum_filter]
  unfold chamberPhysicalJoint
  rw [affineJoint_firstMarginal,affineGibbs,normalizer,Ising.Torus.sectorLaw,gibbsWeight_const_pow]
  rfl

theorem chamberPhysical_add (hL : 5 ≤ L) {s q : Bits (Bond L)}
    (hs : physical s) (hq : physical q) : physical (s+q) := by
  obtain ⟨es,ws⟩ := (physical_iff hL s).mp hs
  obtain ⟨eq,wq⟩ := (physical_iff hL q).mp hq
  apply (physical_iff hL _).mpr
  constructor
  · unfold even at *
    rw [map_add,es,eq,add_zero]
  · rw [map_add,ws,wq,add_zero]

def chamberBridgePhysicalMove (hL : 5 ≤ L) (D : Finset (Bond L)) (s : PhysicalSector L) :
    PhysicalSector L :=
  if allowed : physical (edgeBits D) then
    ⟨s.val+edgeBits D,chamberPhysical_add hL s.property allowed⟩
  else s

theorem chamberBridgePhysicalMove_injective (hL : 5 ≤ L) (D : Finset (Bond L)) :
    Function.Injective (chamberBridgePhysicalMove hL D) := by
  intro s q eq
  by_cases allowed : physical (edgeBits D)
  · apply Subtype.ext
    have val := congrArg Subtype.val eq
    simp only [chamberBridgePhysicalMove,dite_eq_left allowed] at val
    exact add_right_cancel val
  · simpa only [chamberBridgePhysicalMove,dite_eq_right allowed] using eq

theorem chamberBridgePhysicalMove_support (hL : 5 ≤ L) (D : Finset (Bond L)) (s : PhysicalSector L)
    (allowed : physical (edgeBits D)) :
    chamberPhysicalSupport (chamberBridgePhysicalMove hL D s) = chamberPhysicalSupport s ∆ D := by
  simp only [chamberBridgePhysicalMove,dite_eq_left allowed,chamberPhysicalSupport]
  have eq := congrArg (fun q : Bits (Bond L) => edgeSupport q) (edgeBits_symmDiff (edgeSupport s.val) D)
  ext e
  simpa only [edgeBits_edgeSupport,edgeSupport_edgeBits,Finset.mem_symmDiff] using (Finset.ext_iff.mp eq e).symm

structure ChamberOccupiedBridge (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L) (R : ℕ)
    (ω : Finset (Bond L)) where
  reference : ChamberPinchedBridge hL d B R
  target : Finset (Bond L)
  reference_open : reference.support.map (pinchedNativeBond hL d reference.shortRoom reference.left
    reference.right reference.right_axial) ⊆ ω
  target_inside : target ⊆ chamberPairCylinderBonds d B
  target_open : target ⊆ ω
  target_even : even (graph L) (edgeBits target)
  target_axial_zero : h (edgeBits target) d=0

def ChamberOccupiedBridge.nativeWord {ω : Finset (Bond L)} (P : ChamberOccupiedBridge hL d B R ω)
    (hR : 0 < R) :
    let r := 10*R+1
    let S := chamberSliceLengthBound d B
    ChamberBridgeWord hL d B ω (edgeBits P.target)
      ((P.target.card*(2*S+1))*((4*L^4)*(4*r))) (max (8*r+10) (S+1)) 14 (24*r+11*S) :=
  (chamberPinched_globalWord_exists P.reference hR ω P.target P.reference_open P.target_inside P.target_open
    P.target_even P.target_axial_zero).some

def chamberGlobalBridgeWord (hR : 0 < R) (supports : Finset (Finset (Bond L)))
    (bridge : ∀ ω ∈ supports, ChamberOccupiedBridge hL d B R ω) (ω : Finset (Bond L)) : FaceWord L :=
  if mem : ω ∈ supports then ((bridge ω mem).nativeWord hR).word else []

theorem chamberPinched_globalSlot_marginal (hL : 5 ≤ L) (hR : 0 < R)
    (x : ℝ) (hx : 0 < x) (hx₁ : x ≤ 1) (supports : Finset (Finset (Bond L)))
    (bridge : ∀ ω ∈ supports, ChamberOccupiedBridge hL d B R ω)
    (inputs : Finset (PhysicalSector L × Finset (Bond L)))
    (valid : ∀ p ∈ inputs, p.2 ∈ supports)
    (mass : PhysicalSector L × Finset (Bond L) → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (inputDensity : ∀ p ∈ inputs, mass p ≤ H * chamberPhysicalJoint x p.1 p.2)
    (t : ℕ) (q : PhysicalSector L × Finset (Bond L)) :
    let r := 10*R+1
    let S := chamberSliceLengthBound d B
    let mask := fun ω => faceWordMask ((chamberGlobalBridgeWord hR supports bridge ω).take t)
    (∑ p ∈ inputs.filter (fun p => chamberBridgeSlot mask (chamberBridgePhysicalMove hL) p=q), mass p) ≤
      (chamberNativeRecordBound L (max (8*r+10) (S+1)) 14 : ℝ) *
        (H/x^(24*r+11*S)) * chamberPhysicalJoint x q.1 q.2 := by
  intro r S mask
  have : Nonempty (PhysicalSector L) := ⟨⟨0,(physical_iff hL 0).mpr ⟨by simp [even],by simp⟩⟩⟩
  have records (p : PhysicalSector L × Finset (Bond L)) (hp : p ∈ inputs) :
      chamberNativeRecordCover (max (8*r+10) (S+1)) 14 (chamberBridgeAdded mask p.2) ∧
      (chamberBridgeAdded mask p.2).card ≤ 24*r+11*S := by
    have mem := valid p hp
    let result := (bridge p.2 mem).nativeWord hR
    have same : chamberBridgeAdded mask p.2 =
        @SDiff.sdiff (Finset (Bond L)) (@Finset.instSDiff (Bond L) Subtype.instDecidableEq)
          (faceWordMask (result.word.take t)) p.2 := by
      ext e
      simp only [chamberBridgeAdded,mask,chamberGlobalBridgeWord,dite_eq_left mem,result,Finset.mem_sdiff]
    rw [same]
    exact result.records t
  unfold chamberPhysicalJoint at inputDensity ⊢
  have cap := chamberNativeBridgeSlot_marginal_of_cover hL x hx hx₁ chamberPhysicalSupport mask
    (chamberBridgePhysicalMove hL) (chamberBridgePhysicalMove_injective hL) inputs
    (fun p _ => chamberBridgePhysicalMove_support hL _ p.1 (faceWordMask_physical _))
    (max (8*r+10) (S+1)) 14 (24*r+11*S)
    (fun p hp => (records p hp).1) (fun p hp => (records p hp).2) mass H hH inputDensity q
  convert cap using 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGlobalSlot

-- P1 SOURCE PaperA.RelayChamberIntegerOrientation block
/-
module

public import PaperA.RelayChamberLiftedChunks
public import PaperA.IsingStaticCoverSection

/-! A lifted chunk can be oriented in the increasing axial direction
without changing its occupied edges or its binary chain. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising.StaticWinding PaperA.Relay

variable {L : ℕ} [NeZero L]

private theorem chamberOrientedStep_reverse (hL : 5 ≤ L) {e : Bond L} {u v : Vertex L}
    (ends : OrientedEnds (graph L) e u v) (i : Axis) :
    orientedIntegerBondStep e v i = -orientedIntegerBondStep e u i := by
  have forward := bondSheetJump_signed_step hL ends i
  have back := bondSheetJump_signed_step hL ends.symm i
  rw [bondSheetJump_symm hL ends,Pi.neg_apply] at back
  linarith

theorem ChamberIntegerWalk.reverse (hL : 5 ≤ L) {u v : ChamberIntegerVertex} {word : List (Bond L)}
    (walk : ChamberIntegerWalk L u v word) : ChamberIntegerWalk L v u word.reverse := by
  induction walk with
  | nil u => exact .nil u
  | @cons u z v e word ends step tail ih =>
    rw [List.reverse_cons]
    refine ih.append (.cons ends.symm (fun i => ?_) (.nil u))
    rw [chamberOrientedStep_reverse hL ends i,← step i]
    ring

theorem ChamberIntegerWalk.orient_along (hL : 5 ≤ L) {u v : ChamberIntegerVertex} {word : List (Bond L)}
    (walk : ChamberIntegerWalk L u v word) (d : Axis) :
    ∃ (a b : ChamberIntegerVertex) (w : List (Bond L)) (s : ℕ),
      ChamberIntegerWalk L a b w ∧ b d=a d+(s : ℤ) ∧ s≤word.length ∧
      w.length=word.length ∧ walkBits w=walkBits word ∧
      ((a=u ∧ b=v ∧ w=word) ∨ (a=v ∧ b=u ∧ w=word.reverse)) := by
  have bounds := walk.coordinate_distance_le d
  rcases le_total (u d) (v d) with ordered | reverse
  · let s := (v d-u d).toNat
    have cast : (s : ℤ)=v d-u d := Int.toNat_of_nonneg (sub_nonneg.mpr ordered)
    exact ⟨u,v,word,s,walk,by omega,by omega,rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  · let s := (u d-v d).toNat
    have cast : (s : ℤ)=u d-v d := Int.toNat_of_nonneg (sub_nonneg.mpr reverse)
    exact ⟨v,u,word.reverse,s,walk.reverse hL,by omega,by omega,List.length_reverse,walkBits_reverse _,
      .inr ⟨rfl,rfl,rfl⟩⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberIntegerOrientation

-- P1 SOURCE PaperA.RelayChamberLiftedChunks block
/-
module

public import PaperA.RelayChamberIntegerWalk

/-! Split closed lifted jobs into consecutive pieces of bounded length.
All lifted endpoints in each piece stay within its length of its start. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising.StaticWinding PaperA.Relay

variable {L : ℕ} [NeZero L]

inductive ChamberIntegerChunks (L : ℕ) [NeZero L] (R : ℕ) :
    ChamberIntegerVertex → ChamberIntegerVertex → List (Bond L) → List (List (Bond L)) → Prop
  | nil (u) : ChamberIntegerChunks L R u u [] []
  | cons {u z v a b pieces} : ChamberIntegerWalk L u z a → a ≠ [] → a.length ≤ R →
      ChamberIntegerChunks L R z v b pieces → ChamberIntegerChunks L R u v (a++b) (a::pieces)

theorem ChamberIntegerChunks.flatten_eq {R : ℕ} {u v : ChamberIntegerVertex} {word : List (Bond L)}
    {pieces : List (List (Bond L))} (parts : ChamberIntegerChunks L R u v word pieces) : pieces.flatten = word := by
  induction parts with
  | nil u => rfl
  | cons front _ _ rest ih => rw [List.flatten_cons,ih]

theorem ChamberIntegerChunks.count_le {R : ℕ} {u v : ChamberIntegerVertex} {word : List (Bond L)}
    {pieces : List (List (Bond L))} (parts : ChamberIntegerChunks L R u v word pieces) : pieces.length ≤ word.length := by
  induction parts with
  | nil u => exact le_rfl
  | cons p nonempty short rest ih =>
    have pos := List.length_pos_iff.mpr nonempty
    simp only [List.length_cons,List.length_append]
    omega

theorem ChamberIntegerWalk.chunks {R : ℕ} (hR : 0 < R) {u v : ChamberIntegerVertex} {word : List (Bond L)}
    (walk : ChamberIntegerWalk L u v word) : ∃ pieces, ChamberIntegerChunks L R u v word pieces := by
  by_cases empty : word = []
  · subst word
    cases walk
    exact ⟨[],.nil _⟩
  · obtain ⟨z,p,q⟩ := walk.take_drop R
    have length : (word.take R).length ≤ R := by rw [List.length_take]; exact min_le_left _ _
    have nonempty : word.take R ≠ [] := by
      apply List.length_pos_iff.mp
      rw [List.length_take]
      exact lt_min hR (List.length_pos_iff.mpr empty)
    have smaller : (word.drop R).length < word.length := by
      rw [List.length_drop]
      have h := List.length_pos_iff.mpr empty
      omega
    obtain ⟨pieces,hpieces⟩ := q.chunks hR
    refine ⟨word.take R::pieces,?_⟩
    have h := ChamberIntegerChunks.cons p nonempty length hpieces
    rw [List.take_append_drop] at h
    exact h
termination_by word.length

theorem ChamberIntegerWalk.bond_endpoints_near_start {u v : ChamberIntegerVertex} {word : List (Bond L)}
    (walk : ChamberIntegerWalk L u v word) (e : Bond L) (mem : e ∈ word) :
    ∃ a b : ChamberIntegerVertex, OrientedEnds (graph L) e (chamberProjectInteger L a) (chamberProjectInteger L b) ∧
      ∀ i, (u i-(word.length : ℤ) ≤ a i ∧ a i ≤ u i+(word.length : ℤ)) ∧
        (u i-(word.length : ℤ) ≤ b i ∧ b i ≤ u i+(word.length : ℤ)) := by
  induction walk with
  | nil u => simp at mem
  | @cons u z v f word ends step tail ih =>
    have move (i : Axis) : -1 ≤ z i-u i ∧ z i-u i ≤ 1 := by
      rw [step i]
      exact chamberOrientedStep_bounds f (chamberProjectInteger L u) i
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨u,z,ends,fun i => ?_⟩
      have h := move i
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      omega
    · obtain ⟨a,b,orient,bounds⟩ := ih mem
      refine ⟨a,b,orient,fun i => ?_⟩
      have h := move i
      have h' := bounds i
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      omega

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberLiftedChunks

-- P1 SOURCE PaperA.RelayChamberLocalPrefixCover block
/-
module

public import PaperA.RelayChamberLocalWords
public import PaperA.RelayChamberConnectedSets

/-! Every local word slot admits three connected containers for its
excess edges. Two tracks cover the unfinished trail endpoints, and the
two endpoint tracks of the active strip form one connected container. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Marked PaperA.Relay.Scan PaperA.PauliQuotient

variable {L : ℕ} [NeZero L]

private theorem chamberCorner_of_vertex_cell (a x : Vertex L)
    (corner : chamberWordCorner (native ∅ a) x) : x = a := by
  funext i
  simpa only [native,tiles_four,Finset.notMem_empty,ite_false,chamberTileCorner] using
    (chamberWordCorner_fin4_iff _ _).mp corner i

private theorem chamberCone_vertex_track_bond (hL : 5 ≤ L) (B : Axis → Arc L) (a : Vertex L)
    (e : Bond L) (member : edgeKey e.val ∈ (chamberCellSum (chamberConeCells B (native ∅ a))).support) :
    e ∈ chamberContainerBonds (graph L) (chamberConeTrack B a) := by
  have listed := chamberCellSum_mem_list member
  have place (p : Vertex L) (corner : chamberWordCorner (edgeKey e.val) p) : p ∈ chamberConeTrack B a := by
    obtain ⟨base,hbase,hp⟩ := chamberConeCells_corners_in_tracks B listed corner
    rwa [chamberCorner_of_vertex_cell a base hbase] at hp
  exact chamberConnectedSet_bond_mem
    (place _ ((chamberWordCorner_native_bond hL e _).mpr (.inl rfl)))
    (place _ ((chamberWordCorner_native_bond hL e _).mpr (.inr rfl)))

private theorem chamberCone_strip_track_bond (hL : 5 ≤ L) (B : Axis → Arc L)
    (e f : Bond L) (k : ℕ)
    (onBoundary : edgeKey f.val ∈ (d 4 (chamberCellSum ((chamberConeCells B (edgeKey e.val)).take k))).support) :
    f ∈ chamberContainerBonds (graph L) (chamberConeTrack B ((graph L).src e) ∪ chamberConeTrack B ((graph L).dst e)) := by
  obtain ⟨z,hz,hf⟩ := chamberCellSum_boundary_mem_atom onBoundary
  have place (p : Vertex L) (atF : chamberWordCorner (edgeKey f.val) p) :
      p ∈ chamberConeTrack B ((graph L).src e) ∪ chamberConeTrack B ((graph L).dst e) := by
    have atFace := chamberWordCorner_boundary_atom hf atF
    obtain ⟨base,baseCorner,mem⟩ := chamberConeCells_corners_in_tracks B (List.mem_of_mem_take hz) atFace
    rcases (chamberWordCorner_native_bond hL e base).mp baseCorner with u | v
    · exact Finset.mem_union.mpr (.inl (u ▸ mem))
    · exact Finset.mem_union.mpr (.inr (v ▸ mem))
  exact chamberConnectedSet_bond_mem
    (place _ ((chamberWordCorner_native_bond hL f _).mpr (.inl rfl)))
    (place _ ((chamberWordCorner_native_bond hL f _).mpr (.inr rfl)))

/-- Local geometry supplies the connected record premise with three
containers of at most eight times the width plus ten vertices each. -/
theorem chamberLocalNativeWord_prefix_recordCover (hL : 5 ≤ L) (B : Axis → Arc L) (A : Finset (Bond L))
    (closed : even (graph L) (edgeBits A)) (room : ∀ i, (B i).width+1 < L)
    (localBond : ∀ e ∈ A, Inside (graph L) {v | ∀ i, (B i).contains (v i)} e)
    (R : ℕ) (width : ∀ i, (B i).width ≤ R) (t : ℕ) :
    chamberNativeRecordCover (8*R+10) 3 (faceWordMask ((chamberLocalNativeWord B A closed).take t) \ A) := by
  obtain ⟨paths,active,pathForm,activeForm,outside⟩ :=
    chamberLocalNativeWord_prefix_residual hL B A closed room localBond t
  let dummy : ChamberConnectedSet L (8*R+10) := ChamberConnectedSet.singleton _ (by omega) 0
  have pathCarrier : ∃ U V : ChamberConnectedSet L (8*R+10), ∀ e : Bond L, edgeKey e.val ∈ paths.support →
      e ∈ chamberContainerBonds (graph L) U.vertices ∨ e ∈ chamberContainerBonds (graph L) V.vertices := by
    rcases pathForm with eq | ⟨a,b,ha,hb,eq⟩
    · exact ⟨dummy,dummy,fun e he => by simp [eq] at he⟩
    · let P := chamberTrackConnectedSet hL B a R ha width
      let Q := chamberTrackConnectedSet hL B b R hb width
      refine ⟨P.widen (by omega),Q.widen (by omega),?_⟩
      intro e he
      rw [eq] at he
      exact (Finset.mem_union.mp (Finsupp.support_add he)).imp
        (chamberCone_vertex_track_bond hL B a e) (chamberCone_vertex_track_bond hL B b e)
  have stripCarrier : ∃ U : ChamberConnectedSet L (8*R+10), ∀ e : Bond L, edgeKey e.val ∈ active.support →
      e ∈ chamberContainerBonds (graph L) U.vertices := by
    rcases activeForm with eq | ⟨a,ma,k,eq⟩
    · exact ⟨dummy,fun e he => by simp [eq] at he⟩
    · have h := localBond a ma
      let P := chamberTrackConnectedSet hL B ((graph L).src a) R h.1 width
      let Q := chamberTrackConnectedSet hL B ((graph L).dst a) R h.2 width
      let pair := P.join Q ⟨a,.inl ⟨rfl,rfl⟩⟩
      refine ⟨pair.widen (by omega),?_⟩
      intro e he
      rw [eq] at he
      exact chamberCone_strip_track_bond hL B a e k he
  obtain ⟨P,Q,carryPaths⟩ := pathCarrier
  obtain ⟨C,carryStrip⟩ := stripCarrier
  apply chamberNativeRecordCover_of_connectedSets _ (![P,Q,C] : Fin 3 → ChamberConnectedSet L (8*R+10))
  intro e he
  have missing : edgeKey e.val ∈
      (bondMaskChain (faceWordMask ((chamberLocalNativeWord B A closed).take t))).support \ (bondMaskChain A).support := by
    rw [bondMaskChain_support hL,bondMaskChain_support hL,← Finset.map_sdiff]
    exact Finset.mem_map_of_mem (physicalBondWord hL) he
  rcases Finset.mem_union.mp (Finsupp.support_add (outside missing)) with hp | hs
  · rcases carryPaths e hp with left | right
    · exact ⟨0,left⟩
    · exact ⟨1,right⟩
  · exact ⟨2,carryStrip e hs⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberLocalPrefixCover

-- P1 SOURCE PaperA.RelayChamberNativeVertices block
/-
module

public import PaperA.RelayChamberLayout
public import PaperA.RelayTubeChannelEmbedding

/-! Place all disjoint pinched chambers consecutively inside the actual
periodic tube, with the last chamber ending at the torus seam. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.FreeLatticeBox
open PaperA.Ising.StaticWinding

variable {L R : ℕ}

def pinchedOffset (d : Axis) (j : PinchedIndex L R) (i : Axis) : ℕ :=
  if i = d then j.val*(2*R+1) else 0

theorem pinchedSpan (j : PinchedIndex L R) :
    j.val*(2*R+1) + (2*R + pinchedExtension j) < L := by
  have size := pinched_length L R
  have below := j.isLt
  have le : (j.val+1)*(2*R+1) ≤ pinchedChamberCount L R*(2*R+1) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt below)
  unfold pinchedExtension
  split
  · rename_i last
    have eq := congrArg (·*(2*R+1)) last
    rw [Nat.add_mul, one_mul] at eq
    omega
  · rw [Nat.add_mul, one_mul] at le
    omega

theorem pinchedChamber_fits_channel (d : Axis) (j : PinchedIndex L R) (i : Axis) :
    pinchedOffset d j i + pinchedChamberTop d j i ≤ tubeChannelTop L R d i := by
  by_cases h : i = d
  · simp only [pinchedOffset, pinchedChamberTop, tubeChannelTop, h, ite_true]
    have h := pinchedSpan j
    omega
  · simp [pinchedOffset, pinchedChamberTop, tubeChannelTop, h]

def pinchedChamberToChannel (d : Axis) (j : PinchedIndex L R) :
    (rectGraph (pinchedChamberTop d j)).Embedding (rectGraph (tubeChannelTop L R d)) :=
  rectEmbedding (pinchedOffset d j) (pinchedChamber_fits_channel d j)

theorem pinchedChamber_channel_val (d : Axis) (j : PinchedIndex L R)
    (v : RectVertex (pinchedChamberTop d j)) (i : Axis) :
    ((pinchedChamberToChannel d j).vertex v i).val = (v i).val + pinchedOffset d j i := rfl

private theorem pinchedChamber_channel_before {d : Axis} {j k : PinchedIndex L R}
    (before : j < k) (v : RectVertex (pinchedChamberTop d j))
    (z : RectVertex (pinchedChamberTop d k)) :
    ((pinchedChamberToChannel d j).vertex v d).val <
      ((pinchedChamberToChannel d k).vertex z d).val := by
  have hj : j.val < k.val := before
  have hk := k.isLt
  have nlast : j.val+1 ≠ pinchedChamberCount L R := by omega
  have hv := (v d).isLt
  simp only [pinchedChamberTop, ite_true, pinchedExtension, nlast, ite_false, Nat.add_zero] at hv
  have cross := Nat.mul_le_mul_right (2*R+1) (Nat.succ_le_of_lt hj)
  rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at cross
  simp only [pinchedChamber_channel_val, pinchedOffset, ite_true]
  omega

def pinchedVertexToChannel (d : Axis) :
    PinchedVertex (L := L) (R := R) d ↪ RectVertex (tubeChannelTop L R d) where
  toFun v := (pinchedChamberToChannel d v.1).vertex v.2
  inj' := by
    rintro ⟨j,v⟩ ⟨k,z⟩ eq
    have atAxis := congrArg (fun p : RectVertex (tubeChannelTop L R d) => (p d).val) eq
    rcases lt_trichotomy j k with before | equal | after
    · exact (ne_of_lt (pinchedChamber_channel_before before v z) atAxis).elim
    · subst k
      exact congrArg (Sigma.mk j) ((pinchedChamberToChannel d j).vertex.injective eq)
    · exact (ne_of_lt (pinchedChamber_channel_before after z v) atAxis.symm).elim

variable [NeZero L]

def pinchedVertexToInner (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L) :
    PinchedVertex (L := L) (R := R) d ↪ TubeVertex d R (cylinderRoot (L := L) d).val :=
  (pinchedVertexToChannel d).trans (tubeChannelToInner hL d R width).vertex

def pinchedNativeVertex (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L) :
    PinchedVertex (L := L) (R := R) d ↪ Vertex L :=
  (pinchedVertexToInner hL d width).trans ⟨Subtype.val, Subtype.val_injective⟩

theorem pinchedNativeVertex_val (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    (v : PinchedVertex (L := L) (R := R) d) (i : Axis) :
    (pinchedNativeVertex hL d width v i).val =
      (v.2 i).val + pinchedOffset d v.1 i + tubeChannelOffset L R d i := rfl

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberNativeVertices

-- P1 SOURCE PaperA.RelayChamberNativeWinding block
/-
module

public import PaperA.RelayChamberLayoutWind
public import PaperA.RelayChamberNativeBonds
public import PaperA.RelayIntegerClosedWalk

/-! On the actual torus, the pinched port-and-edge witness gives a
closed occupied walk of integer axial winding one. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.FreeLatticeBox
open PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.StaticWinding

variable {L R : ℕ} [NeZero L]

private theorem pinched_sheet_jump (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    {u v : BoxVertex R} (hv : (v d).val = 2*R) (hn : 0 < pinchedChamberCount L R)
    (e : PinchedBond (L := L) (R := R) d) :
    positiveSheetJump (pinchedNativeBond hL d width u v hv e) =
      if e = .inl (pinchedLast hn) then Pi.single d 1 else 0 := by
  have wrap := pinchedNativeBond_wrap_iff hL d width (u := u) hv hn e
  by_cases last : e = .inl (pinchedLast hn)
  · have eq := wrap.mpr last
    rw [ite_eq_left last]
    funext j
    have axis : (bondAnchor (pinchedNativeBond hL d width u v hv e)).1 = d := by
      rw [pinchedNativeBond_anchor, last]
      rfl
    have wrapd : ((bondAnchor (pinchedNativeBond hL d width u v hv e)).2 d).val+1 = L := by
      rwa [axis] at eq
    by_cases hj : j = d
    · subst j
      simp [positiveSheetJump, axis, wrapd]
    · simp [positiveSheetJump, axis, hj]
  · rw [ite_eq_right last]
    funext j
    have no := fun he => last (wrap.mp he)
    change (if _ then (1 : ℤ) else 0) = 0
    apply ite_eq_right
    rintro ⟨h, seam⟩
    exact no (h ▸ seam)

private theorem pinched_native_walk_without_wrap (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    {u v : BoxVertex R} (hu : (u d).val = 0) (hv : (v d).val = 2*R)
    (same : ∀ i, i ≠ d → u i = v i) (hn : 0 < pinchedChamberCount L R)
    (ω : PinchedSupport (L := L) (R := R) d) {x y : PinchedVertex (L := L) (R := R) d}
    (path : Reach (pinchedGraph d u v) (ω.erase (.inl (pinchedLast hn))) x y) :
    let f := pinchedNativeVertex hL d width
    let b := pinchedNativeBond hL d width u v hv
    ∃ word, SheetBondWalk (ω.map b) (f x) (f y) word 0 := by
  let f := pinchedNativeVertex hL d width
  let b := pinchedNativeBond hL d width u v hv
  let S := ω.map b
  change ∃ word, SheetBondWalk S (f x) (f y) word 0
  induction path with
  | refl => exact ⟨[], .nil _⟩
  | @tail x' y' _ step ih =>
    obtain ⟨word, walk⟩ := ih
    obtain ⟨e, he, sameEnds⟩ := step
    have mem : b e ∈ S := Finset.mem_map_of_mem b (Finset.mem_erase.mp he).2
    have notlast := (Finset.mem_erase.mp he).1
    have ends : OrientedEnds (graph L) (b e) (f x') (f y') := by
      have native := pinchedNativeBond_ends hL d width u v hu hv same e
      change ( _ = f ((pinchedGraph (L := L) d u v).src e) ∧
        _ = f ((pinchedGraph (L := L) d u v).dst e)) ∨
        ( _ = f ((pinchedGraph (L := L) d u v).dst e) ∧
        _ = f ((pinchedGraph (L := L) d u v).src e)) at native
      rcases native with ⟨s,t⟩ | ⟨s,t⟩ <;> rcases sameEnds with ⟨a,c⟩ | ⟨a,c⟩
      · exact Or.inl ⟨s.trans (congrArg f a), t.trans (congrArg f c)⟩
      · exact Or.inr ⟨s.trans (congrArg f a), t.trans (congrArg f c)⟩
      · exact Or.inr ⟨s.trans (congrArg f c), t.trans (congrArg f a)⟩
      · exact Or.inl ⟨s.trans (congrArg f c), t.trans (congrArg f a)⟩
    have zero := pinched_sheet_jump hL d width (u := u) hv hn e
    rw [ite_eq_right notlast] at zero
    have jump : bondSheetJump (b e) (f x') = 0 := by
      change (if _ then positiveSheetJump (pinchedNativeBond hL d width u v hv e) else
        -positiveSheetJump (pinchedNativeBond hL d width u v hv e)) = 0
      simp [zero]
    have last : SheetBondWalk S (f x') (f y') [b e] 0 := by
      simpa only [jump, add_zero] using (SheetBondWalk.cons mem ends (.nil (f y')))
    exact ⟨word ++ [b e], by simpa only [add_zero] using walk.append last⟩

theorem pinchedWitness_native_integer_winding (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    {u v : BoxVertex R} (hu : (u d).val = 0) (hv : (v d).val = 2*R)
    (same : ∀ i, i ≠ d → u i = v i) (hn : 0 < pinchedChamberCount L R)
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) :
    let f := pinchedNativeVertex hL d width
    let b := pinchedNativeBond hL d width u v hv
    let last := f ((pinchedRight d u v (pinchedLast hn)).vertex v)
    ∃ word, SheetBondWalk (ω.map b) last last word (Pi.single d 1) := by
  let f := pinchedNativeVertex hL d width
  let b := pinchedNativeBond hL d width u v hv
  let G := pinchedGraph (L := L) d u v
  let e : PinchedBond (L := L) (R := R) d := .inl (pinchedLast hn)
  have endAt : G.dst e = (pinchedLeft d u v (pinchedFirst hn)).vertex u := by
    change (pinchedLeft d u v (pinchedNext (pinchedLast hn))).vertex u = _
    rw [pinchedNext_last]
  have path : Reach G (ω.erase e) (G.dst e) (G.src e) := by
    rw [endAt]
    exact pinched_reach_before_close W
  obtain ⟨word, route⟩ := pinched_native_walk_without_wrap hL d width hu hv same hn ω path
  have ends : OrientedEnds (graph L) (b e) (f (G.src e)) (f (G.dst e)) :=
    pinchedNativeBond_ends hL d width u v hu hv same e
  have openE : b e ∈ ω.map b := Finset.mem_map_of_mem b (pinchedCut_open W (pinchedLast hn))
  have anchor : (bondAnchor (b e)).2 = f (G.src e) :=
    congrArg Prod.snd (pinchedNativeBond_anchor hL d width u v hv e)
  have winding : bondSheetJump (b e) (f (G.src e)) = Pi.single d 1 := by
    rw [bondSheetJump, ite_eq_left anchor.symm]
    have h := pinched_sheet_jump hL d width (u := u) hv hn e
    rw [ite_eq_left (show e = .inl (pinchedLast hn) from rfl)] at h
    exact h
  refine ⟨b e :: word, ?_⟩
  have closed := SheetBondWalk.cons openE ends route
  rwa [winding, add_zero] at closed

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberNativeWinding

-- P1 SOURCE PaperA.RelayChamberPairFrontier block
/-
module

public import PaperA.RelayChamberSliceFrontier
public import Mathlib.Data.Fin.VecNotation

/-! At a cutoff in the job list, two root paths belong to the current
trail and two to the buffer. A running job similarly uses at most two
source segments and their four paths. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay

variable {L : ℕ} [NeZero L] {A : Finset (Bond L)} {U : Set (Vertex L)}
  {d : Axis} {root : Vertex L} {S : ℕ} {hL : 5 ≤ L}
  {paths : ChamberSliceRootPaths A U d root S} {occupied : Finset (Bond L)}
  {words : List (List (Bond L))} {parts : List (ChamberRootedPiece A d root)}
  {jobs : List (ChamberZeroAxialPiece A d root)}

theorem chamberPairFrontier_completed
    (trails : ChamberSlicedTrails paths occupied words parts)
    (schedule : ChamberPairSchedule hL none parts jobs) (seed : ChamberSlicePoint U d) (n : ℕ) :
    ∃ residual : Fin 4 → ChamberSlicePoint U d, ∀ e ∉ occupied,
      (((jobs.take n).map (fun p => walkBits p.val.word)).sum) e ≠ 0 →
        ∃ i, e ∈ paths.word (residual i) := by
  obtain ⟨k,held,_,source,eq⟩ := schedule.prefix_bits n
  obtain ⟨a,b,cuts⟩ := trails.prefix_bits_off seed k
  have localHeld : ∃ c f : ChamberSlicePoint U d, ∀ e ∉ occupied, chamberPendingBits held e ≠ 0 →
      e ∈ paths.word c ∨ e ∈ paths.word f := by
    cases hold : held with
    | none => exact ⟨seed,seed,by simp [chamberPendingBits]⟩
    | some p =>
      have mem : p ∈ parts := List.mem_of_mem_take ((source p hold).resolve_left (by simp))
      obtain ⟨c,f,excess⟩ := trails.piece_excess mem
      refine ⟨c,f,?_⟩
      intro e he nonzero
      have onWord : e ∈ p.word := by
        by_contra absent
        exact nonzero (by simpa only [hold,chamberPendingBits,Option.map_some,Option.getD_some] using
          walkBits_eq_zero_of_notMem absent)
      exact excess e onWord he
  obtain ⟨c,f,buffer⟩ := localHeld
  refine ⟨![a,b,c,f],?_⟩
  intro e he nonzero
  by_contra! no
  have z₀ : walkBits (paths.word a) e = 0 := walkBits_eq_zero_of_notMem (no 0)
  have z₁ : walkBits (paths.word b) e = 0 := walkBits_eq_zero_of_notMem (no 1)
  have pending : chamberPendingBits held e=0 := by
    by_contra nz
    exact (buffer e he nz).elim (no 2) (no 3)
  have point := congrFun eq e
  change _ + chamberPendingBits held e = chamberPendingBits none e + _ at point
  rw [pending,add_zero,cuts e he,z₀,z₁] at point
  exact nonzero (by simpa [chamberPendingBits] using point)

theorem chamberPairFrontier_active
    (trails : ChamberSlicedTrails paths occupied words parts)
    (schedule : ChamberPairSchedule hL none parts jobs)
    (job : ChamberZeroAxialPiece A d root) (hj : job ∈ jobs) :
    ∃ residual : Fin 4 → ChamberSlicePoint U d, ∀ e ∈ job.val.word, e ∉ occupied →
      ∃ i, e ∈ paths.word (residual i) := by
  obtain ⟨p,q,hp,hq,cover⟩ := schedule.job_sources job hj
  have pm : p ∈ parts := hp.resolve_left (by simp)
  have qm : q ∈ parts := hq.resolve_left (by simp)
  obtain ⟨a,b,first⟩ := trails.piece_excess pm
  obtain ⟨c,f,last⟩ := trails.piece_excess qm
  refine ⟨![a,b,c,f],?_⟩
  intro e he outside
  rcases cover e he with left | right
  · rcases first e left outside with x | y
    · exact ⟨0,x⟩
    · exact ⟨1,y⟩
  · rcases last e right outside with x | y
    · exact ⟨2,x⟩
    · exact ⟨3,y⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPairFrontier

-- P1 SOURCE PaperA.RelayChamberPairPrefixes block
/-
module

public import PaperA.RelayChamberPairedPieces

/-! At a job boundary the pairing scan has consumed an initial segment
of its inputs. At most one of those inputs is still buffered. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay

variable {L : ℕ} [NeZero L] {A : Finset (Bond L)} {d : Axis} {root : Vertex L}

def chamberPendingBits (held : Option (ChamberRootedPiece A d root)) : Bits (Bond L) :=
  (held.map (fun p => walkBits p.word)).getD 0

theorem ChamberPairSchedule.prefix_bits {hL : 5 ≤ L}
    {initial : Option (ChamberRootedPiece A d root)} {pieces : List (ChamberRootedPiece A d root)}
    {jobs : List (ChamberZeroAxialPiece A d root)} (schedule : ChamberPairSchedule hL initial pieces jobs) (n : ℕ) :
    ∃ (k : ℕ) (held : Option (ChamberRootedPiece A d root)), k ≤ pieces.length ∧
      (∀ p, held = some p → initial = some p ∨ p ∈ pieces.take k) ∧
      (((jobs.take n).map (fun p => walkBits p.val.word)).sum + chamberPendingBits held) =
        chamberPendingBits initial + ((pieces.take k).map (fun p => walkBits p.word)).sum := by
  induction schedule generalizing n with
  | done =>
    exact ⟨0,none,by simp,by simp,by simp [chamberPendingBits]⟩
  | @zero initial p pieces jobs hz tail ih =>
    cases n with
    | zero => exact ⟨0,initial,by simp,fun _ h => .inl h,by simp⟩
    | succ n =>
      obtain ⟨k,held,small,source,eq⟩ := ih n
      refine ⟨k+1,held,by simpa using Nat.succ_le_succ small,?_,?_⟩
      · intro q hq
        exact (source q hq).imp id (fun hm => List.mem_cons_of_mem _ hm)
      · simp only [List.take_succ_cons,List.map_cons,List.sum_cons]
        calc
          _ = walkBits p.word + (((jobs.take n).map (fun p => walkBits p.val.word)).sum + chamberPendingBits held) := by abel
          _ = _ := by rw [eq]; abel
  | @hold p pieces jobs tail ih =>
    obtain ⟨k,held,small,source,eq⟩ := ih n
    refine ⟨k+1,held,by simpa using Nat.succ_le_succ small,?_,?_⟩
    · intro q hq
      rcases source q hq with someEq | mem
      · cases someEq
        exact .inr List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ mem)
    · simpa only [chamberPendingBits,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
        List.take_succ_cons,List.map_cons,List.sum_cons,zero_add] using eq
  | @pair p q pieces jobs hp hq tail ih =>
    cases n with
    | zero => exact ⟨0,some p,by simp,fun _ h => .inl h,by simp⟩
    | succ n =>
      obtain ⟨k,held,small,source,eq⟩ := ih n
      refine ⟨k+1,held,by simpa using Nat.succ_le_succ small,?_,?_⟩
      · intro b hb
        exact (source b hb).elim (fun no => nomatch no) (fun hm => .inr (List.mem_cons_of_mem _ hm))
      · simp only [List.take_succ_cons,List.map_cons,List.sum_cons,chamberPairZeroAxial_bits hL p q hp hq,
          chamberPendingBits,Option.map_some,Option.getD_some]
        change (walkBits p.word+walkBits q.word+((jobs.take n).map (fun p => walkBits p.val.word)).sum) +
          chamberPendingBits held = _
        rw [add_assoc,eq]
        simp only [chamberPendingBits,Option.map_none,Option.getD_none,zero_add]
        abel

theorem ChamberPairSchedule.job_sources {hL : 5 ≤ L}
    {initial : Option (ChamberRootedPiece A d root)} {pieces : List (ChamberRootedPiece A d root)}
    {jobs : List (ChamberZeroAxialPiece A d root)} (schedule : ChamberPairSchedule hL initial pieces jobs)
    (j : ChamberZeroAxialPiece A d root) (hj : j ∈ jobs) :
    ∃ p q : ChamberRootedPiece A d root, (initial = some p ∨ p ∈ pieces) ∧ (initial = some q ∨ q ∈ pieces) ∧
      ∀ e ∈ j.val.word, e ∈ p.word ∨ e ∈ q.word := by
  induction schedule with
  | done => simp at hj
  | @zero initial p pieces jobs hz tail ih =>
    rcases List.mem_cons.mp hj with eq | hj
    · subst j
      exact ⟨p,p,.inr List.mem_cons_self,.inr List.mem_cons_self,fun _ he => .inl he⟩
    · obtain ⟨a,b,ha,hb,cover⟩ := ih hj
      exact ⟨a,b,ha.imp id (List.mem_cons_of_mem _),hb.imp id (List.mem_cons_of_mem _),cover⟩
  | @hold p pieces jobs tail ih =>
    obtain ⟨a,b,ha,hb,cover⟩ := ih hj
    have lift {q : ChamberRootedPiece A d root} (h : some p = some q ∨ q ∈ pieces) : q ∈ p::pieces := by
      rcases h with eq | hm
      · cases eq
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hm
    exact ⟨a,b,.inr (lift ha),.inr (lift hb),cover⟩
  | @pair p q pieces jobs hp hq tail ih =>
    rcases List.mem_cons.mp hj with eq | hj
    · subst j
      refine ⟨p,q,.inl rfl,.inr List.mem_cons_self,?_⟩
      intro e he
      unfold chamberPairZeroAxial at he
      split at he <;> simpa only [List.mem_append,List.mem_reverse] using he
    · obtain ⟨a,b,ha,hb,cover⟩ := ih hj
      have lift {p : ChamberRootedPiece A d root} (h : (none : Option _) = some p ∨ p ∈ pieces) : p ∈ q::pieces :=
        h.elim (fun no => nomatch no) (List.mem_cons_of_mem _)
      exact ⟨a,b,.inr (lift ha),.inr (lift hb),cover⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPairPrefixes

-- P1 SOURCE PaperA.RelayChamberPairedPieces block
/-
module

public import PaperA.RelayChamberRootedPieces

/-! Execute zero-winding pieces immediately, and keep the first nonzero
piece until the next nonzero piece. Reversing the second piece when
necessary cancels its winding and preserves its binary edge chain. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay

variable {L : ℕ} [NeZero L] {A : Finset (Bond L)} {d : Axis} {root : Vertex L}

abbrev ChamberZeroAxialPiece (A : Finset (Bond L)) (d : Axis) (root : Vertex L) :=
  {p : ChamberRootedPiece A d root // p.wind d = 0}

def chamberPairZeroAxial (hL : 5 ≤ L) (p q : ChamberRootedPiece A d root)
    (hp : p.wind d ≠ 0) (hq : q.wind d ≠ 0) : ChamberZeroAxialPiece A d root := by
  by_cases same : p.wind d = q.wind d
  · have zero : (p.wind + -q.wind) d = 0 := by simp [same]
    exact ⟨⟨p.word++q.word.reverse,p.wind + -q.wind,p.walk.append (q.walk.reverse hL),Or.inr (Or.inl zero)⟩,zero⟩
  · have zero : (p.wind+q.wind) d = 0 := by
      have a := p.axial
      have b := q.axial
      simp only [Pi.add_apply]
      omega
    exact ⟨⟨p.word++q.word,p.wind+q.wind,p.walk.append q.walk,Or.inr (Or.inl zero)⟩,zero⟩

theorem chamberPairZeroAxial_bits (hL : 5 ≤ L) (p q : ChamberRootedPiece A d root)
    (hp : p.wind d ≠ 0) (hq : q.wind d ≠ 0) :
    walkBits (chamberPairZeroAxial hL p q hp hq).val.word = walkBits p.word + walkBits q.word := by
  unfold chamberPairZeroAxial
  split <;> simp only [walkBits_append,walkBits_reverse]

theorem chamberPairZeroAxial_length (hL : 5 ≤ L) (p q : ChamberRootedPiece A d root)
    (hp : p.wind d ≠ 0) (hq : q.wind d ≠ 0) :
    (chamberPairZeroAxial hL p q hp hq).val.word.length = p.word.length+q.word.length := by
  unfold chamberPairZeroAxial
  split <;> simp only [List.length_append,List.length_reverse]

inductive ChamberPairSchedule (hL : 5 ≤ L) :
    Option (ChamberRootedPiece A d root) → List (ChamberRootedPiece A d root) →
    List (ChamberZeroAxialPiece A d root) → Prop
  | done : ChamberPairSchedule hL none [] []
  | zero {pending p pieces jobs} (hz : p.wind d = 0) :
      ChamberPairSchedule hL pending pieces jobs →
      ChamberPairSchedule hL pending (p::pieces) (⟨p,hz⟩::jobs)
  | hold {p pieces jobs} : ChamberPairSchedule hL (some p) pieces jobs →
      ChamberPairSchedule hL none (p::pieces) jobs
  | pair {p q pieces jobs} (hp : p.wind d ≠ 0) (hq : q.wind d ≠ 0) :
      ChamberPairSchedule hL none pieces jobs →
      ChamberPairSchedule hL (some p) (q::pieces) (chamberPairZeroAxial hL p q hp hq::jobs)

theorem chamberPairSchedule_exists (hL : 5 ≤ L) (pending : Option (ChamberRootedPiece A d root))
    (pieces : List (ChamberRootedPiece A d root)) (valid : ∀ p, pending = some p → p.wind d ≠ 0)
    (parity : Even (pieces.countP (fun p => p.wind d ≠ 0) + (if pending.isSome then 1 else 0))) :
    ∃ jobs, ChamberPairSchedule hL pending pieces jobs := by
  induction pieces generalizing pending with
  | nil =>
    cases pending with
    | none => exact ⟨[],.done⟩
    | some p => simp at parity
  | cons p pieces ih =>
    by_cases zero : p.wind d = 0
    · obtain ⟨jobs,schedule⟩ := ih pending valid (by simpa [List.countP_cons,zero] using parity)
      exact ⟨⟨p,zero⟩::jobs,.zero zero schedule⟩
    · cases pending with
      | none =>
        obtain ⟨jobs,schedule⟩ := ih (some p) (by intro q h; cases h; exact zero)
          (by simpa [List.countP_cons,zero,Nat.add_comm] using parity)
        exact ⟨jobs,.hold schedule⟩
      | some q =>
        have evenRest : Even (pieces.countP (fun p => p.wind d ≠ 0)) := by
          rw [List.countP_cons,decide_eq_true zero] at parity
          simp only [ite_true,Option.isSome_some,even_iff_two_dvd] at parity ⊢
          omega
        obtain ⟨jobs,schedule⟩ := ih none (by simp) (by simpa using evenRest)
        exact ⟨_,.pair (valid q rfl) zero schedule⟩

theorem ChamberPairSchedule.bits {hL : 5 ≤ L} {pending : Option (ChamberRootedPiece A d root)}
    {pieces : List (ChamberRootedPiece A d root)} {jobs : List (ChamberZeroAxialPiece A d root)}
    (schedule : ChamberPairSchedule hL pending pieces jobs) :
    (jobs.map (fun p => walkBits p.val.word)).sum =
      (pending.map (fun p => walkBits p.word)).getD 0 + (pieces.map (fun p => walkBits p.word)).sum := by
  induction schedule with
  | done => simp
  | zero _ _ ih => simp only [List.map_cons,List.sum_cons,ih]; abel
  | hold _ ih => simpa only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,
      zero_add,List.map_cons,List.sum_cons] using ih
  | pair hp hq _ ih =>
    simp only [List.map_cons,List.sum_cons,chamberPairZeroAxial_bits hL _ _ hp hq,ih,
      Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,zero_add,add_assoc]

theorem ChamberPairSchedule.length_sum {hL : 5 ≤ L} {pending : Option (ChamberRootedPiece A d root)}
    {pieces : List (ChamberRootedPiece A d root)} {jobs : List (ChamberZeroAxialPiece A d root)}
    (schedule : ChamberPairSchedule hL pending pieces jobs) :
    (jobs.map (fun p => p.val.word.length)).sum =
      (pending.map (fun p => p.word.length)).getD 0 + (pieces.map (fun p => p.word.length)).sum := by
  induction schedule with
  | done => simp
  | zero _ _ ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  | hold _ ih => simpa only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,
      zero_add,List.map_cons,List.sum_cons] using ih
  | pair hp hq _ ih =>
    simp only [List.map_cons,List.sum_cons,chamberPairZeroAxial_length hL _ _ hp hq,ih,
      Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,zero_add,add_assoc]

theorem chamberSliceCut_zeroAxialJobs (hL : 5 ≤ L) {S : ℕ} {U : Set (Vertex L)}
    (paths : ChamberSliceRootPaths A U d root S)
    (inside : ∀ e ∈ A, (graph L).src e ∈ U ∧ (graph L).dst e ∈ U)
    {u : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ}
    (cut : ChamberSliceCut A d u u word δ) (atSlice : u d = 0 ∧ u ∈ U) (evenWind : (δ d : Bit) = 0) :
    ∃ (pieces : List (ChamberRootedPiece A d root)) (jobs : List (ChamberZeroAxialPiece A d root)),
      ChamberPairSchedule hL none pieces jobs ∧ (jobs.map (fun p => walkBits p.val.word)).sum = walkBits word ∧
      (jobs.map (fun p => p.val.word.length)).sum ≤ word.length + pieces.length*(2*S) := by
  obtain ⟨pieces,bits,parity,len⟩ := chamberSliceCut_rooted_even hL paths inside cut atSlice evenWind
  obtain ⟨jobs,schedule⟩ := chamberPairSchedule_exists hL none pieces (by simp) (by simpa using parity)
  refine ⟨pieces,jobs,schedule,by simpa [bits] using schedule.bits,?_⟩
  rw [schedule.length_sum]
  simpa only [Option.map_none,Option.getD_none,zero_add] using len

private theorem chamberSheetBondWalk_transverse {u v : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ}
    (walk : SheetBondWalk A u v word δ) (i : Axis) (s : Vertex L → ℤ)
    (step : ∀ e ∈ A, ∀ ⦃a b⦄, OrientedEnds (graph L) e a b → bondSheetJump e a i = s b-s a) :
    δ i = s v-s u := by
  induction walk with
  | nil => simp
  | cons mem ends _ ih => simp only [Pi.add_apply,step _ mem ends,ih]; ring

theorem chamberZeroAxialPiece_zeroWinding (p : ChamberZeroAxialPiece A d root)
    (s : Axis → Vertex L → ℤ) (step : ∀ i ≠ d, ∀ e ∈ A, ∀ ⦃a b⦄,
      OrientedEnds (graph L) e a b → bondSheetJump e a i = s i b-s i a) : p.val.wind = 0 := by
  funext i
  by_cases axial : i = d
  · subst i
    exact p.property
  · simpa only [sub_self,Pi.zero_apply] using chamberSheetBondWalk_transverse p.val.walk i (s i) (step i axial)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPairedPieces

-- P1 SOURCE PaperA.RelayChamberPhysicalBoxes block
/-
module

public import PaperA.RelayChamberLocalWords
public import PaperA.RelayChamberNativeBonds

/-! The previously placed native chambers are actual short cubical
boxes. Their internal bonds and filling faces are supported in those
boxes, including the chamber with the extended axial interval. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Relay.Marked PaperA.Relay.Scan PaperA.PauliQuotient

variable {L R : ℕ} [NeZero L]

omit [NeZero L] in
theorem pinchedChamberTop_le (d : Axis) (j : PinchedIndex L R) (i : Axis) :
    pinchedChamberTop d j i ≤ 4*R := by
  have tail : pinchedRemainder L R < 2*R+1 := Nat.mod_lt _ (by omega)
  have extra : pinchedExtension j ≤ 2*R := by
    unfold pinchedExtension
    split <;> omega
  unfold pinchedChamberTop
  split <;> omega

def pinchedNativeChamberBox (d : Axis) (room : 4*R+1 < L) (j : PinchedIndex L R) : Axis → Arc L :=
  fun i => ⟨((pinchedOffset d j i + tubeChannelOffset L R d i : ℕ) : Fin L),
    pinchedChamberTop d j i, (pinchedChamberTop_le d j i).trans_lt (by omega)⟩

theorem pinchedNativeChamberBox_room (d : Axis) (room : 4*R+1 < L) (j : PinchedIndex L R) (i : Axis) :
    (pinchedNativeChamberBox d room j i).width+1 < L :=
  (Nat.succ_le_succ (pinchedChamberTop_le d j i)).trans_lt room

theorem pinchedNativeChamberBox_vertex (hL : 5 ≤ L) (d : Axis) (room : 4*R+1 < L)
    (j : PinchedIndex L R) (v : RectVertex (pinchedChamberTop d j)) (i : Axis) :
    (pinchedNativeChamberBox d room j i).contains
      (pinchedNativeVertex hL d (by omega) ⟨j,v⟩ i) := by
  let x := pinchedNativeVertex hL d (by omega) ⟨j,v⟩ i
  let base := pinchedOffset d j i + tubeChannelOffset L R d i
  have xv : x.val = (v i).val+base := by
    rw [show x.val = _ from pinchedNativeVertex_val hL d (by omega) ⟨j,v⟩ i]
    change (v i).val+pinchedOffset d j i+tubeChannelOffset L R d i =
      (v i).val+(pinchedOffset d j i+tubeChannelOffset L R d i)
    exact Nat.add_assoc _ _ _
  have small : (v i).val+base < L := xv ▸ x.isLt
  have xEq : x = (((v i).val+base : ℕ) : Fin L) := by
    apply Fin.ext
    rw [xv,Fin.val_natCast,Nat.mod_eq_of_lt small]
  have vr : (v i).val < L := by omega
  change (x-(base : Fin L)).val ≤ pinchedChamberTop d j i
  rw [xEq,Nat.cast_add,add_sub_cancel_right,Fin.val_natCast,Nat.mod_eq_of_lt vr]
  exact Nat.lt_succ_iff.mp (v i).isLt

def pinchedNativeChamberEdges (hL : 5 ≤ L) (d : Axis) (room : 4*R+1 < L)
    (u v : BoxVertex R) (hv : (v d).val = 2*R) (j : PinchedIndex L R) : Finset (Bond L) :=
  Finset.univ.map ((pinchedLocal d u v j).edge.trans (pinchedNativeBond hL d (by omega) u v hv))

theorem pinchedNativeChamberEdges_inside (hL : 5 ≤ L) (d : Axis) (room : 4*R+1 < L)
    (u v : BoxVertex R) (hu : (u d).val = 0) (hv : (v d).val = 2*R)
    (same : ∀ i, i ≠ d → u i = v i) (j : PinchedIndex L R)
    (e : Bond L) (mem : e ∈ pinchedNativeChamberEdges hL d room u v hv j) :
    Inside (graph L) {x | ∀ i, (pinchedNativeChamberBox d room j i).contains (x i)} e := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp mem
  have ord := pinchedNativeBond_ends hL d (show 2*R+1 < L by omega) u v hu hv same
    (.inr ⟨j,a⟩)
  have left := pinchedNativeChamberBox_vertex hL d room j ((rectGraph (pinchedChamberTop d j)).src a)
  have right := pinchedNativeChamberBox_vertex hL d room j ((rectGraph (pinchedChamberTop d j)).dst a)
  change Inside (graph L) _ (pinchedNativeBond hL d (by omega) u v hv (.inr ⟨j,a⟩))
  rcases ord with ⟨s,t⟩ | ⟨s,t⟩
  · exact ⟨by rw [s]; exact left,by rw [t]; exact right⟩
  · exact ⟨by rw [s]; exact right,by rw [t]; exact left⟩

private theorem arc_contains_val_interval (A : Arc L) (nonwrap : A.start.val+A.width < L)
    {x : Fin L} (inside : A.contains x) : A.start.val ≤ x.val ∧ x.val ≤ A.start.val+A.width := by
  let t := (x-A.start).val
  have td : t ≤ A.width := inside
  have te : (t : Fin L) = x-A.start := Fin.cast_val_eq_self _
  have small : A.start.val+t < L := by omega
  have eq : x = ((A.start.val+t : ℕ) : Fin L) := by
    rw [Nat.cast_add,Fin.cast_val_eq_self,te,add_sub_cancel]
  have xv : x.val = A.start.val+t := by
    rw [eq,Fin.val_natCast,Nat.mod_eq_of_lt small]
  omega

private theorem pinched_chamber_axial_range (d : Axis) (room : 4*R+1 < L) (j : PinchedIndex L R)
    {x : Fin L} (inside : (pinchedNativeChamberBox d room j d).contains x) :
    j.val*(2*R+1) ≤ x.val ∧ x.val ≤ j.val*(2*R+1)+(2*R+pinchedExtension j) := by
  let A := pinchedNativeChamberBox d room j d
  have span := pinchedSpan j
  have start : A.start.val = j.val*(2*R+1) := by
    change (↑(pinchedOffset d j d + tubeChannelOffset L R d d) : Fin L).val = _
    simp only [pinchedOffset,tubeChannelOffset,ite_true,Nat.add_zero, Fin.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  have size : A.width = 2*R+pinchedExtension j := by simp [A,pinchedNativeChamberBox,pinchedChamberTop]
  have bound : A.start.val+A.width < L := by rw [start,size]; exact span
  simpa only [start,size] using arc_contains_val_interval A bound inside

theorem pinchedNativeChamberBoxes_disjoint (d : Axis) (room : 4*R+1 < L)
    {j k : PinchedIndex L R} (ne : j ≠ k) (w : Grid.Word L 4) :
    ¬ (insideWord (pinchedNativeChamberBox d room j) w ∧ insideWord (pinchedNativeChamberBox d room k) w) := by
  intro both
  let x := match tiles w d with
    | vertex y => y
    | edge y => y
  have point (q : PinchedIndex L R) (h : insideWord (pinchedNativeChamberBox d room q) w) :
      (pinchedNativeChamberBox d room q d).contains x := by
    have h' := (insideWord_fin4_iff_tiles _ _).mp h d
    cases ht : tiles w d with
    | vertex a => simpa [ht,x,insideTile] using h'
    | edge a =>
      simp only [ht,insideTile] at h'
      simp only [x,ht,Arc.contains]
      omega
  have aj := pinched_chamber_axial_range d room j (point j both.1)
  have ak := pinched_chamber_axial_range d room k (point k both.2)
  have impossible (p q : PinchedIndex L R) (lt : p < q)
      (high : x.val ≤ p.val*(2*R+1)+(2*R+pinchedExtension p))
      (low : q.val*(2*R+1) ≤ x.val) : False := by
    have lt' : p.val < q.val := lt
    have qn := q.isLt
    have short : pinchedExtension p = 0 := by
      have hn : p.val+1 ≠ pinchedChamberCount L R := by omega
      simp [pinchedExtension,hn]
    have sep := Nat.mul_le_mul_right (2*R+1) (Nat.succ_le_of_lt lt')
    rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul] at sep
    rw [short] at high
    omega
  rcases lt_or_gt_of_ne ne with jk | kj
  · exact impossible j k jk aj.2 ak.1
  · exact impossible k j kj ak.2 aj.1

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPhysicalBoxes

-- P1 SOURCE PaperA.RelayChamberPinchedChartWinding block
/-
module

public import PaperA.RelayChamberPinchedChart
public import PaperA.RelayChamberSourceLaw

/-! In the native pinched chart the axial winding bit is the bit on
the single closing cut. The identity survives station translation. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox
open PaperA.Relay.Current

variable {L R : ℕ} [NeZero L]

theorem chamberTranslateBond_zero (hL : 5 ≤ L) (e : Bond L) :
    translateBond hL (0 : Vertex L) e=e := by
  obtain ⟨⟨i,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
  change translateBond hL (0 : Vertex L) (bondOfAnchor hL i x)=bondOfAnchor hL i x
  rw [translateBond_ofAnchor]
  simp

theorem chamberPinchedChartEdge_zero (hL : 5 ≤ L) (d : Axis) (short : 2*R+1<L)
    (u v : BoxVertex R) (hv : (v d).val=2*R) :
    chamberPinchedChartEdge hL d short u v hv (0 : Vertex L)=pinchedNativeBond hL d short u v hv := by
  apply Function.Embedding.ext
  intro e
  exact chamberTranslateBond_zero hL _

theorem chamberPinchedNative_cutValue (hL : 5 ≤ L) (d : Axis) (short : 2*R+1<L)
    {u v : BoxVertex R} (hv : (v d).val=2*R) (hn : 0 < pinchedChamberCount L R)
    (e : PinchedBond (L := L) (R := R) d) :
    cutValue d (pinchedNativeBond hL d short u v hv e).val =
      if e = .inl (pinchedLast hn) then 1 else 0 := by
  rw [cutValue_eq_anchor hL]
  let a := bondAnchor (pinchedNativeBond hL d short u v hv e)
  have wrap : (a.2 a.1).val+1=L ↔ e = .inl (pinchedLast hn) :=
    pinchedNativeBond_wrap_iff hL d short hv hn e
  have endVal : ((-1 : Fin L).val)+1=L := by
    rw [Fin.val_neg,ite_eq_right (one_ne_zero_torus hL),Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<L)]
    omega
  have atCut : crossesLayer d (-1) (pinchedNativeBond hL d short u v hv e) ↔ e = .inl (pinchedLast hn) := by
    change (a.1=d ∧ a.2 d = -1) ↔ _
    constructor
    · rintro ⟨axis,loc⟩
      apply wrap.mp
      rw [axis,loc,endVal]
    · intro last
      have axis : a.1=d := by
        dsimp only [a]
        rw [pinchedNativeBond_anchor,last]
        rfl
      have val := wrap.mpr last
      rw [axis] at val
      exact ⟨axis,Fin.ext (by omega)⟩
  by_cases atEnd : e = .inl (pinchedLast hn)
  · rw [ite_eq_left (atCut.mpr atEnd),ite_eq_left atEnd]
  · rw [ite_eq_right (fun crosses => atEnd (atCut.mp crosses)),ite_eq_right atEnd]

theorem ChamberSourceChart.extend_edgeSupport {A : Finset (Bond L)} {V E : Type*} [Fintype E]
    {G : Graph V E} (C : ChamberSourceChart A G) (s : Bits E) :
    edgeSupport (C.extend s)=(affineSyndromeSupport s).map C.edgeEmbedding := by
  ext e
  constructor
  · intro hm
    have on : e ∈ A := by
      by_contra absent
      exact (mem_edgeSupport.mp hm) (C.extend_supported s e absent)
    let f := C.edge.symm ⟨e,on⟩
    have eq : C.edgeEmbedding f=e := congrArg Subtype.val (C.edge.apply_symm_apply ⟨e,on⟩)
    refine Finset.mem_map.mpr ⟨f,?_,eq⟩
    have nonzero := mem_edgeSupport.mp hm
    rw [← eq,C.extend_apply_edge] at nonzero
    simp [affineSyndromeSupport,nonzero]
  · intro hm
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hm
    rw [mem_edgeSupport,C.extend_apply_edge]
    exact (Finset.mem_filter.mp hf).2

theorem chamberPinchedChart_wind_unshifted (hL : 5 ≤ L) (d : Axis) (short : 2*R+1<L)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R) (ports : ∀ i, i≠d → u i=v i)
    (hn : 0 < pinchedChamberCount L R) (s : cycles (pinchedGraph (L := L) d u v) Finset.univ) :
    (chamberPinchedChart hL d short u v hu hv ports (0 : Vertex L)).wind d s=pinchedWind d u v hn s := by
  let C := chamberPinchedChart hL d short u v hu hv ports (0 : Vertex L)
  let last : PinchedBond (L := L) (R := R) d := .inl (pinchedLast hn)
  have mapped : C.edgeEmbedding=pinchedNativeBond hL d short u v hv :=
    chamberPinchedChartEdge_zero hL d short u v hv
  change h (C.extend s.val) d=s.val last
  calc
    _ = ∑ e : Bond L, C.extend s.val e * cutValue d e.val := by
      simp [h,edgeEncoding,Fintype.linearCombination_apply,winding,atom,map_sum,smul_eq_mul]
    _ = ∑ e : PinchedBond (L := L) (R := R) d, s.val e * (if e=last then 1 else 0) := by
      symm
      apply Fintype.sum_of_injective C.edgeEmbedding C.edgeEmbedding.injective
      · intro e outside
        have off : e ∉ Finset.univ.map (chamberPinchedChartEdge hL d short u v hv (0 : Vertex L)) := by
          intro on
          obtain ⟨a,_,eq⟩ := Finset.mem_map.mp on
          exact outside ⟨a,eq⟩
        rw [C.extend_supported s.val e off,zero_mul]
      · intro e
        rw [C.extend_apply_edge,mapped,chamberPinchedNative_cutValue hL d short hv hn]
    _ = _ := by simp

theorem chamberPinchedChart_wind (hL : 5 ≤ L) (d : Axis) (short : 2*R+1<L)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R) (ports : ∀ i, i≠d → u i=v i)
    (hn : 0 < pinchedChamberCount L R) (offset : Vertex L)
    (s : cycles (pinchedGraph (L := L) d u v) Finset.univ) :
    (chamberPinchedChart hL d short u v hu hv ports offset).wind d s=pinchedWind d u v hn s := by
  let C := chamberPinchedChart hL d short u v hu hv ports offset
  let C₀ := chamberPinchedChart hL d short u v hu hv ports (0 : Vertex L)
  have part : C.edgeEmbedding=C₀.edgeEmbedding.trans (translateBond hL offset).toEmbedding := by
    change chamberPinchedChartEdge hL d short u v hv offset =
      (chamberPinchedChartEdge hL d short u v hv (0 : Vertex L)).trans (translateBond hL offset).toEmbedding
    rw [chamberPinchedChartEdge_zero]
    rfl
  let X := edgeSupport (C₀.extend s.val)
  have transported : edgeSupport (C.extend s.val)=translated hL offset X := by
    change edgeSupport (C.extend s.val) = (edgeSupport (C₀.extend s.val)).map (translateBond hL offset).toEmbedding
    rw [C.extend_edgeSupport,C₀.extend_edgeSupport,Finset.map_map,part]
  have closed : (incident (graph L)).mulVecLin (edgeBits X)=0 := by
    rw [edgeBits_edgeSupport]
    exact (C₀.extend_even_iff _).mpr s.property.1
  change h (C.extend s.val) d=_
  calc
    _ = h (edgeBits (translated hL offset X)) d := by rw [← transported,edgeBits_edgeSupport]
    _ = h (edgeBits X) d := congrFun (winding_translate_even hL offset X closed) d
    _ = _ := by
      rw [edgeBits_edgeSupport]
      exact chamberPinchedChart_wind_unshifted hL d short hu hv ports hn s

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedChartWinding

-- P1 SOURCE PaperA.RelayChamberPinchedConditionalMeans block
/-
module

public import PaperA.RelayChamberPinchedLabelComparison

/-! Conditional means on finite syndrome labels have the exact
orthogonal decomposition needed for the signed norm readout. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay PaperA.Relay.Scan

section Finite
variable {S T : Type*} [Fintype S]

def chamberFiniteLabelMean (π : S → ℝ) (label : S → T) (f : S → ℝ) (t : T) : ℝ :=
  let fiber := Finset.univ.filter (fun s => label s=t)
  (∑ s ∈ fiber, π s*f s)/(∑ s ∈ fiber, π s)

theorem chamberFiniteLabelMean_residual (π : S → ℝ) (nonneg : ∀ s, 0≤π s)
    (label : S → T) (f : S → ℝ) (t : T) :
    (∑ s ∈ Finset.univ.filter (fun s => label s=t), π s*(f s-chamberFiniteLabelMean π label f t))=0 := by
  let fiber := Finset.univ.filter (fun s => label s=t)
  let total := ∑ s ∈ fiber, π s
  let numerator := ∑ s ∈ fiber, π s*f s
  change (∑ s ∈ fiber, π s*(f s-(numerator/total)))=0
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul]
  change numerator-total*(numerator/total)=0
  by_cases zero : total=0
  · have zeroAt (s : S) (mem : s ∈ fiber) : π s=0 :=
      le_antisymm ((Finset.single_le_sum (fun z _ => nonneg z) mem).trans_eq zero) (nonneg s)
    have numZero : numerator=0 := Finset.sum_eq_zero fun s hs => by rw [zeroAt s hs,zero_mul]
    rw [zero,numZero]
    simp
  · rw [mul_comm total,div_mul_cancel₀ _ zero,sub_self]

variable [Fintype T]

theorem chamberFiniteLabel_sum (label : S → T) (g : S → ℝ) :
    (∑ s, g s) = ∑ t : T, ∑ s ∈ Finset.univ.filter (fun s => label s=t), g s := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp

theorem chamberFiniteLabelMean_norm_split (π : S → ℝ) (nonneg : ∀ s, 0≤π s)
    (label : S → T) (f : S → ℝ) :
    let m s := chamberFiniteLabelMean π label f (label s)
    (∑ s, π s*(f s)^2)=(∑ s, π s*(m s)^2)+∑ s, π s*(f s-m s)^2 := by
  intro m
  have cross : (∑ s, π s*(f s-m s)*m s)=0 := by
    rw [chamberFiniteLabel_sum label]
    apply Finset.sum_eq_zero
    intro t _
    have on (s : S) (mem : s ∈ Finset.univ.filter (fun s => label s=t)) :
        m s=chamberFiniteLabelMean π label f t := by
      dsimp only [m]
      rw [(Finset.mem_filter.mp mem).2]
    calc
      _ = ∑ s ∈ Finset.univ.filter (fun s => label s=t),
          π s*(f s-chamberFiniteLabelMean π label f t)*chamberFiniteLabelMean π label f t := by
        exact Finset.sum_congr rfl fun s mem => by rw [on s mem]
      _ = _ := by
        rw [← Finset.sum_mul,chamberFiniteLabelMean_residual π nonneg label f t,zero_mul]
  calc
    _ = (∑ s, π s*(m s)^2) + (∑ s, π s*(f s-m s)^2) + 2*(∑ s, π s*(f s-m s)*m s) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [cross,mul_zero,add_zero]
end Finite

variable {L R : ℕ} [NeZero L] {d station : Axis}
variable (P : ChamberPinchedPair L R d station)

def ChamberPinchedPair.observable (hL : 5 ≤ L) (kind : PauliKind) (s : Syndrome (L := L)) :
    PhysicalSector L × ChamberTubeLabel L :=
  let p := physicalSectorsEquiv.symm s
  match kind with
  | .z => (p.2,P.label hL p.1)
  | .x => (p.1,P.label hL p.2)

theorem ChamberPinchedPair.observable_readout (hL : 5 ≤ L) (kind : PauliKind)
    (s other : PhysicalSector L) :
    P.observable hL kind (syndromeWithActiveMask kind s other)=(other,P.label hL s) := by
  cases kind <;> simp [ChamberPinchedPair.observable,syndromeWithActiveMask]

def ChamberPinchedPair.conditionalMean (hL : 5 ≤ L) (kind : PauliKind) (w : ℝ)
    (f : Syndrome (L := L) → ℝ) (s : Syndrome (L := L)) : ℝ :=
  chamberFiniteLabelMean (syndromeGibbsWeight (fun _ => w) (fun _ => w)) (P.observable hL kind) f
    (P.observable hL kind s)

theorem ChamberPinchedPair.conditionalMean_readout (hL : 5 ≤ L) (kind : PauliKind) (w : ℝ)
    (f : Syndrome (L := L) → ℝ) (s other : PhysicalSector L) :
    P.conditionalMean hL kind w f (syndromeWithActiveMask kind s other) =
      chamberFiniteLabelMean (syndromeGibbsWeight (fun _ => w) (fun _ => w)) (P.observable hL kind) f
        (other,P.label hL s) := by
  unfold ChamberPinchedPair.conditionalMean
  rw [P.observable_readout]

theorem ChamberPinchedPair.conditionalMean_norm_split (hL : 5 ≤ L) (kind : PauliKind) (w : ℝ)
    (f : Syndrome (L := L) → ℝ) :
    let π := syndromeGibbsWeight (fun _ => w) (fun _ => w)
    let m := P.conditionalMean hL kind w f
    (∑ s, π s*(f s)^2)=(∑ s, π s*(m s)^2)+∑ s, π s*(f s-m s)^2 := by
  intro π m
  apply chamberFiniteLabelMean_norm_split π _ (P.observable hL kind) f
  intro s
  unfold π syndromeGibbsWeight ThermalFrame.gibbsWeight
  exact div_nonneg (Real.exp_pos _).le (syndromePartitionFunction_pos _ _).le

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedConditionalMeans

-- P1 SOURCE PaperA.RelayChamberPinchedPieceMask block
/-
module

public import PaperA.RelayChamberExpandedArc
public import PaperA.RelayChamberReferenceAttachment

/-! One lifted chunk in the pair cylinder closes with the occupied
pinched reference and two fixed slice attachments inside a short box. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.IntCast Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Marked

variable {L R : ℕ} [NeZero L]

theorem chamberPinchedChunk_build_mask (hL : 5 ≤ L) (d : Axis) (room : 10*R+2 < L) (B : Axis → Arc L)
    (transverse : ∀ i ≠ d, (B i).width ≤ 10*R+1)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R)
    (same : ∀ i, i ≠ d → u i = v i) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω)
    (referenceBonds : ω.map (pinchedNativeBond hL d (by omega) u v hv) ⊆ chamberPairCylinderBonds d B)
    (referenceAnchors : ∀ k, (pinchedNativeAnchorData hL d (by omega) hu hv same W k).point ∈ chamberPairCylinder d B)
    {x y : ChamberIntegerVertex} {piece : List (Bond L)} (walk : ChamberIntegerWalk L x y piece)
    (short : piece.length≤R) (s : ℕ) (sR : s ≤ R) (rise : y d=x d+(s : ℤ))
    (inPair : ∀ e ∈ piece, e ∈ chamberPairCylinderBonds d B)
    (atX : chamberProjectInteger L x ∈ chamberPairCylinder d B)
    (atY : chamberProjectInteger L y ∈ chamberPairCylinder d B) :
    let k := chamberIntegerResidue L (x d)
    let k' : Fin L := ((k.val+s : ℕ) : Fin L)
    let p := (pinchedNativeAnchorData hL d (by omega) hu hv same W k).point
    let q := (pinchedNativeAnchorData hL d (by omega) hu hv same W k').point
    let first : ChamberSliceAttachment d B (chamberProjectInteger L x) p :=
      chamberPairCylinder_attachment hL d B atX (referenceAnchors k)
        (pinchedNativeAnchorData hL d (by omega) hu hv same W k).level.symm
    let last : ChamberSliceAttachment d B (chamberProjectInteger L y) q :=
      chamberPairCylinder_attachment hL d B atY (referenceAnchors k') (by
        change chamberIntegerResidue L (y d) = q d
        rw [rise]
        exact (chamberFin_intCast_addNat (x d) s).trans
          (pinchedNativeAnchorData hL d (by omega) hu hv same W k').level.symm)
    ∃ (box : Axis → Arc L) (M : Finset (Bond L)),
      (∀ i, (box i).width ≤ 10*R+1) ∧ (∀ i, (box i).width+1 < L) ∧
      even (graph L) (edgeBits M) ∧ (∀ e ∈ M, Inside (graph L) {z | ∀ i, (box i).contains (z i)} e) ∧
      (∀ i ≠ d, box i=B i) ∧ edgeBits M = walkBits piece + walkBits first.word + walkBits last.word +
        (pinchedNativeReferenceBits hL d (by omega) hu hv same W (x d) +
          pinchedNativeReferenceBits hL d (by omega) hu hv same W (y d)) := by
  intro k k' p q first last
  have room' : 8*R+2<L := by omega
  let j := pinchedAxialIndex (R := R) hn k
  let A := pinchedReferenceWindowBox d room' j d
  have wA : A.width ≤ 8*R+1 := pinchedReferenceWindowBox_width d room' j d
  have padRoom : A.width+2*R<L := by omega
  let outer := chamberExpandedArc A R padRoom
  let box : Axis → Arc L := fun i => if i=d then outer else B i
  have width (i : Axis) : (box i).width ≤ 10*R+1 := by
    by_cases axis : i=d
    · simp only [box,axis,ite_true]
      change A.width+2*R ≤ _
      omega
    · simpa only [box,axis,ite_false] using transverse i axis
  have kA : A.contains k := by
    have fits : j.val*(2*R+1) ≤ k.val ∧ k.val ≤ j.val*(2*R+1)+(2*R+pinchedExtension j) :=
      pinchedAxialIndex_contains hn k
    have eq : A.start = ((j.val*(2*R+1) : ℕ) : Fin L) := by simp [A,pinchedReferenceWindowBox]
    change (k-A.start).val ≤ A.width
    rw [eq,← Fin.cast_val_eq_self k,← Arc.cast_diff fits.1,Fin.val_natCast]
    apply (Nat.mod_le _ _).trans
    change k.val-j.val*(2*R+1) ≤ (pinchedReferenceWindowBox d room' j d).width
    rw [pinchedReferenceWindowBox,ite_eq_left rfl]
    change _ ≤ pinchedChamberTop d j d+1+pinchedChamberTop d (pinchedNext j) d
    simp only [pinchedChamberTop,ite_true]
    omega
  have k'val : chamberIntegerResidue L (y d) = k' := by
    rw [rise]
    exact chamberFin_intCast_addNat (x d) s
  have kOuter : outer.contains (chamberProjectInteger L x d) :=
    chamberExpandedArc_contains_move A R padRoom kA 0 (Nat.zero_le _) (.inl (by change k=k+(0 : Fin L); simp))
  have k'Outer : outer.contains (chamberProjectInteger L y d) :=
    chamberExpandedArc_contains_integer A R padRoom kA (by rw [rise]; omega)
  obtain ⟨ref,refWord,refWalk,refInside⟩ := pinchedNativeReference_between_anchors hL d room' hu hv same W k s sR
  have intoBox (e : Bond L) (mem : e ∈ chamberPairCylinderBonds d B) (a : outer.contains ((graph L).src e d))
      (b : outer.contains ((graph L).dst e d)) : Inside (graph L) {z | ∀ i, (box i).contains (z i)} e := by
    obtain ⟨p,q⟩ := chamberPairCylinder_bond_endpoints d B e mem
    constructor
    · intro i
      by_cases axis : i=d
      · subst i; simpa only [box,ite_true] using a
      · simpa only [box,axis,ite_false] using p i axis
    · intro i
      by_cases axis : i=d
      · subst i; simpa only [box,ite_true] using b
      · simpa only [box,axis,ite_false] using q i axis
  have allFit : ∀ l ∈ [piece,ref,first.word,last.word], ∀ e ∈ l,
      Inside (graph L) {z | ∀ i, (box i).contains (z i)} e := by
    intro l mem e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · have h := walk.bonds_inside_expanded_axis A R padRoom d kA short e he
      exact intoBox e (inPair e he) h.1 h.2
    · have fit := refInside e he
      exact intoBox e (referenceBonds fit.1)
        (chamberExpandedArc_contains_move A R padRoom (fit.2.1 d) 0 (Nat.zero_le _) (.inl (by simp)))
        (chamberExpandedArc_contains_move A R padRoom (fit.2.2 d) 0 (Nat.zero_le _) (.inl (by simp)))
    · exact first.inside_box outer kOuter e he
    · exact last.inside_box outer k'Outer e he
  let M := edgeSupport (walkBits piece + walkBits first.word + walkBits last.word + walkBits ref)
  have info := chamberBridgeClosedPiece_mask box piece ref first.word last.word walk.to_bondWalk refWalk
    first.walk last.walk allFit
  have rail : pinchedNativeReferenceBits hL d (by omega) hu hv same W (x d) +
      pinchedNativeReferenceBits hL d (by omega) hu hv same W (y d) = walkBits ref := by
    rw [rise, pinchedNativeReferenceBits_near hL d room' hu hv same W (x d) s sR,← rise,k'val,← refWord]
  exact ⟨box,M,width,fun i => (Nat.succ_le_succ (width i)).trans_lt room,
    info.1,info.2.1,fun i hi => by simp [box,hi],by rw [rail]; exact info.2.2⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedPieceMask

-- P1 SOURCE PaperA.RelayChamberPinchedWords block
/-
module

public import PaperA.RelayChamberPairCosts

/-! Specialize the box scan and its two-copy cost to the actual chambers
of the pinched construction, including the longer last chamber. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Scan PaperA.Relay.Exchange PaperA.Relay.Density PaperA.Relay.Marked

variable {L R : ℕ} [NeZero L]

theorem pinchedChamberNativeWord_spec (hL : 5 ≤ L) (d : Axis) (room : 4*R+1 < L)
    (u v : BoxVertex R) (hu : (u d).val = 0) (hv : (v d).val = 2*R)
    (same : ∀ i, i ≠ d → u i = v i) (j : PinchedIndex L R) (E : Finset (Bond L))
    (closed : even (graph L) (edgeBits E)) (inside : E ⊆ pinchedNativeChamberEdges hL d room u v hv j) :
    let B := pinchedNativeChamberBox d room j
    let word := chamberLocalNativeWord B E closed
    faceWordMask word = E ∧ word.length ≤ 64*L^4*R ∧
      (∀ k, (faceWordMask (word.take k) \ E).card ≤ 96*R) ∧
      ∀ k, (faceWordTwoChain hL (word.take k)).val ∈ localChains B 2 := by
  intro B word
  have localBond : ∀ e ∈ E, Inside (graph L) {x | ∀ i, (B i).contains (x i)} e :=
    fun e he => pinchedNativeChamberEdges_inside hL d room u v hu hv same j e (inside he)
  have cap (i : Axis) : (B i).width ≤ 4*R := pinchedChamberTop_le d j i
  have free := pinchedNativeChamberBox_room d room j
  refine ⟨chamberLocalNativeWord_fills hL B E closed free localBond,?_,?_,
    chamberLocalNativeWord_prefix_in_box hL B E closed free localBond⟩
  · have card : E.card ≤ 4*L^4 := (Finset.card_le_univ E).trans_eq (bond_card hL)
    calc
      word.length ≤ E.card*(4*(4*R)) := chamberLocalNativeWord_length hL B E closed free localBond _ cap
      _ ≤ (4*L^4)*(4*(4*R)) := Nat.mul_le_mul_right _ card
      _ = 64*L^4*R := by ring
  · intro k
    have bound := chamberLocalNativeWord_prefix_outside hL B E closed free localBond _ cap k
    rw [← Nat.mul_assoc] at bound
    exact bound

theorem pinchedChamberPairLocalSlot_weight_lower (hL : 5 ≤ L) (d : Axis) (room : 4*R+1 < L)
    (u v : BoxVertex R) (hu : (u d).val = 0) (hv : (v d).val = 2*R)
    (same : ∀ i, i ≠ d → u i = v i) (j : PinchedIndex L R) {w : ℝ} (hw : 0 ≤ w)
    (X Y : Finset (Bond L)) (boundary : (incident (graph L)).mulVecLin (edgeBits X) =
      (incident (graph L)).mulVecLin (edgeBits Y))
    (inside : X ∆ Y ⊆ pinchedNativeChamberEdges hL d room u v hv j) (slot : ℕ) :
    Real.exp (-192*w*(R : ℝ))*pairWeight w (X,Y) ≤
      pairWeight w (toggle (chamberLocalPrefixMask (pinchedNativeChamberBox d room j) slot) (X,Y)) := by
  have h := chamberPairLocalSlot_weight_lower hL (pinchedNativeChamberBox d room j)
    (pinchedNativeChamberBox_room d room j) (4*R) (pinchedChamberTop_le d j) hw X Y boundary
    (fun e he => pinchedNativeChamberEdges_inside hL d room u v hu hv same j e (inside he)) slot
  push_cast at h
  convert h using 3
  ring

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedWords

-- P1 SOURCE PaperA.RelayChamberPositivePaths block
/-
module

public import PaperA.WeightedPaths
public import Mathlib.Tactic

/-! Two-copy path comparison for a finite nonnegative probability law.
A fixed-slot permutation may depend on the pair, as required by the
chamber word chosen from the symmetric difference. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators

variable {T A : Type*} [Fintype T] [Fintype A]

omit [Fintype A] in
theorem chamber_variance_pair_identity (μ : T → ℝ) (mass : ∑ x, μ x = 1) (f : T → ℝ) :
    (∑ p : T × T, (μ p.1*μ p.2)*(f p.2-f p.1)^2) =
      2*((∑ x, μ x*f x^2)-(∑ x, μ x*f x)^2) := by
  rw [Fintype.sum_prod_type]
  have expand (x y : T) :
      (μ x*μ y)*(f y-f x)^2 = μ x*(μ y*f y^2) + (μ x*f x^2)*μ y -
        (2*(μ x*f x))*(μ y*f y) := by ring
  simp_rw [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    mass, mul_one, ← Finset.sum_mul, mass, one_mul]
  rw [show (∑ x, 2 * (μ x * f x)) = 2 * (∑ x, μ x * f x) by rw [Finset.mul_sum]]
  ring

theorem chamberPositivePairVariance (μ : T → ℝ) (μnonneg : ∀ x, 0 ≤ μ x) (mass : ∑ x, μ x = 1)
    (jump : T → A → T) (path : ℕ → Equiv.Perm (T × T)) (N : ℕ) (H : ℝ)
    (start : ∀ p : T × T, μ p.1*μ p.2 > 0 → (path 0 p).1 = p.1)
    (finish : ∀ p : T × T, μ p.1*μ p.2 > 0 → (path N p).1 = p.2)
    (step : ∀ k < N, ∀ p : T × T, μ p.1*μ p.2 > 0 →
      (path (k+1) p).1 = (path k p).1 ∨ ∃ a : A, (path (k+1) p).1 = jump (path k p).1 a)
    (density : ∀ k < N, ∀ p : T × T, μ p.1*μ p.2 ≤ H*(μ (path k p).1*μ (path k p).2))
    (f : T → ℝ) :
    (∑ x, μ x*f x^2)-(∑ x, μ x*f x)^2 ≤
      ((N : ℝ)^2*H/2) * ∑ x, μ x * ∑ a, (f (jump x a)-f x)^2 := by
  let pair (p : T × T) := μ p.1*μ p.2
  let energy (x : T) := ∑ a, (f (jump x a)-f x)^2
  have enonneg (x : T) : 0 ≤ energy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have step_le (p : T × T) (pos : 0 < pair p) (k : ℕ) (hk : k ∈ Finset.range N) :
      (f (path (k+1) p).1 - f (path k p).1)^2 ≤ energy (path k p).1 := by
    rcases step k (Finset.mem_range.mp hk) p pos with idle | ⟨a,move⟩
    · simpa only [idle,sub_self,zero_pow (by decide : 2 ≠ 0)] using enonneg (path k p).1
    · rw [move]
      exact Finset.single_le_sum (f := fun b => (f (jump (path k p).1 b)-f (path k p).1)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have paths (p : T × T) : pair p * (f p.2-f p.1)^2 ≤
      pair p * (N * ∑ k ∈ Finset.range N, energy (path k p).1) := by
    have nonneg : 0 ≤ pair p := mul_nonneg (μnonneg p.1) (μnonneg p.2)
    rcases nonneg.eq_or_lt with zero | pos
    · rw [← zero,zero_mul,zero_mul]
    · apply mul_le_mul_of_nonneg_left _ nonneg
      let F (k : ℕ) := f (path k p).1
      have compare := PaperA.telescoping_norm_sq F N N le_rfl
      simp only [Real.norm_eq_abs,sq_abs,F,start p pos,finish p pos] at compare
      exact compare.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (step_le p pos)) (Nat.cast_nonneg N))
  have marginal (k : ℕ) (hk : k ∈ Finset.range N) :
      (∑ p, pair p * energy (path k p).1) ≤ H * ∑ x, μ x*energy x := by
    calc
      _ ≤ ∑ p, H * pair (path k p) * energy (path k p).1 := by
        exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
          (density k (Finset.mem_range.mp hk) p) (enonneg _)
      _ = H * ∑ p : T × T, pair p * energy p.1 := by
        simp only [mul_assoc, ← Finset.mul_sum]
        rw [Equiv.sum_comp (path k) (fun p => pair p * energy p.1)]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [pair, show ∀ x y, (μ x*μ y)*energy x = (μ x*energy x)*μ y from fun x y => by ring,
          ← Finset.mul_sum, mass, mul_one]
  have comparison : (∑ p : T × T, pair p * (f p.2-f p.1)^2) ≤
      (N : ℝ)^2 * H * ∑ x, μ x*energy x := calc
    _ ≤ ∑ p, pair p * (N * ∑ k ∈ Finset.range N, energy (path k p).1) :=
      Finset.sum_le_sum fun p _ => paths p
    _ = N * ∑ k ∈ Finset.range N, ∑ p, pair p * energy (path k p).1 := by
      simp_rw [mul_left_comm (pair _) (↑N), Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ N * ∑ _k ∈ Finset.range N, H * ∑ x, μ x*energy x :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum marginal) (Nat.cast_nonneg N)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  change (∑ p : T × T, (μ p.1*μ p.2)*(f p.2-f p.1)^2) ≤ _ at comparison
  rw [chamber_variance_pair_identity μ mass f] at comparison
  change _ ≤ ((N : ℝ)^2*H/2) * ∑ x, μ x * energy x
  linarith only [comparison]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPositivePaths

-- P1 SOURCE PaperA.RelayChamberReferenceAttachment block
/-
module

public import PaperA.RelayChamberCylinderSupport
public import PaperA.RelayChamberAnchoredNative

/-! Fixed transverse attachments depend only on their endpoints. When
a reference piece and a job piece share a box, they close to the even
mask consumed by the native local fill. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

structure ChamberSliceAttachment (d : Axis) (B : Axis → Arc L) (u v : Vertex L) where
  word : List (Bond L)
  walk : BondWalk (graph L) u v word
  short : word.length ≤ chamberSliceLengthBound d B
  support : ∀ e ∈ word, e ∈ chamberPairCylinderBonds d B ∧
    (graph L).src e d = u d ∧ (graph L).dst e d = u d

def chamberPairCylinder_attachment (hL : 5 ≤ L) (d : Axis) (B : Axis → Arc L)
    {u v : Vertex L} (left : u ∈ chamberPairCylinder d B) (right : v ∈ chamberPairCylinder d B)
    (same : u d = v d) : ChamberSliceAttachment d B u v := by
  let choice := chamberPairCylinder_slice_walk hL d B left right same
  let spec := choice.choose_spec.choose_spec
  exact ⟨choice.choose,chamberSheetBondWalk_to_bondWalk spec.1,spec.2.2.1,fun e he =>
    ⟨chamberSheetBondWalk_bonds_mem spec.1 e he,spec.2.2.2 e he⟩⟩

theorem ChamberSliceAttachment.inside_box {d : Axis} {B : Axis → Arc L} {u v : Vertex L}
    (a : ChamberSliceAttachment d B u v) (A : Arc L) (atLevel : A.contains (u d)) :
    ∀ e ∈ a.word, Inside (graph L) {x | ∀ i, (if i=d then A else B i).contains (x i)} e := by
  intro e he
  obtain ⟨mem,hsrc,hdst⟩ := a.support e he
  obtain ⟨left,right⟩ := chamberPairCylinder_bond_endpoints d B e mem
  constructor
  · intro i
    by_cases same : i=d
    · subst i
      simpa only [ite_true,hsrc] using atLevel
    · rw [ite_eq_right same]
      exact left i same
  · intro i
    by_cases same : i=d
    · subst i
      simpa only [ite_true,hdst] using atLevel
    · rw [ite_eq_right same]
      exact right i same

theorem chamberBridgeClosedPiece_mask (B : Axis → Arc L) {u v p q : Vertex L}
    (piece ref first last : List (Bond L)) (path : BondWalk (graph L) u v piece) (rail : BondWalk (graph L) p q ref)
    (atStart : BondWalk (graph L) u p first) (atEnd : BondWalk (graph L) v q last)
    (inside : ∀ w ∈ [piece,ref,first,last], ∀ e ∈ w,
      Inside (graph L) {x | ∀ i, (B i).contains (x i)} e) :
    let M := edgeSupport (walkBits piece + walkBits first + walkBits last + walkBits ref)
    even (graph L) (edgeBits M) ∧
      (∀ e ∈ M, Inside (graph L) {x | ∀ i, (B i).contains (x i)} e) ∧
      edgeBits M = walkBits piece + walkBits first + walkBits last + walkBits ref := by
  intro M
  let order := ((piece++last)++ref.reverse)++first.reverse
  have loop : BondWalk (graph L) u u order := ((path.append atEnd).append rail.reverse).append atStart.reverse
  have eq : walkBits order = walkBits piece + walkBits first + walkBits last + walkBits ref := by
    simp only [order,walkBits_append,walkBits_reverse]
    abel
  have mask : edgeBits M = walkBits order := by
    rw [eq]
    exact edgeBits_edgeSupport _
  refine ⟨?_,?_,mask.trans eq⟩
  · rw [even,mask,loop.boundary,twoSource,ZModModule.add_self]
  · intro e he
    have onOrder : e ∈ order := by
      by_contra absent
      have h := mem_edgeSupport.mp (show e ∈ edgeSupport (walkBits order) by simpa only [eq] using he)
      exact h (walkBits_eq_zero_of_notMem absent)
    simp only [order,List.mem_append,List.mem_reverse] at onOrder
    rcases onOrder with ((direct | endPath) | onRef) | startPath
    · exact inside piece (by simp) e direct
    · exact inside last (by simp) e endPath
    · exact inside ref (by simp) e onRef
    · exact inside first (by simp) e startPath

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberReferenceAttachment

-- P1 SOURCE PaperA.RelayChamberReferencePaths block
/-
module

public import PaperA.RelayChamberReferenceWindow

/-! Choose the reference anchor once per axial residue. Between nearby
levels the occupied reference connector uses either one local block or
two consecutive blocks and their open cut bond. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.Relay.Marked

variable {L R : ℕ} [NeZero L]

structure PinchedNativeAnchorData (d : Axis) (k : Fin L) (left right : Vertex L) (block : List (Bond L)) where
  point : Vertex L
  front : List (Bond L)
  back : List (Bond L)
  level : point d = k
  split : block = front++back
  frontWalk : BondWalk (graph L) left point front
  backWalk : BondWalk (graph L) point right back

def pinchedNativeAnchorData (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R)
    (same : ∀ i, i ≠ d → u i = v i) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (k : Fin L) :
    let j := pinchedAxialIndex (R := R) hn k
    let a := pinchedNativeVertex hL d width ⟨j,(pinchedLeftLocal d j).vertex u⟩
    let b := pinchedNativeVertex hL d width ⟨j,(pinchedRightLocal d j).vertex v⟩
    PinchedNativeAnchorData d k a b (pinchedNativeReferenceBlock hL d width hv W j) := by
  intro j a b
  let c := pinchedNativeReferenceBlock_anchors hL d width hu hv same W k
  exact ⟨c.choose,c.choose_spec.choose,c.choose_spec.choose_spec.choose,
    c.choose_spec.choose_spec.choose_spec.1,c.choose_spec.choose_spec.choose_spec.2.1,
    c.choose_spec.choose_spec.choose_spec.2.2.1,c.choose_spec.choose_spec.choose_spec.2.2.2⟩

def pinchedNativeReferenceWindowWord (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R)
    (same : ∀ i, i ≠ d → u i = v i) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (k k' : Fin L) : List (Bond L) :=
  let j := pinchedAxialIndex (R := R) hn k
  let p := pinchedNativeAnchorData hL d width hu hv same W k
  let q := pinchedNativeAnchorData hL d width hu hv same W k'
  if pinchedAxialIndex hn k'=j then p.front.reverse++q.front
  else p.back++pinchedNativeBond hL d width u v hv (.inl j)::q.front

private theorem pinchedReferenceWindowBox_chamber_bond (hL : 5 ≤ L) (d : Axis) (room : 8*R+2 < L)
    (u v : BoxVertex R) (hu : (u d).val=0) (hv : (v d).val=2*R) (same : ∀ i, i ≠ d → u i = v i)
    (j J : PinchedIndex L R) (near : J=j ∨ J=pinchedNext j) (e : Bond L)
    (mem : e ∈ pinchedNativeChamberEdges hL d (by omega) u v hv J) :
    Inside (graph L) {x | ∀ i, (pinchedReferenceWindowBox d room j i).contains (x i)} e := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_map.mp mem
  have ends := pinchedNativeBond_ends hL d (show 2*R+1<L by omega) u v hu hv same (.inr ⟨J,g⟩)
  have left := pinchedReferenceWindowBox_vertex hL d room j J near ((rectGraph (pinchedChamberTop d J)).src g)
  have right := pinchedReferenceWindowBox_vertex hL d room j J near ((rectGraph (pinchedChamberTop d J)).dst g)
  change Inside (graph L) _ (pinchedNativeBond hL d (by omega) u v hv (.inr ⟨J,g⟩))
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨by rw [a]; exact left,by rw [b]; exact right⟩
  · exact ⟨by rw [a]; exact right,by rw [b]; exact left⟩

private theorem pinchedReferenceWindowBox_cut_bond (hL : 5 ≤ L) (d : Axis) (room : 8*R+2 < L)
    (u v : BoxVertex R) (hu : (u d).val=0) (hv : (v d).val=2*R) (same : ∀ i, i ≠ d → u i = v i)
    (j : PinchedIndex L R) :
    Inside (graph L) {x | ∀ i, (pinchedReferenceWindowBox d room j i).contains (x i)}
      (pinchedNativeBond hL d (by omega) u v hv (.inl j)) := by
  have ends := pinchedNativeBond_ends hL d (show 2*R+1<L by omega) u v hu hv same (.inl j)
  have left := pinchedReferenceWindowBox_vertex hL d room j j (.inl rfl) ((pinchedRightLocal d j).vertex v)
  have right := pinchedReferenceWindowBox_vertex hL d room j (pinchedNext j) (.inr rfl)
    ((pinchedLeftLocal d (pinchedNext j)).vertex u)
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨by rw [a]; exact left,by rw [b]; exact right⟩
  · exact ⟨by rw [a]; exact right,by rw [b]; exact left⟩

theorem pinchedNativeReference_between_anchors (hL : 5 ≤ L) (d : Axis) (room : 8*R+2 < L)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R)
    (same : ∀ i, i ≠ d → u i = v i) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (k : Fin L) (s : ℕ) (short : s ≤ R) :
    let k' : Fin L := ((k.val+s : ℕ) : Fin L)
    let j := pinchedAxialIndex (R := R) hn k
    let p := pinchedNativeAnchorData hL d (by omega) hu hv same W k
    let q := pinchedNativeAnchorData hL d (by omega) hu hv same W k'
    ∃ word : List (Bond L), word = pinchedNativeReferenceWindowWord hL d (by omega) hu hv same W k k' ∧
      BondWalk (graph L) p.point q.point word ∧
      ∀ e ∈ word, e ∈ ω.map (pinchedNativeBond hL d (by omega) u v hv) ∧
        Inside (graph L) {x | ∀ i, (pinchedReferenceWindowBox d room j i).contains (x i)} e := by
  intro k' j p q
  let J := pinchedAxialIndex (R := R) hn k'
  have near : J=j ∨ J=pinchedNext j := pinchedAxialIndex_nearby hn (by omega) k s short
  have spec (r : Fin L) (near' : pinchedAxialIndex (R := R) hn r=j ∨ pinchedAxialIndex hn r=pinchedNext j)
      (e : Bond L) (mem : e ∈ pinchedNativeReferenceBlock hL d (by omega) hv W (pinchedAxialIndex hn r)) :
      e ∈ ω.map (pinchedNativeBond hL d (by omega) u v hv) ∧
        Inside (graph L) {x | ∀ i, (pinchedReferenceWindowBox d room j i).contains (x i)} e := by
    have h := pinchedNativeReferenceBlock_open hL d (by omega) hv W (pinchedAxialIndex hn r) e mem
    exact ⟨h.1,pinchedReferenceWindowBox_chamber_bond hL d room u v hu hv same j _ near' e h.2⟩
  have front (e : Bond L) (mem : e ∈ q.front) : e ∈ pinchedNativeReferenceBlock hL d (by omega) hv W J := by
    rw [q.split]
    exact List.mem_append.mpr (.inl mem)
  by_cases equal : J=j
  · have right : BondWalk (graph L) (pinchedNativeVertex hL d (by omega) ⟨j,(pinchedLeftLocal d j).vertex u⟩)
        q.point q.front := by
      have h := q.frontWalk
      change BondWalk (graph L) (pinchedNativeVertex hL d (by omega) ⟨J,(pinchedLeftLocal d J).vertex u⟩) q.point q.front at h
      have port := congrArg (fun m => pinchedNativeVertex hL d (show 2*R+1<L by omega)
        ⟨m,(pinchedLeftLocal d m).vertex u⟩) equal
      exact port ▸ h
    refine ⟨p.front.reverse++q.front,?_,p.frontWalk.reverse.append right,?_⟩
    · exact (ite_eq_left equal).symm
    intro e he
    rcases List.mem_append.mp he with le | ri
    · apply spec k (.inl rfl)
      rw [p.split]
      exact List.mem_append.mpr (.inl (List.mem_reverse.mp le))
    · exact spec k' (.inl equal) e (front e ri)
  · have succ := near.resolve_left equal
    let cut := pinchedNativeBond hL d (by omega) u v hv (.inl j)
    have opened : cut ∈ ω.map (pinchedNativeBond hL d (by omega) u v hv) :=
      Finset.mem_map_of_mem _ (pinchedCut_open W j)
    have ends : OrientedEnds (graph L) cut
        (pinchedNativeVertex hL d (by omega) ⟨j,(pinchedRightLocal d j).vertex v⟩)
        (pinchedNativeVertex hL d (by omega) ⟨J,(pinchedLeftLocal d J).vertex u⟩) := by
      rw [succ]
      exact pinchedNativeBond_ends hL d (by omega) u v hu hv same (.inl j)
    refine ⟨p.back++cut::q.front,?_,p.backWalk.append (.cons ends q.frontWalk),?_⟩
    · exact (ite_eq_right equal).symm
    intro e he
    rcases List.mem_append.mp he with le | ri
    · apply spec k (.inl rfl)
      rw [p.split]
      exact List.mem_append.mpr (.inr le)
    · rcases List.mem_cons.mp ri with eq | ri
      · subst e
        exact ⟨opened,pinchedReferenceWindowBox_cut_bond hL d room u v hu hv same j⟩
      · exact spec k' (.inr succ) e (front e ri)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberReferencePaths

-- P1 SOURCE PaperA.RelayChamberReferenceWindow block
/-
module

public import PaperA.RelayChamberPinchedAnchors

/-! Axial pieces of length at most R meet at most two successive
pinched chambers. Their common native box is short across the seam too. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.Relay.Marked

variable {L R : ℕ} [NeZero L]

theorem pinchedAxialIndex_nearby_cases (hn : 0 < pinchedChamberCount L R) (room : R < L)
    (k : Fin L) (s : ℕ) (short : s ≤ R) :
    let k' : Fin L := ((k.val+s : ℕ) : Fin L)
    let j := pinchedAxialIndex (R := R) hn k
    let j' := pinchedAxialIndex (R := R) hn k'
    (k.val+s < L ∧ (j' = j ∨ j'.val = j.val+1)) ∨
      (L ≤ k.val+s ∧ j = pinchedLast hn ∧ j' = pinchedFirst hn) := by
  intro k' j j'
  have fits : j.val*(2*R+1) ≤ k.val ∧ k.val ≤ j.val*(2*R+1)+(2*R+pinchedExtension j) :=
    pinchedAxialIndex_contains hn k
  have fits' : j'.val*(2*R+1) ≤ k'.val ∧ k'.val ≤ j'.val*(2*R+1)+(2*R+pinchedExtension j') :=
    pinchedAxialIndex_contains hn k'
  have hk := k.isLt
  by_cases samePeriod : k.val+s < L
  · have eq : k'.val = k.val+s := by rw [show k' = (↑(k.val+s) : Fin L) by rfl,Fin.val_natCast,Nat.mod_eq_of_lt samePeriod]
    have order : j.val ≤ j'.val := by
      by_contra! order
      have nonlast : j'.val+1 ≠ pinchedChamberCount L R := by have := j.isLt; omega
      have small : pinchedExtension j' = 0 := by simp [pinchedExtension,nonlast]
      have sep := Nat.mul_le_mul_right (2*R+1) (show j'.val+1 ≤ j.val by omega)
      rw [Nat.add_mul,one_mul] at sep
      rw [small,eq] at fits'
      omega
    have close : j'.val ≤ j.val+1 := by
      by_contra! far
      have nonlast : j.val+1 ≠ pinchedChamberCount L R := by have := j'.isLt; omega
      have small : pinchedExtension j = 0 := by simp [pinchedExtension,nonlast]
      have sep := Nat.mul_le_mul_right (2*R+1) (show j.val+2 ≤ j'.val by omega)
      rw [Nat.add_mul,two_mul (2*R+1)] at sep
      rw [small] at fits
      rw [eq] at fits'
      omega
    exact Or.inl ⟨samePeriod,by
      by_cases equal : j'.val = j.val
      · exact .inl (Fin.ext equal)
      · exact .inr (by omega)⟩
  · have eq : k'.val = k.val+s-L := by
      change (k.val+s)%L = k.val+s-L
      rw [show k.val+s = L+(k.val+s-L) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      omega
    have atLast : j = pinchedLast hn := by
      apply Fin.ext
      change j.val = pinchedChamberCount L R-1
      by_contra notLast
      have nonlast : j.val+1 ≠ pinchedChamberCount L R := by omega
      have small : pinchedExtension j = 0 := by simp [pinchedExtension,nonlast]
      have sep := Nat.mul_le_mul_right (2*R+1) (show j.val+2 ≤ pinchedChamberCount L R by have := j.isLt; omega)
      rw [Nat.add_mul,two_mul (2*R+1)] at sep
      rw [small] at fits
      have total := pinched_length L R
      omega
    refine .inr ⟨Nat.le_of_not_gt samePeriod,atLast,?_⟩
    apply Fin.ext
    change j'.val = 0
    by_contra nonzero
    have upper := Nat.mul_le_mul_right (2*R+1) (show 1 ≤ j'.val by omega)
    rw [one_mul] at upper
    rw [eq] at fits'
    omega

theorem pinchedAxialIndex_nearby (hn : 0 < pinchedChamberCount L R) (room : R < L)
    (k : Fin L) (s : ℕ) (short : s ≤ R) :
    let k' : Fin L := ((k.val+s : ℕ) : Fin L)
    let j := pinchedAxialIndex (R := R) hn k
    let j' := pinchedAxialIndex (R := R) hn k'
    j' = j ∨ j' = pinchedNext j := by
  intro k' j j'
  have h := pinchedAxialIndex_nearby_cases hn room k s short
  change (k.val+s < L ∧ (j'=j ∨ j'.val=j.val+1)) ∨
    (L ≤ k.val+s ∧ j=pinchedLast hn ∧ j'=pinchedFirst hn) at h
  rcases h with ⟨_,eq | succ⟩ | ⟨_,last,first⟩
  · exact .inl eq
  · have lt : j.val+1 < pinchedChamberCount L R := succ ▸ j'.isLt
    exact .inr (Fin.ext (by rw [pinchedNext,dite_eq_left lt]; exact succ))
  · exact .inr (by rw [last,pinchedNext_last,first])

theorem pinchedNext_axialStart_cast (j : PinchedIndex L R) :
    (((pinchedNext j).val*(2*R+1) : ℕ) : Fin L) =
      ((j.val*(2*R+1) : ℕ) : Fin L)+((2*R+pinchedExtension j+1 : ℕ) : Fin L) := by
  by_cases last : j.val+1 < pinchedChamberCount L R
  · rw [pinchedNext,dite_eq_left last]
    have small : pinchedExtension j = 0 := by simp [pinchedExtension,last.ne]
    change ((((j.val+1)*(2*R+1) : ℕ)) : Fin L) = _
    rw [small,add_zero,Nat.add_mul,one_mul,Nat.cast_add]
  · have exactLast : j.val+1 = pinchedChamberCount L R := by have := j.isLt; omega
    have size := pinched_length L R
    have idx := congrArg (·*(2*R+1)) exactLast
    rw [Nat.add_mul,one_mul] at idx
    have total : j.val*(2*R+1)+(2*R+pinchedExtension j+1) = L := by
      rw [pinchedExtension,ite_eq_left exactLast]
      omega
    rw [pinchedNext,dite_eq_right last]
    change ((0*(2*R+1) : ℕ) : Fin L) = _
    rw [zero_mul,Nat.cast_zero,← Nat.cast_add,total]
    apply Fin.ext
    simp

def pinchedReferenceWindowBox (d : Axis) (room : 8*R+2 < L) (j : PinchedIndex L R) : Axis → Arc L :=
  fun i => if i=d then
    ⟨(j.val*(2*R+1) : ℕ),pinchedChamberTop d j d+1+pinchedChamberTop d (pinchedNext j) d,
      by have h := pinchedChamberTop_le d j d; have h' := pinchedChamberTop_le d (pinchedNext j) d; omega⟩
  else pinchedNativeChamberBox d (by omega) j i

theorem pinchedReferenceWindowBox_width (d : Axis) (room : 8*R+2 < L) (j : PinchedIndex L R) (i : Axis) :
    (pinchedReferenceWindowBox d room j i).width ≤ 8*R+1 := by
  by_cases axial : i=d
  · rw [pinchedReferenceWindowBox,ite_eq_left axial]
    have h := pinchedChamberTop_le d j d
    have h' := pinchedChamberTop_le d (pinchedNext j) d
    change pinchedChamberTop d j d + 1 + pinchedChamberTop d (pinchedNext j) d ≤ _
    omega
  · rw [pinchedReferenceWindowBox,ite_eq_right axial]
    exact (pinchedChamberTop_le d j i).trans (by omega)

theorem pinchedReferenceWindowBox_vertex (hL : 5 ≤ L) (d : Axis) (room : 8*R+2 < L)
    (j J : PinchedIndex L R) (within : J=j ∨ J=pinchedNext j) (z : RectVertex (pinchedChamberTop d J)) :
    ∀ i, (pinchedReferenceWindowBox d room j i).contains (pinchedNativeVertex hL d (by omega) ⟨J,z⟩ i) := by
  intro i
  by_cases axial : i=d
  · subst i
    rw [pinchedReferenceWindowBox,ite_eq_left rfl]
    let x := pinchedNativeVertex hL d (by omega) ⟨J,z⟩ d
    have read : x.val = (z d).val+J.val*(2*R+1) := by
      rw [show x.val = _ from pinchedNativeVertex_val hL d (by omega) ⟨J,z⟩ d]
      simp [pinchedOffset,tubeChannelOffset]
    have mod : x = (((z d).val+J.val*(2*R+1) : ℕ) : Fin L) := by
      apply Fin.ext
      rw [read,Fin.val_natCast,Nat.mod_eq_of_lt (read ▸ x.isLt)]
    have small : (z d).val ≤ pinchedChamberTop d J d := Nat.lt_succ_iff.mp (z d).isLt
    change (x-((j.val*(2*R+1) : ℕ) : Fin L)).val ≤ pinchedChamberTop d j d+1+pinchedChamberTop d (pinchedNext j) d
    rw [mod,Nat.cast_add]
    rcases within with rfl | rfl
    · rw [add_sub_cancel_right,Fin.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    · rw [pinchedNext_axialStart_cast]
      rw [show (↑(z d).val : Fin L)+(↑(j.val*(2*R+1) : ℕ)+↑(2*R+pinchedExtension j+1))-↑(j.val*(2*R+1) : ℕ) =
        (↑(z d).val : Fin L)+↑(2*R+pinchedExtension j+1) by abel]
      rw [← Nat.cast_add,Fin.val_natCast]
      apply (Nat.mod_le _ _).trans
      simp only [pinchedChamberTop,ite_true] at small ⊢
      omega
  · rw [pinchedReferenceWindowBox,ite_eq_right axial]
    simpa [pinchedNativeChamberBox,pinchedOffset,pinchedChamberTop,axial] using
      pinchedNativeChamberBox_vertex hL d (by omega) J z i

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberReferenceWindow

-- P1 SOURCE PaperA.RelayChamberSectorSlot block
/-
module

public import PaperA.RelayChamberGlobalSlot
public import PaperA.RelayBoxedEndpointGauge

/-! Projection of the augmented bridge law to the genuine active
syndrome, with the other physical sector fixed. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay.Current PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {hL : 5 ≤ L} {d : Axis} {B : Axis → Arc L}

theorem chamberBridgeSector_slot_marginal (hL : 5 ≤ L) (hR : 0 < R)
    {w : ℝ} (hw : 0 ≤ w) (supports : Finset (Finset (Bond L)))
    (bridge : ∀ ω ∈ supports, ChamberOccupiedBridge hL d B R ω)
    (inputs : Finset (PhysicalSector L × Finset (Bond L)))
    (valid : ∀ p ∈ inputs, p.2 ∈ supports)
    (mass : PhysicalSector L × Finset (Bond L) → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (inputDensity : ∀ p ∈ inputs, mass p ≤ H * chamberPhysicalJoint (Real.exp (-w)) p.1 p.2)
    (t : ℕ) (s : PhysicalSector L) :
    let r := 10*R+1
    let S := chamberSliceLengthBound d B
    let mask := fun ω => faceWordMask ((chamberGlobalBridgeWord hR supports bridge ω).take t)
    (∑ p ∈ inputs.filter (fun p => (chamberBridgeSlot mask (chamberBridgePhysicalMove hL) p).1=s), mass p) ≤
      (chamberNativeRecordBound L (max (8*r+10) (S+1)) 14 : ℝ) *
        (H/(Real.exp (-w))^(24*r+11*S)) * Ising.Torus.sectorLaw (fun _ => w) s := by
  intro r S mask
  let x := Real.exp (-w)
  let dest := chamberBridgeSlot mask (chamberBridgePhysicalMove hL)
  let cost := (chamberNativeRecordBound L (max (8*r+10) (S+1)) 14 : ℝ) * (H/x^(24*r+11*S))
  have cap (ω : Finset (Bond L)) :
      (∑ p ∈ inputs.filter (fun p => dest p=(s,ω)), mass p) ≤ cost * chamberPhysicalJoint x s ω := by
    have h := chamberPinched_globalSlot_marginal hL hR x (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)) supports bridge inputs valid mass H hH inputDensity t (s,ω)
    exact h
  calc
    (∑ p ∈ inputs.filter (fun p => (dest p).1=s), mass p) =
        ∑ ω : Finset (Bond L), ∑ p ∈ inputs.filter (fun p => dest p=(s,ω)), mass p := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      cases fixed : dest p with
      | mk a b =>
        by_cases active : a=s
        · subst a
          simp [Prod.mk.injEq]
        · simp [Prod.mk.injEq,active]
    _ ≤ ∑ ω : Finset (Bond L), cost * chamberPhysicalJoint x s ω := Finset.sum_le_sum fun ω _ => cap ω
    _ = _ := by
      rw [← Finset.mul_sum,chamberPhysicalJoint_firstMarginal]

theorem chamberBridge_nativeEndState (hL : 5 ≤ L) (kind : PauliKind) (s other : PhysicalSector L)
    (w : FaceWord L) :
    endState hL (syndromeWithActiveMask kind s other) (nativeFaceWord hL kind w) =
      syndromeWithActiveMask kind (chamberBridgePhysicalMove hL (faceWordMask w) s) other := by
  have allowed := faceWordMask_physical w
  apply Subtype.ext
  rw [nativeFaceWord_endState,← faceWordMask_encoding w]
  cases kind <;> simp only [syndromeWithActiveMask,physicalSectorsEquiv,Equiv.coe_fn_mk,
    chamberBridgePhysicalMove,dite_eq_left allowed,map_add,Prod.mk_add_mk,add_zero]

theorem chamberGlobalBridgeWord_length (hL : 5 ≤ L) (hR : 0 < R)
    (supports : Finset (Finset (Bond L)))
    (bridge : ∀ ω ∈ supports, ChamberOccupiedBridge hL d B R ω) (ω : Finset (Bond L)) :
    (chamberGlobalBridgeWord hR supports bridge ω).length ≤ 448*L^10 := by
  by_cases mem : ω ∈ supports
  · let P := bridge ω mem
    let r := 10*R+1
    let S := chamberSliceLengthBound d B
    have width := chamberSliceLengthBound_le d B r P.reference.transverse
    have room := P.reference.room
    have lengthBound : (chamberGlobalBridgeWord hR supports bridge ω).length ≤
        P.target.card*(2*S+1)*((4*L^4)*(4*r)) := by
      simpa only [chamberGlobalBridgeWord,dite_eq_left mem] using (P.nativeWord hR).length_le
    have cardinal := (Finset.card_le_univ P.target).trans_eq (bond_card hL)
    have rL : r≤L := by dsimp [r]; omega
    have SL : 2*S+1≤7*L := by change S≤3*r at width; omega
    calc
      _ ≤ P.target.card*(2*S+1)*((4*L^4)*(4*r)) := lengthBound
      _ ≤ (4*L^4)*(7*L)*((4*L^4)*(4*L)) := by gcongr
      _ = _ := by ring
  · simp [chamberGlobalBridgeWord,mem]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberSectorSlot

-- P1 SOURCE PaperA.RelayChamberSignedPathCost block
/-
module

public import PaperA.RelayThomson

/-! The squared signed endpoint difference for an arbitrary native
path, averaged under a cap on each slot's stationary density. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Relay

variable {S A P : Type*} [Fintype S] {M : SignedSystem S A} {N : ℕ}

theorem chamberSigned_endpoint_sq_le (path : NativePath M N) (f : S → ℝ) :
    (f (path.state 0)-path.transportSign N*f (path.state N))^2 ≤
      (N : ℝ) * ∑ i ∈ Finset.range N, path.cost f i := by
  let g (i : ℕ) := path.transportSign i * f (path.state i)
  have compare := PaperA.telescoping_norm_sq g N N le_rfl
  have step (i : ℕ) (hi : i ∈ Finset.range N) : ‖g (i+1)-g i‖^2 = path.cost f i := by
    rw [Real.norm_eq_abs,sq_abs]
    have actual := path.valid i (Finset.mem_range.mp hi)
    dsimp only [g]
    rw [NativePath.transportSign,NativePath.stepSign,NativePath.cost]
    cases label : path.action i with
    | none => simp [label] at actual; simp [actual]
    | some a =>
      simp only [label] at actual
      simp only [actual,SignedSystem.diff]
      have pull : path.transportSign i * M.sign (path.state i) a * f (M.jump (path.state i) a) -
          path.transportSign i * f (path.state i) =
          -(path.transportSign i * (f (path.state i) - M.sign (path.state i) a * f (M.jump (path.state i) a))) := by ring
      rw [pull,neg_sq,mul_pow,path.transportSign_sq,one_mul]
  rw [Finset.sum_congr rfl step,Real.norm_eq_abs,sq_abs] at compare
  have square : (g N-g 0)^2=(f (path.state 0)-path.transportSign N*f (path.state N))^2 := by
    simp only [g,NativePath.transportSign,one_mul]
    ring
  exact square ▸ compare

private theorem chamberSigned_slot_cost [Fintype A] [Fintype P]
    (q : P → ℝ) (nonneg : ∀ p, 0 ≤ q p) (paths : P → NativePath M N)
    {D g : ℝ} (hD : 0 ≤ D) (hg : 0 < g) (floor : ∀ s a, g ≤ M.rate s a)
    (t : ℕ) (density : ∀ s, timeMarginal q paths t s ≤ D*M.π s) (f : S → ℝ) :
    (∑ p, q p * (paths p).cost f t) ≤ (2*D/g)*M.energy f := by
  let unweighted (s : S) := ∑ a, M.diff f s a ^ 2
  have cost (p : P) : (paths p).cost f t ≤ unweighted ((paths p).state t) := by
    rw [NativePath.cost]
    split
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact Finset.single_le_sum (f := fun a => M.diff f ((paths p).state t) a^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have energy : g * (∑ s, M.π s * unweighted s) ≤ 2*M.energy f := by
    unfold SignedSystem.energy
    rw [← mul_assoc,show (2 : ℝ)*(1/2)=1 by norm_num,one_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    simp only [unweighted,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [← mul_assoc, mul_comm g]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (floor s a) (M.mass_pos s).le
  calc
    _ ≤ ∑ p, q p * unweighted ((paths p).state t) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (cost p) (nonneg p)
    _ = ∑ s, timeMarginal q paths t s * unweighted s := (marginal_sum_mul q paths t unweighted).symm
    _ ≤ D * ∑ s, M.π s * unweighted s := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (density s) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ D * (2*M.energy f/g) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hg).mpr (by rwa [mul_comm _ g])) hD
    _ = _ := by ring

theorem chamberSigned_paths_le_energy [Fintype A] [Fintype P]
    (q : P → ℝ) (nonneg : ∀ p, 0 ≤ q p) (paths : P → NativePath M N)
    {D g : ℝ} (hD : 0 ≤ D) (hg : 0 < g) (floor : ∀ s a, g ≤ M.rate s a)
    (density : ∀ t < N, ∀ s, timeMarginal q paths t s ≤ D*M.π s) (f : S → ℝ) :
    (∑ p, q p * (f ((paths p).state 0)-(paths p).transportSign N*f ((paths p).state N))^2) ≤
      (2*(N : ℝ)^2*D/g) * M.energy f := by
  calc
    _ ≤ ∑ p, q p * ((N : ℝ) * ∑ t ∈ Finset.range N, (paths p).cost f t) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (chamberSigned_endpoint_sq_le (paths p) f) (nonneg p)
    _ = (N : ℝ) * ∑ t ∈ Finset.range N, ∑ p, q p * (paths p).cost f t := by
      conv_rhs => rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      simp only [← Finset.mul_sum]
      ring
    _ ≤ (N : ℝ) * ∑ _t ∈ Finset.range N, (2*D/g)*M.energy f :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht =>
        chamberSigned_slot_cost q nonneg paths hD hg floor t (density t (Finset.mem_range.mp ht)) f) (Nat.cast_nonneg N)
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberSignedPathCost

-- P1 SOURCE PaperA.RelayChamberSourceChart block
/-
module

public import PaperA.RelayChamberPhysicalFiber

/-! Identify a tube's native supported increments with the even
cycles of a finite local chart at fixed axial tag. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus

variable {L : ℕ} [NeZero L] {V E : Type*}

structure ChamberSourceChart (A : Finset (Bond L)) (G : Graph V E) where
  vertex : V ↪ Vertex L
  edge : E ≃ ↥A
  endpoints : ∀ e,
    ((graph L).src (edge e).val=vertex (G.src e) ∧ (graph L).dst (edge e).val=vertex (G.dst e)) ∨
    ((graph L).src (edge e).val=vertex (G.dst e) ∧ (graph L).dst (edge e).val=vertex (G.src e))

variable {A : Finset (Bond L)} {G : Graph V E}

def ChamberSourceChart.edgeEmbedding (C : ChamberSourceChart A G) : E ↪ Bond L :=
  C.edge.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩

def ChamberSourceChart.restrict (C : ChamberSourceChart A G) (q : Bits (Bond L)) : Bits E :=
  q ∘ C.edgeEmbedding

def ChamberSourceChart.extend (C : ChamberSourceChart A G) (s : Bits E) : Bits (Bond L) :=
  fun e => if he : e ∈ A then s (C.edge.symm ⟨e,he⟩) else 0

theorem ChamberSourceChart.extend_apply_edge (C : ChamberSourceChart A G) (s : Bits E) (e : E) :
    C.extend s (C.edgeEmbedding e) = s e := by
  change C.extend s (C.edge e).val=s e
  rw [ChamberSourceChart.extend,dite_eq_left (C.edge e).property]
  exact congrArg s (C.edge.symm_apply_apply e)

theorem ChamberSourceChart.extend_supported (C : ChamberSourceChart A G) (s : Bits E) :
    C.extend s ∈ openSpace A := by
  intro e absent
  exact dite_eq_right absent

theorem ChamberSourceChart.restrict_extend (C : ChamberSourceChart A G) (s : Bits E) :
    C.restrict (C.extend s)=s := funext (C.extend_apply_edge s)

theorem ChamberSourceChart.extend_restrict (C : ChamberSourceChart A G) {q : Bits (Bond L)}
    (supported : q ∈ openSpace A) : C.extend (C.restrict q)=q := by
  funext e
  by_cases on : e ∈ A
  · let f := C.edge.symm ⟨e,on⟩
    have eq : C.edgeEmbedding f=e := congrArg Subtype.val (C.edge.apply_symm_apply ⟨e,on⟩)
    rw [← eq,C.extend_apply_edge]
    rfl
  · rw [C.extend_supported _ e on,supported e on]

def ChamberSourceChart.extendLinear (C : ChamberSourceChart A G) : Bits E →ₗ[Bit] Bits (Bond L) where
  toFun := C.extend
  map_add' s t := by
    funext e
    by_cases on : e ∈ A <;> simp [ChamberSourceChart.extend,on]
  map_smul' c s := by
    funext e
    by_cases on : e ∈ A <;> simp [ChamberSourceChart.extend,on]

variable [Fintype E]

theorem ChamberSourceChart.extend_boundary_image (C : ChamberSourceChart A G) (s : Bits E) (v : V) :
    (incident (graph L)).mulVecLin (C.extend s) (C.vertex v) = (incident G).mulVecLin s v := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  symm
  apply Fintype.sum_of_injective C.edgeEmbedding C.edgeEmbedding.injective
  · intro e outside
    have off : e ∉ A := by
      intro on
      apply outside
      refine ⟨C.edge.symm ⟨e,on⟩,?_⟩
      exact congrArg Subtype.val (C.edge.apply_symm_apply ⟨e,on⟩)
    rw [C.extend_supported s e off,mul_zero]
  · intro e
    rw [C.extend_apply_edge]
    unfold incident
    rcases C.endpoints e with ⟨src,dst⟩ | ⟨src,dst⟩
    · rw [show (graph L).src (C.edgeEmbedding e)=C.vertex (G.src e) from src,
        show (graph L).dst (C.edgeEmbedding e)=C.vertex (G.dst e) from dst]
      simp [C.vertex.injective.eq_iff]
    · rw [show (graph L).src (C.edgeEmbedding e)=C.vertex (G.dst e) from src,
        show (graph L).dst (C.edgeEmbedding e)=C.vertex (G.src e) from dst]
      simp [C.vertex.injective.eq_iff,add_comm]

omit [Fintype E] in
theorem ChamberSourceChart.extend_boundary_off (C : ChamberSourceChart A G) (s : Bits E) {v : Vertex L}
    (outside : v ∉ Set.range C.vertex) :
    (incident (graph L)).mulVecLin (C.extend s) v=0 := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro e _
  by_cases on : e ∈ A
  · let f := C.edge.symm ⟨e,on⟩
    have eq : (C.edge f).val=e := congrArg Subtype.val (C.edge.apply_symm_apply ⟨e,on⟩)
    rw [← eq]
    have guard (a : V) : v ≠ C.vertex a := fun yes => outside ⟨a,yes.symm⟩
    rcases C.endpoints f with ⟨src,dst⟩ | ⟨src,dst⟩ <;> simp [incident,src,dst,guard]
  · rw [C.extend_supported s e on,mul_zero]

theorem ChamberSourceChart.extend_even_iff (C : ChamberSourceChart A G) (s : Bits E) :
    even (graph L) (C.extend s) ↔ even G s := by
  constructor
  · intro closed
    funext v
    rw [← C.extend_boundary_image,closed]
    rfl
  · intro closed
    funext v
    by_cases on : v ∈ Set.range C.vertex
    · obtain ⟨u,rfl⟩ := on
      rw [C.extend_boundary_image,closed]
      rfl
    · exact C.extend_boundary_off s on

def ChamberSourceChart.wind (C : ChamberSourceChart A G) (d : Axis) :
    cycles G Finset.univ →ₗ[Bit] Bit :=
  (LinearMap.proj d).comp (h.comp (C.extendLinear.comp (cycles G Finset.univ).subtype))

theorem ChamberSourceChart.wind_apply (C : ChamberSourceChart A G) (d : Axis) (s : cycles G Finset.univ) :
    C.wind d s=h (C.extend s.val) d := rfl

theorem ChamberSourceChart.restrict_cycle (hL : 5 ≤ L) (C : ChamberSourceChart A G) (q : ChamberTubeIncrement A) :
    C.restrict q.val.val ∈ cycles G Finset.univ := by
  refine ⟨?_,fun e absent => (absent (Finset.mem_univ e)).elim⟩
  apply (C.extend_even_iff _).mp
  rw [C.extend_restrict q.property]
  exact ((physical_iff hL _).mp q.val.property).1

def ChamberSourceChart.incrementEquiv (hL : 5 ≤ L) {d : Axis} {T : ChamberTubeRegion L d}
    (C : ChamberSourceChart T.edges G) :
    ChamberTubeIncrement T.edges ≃ {s : cycles G Finset.univ // C.wind d s=0} where
  toFun q := ⟨⟨C.restrict q.val.val,C.restrict_cycle hL q⟩,by
    rw [C.wind_apply]
    change h (C.extend (C.restrict q.val.val)) d=0
    rw [C.extend_restrict q.property,((physical_iff hL _).mp q.val.property).2]
    rfl⟩
  invFun s := ⟨⟨C.extend s.val.val,T.physical_of_tag_zero hL (C.extend_supported _)
    ((C.extend_even_iff _).mpr s.val.property.1) s.property⟩,C.extend_supported _⟩
  left_inv q := Subtype.ext (Subtype.ext (C.extend_restrict q.property))
  right_inv s := Subtype.ext (Subtype.ext (C.restrict_extend s.val.val))

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberSourceChart

-- P1 SOURCE PaperA.RelayChamberTrailOrder block
/-
module

public import PaperA.NativeLowTemperatureEuler
public import PaperA.IsingStaticBondWalks

/-! Choose a deterministic order of the edge-disjoint closed trails
of an even support. Each prefix finishes entire closed trails and
starts at most one more trail. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.FK PaperA.Ising PaperA.Ising.StaticWinding PaperA.LowTemperature

variable {V E : Type*}

private theorem simplePath_ordered_bondWalk {G : Graph V E} {u v : V} {A : Finset E} {S : Finset V}
    (path : SimplePath G u v A S) :
    ∃ l : List E, BondWalk G u v l ∧ l.Nodup ∧ l.toFinset = A := by
  induction path with
  | nil u => exact ⟨[], .nil u, by simp, by simp⟩
  | @cons u x v e A S ends _ fresh tail ih =>
    obtain ⟨l,walk,disj,eq⟩ := ih
    have notin : e ∉ l := fun h => fresh (eq ▸ List.mem_toFinset.mpr h)
    exact ⟨e :: l, .cons ends walk, List.nodup_cons.mpr ⟨notin,disj⟩, by simp [eq]⟩

theorem chamberBondWalk_take {G : Graph V E} {u v : V} {l : List E}
    (walk : BondWalk G u v l) (n : ℕ) : ∃ z, BondWalk G u z (l.take n) := by
  induction walk generalizing n with
  | nil u => exact ⟨u, by simpa only [List.take_nil] using (BondWalk.nil (G := G) u)⟩
  | @cons u x v e l ends tail ih =>
    cases n with
    | zero => exact ⟨u, .nil u⟩
    | succ n =>
      obtain ⟨z,part⟩ := ih n
      exact ⟨z,.cons ends part⟩

private theorem nodup_walkBits_eq [Fintype E] {l : List E} (disj : l.Nodup) :
    walkBits l = edgeBits l.toFinset := by
  induction l with
  | nil => funext e; simp [walkBits,edgeBits]
  | cons e l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp disj
    rw [walkBits_cons,ih tail,List.toFinset_cons]
    funext a
    by_cases h : a = e
    · subst a
      simp [edgeBits, fresh]
    · simp [edgeBits, h]

variable [Fintype V] [Fintype E]

theorem even_chamber_edges_decompose (G : Graph V E) (A : Finset E)
    (closed : even G (edgeBits A)) :
    ∃ lists : List (List E), (∀ l ∈ lists, ∃ u, BondWalk G u u l) ∧
      lists.flatten.Nodup ∧ lists.flatten.toFinset = A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases empty : A = ∅
    · subst A
      exact ⟨[],by simp⟩
    obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨P,U,hP,path⟩ := (reach_between_ends_after_erasing_even_edge G closed he).exists_simplePath
    obtain ⟨l,walk,ld,lf⟩ := simplePath_ordered_bondWalk path
    let c := e :: l
    let C := c.toFinset
    have cWalk : BondWalk G (G.dst e) (G.dst e) c := .cons (.inr ⟨rfl,rfl⟩) walk
    have cd : c.Nodup := by
      have no : e ∉ l := fun hm => Finset.notMem_erase e A (hP (lf ▸ List.mem_toFinset.mpr hm))
      exact List.nodup_cons.mpr ⟨no,ld⟩
    have ce : e ∈ C := List.mem_toFinset.mpr List.mem_cons_self
    have csub : C ⊆ A := by
      change (e :: l).toFinset ⊆ A
      rw [List.toFinset_cons,lf]
      exact Finset.insert_subset he (hP.trans (Finset.erase_subset _ _))
    have cclosed : even G (edgeBits C) := by
      change (incident G).mulVecLin (edgeBits C) = 0
      rw [← nodup_walkBits_eq cd, cWalk.boundary, twoSource, ZModModule.add_self]
    have small : A \ C ⊂ A := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset,fun eq => (Finset.mem_sdiff.mp (eq.symm ▸ he)).2 ce⟩
    have split : edgeBits (A \ C) + edgeBits C = edgeBits A := by
      funext a
      by_cases h : a ∈ C
      · simp [edgeBits,h,csub h]
      · simp [edgeBits,h]
    have residual : even G (edgeBits (A \ C)) := by
      have eq := congrArg (incident G).mulVecLin split
      change (incident G).mulVecLin (edgeBits C) = 0 at cclosed
      simpa only [even,map_add,cclosed,add_zero] using eq.trans closed
    obtain ⟨cs,ct,cn,cf⟩ := ih _ small residual
    refine ⟨c :: cs, ?_, ?_, ?_⟩
    · intro ls hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_,cWalk⟩
      · exact ct ls hm
    · change (c ++ cs.flatten).Nodup
      refine List.nodup_append.mpr ⟨cd,cn,?_⟩
      intro a ha b hb eq
      subst b
      exact (Finset.mem_sdiff.mp (cf ▸ List.mem_toFinset.mpr hb)).2 (List.mem_toFinset.mpr ha)
    · change (c ++ cs.flatten).toFinset = A
      rw [List.toFinset_append,cf]
      exact Finset.union_sdiff_of_subset csub

/-- This choice depends only on the edge set, including when a component
has more than one possible closed trail. -/
def chamberEvenTrailLists (G : Graph V E) (A : Finset E) (closed : even G (edgeBits A)) : List (List E) :=
  Classical.choose (even_chamber_edges_decompose G A closed)

theorem chamberEvenTrailLists_spec (G : Graph V E) (A : Finset E) (closed : even G (edgeBits A)) :
    let lists := chamberEvenTrailLists G A closed
    (∀ l ∈ lists, ∃ u, BondWalk G u u l) ∧ lists.flatten.Nodup ∧ lists.flatten.toFinset = A :=
  Classical.choose_spec (even_chamber_edges_decompose G A closed)

theorem chamberEvenTrailLists_mem (G : Graph V E) (A : Finset E) (closed : even G (edgeBits A)) (e : E) :
    e ∈ (chamberEvenTrailLists G A closed).flatten ↔ e ∈ A := by
  have eq := (chamberEvenTrailLists_spec G A closed).2.2
  simpa only [List.mem_toFinset] using Finset.ext_iff.mp eq e

theorem chamberEvenTrailLists_toFinset [DecidableEq E] (G : Graph V E) (A : Finset E)
    (closed : even G (edgeBits A)) : (chamberEvenTrailLists G A closed).flatten.toFinset = A := by
  ext e
  rw [List.mem_toFinset]
  exact chamberEvenTrailLists_mem G A closed e

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberTrailOrder

-- P1 SOURCE PaperA.RelayChamberWalkRecordCost block
/-
module

public import PaperA.RelayChamberWalkRecords

/-! A bounded list of short walks pays both ingredients of the bridge
slot comparison. The same walks bound the size of the added mask and
give its connected record cover. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators symmDiff
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising.StaticWinding

variable {L : ℕ} [NeZero L]

theorem chamberNativeRecord_size_of_walks (K n : ℕ) (D : Finset (Bond L)) (word : Fin n → List (Bond L))
    (short : ∀ j, (word j).length+1 ≤ K) (contained : ∀ e ∈ D, ∃ j, e ∈ word j) : D.card ≤ n*(K-1) := by
  let union := (Finset.univ : Finset (Fin n)).biUnion fun j => (word j).toFinset
  have sub : D ⊆ union := by
    intro e he
    obtain ⟨j,hj⟩ := contained e he
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr hj⟩
  apply (Finset.card_le_card sub).trans
  have bound := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin n))
    (fun j => (word j).toFinset) (K-1) (by
      intro j _
      exact (List.toFinset_card_le _).trans (by have h := short j; omega))
  simpa only [Finset.card_univ,Fintype.card_fin] using bound

theorem chamberNativeBridgeSlot_marginal_of_walks {A : Type*} [Fintype A] [Nonempty A] (hL : 5 ≤ L)
    (x : ℝ) (hx : 0 < x) (hx₁ : x ≤ 1) (s : A → Finset (Bond L))
    (mask : Finset (Bond L) → Finset (Bond L)) (move : Finset (Bond L) → A → A)
    (fixed : ∀ D, Function.Injective (move D)) (inputs : Finset (A × Finset (Bond L)))
    (movesMask : ∀ p ∈ inputs, s (move (mask p.2) p.1) = s p.1 ∆ mask p.2) (K n : ℕ)
    (walks : ∀ p ∈ inputs, ∃ (u v : Fin n → Vertex L) (word : Fin n → List (Bond L)),
      (∀ j, BondWalk (graph L) (u j) (v j) (word j)) ∧ (∀ j, (word j).length+1 ≤ K) ∧
      ∀ e ∈ chamberBridgeAdded mask p.2, ∃ j, e ∈ word j)
    (mass : A × Finset (Bond L) → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (inputDensity : ∀ p ∈ inputs, mass p ≤ H * affineJoint x s p.1 p.2)
    (q : A × Finset (Bond L)) :
    (∑ p ∈ inputs.filter (fun p => chamberBridgeSlot mask move p = q), mass p) ≤
      (chamberNativeRecordBound L K n : ℝ) * (H/x^(n*(K-1))) * affineJoint x s q.1 q.2 := by
  apply chamberNativeBridgeSlot_marginal_of_cover hL x hx hx₁ s mask move fixed inputs movesMask K n (n*(K-1))
  · intro p hp
    obtain ⟨u,v,word,walk,short,contained⟩ := walks p hp
    exact chamberNativeRecordCover_of_walks K n _ u v word walk short contained
  · intro p hp
    obtain ⟨_,_,word,_,short,contained⟩ := walks p hp
    exact chamberNativeRecord_size_of_walks K n _ word short contained
  · exact hH
  · exact inputDensity

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberWalkRecordCost

-- P1 SOURCE PaperA.RelayChamberWiredExit block
/-
module

public import PaperA.FKWiredCubeArms
public import PaperA.FKSurfaceBulkPlusLimit
public import PaperA.IsingXiCubeCoefficient

/-! A free interior cube controls the plus magnetization by a single
Simon–Lieb first exit. The incident edges are retained in the wired graph. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators NNReal
open PaperA.Cubical PaperA.FK PaperA.FK.LocalArmDensity PaperA.Ising.FreeLatticeBox PaperA.CompletePauliLift

private theorem centeredVertex_not_wired (r : ℕ) (u : BoxVertex (r+1)) :
    ¬ wiredCubeBoundary (r+2) (centerVertices (Nat.le_succ (r+1)) u) := by
  apply (not_mem_boxOuterBoundary_iff _).mpr
  intro j
  rw [centerVertices_val]
  have fit := (u j).isLt
  omega

private theorem eq_of_boundary_eq_free {R : ℕ} {a b : BoxVertex R}
    (free : ¬ wiredCubeBoundary R b)
    (eq : boundaryVertex (wiredCubeBoundary R) a = boundaryVertex (wiredCubeBoundary R) b) : a = b := by
  rw [boundaryVertex_eq_free free] at eq
  by_cases wired : wiredCubeBoundary R a
  · rw [boundaryVertex_eq_wired wired] at eq
    cases eq
  · rw [boundaryVertex_eq_free wired] at eq
    exact congrArg Subtype.val (Sum.inr.inj eq)

private def centeredWiredCubeEmbedding (r : ℕ) :
    (boxGraph (r+1)).Embedding ((boxGraph (r+2)).collapseBoundary (wiredCubeBoundary (r+2))) := by
  let i := centerEmbedding (Nat.le_succ (r+1))
  let read := boundaryVertex (wiredCubeBoundary (r+2))
  refine ⟨⟨read ∘ i.vertex,?_⟩,i.edge,?_,?_⟩
  · intro a b eq
    exact i.vertex.injective (eq_of_boundary_eq_free (centeredVertex_not_wired r b) eq)
  · intro e
    exact congrArg read (i.src_eq e)
  · intro e
    exact congrArg read (i.dst_eq e)

private theorem centeredWiredCube_incident (r : ℕ) (e : BoxBond (r+2)) :
    let H := (boxGraph (r+2)).collapseBoundary (wiredCubeBoundary (r+2))
    let i := centeredWiredCubeEmbedding r
    H.src e ∈ (cubeInNext r).map i.vertex ∨ H.dst e ∈ (cubeInNext r).map i.vertex →
      e ∈ Set.range i.edge := by
  intro H i ends
  let embed := centerEmbedding (Nat.le_succ (r+1))
  have interior (v : BoxVertex (r+1)) (inside : v ∈ cubeInNext r) (j : Axis) :
      0 < (v j).val ∧ (v j).val < 2*(r+1) := by
    have bounds := (mem_cubeInNext v).mp inside j
    omega
  apply centerEmbedding_covers_interior (Nat.le_succ (r+1)) (cubeInNext r) interior e
  rcases ends with src | dst
  · obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp src
    have read : boundaryVertex (wiredCubeBoundary (r+2)) (embed.vertex v) =
        boundaryVertex (wiredCubeBoundary (r+2)) ((boxGraph (r+2)).src e) := eq
    exact Or.inl (Finset.mem_map.mpr ⟨v,hv,(eq_of_boundary_eq_free (centeredVertex_not_wired r v) read.symm).symm⟩)
  · obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp dst
    have read : boundaryVertex (wiredCubeBoundary (r+2)) (embed.vertex v) =
        boundaryVertex (wiredCubeBoundary (r+2)) ((boxGraph (r+2)).dst e) := eq
    exact Or.inr (Finset.mem_map.mpr ⟨v,hv,(eq_of_boundary_eq_free (centeredVertex_not_wired r v) read.symm).symm⟩)

theorem latticeBoxPlus_le_cubeCoefficient (K : ℝ≥0) (r : ℕ) :
    latticeBoxPlus K (r+1) ≤ cubeCoefficient (Real.tanh (K : ℝ)) r := by
  let H := (boxGraph (r+2)).collapseBoundary (wiredCubeBoundary (r+2))
  let i := centeredWiredCubeEmbedding r
  let S := (cubeInNext r).map i.vertex
  let root := i.vertex (center (r+1))
  let hub : BoundaryVertex (wiredCubeBoundary (r+2)) := .inl ()
  let x := Real.tanh (K : ℝ)
  let a (_ : BoxBond (r+2)) := x
  have xNonneg : 0 ≤ x := by
    unfold x
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [K.property]))) (by positivity)
  have xLe : x ≤ 1 := (Real.tanh_lt_one _).le
  have rootMem : root ∈ S := by
    apply Finset.mem_map_of_mem
    exact (mem_cubeInNext (center (r+1))).mpr (fun j => by
      change 1 ≤ r+1 ∧ r+1 ≤ 2*r+1
      omega)
  have outside : hub ∉ S := by
    intro hit
    obtain ⟨u,_,eq⟩ := Finset.mem_map.mp hit
    change boundaryVertex (wiredCubeBoundary (r+2)) (centerVertices (Nat.le_succ (r+1)) u) = .inl () at eq
    rw [boundaryVertex_eq_free (centeredVertex_not_wired r u)] at eq
    cases eq
  have rootEq : root = boundaryVertex (wiredCubeBoundary (r+2)) (center (r+2)) := by
    change boundaryVertex (wiredCubeBoundary (r+2)) (centerVertices (Nat.le_succ (r+1)) (center (r+1))) = _
    rw [centerVertices_center]
  have exitSum : (∑ j, exitWeight H a S root j) = cubeCoefficient x r := by
    have transport := i.sum_exitWeight_map a (cubeInNext r) (center (r+1)) (centeredWiredCube_incident r)
    exact transport.trans (cube_coefficient_eq_exitWeight x r)
  have corr : sourceCorrelation H a root hub ≤ cubeCoefficient x r := by
    calc
      _ ≤ ∑ j : BoxBond (r+2) × BoundaryVertex (wiredCubeBoundary (r+2)) ×
          BoundaryVertex (wiredCubeBoundary (r+2)),
          if Crosses H S j.1 j.2.1 j.2.2 then
            a j.1 * sourceCorrelationOn H a (internalEdges H S) root j.2.1 *
              sourceCorrelation H a j.2.2 hub else 0 :=
        sourceCorrelation_le_first_exit H a (fun _ => xNonneg) S rootMem outside
      _ ≤ ∑ j, exitWeight H a S root j := by
        apply Finset.sum_le_sum
        intro j _
        by_cases cross : Crosses H S j.1 j.2.1 j.2.2
        · simp only [exitWeight,cross,ite_true]
          exact mul_le_of_le_one_right
            (mul_nonneg xNonneg (sourceCorrelationOn_nonneg H a (fun _ => xNonneg) _ _ _))
            (sourceCorrelation_le_one H a (fun _ => ⟨xNonneg,xLe⟩) _ _)
        · simp [exitWeight,cross]
      _ = _ := exitSum
  rw [← wiredCubeConnection_eq_latticeBoxPlus K (r+1)]
  have parameter : (fun _ : BoxBond (r+2) => isingBondIntens (K : ℝ)) = bondFromActivity a :=
    (funext (fk_parameter_tanh (fun _ : BoxBond (r+2) => (K : ℝ)))).symm
  change graphEvent H (fun _ => isingBondIntens (K : ℝ))
    (fun ω => Reach H ω hub (boundaryVertex (wiredCubeBoundary (r+2)) (center (r+2)))) ≤ _
  rw [parameter,← rootEq,← sourceCorrelation_eq_fk_connected H a (fun _ => ⟨xNonneg,xLe⟩),
    sourceCorrelation_symm]
  exact corr

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.RelayChamberWiredExit

-- P1 SOURCE PaperA.RelayChamberWitnessBridge block
/-
module

public import PaperA.RelayChamberGlobalSlot
public import PaperA.RelayChamberBridgeFilling
public import PaperA.RelayChamberCylinderExact

/-! Two occupied walks with the same integer winding give the exact
target of the controlled bridge. Its native filling has a well-defined
quotient class inside the pair cylinder. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Ising.FreeLatticeBox
open PaperA.Relay.Current PaperA.Relay.Scan PaperA.PauliQuotient

variable {L R : ℕ} [NeZero L] {hL : 5 ≤ L} {d : Axis} {B : Axis → Arc L}

theorem chamberBridgeWalkMask_sub {A₀ A₁ D : Finset (Bond L)} {u v : Vertex L}
    {w₀ w₁ : List (Bond L)} {δ : Axis → ℤ}
    (p : SheetBondWalk A₀ u u w₀ δ) (q : SheetBondWalk A₁ v v w₁ δ)
    (s₀ : A₀ ⊆ D) (s₁ : A₁ ⊆ D) : chamberBridgeWalkMask w₀ w₁ ⊆ D := by
  intro e he
  by_contra absent
  have zero₀ : walkBits w₀ e=0 := by
    by_contra nz
    exact absent (s₀ (chamberSheetBondWalk_support p (mem_edgeSupport.mpr nz)))
  have zero₁ : walkBits w₁ e=0 := by
    by_contra nz
    exact absent (s₁ (chamberSheetBondWalk_support q (mem_edgeSupport.mpr nz)))
  exact (mem_edgeSupport.mp he) (by simp [zero₀,zero₁])

def ChamberOccupiedBridge.ofWindingWalks (C : ChamberPinchedBridge hL d B R)
    {ω A₀ A₁ : Finset (Bond L)} {u v : Vertex L} {w₀ w₁ : List (Bond L)} {δ : Axis → ℤ}
    (p : SheetBondWalk A₀ u u w₀ δ) (q : SheetBondWalk A₁ v v w₁ δ)
    (refOpen : C.support.map (pinchedNativeBond hL d C.shortRoom C.left C.right C.right_axial) ⊆ ω)
    (c₀ : A₀ ⊆ chamberPairCylinderBonds d B) (c₁ : A₁ ⊆ chamberPairCylinderBonds d B)
    (o₀ : A₀ ⊆ ω) (o₁ : A₁ ⊆ ω) : ChamberOccupiedBridge hL d B R ω := by
  let E := chamberBridgeWalkMask w₀ w₁
  have phys := (physical_iff hL (edgeBits E)).mp (chamberBridgeWalkMask_physical hL p q)
  exact ⟨C,E,refOpen,chamberBridgeWalkMask_sub p q c₀ c₁,chamberBridgeWalkMask_sub p q o₀ o₁,
    phys.1,show h (edgeBits E) d=0 by rw [phys.2]; rfl⟩

/-- Select the first winding from the native pinched witness and the
second from the occupied neighboring tube. -/
noncomputable def ChamberOccupiedBridge.ofNeighbor (C : ChamberPinchedBridge hL d B R) {ω A : Finset (Bond L)}
    (refOpen : C.support.map (pinchedNativeBond hL d C.shortRoom C.left C.right C.right_axial) ⊆ ω)
    (inside : A ⊆ chamberPairCylinderBonds d B) (opened : A ⊆ ω)
    (neighbor : ∃ (z : Vertex L) (word : List (Bond L)), SheetBondWalk A z z word (Pi.single d 1)) :
    ChamberOccupiedBridge hL d B R ω := by
  let first := pinchedWitness_native_integer_winding hL d C.shortRoom C.left_axial C.right_axial
    C.ports_agree C.count C.witness
  exact ofWindingWalks C first.choose_spec neighbor.choose_spec.choose_spec
    refOpen C.support_inside inside refOpen opened

theorem chamberBridgeWordLocal_full {w : FaceWord L} (fit : chamberBridgeWordLocal hL d B w) :
    (faceWordTwoChain hL w).val ∈ productChains (chamberPairCylinderRegion d B) 2 := by
  simpa only [List.take_length] using fit w.length

theorem chamberBridgeWord_sameClass {u v : FaceWord L}
    (insideU : chamberBridgeWordLocal hL d B u) (insideV : chamberBridgeWordLocal hL d B v)
    (same : faceWordMask u = faceWordMask v) :
    sectorClass (faceWordTwoChain hL u) = sectorClass (faceWordTwoChain hL v) := by
  apply chamberProduct_gauged_class_eq_reference (chamberPairCylinderRegion d B) d
    (chamberPairCylinderRegion_periodic d B)
  · change Grid.d 4 (recode faceKey (faceWordChain u)) = Grid.d 4 (recode faceKey (faceWordChain v))
    rw [← faceWordMask_chain u,← faceWordMask_chain v,same]
  · exact Submodule.add_mem _ (chamberBridgeWordLocal_full insideU) (chamberBridgeWordLocal_full insideV)

theorem ChamberOccupiedBridge.gaugedClass {ω : Finset (Bond L)} (P : ChamberOccupiedBridge hL d B R ω)
    (hR : 0 < R) (G H T : TwoChain L)
    (localG : G.val ∈ productChains (chamberPairCylinderRegion d B) 2)
    (localH : H.val ∈ productChains (chamberPairCylinderRegion d B) 2)
    (localT : T.val ∈ productChains (chamberPairCylinderRegion d B) 2)
    (ends : Grid.d 4 (G+faceWordTwoChain hL (P.nativeWord hR).word+H : TwoChain L).val=Grid.d 4 T.val) :
    sectorClass (G+faceWordTwoChain hL (P.nativeWord hR).word+H) = sectorClass T := by
  apply chamberProduct_gauged_class_eq_reference (chamberPairCylinderRegion d B) d
    (chamberPairCylinderRegion_periodic d B) _ _ ends
  change G.val+(faceWordTwoChain hL (P.nativeWord hR).word).val+H.val+T.val ∈ _
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ localG
    (chamberBridgeWordLocal_full (P.nativeWord hR).confined)) localH) localT

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberWitnessBridge

-- P1 SOURCE PaperA.RelayCriticalChamberScale block
/-
module

public import PaperA.RelayDensityExponent

/-! The integer chamber scale used in the near-transition gap estimate
has the stated square-root cost, with a uniform finite-size cutoff. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Topology
open Filter

def criticalChamberRadius (L : ℕ) : ℕ :=
  ⌊Real.sqrt ((L : ℝ)*Real.log L)⌋₊

def criticalChamberCost (L R : ℕ) : ℝ :=
  (R : ℝ) + ((L : ℝ)/R)*Real.log ((R : ℝ)+1) + Real.log L

theorem criticalChamberRadius_cost {L : ℕ} (size : 4 ≤ L)
    (logLarge : 1 ≤ Real.log (L : ℝ)) :
    1 ≤ criticalChamberRadius L ∧
      (criticalChamberRadius L : ℝ) ≤ Real.sqrt ((L : ℝ)*Real.log L) ∧
      criticalChamberCost L (criticalChamberRadius L) ≤ 6*Real.sqrt ((L : ℝ)*Real.log L) := by
  let ℓ := Real.log (L : ℝ)
  let t := Real.sqrt ((L : ℝ)*ℓ)
  let R := criticalChamberRadius L
  have large : (4 : ℝ) ≤ L := by exact_mod_cast size
  have pos : (0 : ℝ) < L := by linarith
  have logPos : 0 ≤ ℓ := (by norm_num : (0 : ℝ) ≤ 1).trans logLarge
  have logLe : ℓ ≤ L := (Real.log_le_sub_one_of_pos pos).trans (sub_le_self _ (by norm_num))
  have square : t^2 = (L : ℝ)*ℓ := Real.sq_sqrt (mul_nonneg pos.le logPos)
  have tLow : (2 : ℝ) ≤ t :=
    (Real.le_sqrt (by norm_num) (mul_nonneg pos.le logPos)).mpr (by
      have h := mul_le_mul_of_nonneg_left logLarge pos.le
      linarith only [h,large])
  have tHigh : t ≤ (L : ℝ) :=
    (Real.sqrt_le_iff.mpr ⟨pos.le,by rw [pow_two]; exact mul_le_mul_of_nonneg_left logLe pos.le⟩)
  have rHigh : (R : ℝ) ≤ t := Nat.floor_le (Real.sqrt_nonneg _)
  have next : t < (R : ℝ)+1 := Nat.lt_floor_add_one _
  have half : t/2 ≤ (R : ℝ) := by linarith
  have rPos : (0 : ℝ) < R := by linarith
  have rOne : 1 ≤ R := by exact_mod_cast (show (1 : ℝ) ≤ R by linarith)
  have lLow : ℓ ≤ t :=
    (Real.le_sqrt logPos (mul_nonneg pos.le logPos)).mpr
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right logLe logPos)
  have logR : Real.log ((R : ℝ)+1) ≤ 2*ℓ := by
    calc
      _ ≤ Real.log (2*(L : ℝ)) := Real.log_le_log (by linarith) (by linarith [rHigh,tHigh])
      _ = Real.log 2 + ℓ := Real.log_mul (by norm_num) pos.ne'
      _ ≤ _ := by
        have h : Real.log (2 : ℝ) ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
        linarith only [h]
  have middle : ((L : ℝ)/(R : ℝ))*Real.log ((R : ℝ)+1) ≤ 4*t := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ rPos).mpr
    calc
      _ ≤ (L : ℝ)*(2*ℓ) := mul_le_mul_of_nonneg_left logR pos.le
      _ = 4*t*(t/2) := by calc
        _ = 2*((L : ℝ)*ℓ) := by ring
        _ = _ := by rw [← square]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left half (by linarith)
  exact ⟨rOne,rHigh,by
    change (R : ℝ) + ((L : ℝ)/(R : ℝ))*Real.log ((R : ℝ)+1) + ℓ ≤ 6*t
    linarith only [rHigh,middle,lLow]⟩

theorem criticalChamberRadius_eventually_valid {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ L : ℕ in atTop,
      1 ≤ criticalChamberRadius L ∧ (criticalChamberRadius L : ℝ) ≤ c₀*(L : ℝ) ∧
        criticalChamberCost L (criticalChamberRadius L) ≤ 6*Real.sqrt ((L : ℝ)*Real.log L) := by
  have logOver : Tendsto (fun u : ℝ => Real.log u/u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have logL := logOver.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have near : ∀ᶠ L : ℕ in atTop, Real.log (L : ℝ)/(L : ℝ) < c₀^2 :=
    logL.eventually (gt_mem_nhds (pow_pos hc _))
  have large : ∀ᶠ L : ℕ in atTop, Real.exp 1 ≤ (L : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [near,large,eventually_ge_atTop (4 : ℕ)] with L tiny big size
  have pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have logLarge : 1 ≤ Real.log (L : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) big
  obtain ⟨low,high,cost⟩ := criticalChamberRadius_cost size logLarge
  have cap : Real.sqrt ((L : ℝ)*Real.log L) ≤ c₀*(L : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hc.le pos.le,?_⟩
    have le := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).mp tiny).le pos.le
    calc
      _ ≤ (L : ℝ)*(c₀^2*(L : ℝ)) := le
      _ = _ := by ring
  exact ⟨low,high.trans cap,cost⟩

/-- The gap at the optimized integer scale, conditional on the
chamber estimate with no inverse-correlation-length term. -/
theorem critical_chamber_gap_at_optimized_radius {c₀ C g : ℝ}
    (hc : 0 < c₀) (hC : 0 ≤ C) (hg : 0 ≤ g) (gap : ℕ → ℝ)
    (chamber : ∀ᶠ L : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ c₀*(L : ℝ) →
      g*Real.exp (-C*criticalChamberCost L R) ≤ gap L) :
    ∀ᶠ L : ℕ in atTop, g*Real.exp (-(6*C)*Real.sqrt ((L : ℝ)*Real.log L)) ≤ gap L := by
  filter_upwards [criticalChamberRadius_eventually_valid hc,chamber] with L geometry bound
  obtain ⟨low,high,cost⟩ := geometry
  have cap := mul_le_mul_of_nonneg_left cost hC
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hg).trans
    (bound (criticalChamberRadius L) low high)
  linarith only [cap]

end
end PaperA.Relay.Tube

-/
-- P1 END PaperA.RelayCriticalChamberScale
