module

public import PaperA.RelayNativeSystem
public import PaperA.RelayThomson

/-!
# K.1 · Signed Thomson bound

Paper label: relay:lem:thomson.

Checked Lean declarations:
- `PaperA.Relay.native_reference_signed_thomson`
- `PaperA.Relay.signed_thomson`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.DaviesComparison block
/-
module

public import PaperA.CoherenceTime
public import PaperA.RecoveryComparison
public import Mathlib.Topology.Instances.Matrix

/-! The physical comparison and recovery estimates of G.12 from a bound on
the diagonal part of the native Davies evolution. -/

@[expose] public section
namespace PaperA.DaviesComparison
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix Matrix.Norms.Operator
open PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.NativeSyndromeResolution PaperA.ThermalFrame
open PaperA.SectorMajorant PaperA.SyndromeSectors PaperA.SyndromeCoherence PaperA.CoherenceTime
open PaperA.FiniteBlockMajorant PaperA.DiamondNorm PaperA.DiamondBounds
open PaperA.MeasurePrepare PaperA.QuantumChannels PaperA.RecoveryComparison

variable {L : ℕ} [NeZero L]

/-- The native evolution on the physical space without a reference. -/
def nativeEvolutionMap (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (t : ℝ) :
    NativeOperator L →ₗ[ℂ] NativeOperator L :=
  (NormedSpace.exp ((t : ℂ) • nativeHeatBathGenerator hL w γ HLS)).toLinearMap

theorem amplify_nativeEvolutionMap {R : Type*} [Fintype R] [DecidableEq R]
    (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (t : ℝ) :
    amplify R (nativeEvolutionMap hL w γ HLS t) =
      (referenceHeatBathEvolution hL w γ HLS t).toLinearMap := by
  apply amplify_eq_of_kronecker
  intro A B
  exact referenceHeatBathEvolution_kronecker hL w γ HLS t A B

/-- The amplified semigroup preserves Hermiticity. -/
theorem amplify_nativeEvolutionMap_isHermitian {R : Type*} [Fintype R] [DecidableEq R]
    (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (hLS : HLSᴴ = HLS) (t : ℝ)
    (Y : RefOperator L R) (hY : Y.IsHermitian) :
    (amplify R (nativeEvolutionMap hL w γ HLS t) Y).IsHermitian := by
  rw [amplify_nativeEvolutionMap]
  let G := (t : ℂ) • referenceHeatBathGenerator (R := R) hL w γ HLS
  let y : (NativePauli.PhysicalConfig (L := L) × R) → (NativePauli.PhysicalConfig (L := L) × R) → ℂ := Y
  have hG (X : RefOperator L R) (hX : X.IsHermitian) : (Matrix.of (G X)).IsHermitian := by
    change ((t : ℂ) • referenceDaviesLinear hL (fun _ => w) (fun _ => w) HLS
      (fun _ ω => γ / (1 + Real.exp (-ω))) X).IsHermitian
    rw [referenceDaviesLinear_apply]
    have he : Matrix.IsHermitian (referenceDaviesGenerator hL (fun _ => w) (fun _ => w) HLS
        (fun _ ω => γ / (1 + Real.exp (-ω))) X) :=
      referenceDaviesGenerator_selfAdjoint hL _ _ HLS hLS _ X hX.eq
    exact he.smul (by change star (t : ℂ) = t; simp)
  have hpow (n : ℕ) : (Matrix.of ((G ^ n) y)).IsHermitian := by
    induction n with
    | zero =>
      rw [pow_zero, one_apply_eq_self]
      exact hY
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hG _ ih
  let ev : MatrixEnd (NativePauli.PhysicalConfig (L := L) × R) →L[ℂ]
      ((NativePauli.PhysicalConfig (L := L) × R) → (NativePauli.PhysicalConfig (L := L) × R) → ℂ) :=
    ContinuousLinearMap.apply ℂ _ y
  have hsum : HasSum (fun n : ℕ => ((Nat.factorial n : ℂ)⁻¹) • Matrix.of ((G ^ n) y))
      (Matrix.of (NormedSpace.exp G y)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) G).mapL ev
  exact (hsum.isSelfAdjoint (fun n => ((hpow n).smul
    (by change star ((Nat.factorial n : ℂ)⁻¹) = _; simp)).isSelfAdjoint)).isHermitian

/-- Evolution after projecting onto the syndrome-diagonal blocks. -/
def nativeDiagonalMap (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (t : ℝ) :
    NativeOperator L →ₗ[ℂ] NativeOperator L :=
  (nativeEvolutionMap hL w γ HLS t).comp (pinchingMap (nativeSyndromeProjector hL))

/-- The physical comparison splits into diagonal and coherence errors. -/
theorem native_approximation_le (hL : 5 ≤ L) (w γ : ℝ) (HLS : NativeOperator L) (t : ℝ)
    (M : NativeOperator L →ₗ[ℂ] NativeOperator L) :
    diamondNorm (nativeEvolutionMap hL w γ HLS t - M) ≤
      diamondNorm (nativeDiagonalMap hL w γ HLS t - M) + diamondNorm (coherenceMap hL w γ HLS t) := by
  let T := nativeEvolutionMap hL w γ HLS t
  let P := pinchingMap (nativeSyndromeProjector hL)
  have hsplit : T - M = (T.comp P - M) + T.comp (LinearMap.id - P) := by
    apply LinearMap.ext
    intro X
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    abel
  change diamondNorm (T - M) ≤ diamondNorm (T.comp P - M) + diamondNorm (T.comp (LinearMap.id - P))
  rw [hsplit]
  exact diamondNorm_add_le _ _

/-- Once the diagonal error is at most δ/2, G.11 supplies the other half
of the physical budget and the recovery bound follows for all logical dimensions. -/
theorem native_deadline_of_diagonal_bound (hL : 5 ≤ L) (w γ : ℝ) (hw : 0 < w) (hγ : 0 < γ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hLS : HLSᴴ = HLS)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℝ) (ht : coherenceTime L w γ (δ / 2) ≤ t)
    (σ : Syndrome (L := L) → NativeOperator L)
    (hσ : ∀ s, (σ s).PosSemidef) (htσ : ∀ s, Matrix.trace (σ s) = 1)
    (hdiag : diamondNorm (nativeDiagonalMap hL w γ HLS t -
      measurePrepare (nativeSyndromeProjector hL) σ) ≤ δ / 2) :
    diamondNorm (nativeEvolutionMap hL w γ HLS t - measurePrepare (nativeSyndromeProjector hL) σ) ≤ δ ∧
      ∀ (m : ℕ), 0 < m → ∀ (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] NativeOperator L), IsChannel E →
        ∀ (D : NativeOperator L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ), IsChannel D →
          2 * (1 - (m : ℝ)⁻¹) - δ ≤ diamondNorm (D.comp ((nativeEvolutionMap hL w γ HLS t).comp E) - LinearMap.id) := by
  have hcoh := coherenceDecay_lt L hL w γ hw hγ HLS ha hLS (δ / 2) (by linarith) (by linarith) t ht
  have hphys := native_approximation_le hL w γ HLS t (measurePrepare (nativeSyndromeProjector hL) σ)
  have happrox : diamondNorm (nativeEvolutionMap hL w γ HLS t -
      measurePrepare (nativeSyndromeProjector hL) σ) ≤ δ := by linarith
  refine ⟨happrox, ?_⟩
  intro m hm E hE D hD
  exact recovery_error_ge_of_measurePrepare_of_hermitian m hm (nativeEvolutionMap hL w γ HLS t)
    (fun Y hY => amplify_nativeEvolutionMap_isHermitian hL w γ HLS hLS t Y hY.1)
    (nativeSyndromeProjector hL) σ (nativeSyndromeProjector_selfAdjoint hL)
    (nativeSyndromeProjector_mul_self hL) (nativeSyndromeProjectors_complete hL)
    hσ htσ E hE D hD δ happrox

end
end PaperA.DaviesComparison
-/
-- P1 END PaperA.DaviesComparison

-- P1 SOURCE PaperA.LogicalFiber block
/-
module

public import PaperA.PauliQuotient

/-! The kernel of the physical syndrome map and its membrane coordinates. -/

@[expose] public section
namespace PaperA.LogicalFiber
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.PauliQuotient
open PaperA.NativeSyndromeCount PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

theorem boundaryOnTwoChains_zero_iff (hL : 5 ≤ L) (c : TwoChain L) :
    boundaryOnTwoChains c = 0 ↔ d 4 c.val = 0 := by
  let b := boundary₂ (faceCoordinates c.val)
  have hf := faceCoordinates_legal c.val
  have hb : ∀ e ∈ b.support, legalEdge e := boundary₂_valid_of_faces hf
  have he : d 4 c.val = recode edgeKey b := by
    rw [← d_faces _ hf, face_roundtrip hL _ (fun _ hw => c.property hw)]
  change b = 0 ↔ d 4 c.val = 0
  rw [he]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply Finsupp.mapDomain_injOn {e | legalEdge e}
      (fun _ h₁ _ h₂ he' => key_injective hL h₁ h₂ he') (fun {_} hz => hb _ hz) (by simp)
    change recode edgeKey b = recode edgeKey 0
    rwa [map_zero]

/-- A degree-two cycle maps to a quotient class of zero syndrome. -/
def cycleToSectorKernel (hL : 5 ≤ L) :
    torusTwoCycles L →ₗ[ZMod 2] LinearMap.ker (sectorBoundary hL) := by
  let f := (cubeBoundaries L).mkQ.comp ((torusTwoCycles L).inclusion inf_le_left)
  refine f.codRestrict _ (fun c => ?_)
  change boundaryOnTwoChains (⟨c.val, c.property.1⟩ : TwoChain L) = 0
  exact (boundaryOnTwoChains_zero_iff hL _).2 c.property.2

theorem cycleToSectorKernel_ker (hL : 5 ≤ L) :
    LinearMap.ker (cycleToSectorKernel hL) = torusTwoBoundaries L := by
  ext c
  change cycleToSectorKernel hL c = 0 ↔ c ∈ torusTwoBoundaries L
  have he : cycleToSectorKernel hL c = 0 ↔
      (Submodule.Quotient.mk (⟨c.val, c.property.1⟩ : TwoChain L) : SectorClass L) = 0 := by
    constructor
    · exact fun h => congrArg Subtype.val h
    · intro h
      apply Subtype.ext
      exact h
  rw [he, Submodule.Quotient.mk_eq_zero]
  rfl

theorem cycleToSectorKernel_surjective (hL : 5 ≤ L) :
    Function.Surjective (cycleToSectorKernel (L := L) hL) := by
  intro q
  obtain ⟨c, hc⟩ := (cubeBoundaries L).mkQ_surjective q.val
  have hb : boundaryOnTwoChains c = 0 := by
    change sectorBoundary hL (sectorClass c) = 0
    rw [show sectorClass c = q.val from hc]
    exact q.property
  let z : torusTwoCycles L := ⟨c.val, c.property, (boundaryOnTwoChains_zero_iff hL c).1 hb⟩
  exact ⟨z, Subtype.ext hc⟩

/-- The kernel in either Pauli sector is precisely the existing second homology. -/
def sectorKernelHomology (hL : 5 ≤ L) :
    torusSecondHomology L ≃ₗ[ZMod 2] LinearMap.ker (sectorBoundary hL) := by
  unfold torusSecondHomology
  rw [← cycleToSectorKernel_ker hL]
  exact (cycleToSectorKernel hL).quotKerEquivOfSurjective (cycleToSectorKernel_surjective hL)

/-- Zero-syndrome translations are a submodule of the phase-free Pauli quotient. -/
def logicalKernel (hL : 5 ≤ L) : Submodule (ZMod 2) (PauliClass L) :=
  (LinearMap.ker (sectorBoundary hL)).prod (LinearMap.ker (sectorBoundary hL))

/-- The two Pauli sectors each contribute six independent binary membrane coordinates. -/
def logicalKernelCoordinates (hL : 5 ≤ L) : logicalKernel hL ≃ₗ[ZMod 2]
    (MembraneDirection → ZMod 2) × (MembraneDirection → ZMod 2) := by
  let E := (sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L)
  exact (Submodule.prodEquiv _ _).trans (E.prodCongr E)

theorem syndrome_eq_iff_sub_mem (hL : 5 ≤ L) (x y : PauliClass L) :
    syndrome hL x = syndrome hL y ↔ x - y ∈ logicalKernel hL := by
  constructor
  · intro h
    have he := congrArg Subtype.val h
    change sectorBoundary hL (x.1 - y.1) = 0 ∧ sectorBoundary hL (x.2 - y.2) = 0
    rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero]
    exact Prod.mk.inj he
  · intro h
    change sectorBoundary hL (x.1 - y.1) = 0 ∧ sectorBoundary hL (x.2 - y.2) = 0 at h
    rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at h
    exact Subtype.ext (Prod.ext h.1 h.2)

theorem mem_logicalKernel_iff (hL : 5 ≤ L) (x : PauliClass L) :
    x ∈ logicalKernel hL ↔ syndrome hL x = zeroSyndrome := by
  have hz : syndrome (L := L) hL 0 = zeroSyndrome := by
    apply Subtype.ext
    change (sectorBoundary hL 0, sectorBoundary hL 0) = (0, 0)
    simp
  rw [← hz, syndrome_eq_iff_sub_mem, sub_zero]

abbrev SyndromeFiber (hL : 5 ≤ L) (s : Syndrome (L := L)) := {x : PauliClass L // syndrome hL x = s}

/-- Any chosen representative serves as the origin of its syndrome fiber. -/
def fiberEquivKernel (hL : 5 ≤ L) (s : Syndrome (L := L)) (base : SyndromeFiber hL s) :
    SyndromeFiber hL s ≃ logicalKernel hL where
  toFun x := ⟨x.val - base.val, (syndrome_eq_iff_sub_mem hL _ _).1 (x.property.trans base.property.symm)⟩
  invFun k := ⟨k.val + base.val, by
    have he := (syndrome_eq_iff_sub_mem hL (k.val + base.val) base.val).2
      (by rw [add_sub_cancel_right]; exact k.property)
    exact he.trans base.property⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv k := Subtype.ext (add_sub_cancel_right _ _)

/-- The representative defined by the primal and dual fillings of a correction. -/
def correctionRepresentative (hL : 5 ≤ L) (R : R1BData (L := L)) (s : Syndrome (L := L)) :
    SyndromeFiber hL s := by
  let a := R.primalCorrection s
  let b := R.dualCorrection s
  have ha := R.primal_fills s
  have hb := R.dual_fills s
  let x : TwoChain L := ⟨recode faceKey a, recode_faces_grade hL a ha.1⟩
  let y : TwoChain L := ⟨recode faceKey b, recode_faces_grade hL b hb.1⟩
  refine ⟨(sectorClass x, sectorClass y), Subtype.ext (Prod.ext ?_ ?_)⟩
  · change boundary₂ (faceCoordinates (recode faceKey a)) = s.val.1
    rw [physical_roundtrip hL ha.1, ha.2]
  · change boundary₂ (faceCoordinates (recode faceKey b)) = s.val.2
    rw [physical_roundtrip hL hb.1, hb.2]

/-- The correction labels the fiber by two six-bit membrane coordinates. -/
def fiberCoordinates (hL : 5 ≤ L) (R : R1BData (L := L)) (s : Syndrome (L := L)) :
    SyndromeFiber hL s ≃ (MembraneDirection → ZMod 2) × (MembraneDirection → ZMod 2) :=
  (fiberEquivKernel hL s (correctionRepresentative hL R s)).trans (logicalKernelCoordinates hL).toEquiv

theorem logicalKernel_card (hL : 5 ≤ L) : Nat.card (logicalKernel (L := L) hL) = 4096 := by
  rw [Nat.card_congr (logicalKernelCoordinates hL).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fun, ZMod.card, membraneDirection_card]
  decide

theorem syndromeFiber_card (hL : 5 ≤ L) (s : Syndrome (L := L)) : Nat.card (SyndromeFiber hL s) = 4096 := by
  obtain ⟨x, hx⟩ := syndrome_surjective hL s
  rw [Nat.card_congr (fiberEquivKernel hL s ⟨x, hx⟩), logicalKernel_card]

/-- Separate the syndrome from the two sets of logical bits using a fixed correction. -/
def quotientCoordinates (hL : 5 ≤ L) (R : R1BData (L := L)) : PauliClass L ≃
    Syndrome (L := L) × ((MembraneDirection → ZMod 2) × (MembraneDirection → ZMod 2)) :=
  (Equiv.sigmaFiberEquiv (syndrome hL)).symm.trans (Equiv.sigmaEquivProdOfEquiv (fiberCoordinates hL R))

theorem pauliClass_card (hL : 5 ≤ L) : Nat.card (PauliClass L) = 2 ^ (6 * L ^ 4 + 6) := by
  rw [Nat.card_congr (quotientCoordinates hL (canonicalR1BShortBranchDataExtension hL)),
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, nativeSyndrome_card hL,
    Fintype.card_fun, ZMod.card, membraneDirection_card]
  change 2 ^ (6 * L ^ 4 - 6) * 2 ^ 12 = 2 ^ (6 * L ^ 4 + 6)
  have hp : 6 ≤ 6 * L ^ 4 := by
    have ht : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  rw [← pow_add]
  congr 1
  omega

theorem syndrome_add_kernel (hL : 5 ≤ L) (x : PauliClass L) (k : logicalKernel hL) :
    syndrome hL (x + k.val) = syndrome hL x := by
  apply (syndrome_eq_iff_sub_mem hL _ _).2
  rw [add_comm x k.val, add_sub_cancel_right]
  exact k.property

/-- Translation of functions by a zero-syndrome Pauli class. -/
def translate (hL : 5 ≤ L) (k : logicalKernel hL) : (PauliClass L → ℝ) →ₗ[ℝ] PauliClass L → ℝ :=
  LinearMap.funLeft ℝ ℝ (fun x => x + k.val)

theorem generator_comp_translate (hL : 5 ≤ L) (w γ : ℝ) (k : logicalKernel hL) :
    (generator hL w γ).mulVecLin.comp (translate hL k) =
      (translate hL k).comp (generator hL w γ).mulVecLin := by
  apply LinearMap.ext
  intro f
  funext x
  have hm (a : PaperA.ThermalDynamics.SingleFaceLabel L) :
      move hL a x + k.val = move hL a (x + k.val) := add_right_comm x _ _
  change (generator hL w γ *ᵥ translate hL k f) x = (generator hL w γ *ᵥ f) (x + k.val)
  rw [generator_mulVec, generator_mulVec]
  simp only [translate, LinearMap.funLeft_apply, hm]
  rw [syndrome_add_kernel hL x k]

noncomputable instance (hL : 5 ≤ L) : Fintype (logicalKernel hL) := Fintype.ofFinite _

noncomputable instance (hL : 5 ≤ L) (s : Syndrome (L := L)) : Fintype (SyndromeFiber hL s) :=
  Fintype.ofFinite _

/-- Uniform logical average, with the original factor 1/4096. -/
def logicalAverage (hL : 5 ≤ L) : (PauliClass L → ℝ) →ₗ[ℝ] PauliClass L → ℝ :=
  ((4096 : ℝ)⁻¹) • ∑ k : logicalKernel hL, translate hL k

theorem logicalAverage_eq_fiber_average (hL : 5 ≤ L) (f : PauliClass L → ℝ) (x : PauliClass L) :
    logicalAverage hL f x = (4096 : ℝ)⁻¹ * ∑ y : SyndromeFiber hL (syndrome hL x), f y.val := by
  let e := (fiberEquivKernel hL (syndrome hL x) ⟨x, rfl⟩).symm
  have h := e.sum_comp (fun y : SyndromeFiber hL (syndrome hL x) => f y.val)
  simp only [logicalAverage, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, translate, LinearMap.funLeft_apply]
  congr 1
  refine (Finset.sum_congr rfl (fun k _ => ?_)).trans h
  exact congrArg f (show x + k.val = k.val + x from add_comm _ _)

theorem logicalAverage_eq_of_syndrome_eq (hL : 5 ≤ L) (f : PauliClass L → ℝ)
    (x y : PauliClass L) (h : syndrome hL x = syndrome hL y) :
    logicalAverage hL f x = logicalAverage hL f y := by
  rw [logicalAverage_eq_fiber_average, logicalAverage_eq_fiber_average, h]

theorem logicalAverage_idempotent (hL : 5 ≤ L) (f : PauliClass L → ℝ) :
    logicalAverage hL (logicalAverage hL f) = logicalAverage hL f := by
  funext x
  rw [logicalAverage_eq_fiber_average]
  have h (y : SyndromeFiber hL (syndrome hL x)) :
      logicalAverage hL f y.val = logicalAverage hL f x :=
    logicalAverage_eq_of_syndrome_eq hL f y.val x y.property
  have hc : Fintype.card (SyndromeFiber hL (syndrome hL x)) = 4096 :=
    Nat.card_eq_fintype_card.symm.trans (syndromeFiber_card hL (syndrome hL x))
  simp only [h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc]
  rw [← mul_assoc]
  norm_num

theorem generator_comp_logicalAverage (hL : 5 ≤ L) (w γ : ℝ) :
    (generator hL w γ).mulVecLin.comp (logicalAverage hL) =
      (logicalAverage hL).comp (generator hL w γ).mulVecLin := by
  apply LinearMap.ext
  intro f
  simp only [logicalAverage, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun F : (PauliClass L → ℝ) →ₗ[ℝ] PauliClass L → ℝ => F f)
    (generator_comp_translate hL w γ k)

end
end PaperA.LogicalFiber
-/
-- P1 END PaperA.LogicalFiber

-- P1 SOURCE PaperA.RecoveryComparison block
/-
module

public import PaperA.MeasurePrepare
public import PaperA.NativeDavies
public import PaperA.NativeSyndromeResolution

/-! The recovery part of G.12 from a physical diamond-norm approximation. -/

@[expose] public section
namespace PaperA.RecoveryComparison
noncomputable section

open scoped BigOperators Classical ComplexOrder Matrix
open Matrix PaperA.DiamondNorm PaperA.DiamondBounds PaperA.EntanglementWitness
open PaperA.MeasurePrepare PaperA.QuantumChannels PaperA.TraceNorm

/-- A physical diamond-norm bound controls the recovered channel's error
against the identity for every CPTP encoder and terminal recovery. -/
theorem recovery_error_ge_of_measurePrepare_of_hermitian {I ι : Type*}
    [Fintype I] [DecidableEq I] [Fintype ι]
    (m : ℕ) (hm : 0 < m) (T : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hT : ∀ Y : Matrix (I × Fin m) (I × Fin m) ℂ, Y.PosSemidef → (amplify (Fin m) T Y).IsHermitian)
    (P : ι → Matrix I I ℂ) (σ : ι → Matrix I I ℂ)
    (hP : ∀ s, (P s)ᴴ = P s) (hPP : ∀ s, P s * P s = P s) (hI : ∑ s, P s = 1)
    (hσ : ∀ s, (σ s).PosSemidef) (htσ : ∀ s, Matrix.trace (σ s) = 1)
    (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix I I ℂ) (hE : IsChannel E)
    (D : Matrix I I ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) (hD : IsChannel D)
    (ε : ℝ) (happrox : diamondNorm (T - measurePrepare P σ) ≤ ε) :
    2 * (1 - (m : ℝ)⁻¹) - ε ≤ diamondNorm (D.comp (T.comp E) - LinearMap.id) := by
  let M := measurePrepare P σ
  have hM : IsEntanglementBreaking M := measurePrepare_entanglementBreaking P σ hP hPP hI hσ htσ
  have hDM : IsEntanglementBreaking (D.comp M) := by
    rw [show M = measurePrepare P σ from rfl, comp_measurePrepare]
    exact measurePrepare_entanglementBreaking P _ hP hPP hI
      (fun s => hD.posSemidef (hσ s)) (fun s => (hD.1 _).trans (htσ s))
  let Φ := bellState m
  let Y := amplify (Fin m) E Φ
  let X := amplify (Fin m) (T - M) Y
  let A := amplify (Fin m) (D.comp (T.comp E)) Φ
  let B := amplify (Fin m) ((D.comp M).comp E) Φ
  have hΦ := bellVector_normalized m hm
  have hΦpos : Φ.PosSemidef := pureState_posSemidef _ hΦ
  have hΦtr : Matrix.trace Φ = 1 := pureState_trace _ hΦ
  have hY := hE.2 m Φ hΦpos
  have hYtr : Matrix.trace Y = 1 := (trace_amplify E hE.1 Φ).trans hΦtr
  have hYnorm : traceNorm Y = 1 := by rw [traceNorm_posSemidef hY, hYtr, Complex.one_re]
  have hX : X.IsHermitian := by
    dsimp only [X]
    rw [amplify_sub, LinearMap.sub_apply]
    exact (hT Y hY).sub (separable_posSemidef (hM m Y hY hYtr)).1
  have hXnorm : traceNorm X ≤ ε := (test_le_diamondNorm (T - M) m Y hYnorm.le).trans happrox
  have hB : Separable B := entanglementBreaking_comp_channel hDM hE m Φ hΦpos hΦtr
  have hdiff : A - B = amplify (Fin m) D X := by
    simp only [A, B, X, Y, amplify_comp, amplify_sub, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  have hAB : traceNorm (A - B) ≤ ε := by
    rw [hdiff]
    exact (traceNorm_map_hermitian_le (amplify (Fin m) D) (hD.2 m) (trace_amplify D hD.1) hX).trans hXnorm
  have hA : traceNorm (A - Φ) ≤ diamondNorm (D.comp (T.comp E) - LinearMap.id) := by
    have h := test_le_diamondNorm (D.comp (T.comp E) - LinearMap.id) m Φ (bellState_traceNorm m hm).le
    exact h
  have hsplit : Φ - B = (-1 : ℂ) • (A - Φ) + (A - B) := by rw [neg_one_smul]; abel
  have htriangle : traceNorm (Φ - B) ≤ traceNorm (A - Φ) + traceNorm (A - B) := by
    rw [hsplit]
    simpa only [traceNorm_smul, norm_neg, norm_one, one_mul] using
      traceNorm_add_le ((-1 : ℂ) • (A - Φ)) (A - B)
  have hlower := separable_bell_distance_ge m hm hB
  linarith

/-- The recovery bound with an arbitrary CPTP physical channel. -/
theorem recovery_error_ge_of_measurePrepare {I ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι]
    (m : ℕ) (hm : 0 < m) (T : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (hT : IsChannel T)
    (P : ι → Matrix I I ℂ) (σ : ι → Matrix I I ℂ)
    (hP : ∀ s, (P s)ᴴ = P s) (hPP : ∀ s, P s * P s = P s) (hI : ∑ s, P s = 1)
    (hσ : ∀ s, (σ s).PosSemidef) (htσ : ∀ s, Matrix.trace (σ s) = 1)
    (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix I I ℂ) (hE : IsChannel E)
    (D : Matrix I I ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) (hD : IsChannel D)
    (ε : ℝ) (happrox : diamondNorm (T - measurePrepare P σ) ≤ ε) :
    2 * (1 - (m : ℝ)⁻¹) - ε ≤ diamondNorm (D.comp (T.comp E) - LinearMap.id) :=
  recovery_error_ge_of_measurePrepare_of_hermitian m hm T (fun Y hY => (hT.2 m Y hY).1)
    P σ hP hPP hI hσ htσ E hE D hD ε happrox

open PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.NativeSyndromeResolution PaperA.ThermalFrame in
/-- The projective comparison in G.12 measures the native physical syndrome. -/
theorem native_recovery_error_ge {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (m : ℕ) (hm : 0 < m) (T : NativeOperator L →ₗ[ℂ] NativeOperator L) (hT : IsChannel T)
    (σ : Syndrome (L := L) → NativeOperator L)
    (hσ : ∀ s, (σ s).PosSemidef) (htσ : ∀ s, Matrix.trace (σ s) = 1)
    (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] NativeOperator L) (hE : IsChannel E)
    (D : NativeOperator L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) (hD : IsChannel D)
    (ε : ℝ) (happrox : diamondNorm (T - measurePrepare (nativeSyndromeProjector hL) σ) ≤ ε) :
    2 * (1 - (m : ℝ)⁻¹) - ε ≤ diamondNorm (D.comp (T.comp E) - LinearMap.id) :=
  recovery_error_ge_of_measurePrepare m hm T hT (nativeSyndromeProjector hL) σ
    (nativeSyndromeProjector_selfAdjoint hL) (nativeSyndromeProjector_mul_self hL)
    (nativeSyndromeProjectors_complete hL) hσ htσ E hE D hD ε happrox

end
end PaperA.RecoveryComparison
-/
-- P1 END PaperA.RecoveryComparison

-- P1 SOURCE PaperA.RelayNativeSystem block
/-
module

public import PaperA.RelayThomson
public import PaperA.LogicalFiber
public import PaperA.PairSurvivalRates

/-! Instantiation of the signed Thomson bound on the actual native
single-face labels and legal syndrome space, for any filling section. -/

@[expose] public section
namespace PaperA.Relay

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

abbrev SyndromeSection (hL : 5 ≤ L) := ∀ s : Syndrome (L := L), SyndromeFiber hL s

def sectionIncrement (hL : 5 ≤ L) (base : SyndromeSection hL)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L) : logicalKernel hL :=
  ⟨move hL a (base s).val - (base (updateSyndrome hL a s)).val,
    (syndrome_eq_iff_sub_mem hL _ _).1 (by
      rw [syndrome_move, (base s).property, (base (updateSyndrome hL a s)).property])⟩

private theorem pauli_sub_eq_add (x y : PauliClass L) : x - y = x + y := by
  apply (sub_eq_iff_eq_add).mpr
  rw [add_assoc, ZModModule.add_self, add_zero]

theorem sectionIncrement_rev (hL : 5 ≤ L) (base : SyndromeSection hL)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    sectionIncrement hL base (updateSyndrome hL a s) a = sectionIncrement hL base s a := by
  apply Subtype.ext
  simp only [sectionIncrement]
  rw [pauli_sub_eq_add, pauli_sub_eq_add]
  rw [show updateSyndrome hL a (updateSyndrome hL a s) = s from updateSyndrome_involutive hL a s]
  unfold move
  ac_rfl

/-- Shift the filling at each syndrome by a zero-syndrome logical class. -/
def shiftSection (hL : 5 ≤ L) (base : SyndromeSection hL)
    (b : Syndrome (L := L) → logicalKernel hL) : SyndromeSection hL :=
  fun s => ⟨(base s).val + (b s).val, (syndrome_add_kernel hL _ _).trans (base s).property⟩

/-- The change of filling produces exactly the two endpoint terms in
the gauge shift of the logical increment. -/
theorem sectionIncrement_shift (hL : 5 ≤ L) (base : SyndromeSection hL)
    (b : Syndrome (L := L) → logicalKernel hL) (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    sectionIncrement hL (shiftSection hL base b) s a =
      sectionIncrement hL base s a + b s + b (updateSyndrome hL a s) := by
  apply Subtype.ext
  change ((base s).val + (b s).val + labelClass hL a) -
        ((base (updateSyndrome hL a s)).val + (b (updateSyndrome hL a s)).val) =
      ((base s).val + labelClass hL a - (base (updateSyndrome hL a s)).val) +
        (b s).val + (b (updateSyndrome hL a s)).val
  rw [pauli_sub_eq_add, pauli_sub_eq_add]
  ac_rfl

def nativeSectionSign (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (s : Syndrome (L := L)) (a : SingleFaceLabel L) : ℝ :=
  if χ (sectionIncrement hL base s a) = 0 then 1 else -1

def nativeKMSSignedSystem (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2)
    (R : SingleFaceKMSRates (L := L)) : SignedSystem (Syndrome (L := L)) (SingleFaceLabel L) where
  jump s a := updateSyndrome hL a s
  sign := nativeSectionSign hL base χ
  rate s a := R.rate a (bohrDrop hL wX wZ a s)
  π := syndromeGibbsWeight wX wZ
  jump_rev s a := updateSyndrome_involutive hL a s
  sign_rev s a := by simp only [nativeSectionSign, sectionIncrement_rev]
  sign_sq s a := by unfold nativeSectionSign; split <;> norm_num
  rate_nonneg _ _ := R.rate_nonneg _ _
  mass_pos s := by
    unfold syndromeGibbsWeight gibbsWeight
    exact div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)
  mass_sum := (syndromeGibbsLaw wX wZ).normalized
  balance s a := (syndromeGibbs_KMS_balance_of_profile hL wX wZ R a s).symm

def referenceRelayRates (γ : ℝ) (hγ : 0 < γ) : SingleFaceKMSRates (L := L) where
  gamma0 := γ
  gamma0_pos := hγ
  rate _ ω := γ / (1 + Real.exp (-ω))
  rate_nonneg _ _ := by positivity
  rate_cap _ ω := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg hγ.le (Real.exp_pos (-ω)).le]
  kms _ ω := by
    rw [neg_neg, Real.exp_neg]
    have h := Real.exp_pos ω
    field_simp [h.ne']
    ring

def referenceRateFloor (w γ : ℝ) : ℝ := γ * PaperA.PairChainSurvival.gw w

theorem native_reference_rate_floor (hL : 5 ≤ L) (base : SyndromeSection hL)
    (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) {w γ : ℝ} (hw : 0 ≤ w) (hγ : 0 < γ)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    referenceRateFloor w γ ≤
      (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ (referenceRelayRates γ hγ)).rate s a := by
  change γ * PaperA.PairChainSurvival.gw w ≤ γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a s))
  rw [PaperA.LocalAgreement.nativeHeatBath_eq_localRate]
  exact PaperA.PairChainSurvival.heatBathRate_ge w γ hw hγ.le _

theorem referenceRateFloor_eq (w γ : ℝ) :
    referenceRateFloor w γ = γ / (1 + (Real.exp (-w) ^ 4)⁻¹) := by
  have h : (Real.exp (-w) ^ 4)⁻¹ = Real.exp (4 * w) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  rw [h, referenceRateFloor, PaperA.PairChainSurvival.gw, mul_one_div]

/-- Relay:lem:thomson for the paper's actual reference heat bath.
The filling section and the random path with its three estimates are inputs. -/
theorem native_reference_signed_thomson {P : Type*} [Fintype P]
    (hL : 5 ≤ L) (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2)
    {w γ ζ : ℝ} (hw : 0 ≤ w) (hγ : 0 < γ) (hζ : 0 < ζ)
    (q : P → ℝ) (hq : ∀ β, 0 ≤ q β) (hm : ∑ β, q β = 1) (N : ℕ) {D C : ℝ}
    (paths : P → NativePath
      (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ (referenceRelayRates γ hγ)) N)
    (hneg : ∀ β, (paths β).transportSign N = -1)
    (hD : ∀ i ≤ N, ∀ s, timeMarginal q paths i s ≤ D * syndromeGibbsWeight (fun _ => w) (fun _ => w) s)
    (hC₀ : ∀ s, timeMarginal q paths 0 s ≤ C * syndromeGibbsWeight (fun _ => w) (fun _ => w) s)
    (hCₙ : ∀ s, timeMarginal q paths N s ≤ C * syndromeGibbsWeight (fun _ => w) (fun _ => w) s) :
    4 ≤ (2 * ζ * (N : ℝ) ^ 2 * D / referenceRateFloor w γ + 4 * C) *
      (1 - (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ
        (referenceRelayRates γ hγ)).resolventMean ζ hζ) := by
  have hfloor : 0 < referenceRateFloor w γ :=
    mul_pos hγ (PaperA.PairChainSurvival.gw_bounds w).1
  exact signed_thomson q hq hm paths hneg hfloor hζ (native_reference_rate_floor hL base χ hw hγ) hD hC₀ hCₙ

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayNativeSystem

-- P1 SOURCE PaperA.RelaySignedLaplacian block
/-
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The finite signed Laplacian and resolvent identities in Appendix R's
thermal-relay argument. Reverse transitions use the original edge label. -/

@[expose] public section
namespace PaperA.Relay

noncomputable section
open scoped BigOperators Classical

variable {S A : Type*}

/-- A finite reversible labelled jump system with a sign on each directed
edge. A reversal has the same label, sign, and stationary conductance. -/
structure SignedSystem (S A : Type*) [Fintype S] where
  jump : S → A → S
  sign : S → A → ℝ
  rate : S → A → ℝ
  π : S → ℝ
  jump_rev (s : S) (a : A) : jump (jump s a) a = s
  sign_rev (s : S) (a : A) : sign (jump s a) a = sign s a
  sign_sq (s : S) (a : A) : sign s a ^ 2 = 1
  rate_nonneg (s : S) (a : A) : 0 ≤ rate s a
  mass_pos (s : S) : 0 < π s
  mass_sum : ∑ s, π s = 1
  balance (s : S) (a : A) : π (jump s a) * rate (jump s a) a = π s * rate s a

variable [Fintype S] [Fintype A]

namespace SignedSystem

def diff (M : SignedSystem S A) (f : S → ℝ) (s : S) (a : A) : ℝ :=
  f s - M.sign s a * f (M.jump s a)

def energy (M : SignedSystem S A) (f : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s, ∑ a, M.π s * M.rate s a * M.diff f s a ^ 2

def dot (M : SignedSystem S A) (f g : S → ℝ) : ℝ := ∑ s, M.π s * f s * g s
def normSq (M : SignedSystem S A) (f : S → ℝ) : ℝ := ∑ s, M.π s * f s ^ 2
def mean (M : SignedSystem S A) (f : S → ℝ) : ℝ := ∑ s, M.π s * f s

theorem energy_nonneg (M : SignedSystem S A) (f : S → ℝ) : 0 ≤ M.energy f := by
  unfold energy
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (M.mass_pos s).le (M.rate_nonneg s a)) (sq_nonneg _)

omit [Fintype A] in
theorem normSq_nonneg (M : SignedSystem S A) (f : S → ℝ) : 0 ≤ M.normSq f :=
  Finset.sum_nonneg fun s _ => mul_nonneg (M.mass_pos s).le (sq_nonneg _)

omit [Fintype A] in
theorem eq_zero_of_normSq_eq_zero (M : SignedSystem S A) (f : S → ℝ) (hf : M.normSq f = 0) :
    f = 0 := by
  funext s
  change f s = 0
  have h : M.π s * f s ^ 2 ≤ M.normSq f := Finset.single_le_sum
    (s := Finset.univ) (f := fun u => M.π u * f u ^ 2)
    (fun u _ => mul_nonneg (M.mass_pos u).le (sq_nonneg _)) (Finset.mem_univ s)
  rw [hf] at h
  have hsq : f s ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h (M.mass_pos s)
  nlinarith only [hsq, sq_nonneg (f s)]

/-- The Laplacian with the original forward labels and rates. -/
def laplacian (M : SignedSystem S A) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f s := ∑ a, M.rate s a * M.diff f s a
  map_add' f g := by
    funext s
    change (∑ a, M.rate s a * M.diff (f + g) s a) =
      (∑ a, M.rate s a * M.diff f s a) + ∑ a, M.rate s a * M.diff g s a
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [diff, Pi.add_apply]
    ring
  map_smul' c f := by
    funext s
    change (∑ a, M.rate s a * M.diff (c • f) s a) = c * ∑ a, M.rate s a * M.diff f s a
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [diff, Pi.smul_apply, smul_eq_mul]
    ring

@[simp] theorem laplacian_apply (M : SignedSystem S A) (f : S → ℝ) (s : S) :
    M.laplacian f s = ∑ a, M.rate s a * M.diff f s a := rfl

theorem dot_laplacian (M : SignedSystem S A) (f : S → ℝ) :
    M.dot f (M.laplacian f) = M.energy f := by
  let forward (s : S) (a : A) := M.π s * M.rate s a * (f s * M.diff f s a)
  let reverse (s : S) (a : A) := M.π s * M.rate s a *
    (f (M.jump s a) * (f (M.jump s a) - M.sign s a * f s))
  have hrev : (∑ s, ∑ a, reverse s a) = ∑ s, ∑ a, forward s a := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    let e : S ≃ S := ⟨fun s => M.jump s a, fun s => M.jump s a,
      (fun s => M.jump_rev s a), (fun s => M.jump_rev s a)⟩
    calc
      _ = ∑ s, forward (e s) a := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [reverse, forward, e, Equiv.coe_fn_mk, diff, M.jump_rev, M.sign_rev, M.balance]
      _ = _ := Equiv.sum_comp e (fun s => forward s a)
  have hpoint (s : S) (a : A) :
      M.π s * M.rate s a * M.diff f s a ^ 2 = forward s a + reverse s a := by
    unfold forward reverse
    rw [← mul_add]
    apply congrArg (fun z => M.π s * M.rate s a * z)
    unfold diff
    linear_combination (f (M.jump s a)) ^ 2 * (M.sign_sq s a)
  calc
    _ = ∑ s, ∑ a, forward s a := by
      simp only [dot, laplacian_apply, Finset.mul_sum, forward]
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = M.energy f := by
      simp only [energy, hpoint, Finset.sum_add_distrib, hrev]
      ring

def shifted (M : SignedSystem S A) (ζ : ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
  M.laplacian + ζ • LinearMap.id

theorem shifted_apply (M : SignedSystem S A) (ζ : ℝ) (f : S → ℝ) (s : S) :
    M.shifted ζ f s = M.laplacian f s + ζ * f s := rfl

private theorem dot_shifted (M : SignedSystem S A) (ζ : ℝ) (f : S → ℝ) :
    M.dot f (M.shifted ζ f) = M.energy f + ζ * M.normSq f := by
  rw [← M.dot_laplacian f]
  simp only [dot, shifted_apply, normSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem shifted_injective (M : SignedSystem S A) {ζ : ℝ} (hζ : 0 < ζ) :
    Function.Injective (M.shifted ζ) := by
  intro f g hfg
  have hmap : M.shifted ζ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  have hE := M.dot_shifted ζ (f - g)
  rw [hmap] at hE
  simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hE
  have hnorm : M.normSq (f - g) = 0 := by
    have := M.energy_nonneg (f - g)
    have := M.normSq_nonneg (f - g)
    nlinarith only [hE, ‹0 ≤ M.energy (f - g)›, ‹0 ≤ M.normSq (f - g)›, hζ]
  exact sub_eq_zero.mp (M.eq_zero_of_normSq_eq_zero (f - g) hnorm)

/-- The genuine inverse of the shifted signed Laplacian in finite dimension. -/
def shiftedEquiv (M : SignedSystem S A) (ζ : ℝ) (hζ : 0 < ζ) : (S → ℝ) ≃ₗ[ℝ] (S → ℝ) :=
  LinearEquiv.ofBijective (M.shifted ζ) ⟨M.shifted_injective hζ,
    LinearMap.injective_iff_surjective.mp (M.shifted_injective hζ)⟩

def resolventVector (M : SignedSystem S A) (ζ : ℝ) (hζ : 0 < ζ) : S → ℝ :=
  (M.shiftedEquiv ζ hζ).symm (fun _ => ζ)

def resolventMean (M : SignedSystem S A) (ζ : ℝ) (hζ : 0 < ζ) : ℝ :=
  M.mean (M.resolventVector ζ hζ)

theorem resolventVector_eq_smul (M : SignedSystem S A) (ζ : ℝ) (hζ : 0 < ζ) :
    M.resolventVector ζ hζ = ζ • (M.shiftedEquiv ζ hζ).symm (fun _ => 1) := by
  rw [← map_smul]
  unfold resolventVector
  apply congrArg (fun f : S → ℝ => (M.shiftedEquiv ζ hζ).symm f)
  funext s
  exact (mul_one ζ).symm

theorem shifted_resolventVector (M : SignedSystem S A) (ζ : ℝ) (hζ : 0 < ζ) :
    M.shifted ζ (M.resolventVector ζ hζ) = (fun _ => ζ) :=
  (M.shiftedEquiv ζ hζ).apply_symm_apply _

theorem resolvent_energy (M : SignedSystem S A) (ζ : ℝ) (hζ : 0 < ζ) :
    M.energy (M.resolventVector ζ hζ) =
      ζ * (M.resolventMean ζ hζ - M.normSq (M.resolventVector ζ hζ)) := by
  have he := M.dot_shifted ζ (M.resolventVector ζ hζ)
  rw [M.shifted_resolventVector ζ hζ] at he
  simp only [dot, ← Finset.sum_mul] at he
  unfold resolventMean mean
  linear_combination -he

omit [Fintype A] in
theorem complement_normSq (M : SignedSystem S A) (f : S → ℝ) :
    M.normSq (fun s => 1 - f s) = 1 - 2 * M.mean f + M.normSq f := by
  calc
    _ = ∑ s, (M.π s - 2 * (M.π s * f s) + M.π s * f s ^ 2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        M.mass_sum, normSq, mean]

end SignedSystem
end
end PaperA.Relay
-/
-- P1 END PaperA.RelaySignedLaplacian

-- P1 SOURCE PaperA.RelayThomson block
/-
module

public import PaperA.RelaySignedLaplacian
public import PaperA.WeightedPaths

/-! Appendix R, relay:lem:thomson. Signed telescoping along the native paths
gives the same test-function bound as the averaged signed current. -/

@[expose] public section
namespace PaperA.Relay

noncomputable section
open scoped BigOperators Classical

variable {S A P : Type*} [Fintype S]

/-- A path padded to N steps. An idle label keeps the state and sign fixed. -/
structure NativePath (M : SignedSystem S A) (N : ℕ) where
  state : ℕ → S
  action : ℕ → Option A
  valid (i : ℕ) (hi : i < N) : state (i + 1) =
    match action i with
    | none => state i
    | some a => M.jump (state i) a

namespace NativePath

variable {M : SignedSystem S A} {N : ℕ}

def stepSign (path : NativePath M N) (i : ℕ) : ℝ :=
  match path.action i with
  | none => 1
  | some a => M.sign (path.state i) a

def transportSign (path : NativePath M N) : ℕ → ℝ
  | 0 => 1
  | i + 1 => path.transportSign i * path.stepSign i

theorem transportSign_sq (path : NativePath M N) (i : ℕ) : path.transportSign i ^ 2 = 1 := by
  induction i with
  | zero => norm_num [transportSign]
  | succ i ih =>
    rw [transportSign, mul_pow, ih, one_mul, stepSign]
    split
    · norm_num
    · exact M.sign_sq _ _

def cost (path : NativePath M N) (f : S → ℝ) (i : ℕ) : ℝ :=
  match path.action i with
  | none => 0
  | some a => M.diff f (path.state i) a ^ 2

theorem cost_nonneg (path : NativePath M N) (f : S → ℝ) (i : ℕ) : 0 ≤ path.cost f i := by
  unfold cost
  split
  · exact le_rfl
  · exact sq_nonneg _

private theorem signedValue_step_sq (path : NativePath M N) (f : S → ℝ) (i : ℕ) (hi : i < N) :
    (path.transportSign (i + 1) * f (path.state (i + 1)) -
      path.transportSign i * f (path.state i)) ^ 2 = path.cost f i := by
  have hvalid := path.valid i hi
  have hs := path.transportSign_sq i
  rw [transportSign, stepSign, cost]
  cases h : path.action i with
  | none =>
    simp only [h] at hvalid
    simp [hvalid]
  | some a =>
    simp only [h] at hvalid
    simp only [hvalid, SignedSystem.diff]
    have hdiff : path.transportSign i * M.sign (path.state i) a * f (M.jump (path.state i) a) -
        path.transportSign i * f (path.state i) =
        -(path.transportSign i * (f (path.state i) - M.sign (path.state i) a *
          f (M.jump (path.state i) a))) := by ring
    rw [hdiff, neg_sq, mul_pow, hs, one_mul]

/-- Signed path telescoping with the paper's factor N. -/
theorem endpoint_sum_sq_le (path : NativePath M N) (hneg : path.transportSign N = -1)
    (f : S → ℝ) :
    (f (path.state 0) + f (path.state N)) ^ 2 ≤
      (N : ℝ) * ∑ i ∈ Finset.range N, path.cost f i := by
  let g (i : ℕ) := path.transportSign i * f (path.state i)
  have h := PaperA.telescoping_norm_sq g N N le_rfl
  have hs (i : ℕ) (hi : i ∈ Finset.range N) : ‖g (i + 1) - g i‖ ^ 2 = path.cost f i := by
    rw [Real.norm_eq_abs, sq_abs]
    exact signedValue_step_sq path f i (Finset.mem_range.mp hi)
  rw [Finset.sum_congr rfl hs, Real.norm_eq_abs, sq_abs] at h
  have hv : (g N - g 0) ^ 2 = (f (path.state 0) + f (path.state N)) ^ 2 := by
    simp only [g, hneg, transportSign, one_mul]
    ring
  exact hv ▸ h

end NativePath

variable {M : SignedSystem S A} {N : ℕ} [Fintype P]

def timeMarginal (q : P → ℝ) (paths : P → NativePath M N) (i : ℕ) (s : S) : ℝ :=
  ∑ β, if (paths β).state i = s then q β else 0

theorem marginal_sum_mul (q : P → ℝ) (paths : P → NativePath M N) (i : ℕ) (v : S → ℝ) :
    (∑ s, timeMarginal q paths i s * v s) = ∑ β, q β * v ((paths β).state i) := by
  unfold timeMarginal
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  simp

theorem marginal_sum (q : P → ℝ) (paths : P → NativePath M N) (i : ℕ) :
    ∑ s, timeMarginal q paths i s = ∑ β, q β := by
  simpa only [mul_one] using marginal_sum_mul q paths i (fun _ => 1)

private theorem marginal_bound_nonneg (q : P → ℝ) (hq : ∑ β, q β = 1)
    (paths : P → NativePath M N) (i : ℕ) {D : ℝ}
    (hD : ∀ s, timeMarginal q paths i s ≤ D * M.π s) : 0 ≤ D := by
  have h := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hD s)
  rw [marginal_sum, hq, ← Finset.mul_sum, M.mass_sum, mul_one] at h
  exact zero_le_one.trans h

private theorem expected_marginal_le (q : P → ℝ) (paths : P → NativePath M N)
    (i : ℕ) {D : ℝ} (hD : ∀ s, timeMarginal q paths i s ≤ D * M.π s)
    (v : S → ℝ) (hv : ∀ s, 0 ≤ v s) :
    (∑ β, q β * v ((paths β).state i)) ≤ D * ∑ s, M.π s * v s := by
  rw [← marginal_sum_mul q paths i v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [← mul_assoc D]
  exact mul_le_mul_of_nonneg_right (hD s) (hv s)

variable [Fintype A]

private theorem expected_cost_le (q : P → ℝ) (hq : ∀ β, 0 ≤ q β)
    (paths : P → NativePath M N) {D rmin : ℝ} (hD₀ : 0 ≤ D) (hr : 0 < rmin)
    (hfloor : ∀ s a, rmin ≤ M.rate s a) (i : ℕ)
    (hD : ∀ s, timeMarginal q paths i s ≤ D * M.π s) (f : S → ℝ) :
    (∑ β, q β * (paths β).cost f i) ≤ (2 * D / rmin) * M.energy f := by
  let raw (s : S) := ∑ a, M.diff f s a ^ 2
  have hraw (s : S) : 0 ≤ raw s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpoint (β : P) : (paths β).cost f i ≤ raw ((paths β).state i) := by
    rw [NativePath.cost]
    split
    · exact hraw _
    · exact Finset.single_le_sum (s := Finset.univ) (f := fun a => M.diff f ((paths β).state i) a ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hrsum : rmin * (∑ s, M.π s * raw s) ≤ 2 * M.energy f := by
    have hEq : 2 * M.energy f = ∑ s, ∑ a, M.π s * M.rate s a * M.diff f s a ^ 2 := by
      unfold SignedSystem.energy
      ring
    rw [hEq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    simp only [raw, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hfloor s a) (M.mass_pos s).le) (sq_nonneg (M.diff f s a))
    calc
      _ = M.π s * rmin * M.diff f s a ^ 2 := by ring
      _ ≤ _ := h
  have hscaled := (le_div_iff₀ hr).mpr (by rwa [mul_comm] : (∑ s, M.π s * raw s) * rmin ≤ 2 * M.energy f)
  calc
    _ ≤ ∑ β, q β * raw ((paths β).state i) :=
      Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hpoint β) (hq β)
    _ ≤ D * ∑ s, M.π s * raw s := expected_marginal_le q paths i hD raw hraw
    _ ≤ D * ((2 * M.energy f) / rmin) := mul_le_mul_of_nonneg_left hscaled hD₀
    _ = _ := by ring

private theorem expected_endpoint_sq_le_energy (q : P → ℝ) (hq : ∀ β, 0 ≤ q β)
    (paths : P → NativePath M N) (hneg : ∀ β, (paths β).transportSign N = -1)
    {D rmin : ℝ} (hD₀ : 0 ≤ D) (hr : 0 < rmin) (hfloor : ∀ s a, rmin ≤ M.rate s a)
    (hD : ∀ i ≤ N, ∀ s, timeMarginal q paths i s ≤ D * M.π s) (f : S → ℝ) :
    (∑ β, q β * (f ((paths β).state 0) + f ((paths β).state N)) ^ 2) ≤
      (2 * (N : ℝ) ^ 2 * D / rmin) * M.energy f := by
  calc
    _ ≤ ∑ β, q β * ((N : ℝ) * ∑ i ∈ Finset.range N, (paths β).cost f i) :=
      Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left ((paths β).endpoint_sum_sq_le (hneg β) f) (hq β)
    _ = (N : ℝ) * ∑ β, q β * ∑ i ∈ Finset.range N, (paths β).cost f i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (N : ℝ) * ∑ i ∈ Finset.range N, ∑ β, q β * (paths β).cost f i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ (N : ℝ) * ∑ _i ∈ Finset.range N, (2 * D / rmin) * M.energy f := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      exact Finset.sum_le_sum fun i hi => expected_cost_le q hq paths hD₀ hr hfloor i
        (hD i (Finset.mem_range.mp hi).le) f
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

omit [Fintype A] in
private theorem expected_endpoint_sq_le_norm (q : P → ℝ) (hq : ∀ β, 0 ≤ q β)
    (paths : P → NativePath M N) {C : ℝ}
    (hC₀ : ∀ s, timeMarginal q paths 0 s ≤ C * M.π s)
    (hCₙ : ∀ s, timeMarginal q paths N s ≤ C * M.π s) (f : S → ℝ) :
    (∑ β, q β * (f ((paths β).state 0) + f ((paths β).state N)) ^ 2) ≤ 4 * C * M.normSq f := by
  have h (i : ℕ) (hC : ∀ s, timeMarginal q paths i s ≤ C * M.π s) :
      (∑ β, q β * f ((paths β).state i) ^ 2) ≤ C * M.normSq f :=
    expected_marginal_le q paths i hC (fun s => f s ^ 2) (fun _ => sq_nonneg _)
  calc
    _ ≤ ∑ β, q β * (2 * f ((paths β).state 0) ^ 2 + 2 * f ((paths β).state N) ^ 2) := by
      apply Finset.sum_le_sum
      intro β _
      apply mul_le_mul_of_nonneg_left _ (hq β)
      nlinarith only [sq_nonneg (f ((paths β).state 0) - f ((paths β).state N))]
    _ = 2 * (∑ β, q β * f ((paths β).state 0) ^ 2) +
        2 * (∑ β, q β * f ((paths β).state N) ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (q _) 2, ← Finset.mul_sum]
    _ ≤ _ := by linarith only [h 0 hC₀, h N hCₙ]

private theorem expected_sq_ge_sq_expected (q : P → ℝ) (hq : ∀ β, 0 ≤ q β) (hm : ∑ β, q β = 1)
    (v : P → ℝ) : (∑ β, q β * v β) ^ 2 ≤ ∑ β, q β * v β ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun β => q β * v β) (f := q) (g := fun β => q β * v β ^ 2)
    (fun β _ => hq β) (fun β _ => mul_nonneg (hq β) (sq_nonneg _))
    (fun β _ => by ring_nf; exact le_rfl)
  rwa [hm, one_mul] at h

private theorem sq_add_le_mul_of_bounds {a b u v x y : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ^ 2 ≤ u * x) (hb : b ^ 2 ≤ v * y) :
    (a + b) ^ 2 ≤ (u + v) * (x + y) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i : Bool => if i then a else b)
    (f := fun i : Bool => if i then u else v)
    (g := fun i : Bool => if i then x else y)
    (fun i _ => by cases i <;> simpa)
    (fun i _ => by cases i <;> simpa)
    (fun i _ => by cases i <;> simpa)
  simpa using h

/-- Relay:lem:thomson for the finite signed Laplacian and its actual resolvent.
The three path assumptions are the negative sign product, the time-marginal
bound, and the two endpoint bounds from the manuscript. -/
theorem signed_thomson (q : P → ℝ) (hq : ∀ β, 0 ≤ q β) (hm : ∑ β, q β = 1)
    (paths : P → NativePath M N) (hneg : ∀ β, (paths β).transportSign N = -1)
    {D C rmin ζ : ℝ} (hr : 0 < rmin) (hζ : 0 < ζ)
    (hfloor : ∀ s a, rmin ≤ M.rate s a)
    (hD : ∀ i ≤ N, ∀ s, timeMarginal q paths i s ≤ D * M.π s)
    (hC₀ : ∀ s, timeMarginal q paths 0 s ≤ C * M.π s)
    (hCₙ : ∀ s, timeMarginal q paths N s ≤ C * M.π s) :
    4 ≤ (2 * ζ * (N : ℝ) ^ 2 * D / rmin + 4 * C) * (1 - M.resolventMean ζ hζ) := by
  let h := M.resolventVector ζ hζ
  let g (s : S) := 1 - h s
  let bound := 2 * (N : ℝ) ^ 2 * D / rmin
  let first (β : P) := h ((paths β).state 0) + h ((paths β).state N)
  let last (β : P) := g ((paths β).state 0) + g ((paths β).state N)
  have hD₀ : 0 ≤ D := marginal_bound_nonneg q hm paths 0 (hD 0 (Nat.zero_le _))
  have hC : 0 ≤ C := marginal_bound_nonneg q hm paths 0 hC₀
  have hfirst : (∑ β, q β * first β) ^ 2 ≤ (ζ * bound) * (M.energy h / ζ) := by
    have hE := (expected_sq_ge_sq_expected q hq hm first).trans
      (expected_endpoint_sq_le_energy q hq paths hneg hD₀ hr hfloor hD h)
    have heq : (ζ * bound) * (M.energy h / ζ) = bound * M.energy h := by field_simp
    rw [heq]
    exact hE
  have hlast : (∑ β, q β * last β) ^ 2 ≤ (4 * C) * M.normSq g :=
    (expected_sq_ge_sq_expected q hq hm last).trans (expected_endpoint_sq_le_norm q hq paths hC₀ hCₙ g)
  have hsum : (∑ β, q β * first β) + (∑ β, q β * last β) = 2 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ β, q β * 2 := by
        apply Finset.sum_congr rfl
        intro β _
        unfold first last g
        ring
      _ = _ := by rw [← Finset.sum_mul, hm, one_mul]
  have hid : M.energy h / ζ + M.normSq g = 1 - M.resolventMean ζ hζ := by
    change M.energy (M.resolventVector ζ hζ) / ζ + M.normSq (fun s => 1 - h s) = _
    rw [M.resolvent_energy ζ hζ, mul_div_cancel_left₀ _ hζ.ne', M.complement_normSq h]
    change (M.mean h - M.normSq h) + (1 - 2 * M.mean h + M.normSq h) = 1 - M.mean h
    ring
  have hcauchy := sq_add_le_mul_of_bounds (by dsimp [bound]; positivity) (by positivity)
    (div_nonneg (M.energy_nonneg h) hζ.le) (M.normSq_nonneg g) hfirst hlast
  rw [hsum, hid] at hcauchy
  have hb : ζ * bound = 2 * ζ * (N : ℝ) ^ 2 * D / rmin := by unfold bound; ring
  rw [hb] at hcauchy
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hcauchy

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayThomson

-- P1 SOURCE PaperA.SyndromePreparation block
/-
module

public import PaperA.NativeSyndromeCount
public import PaperA.PairChain
public import PaperA.FiniteChainEvolution
public import PaperA.FiniteBlockEvolution
public import PaperA.DaviesComparison

/-! The native syndrome chain and the syndrome-weighted preparations of G.12. -/

@[expose] public section
namespace PaperA.SyndromePreparation
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix Matrix.Norms.Operator
open Matrix PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.NativeSyndromeCount
open PaperA.NativeSyndromeResolution PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.LocalAgreement PaperA.SyndromeSectors PaperA.PairChain
open PaperA.FiniteChainEvolution PaperA.MeasurePrepare PaperA.EntanglementWitness
open PaperA.NativePauli PaperA.SectorMajorant PaperA.DaviesComparison PaperA.FiniteBlockEvolution

variable {L : ℕ} [NeZero L]

/-- The native syndrome generator is the pair generator with zero difference. -/
def syndromeGenerator (hL : 5 ≤ L) (w γ : ℝ) :
    Matrix (Syndrome (L := L)) (Syndrome (L := L)) ℝ :=
  killedGenerator hL w γ zeroSyndrome

theorem jumpRate_zero_difference (hL : 5 ≤ L) (w γ : ℝ) (s : Syndrome (L := L))
    (a : SingleFaceLabel L) :
    jumpRate hL w γ zeroSyndrome s a = heatBathRate w γ (localCount hL a s) := by
  simp [jumpRate, agrees, addSyndromes_zero]

theorem killing_zero_difference (hL : 5 ≤ L) (w γ : ℝ) (s : Syndrome (L := L)) :
    killing hL w γ zeroSyndrome s = 0 := by
  simp [killing, killingRate, agrees, addSyndromes_zero]

/-- Eq. `ae:eq:syndrome-generator` with the native heat-bath rates. -/
theorem syndromeGenerator_mulVec (hL : 5 ≤ L) (w γ : ℝ)
    (f : Syndrome (L := L) → ℝ) (s : Syndrome (L := L)) :
    (syndromeGenerator hL w γ *ᵥ f) s = ∑ a : SingleFaceLabel L,
      (γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a s))) *
        (f (updateSyndrome hL a s) - f s) := by
  let c (a : SingleFaceLabel L) := heatBathRate w γ (localCount hL a s)
  have hj : (∑ r, transition hL w γ zeroSyndrome s r * f r) = ∑ a, c a * f (updateSyndrome hL a s) := by
    simp only [transition, jumpRate_zero_difference, Finset.sum_mul, ite_mul, zero_mul, c]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (updateSyndrome hL a s)]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  have hloss : (∑ r : Syndrome (L := L),
      (if s = r then jumpTotal hL w γ zeroSyndrome s else 0) * f r) = ∑ a, c a * f s := by
    simp [ite_mul, jumpTotal, jumpRate_zero_difference, c, Finset.sum_mul]
  simp only [syndromeGenerator, Matrix.mulVec, dotProduct, killedGenerator,
    killing_zero_difference, add_zero, sub_mul, Finset.sum_sub_distrib, hj, hloss,
    nativeHeatBath_eq_localRate, mul_sub, c]

theorem syndromeGenerator_row_sum (hL : 5 ≤ L) (w γ : ℝ) (s : Syndrome (L := L)) :
    ∑ r, syndromeGenerator hL w γ s r = 0 := by
  rw [syndromeGenerator, killedGenerator_row_sum, killing_zero_difference, neg_zero]

/-- The distribution on the final syndrome conditional on the initial syndrome. -/
def syndromeKernel (hL : 5 ≤ L) (w γ t : ℝ) :
    Matrix (Syndrome (L := L)) (Syndrome (L := L)) ℝ :=
  NormedSpace.exp (t • syndromeGenerator hL w γ)

theorem syndromeKernel_nonneg (hL : 5 ≤ L) (w γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (s r : Syndrome (L := L)) : 0 ≤ syndromeKernel hL w γ t s r := by
  have h := evolve_nonneg (syndromeGenerator hL w γ)
    (killedGenerator_offDiagonal_nonneg hL w γ hγ zeroSyndrome) t ht (Pi.single r 1)
    (fun j => by by_cases h : j = r <;> simp [h]) s
  simpa only [evolve, Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply, syndromeKernel] using h

theorem syndromeKernel_row_sum (hL : 5 ≤ L) (w γ t : ℝ) (s : Syndrome (L := L)) :
    ∑ r, syndromeKernel hL w γ t s r = 1 := by
  have hzero : (syndromeGenerator hL w γ) *ᵥ (fun _ => 1) = 0 := by
    funext j
    simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using syndromeGenerator_row_sum hL w γ j
  simpa only [evolve, Matrix.mulVec, dotProduct, mul_one, syndromeKernel] using
    evolve_of_mulVec_zero (syndromeGenerator hL w γ) (fun _ => 1) hzero t s

/-- The maximally mixed density matrix on a native syndrome block. -/
def syndromeState (hL : 5 ≤ L) (s : Syndrome (L := L)) : NativeOperator L :=
  (1 / 64 : ℂ) • nativeSyndromeProjector hL s

theorem syndromeState_posSemidef (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    Matrix.PosSemidef (syndromeState hL s) := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (nativeSyndromeProjector hL s)
  rw [nativeSyndromeProjector_selfAdjoint, nativeSyndromeProjector_mul_self] at hp
  unfold syndromeState
  apply hp.smul
  rw [show (1 / 64 : ℂ) = ((1 / 64 : ℝ) : ℂ) by norm_num]
  have hn : (0 : ℝ) ≤ 1 / 64 := by positivity
  exact RCLike.ofReal_nonneg.mpr hn

theorem syndromeState_trace (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    Matrix.trace (syndromeState hL s) = 1 := by
  rw [syndromeState, Matrix.trace_smul, nativeSyndromeProjector_trace, smul_eq_mul]
  norm_num

/-- The prepared density matrix uses the native syndrome marginal as its weights. -/
def preparedState (hL : 5 ≤ L) (w γ t : ℝ) (s : Syndrome (L := L)) : NativeOperator L :=
  ∑ r, (syndromeKernel hL w γ t s r : ℂ) • syndromeState hL r

theorem preparedState_posSemidef (hL : 5 ≤ L) (w γ t : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (s : Syndrome (L := L)) : Matrix.PosSemidef (preparedState hL w γ t s) := by
  apply Matrix.posSemidef_sum
  intro r _
  exact (syndromeState_posSemidef hL r).smul
    (RCLike.ofReal_nonneg.mpr (syndromeKernel_nonneg hL w γ t hγ ht s r))

theorem preparedState_trace (hL : 5 ≤ L) (w γ t : ℝ) (s : Syndrome (L := L)) :
    Matrix.trace (preparedState hL w γ t s) = 1 := by
  simp only [preparedState, Matrix.trace_sum, Matrix.trace_smul, syndromeState_trace,
    smul_eq_mul, mul_one, ← Complex.ofReal_sum, syndromeKernel_row_sum, Complex.ofReal_one]

/-- Measure the initial syndrome and prepare the corresponding mixture at time t. -/
def nativeComparisonMap (hL : 5 ≤ L) (w γ t : ℝ) : NativeOperator L →ₗ[ℂ] NativeOperator L :=
  measurePrepare (nativeSyndromeProjector hL) (preparedState hL w γ t)

theorem nativeComparisonMap_entanglementBreaking (hL : 5 ≤ L) (w γ t : ℝ)
    (hγ : 0 ≤ γ) (ht : 0 ≤ t) : IsEntanglementBreaking (nativeComparisonMap hL w γ t) :=
  measurePrepare_entanglementBreaking (nativeSyndromeProjector hL) (preparedState hL w γ t)
    (nativeSyndromeProjector_selfAdjoint hL) (nativeSyndromeProjector_mul_self hL)
    (nativeSyndromeProjectors_complete hL) (preparedState_posSemidef hL w γ t hγ ht)
    (preparedState_trace hL w γ t)

/-- The native Davies generator preserves the span of normalized syndrome projectors
and acts there by the row-oriented syndrome generator. -/
theorem nativeHeatBathGenerator_syndromeState (hL : 5 ≤ L) (w γ : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (s : Syndrome (L := L)) :
    Matrix.of (nativeHeatBathGenerator hL w γ HLS (syndromeState hL s)) =
      ∑ r, (syndromeGenerator hL w γ s r : ℂ) • syndromeState hL r := by
  let B := syndromeState hL
  let I₁ : Matrix Unit Unit ℂ := 1
  have hblock : referenceProjector Unit hL s * (B s ⊗ₖ I₁) *
      referenceProjector Unit hL (addSyndromes s zeroSyndrome) = B s ⊗ₖ I₁ := by
    rw [addSyndromes_zero]
    simp only [referenceProjector, I₁, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      B, syndromeState, Matrix.mul_smul, Matrix.smul_mul, nativeSyndromeProjector_mul_self]
  have hc (a : SingleFaceLabel L) :
      referenceCoupling Unit a * (B s ⊗ₖ I₁) * (referenceCoupling Unit a)ᴴ =
        B (updateSyndrome hL a s) ⊗ₖ I₁ := by
    change (nativeCouplingPauli a ⊗ₖ I₁) * (B s ⊗ₖ I₁) * (nativeCouplingPauli a ⊗ₖ I₁)ᴴ = _
    simp only [I₁, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      nativeCouplingPauli_selfAdjoint, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      B, syndromeState, Matrix.mul_smul, Matrix.smul_mul, nativeCoupling_conjugates_syndromeProjector]
  obtain ⟨h, _, hgen⟩ := referenceDaviesGenerator_pairBlock (R := Unit) hL w γ HLS ha hs
  have he := hgen zeroSyndrome s _ hblock
  have hp : phase w h zeroSyndrome s = 0 := by simp [phase, addSyndromes_zero]
  rw [referenceDaviesGenerator_kronecker, killing_zero_difference, add_zero, hp] at he
  simp only [hc, Complex.ofReal_zero, mul_zero, add_zero] at he
  have hstep : Matrix.of (nativeHeatBathGenerator hL w γ HLS (B s)) =
      (∑ a : SingleFaceLabel L, (jumpRate hL w γ zeroSyndrome s a : ℂ) • B (updateSyndrome hL a s)) -
        (jumpTotal hL w γ zeroSyndrome s : ℂ) • B s := by
    ext i j
    have hh := congrArg (fun Z : RefOperator L Unit => Z (i, ()) (j, ())) he
    change (nativeDaviesLinear hL (fun _ => w) (fun _ => w) HLS
      (fun _ ω => γ / (1 + Real.exp (-ω))) (B s)) i j = _
    rw [nativeDaviesLinear_apply]
    simpa only [Matrix.kronecker_apply, I₁, Matrix.one_apply_eq, mul_one,
      Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply] using hh
  have hj : (∑ r, (transition hL w γ zeroSyndrome s r : ℂ) • B r) =
      ∑ a : SingleFaceLabel L, (jumpRate hL w γ zeroSyndrome s a : ℂ) • B (updateSyndrome hL a s) := by
    simp only [transition, Complex.ofReal_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (updateSyndrome hL a s)]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  have hloss : (∑ r, ((if s = r then jumpTotal hL w γ zeroSyndrome s else 0 : ℝ) : ℂ) • B r) =
      (jumpTotal hL w γ zeroSyndrome s : ℂ) • B s := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  rw [hstep]
  simp only [syndromeGenerator, killedGenerator, killing_zero_difference, add_zero,
    Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, hj, hloss, B]

/-- A preparation from the syndrome chain is the exact native evolution of
the maximally mixed state in the initial syndrome block. -/
theorem nativeEvolutionMap_syndromeState (hL : 5 ≤ L) (w γ : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (t : ℝ) (s : Syndrome (L := L)) :
    nativeEvolutionMap hL w γ HLS t (syndromeState hL s) = preparedState hL w γ t s := by
  let G := nativeHeatBathGenerator hL w γ HLS
  let Q := syndromeGenerator hL w γ
  let B (r : Syndrome (L := L)) : PhysicalConfig (L := L) → PhysicalConfig (L := L) → ℂ :=
    syndromeState hL r
  have hstep (r : Syndrome (L := L)) : G (B r) = ∑ a, (Q r a : ℂ) • B a :=
    nativeHeatBathGenerator_syndromeState hL w γ HLS ha hs r
  exact exp_action_eq_sum G Q B hstep t s

/-- The comparison map can also be formed by depolarizing inside each
syndrome block and then running the original physical evolution. -/
theorem nativeComparisonMap_eq_evolution_comp (hL : 5 ≤ L) (w γ : ℝ)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS) (t : ℝ) :
    nativeComparisonMap hL w γ t = (nativeEvolutionMap hL w γ HLS t).comp
      (measurePrepare (nativeSyndromeProjector hL) (syndromeState hL)) := by
  apply LinearMap.ext
  intro X
  simp only [nativeComparisonMap, LinearMap.comp_apply, measurePrepare_apply, map_sum, map_smul,
    nativeEvolutionMap_syndromeState hL w γ HLS ha hs]

end
end PaperA.SyndromePreparation
-/
-- P1 END PaperA.SyndromePreparation

-- P1 SOURCE PaperA.WeightedPaths block
/-
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Group.Basic

/-! Finite weighted path comparison with a prescribed congestion bound. -/

@[expose] public section
namespace PaperA
open scoped BigOperators Classical

variable {S T Y : Type*} [Fintype S] [Fintype T] [SeminormedAddCommGroup Y]

/-- Bound a squared endpoint difference by the sum of squared step differences. -/
theorem telescoping_norm_sq (v : ℕ → Y) (n N : ℕ) (hn : n ≤ N) :
    ‖v n - v 0‖ ^ 2 ≤ (N : ℝ) * ∑ i ∈ Finset.range n, ‖v (i + 1) - v i‖ ^ 2 := by
  have hnorm : ‖v n - v 0‖ ≤ ∑ i ∈ Finset.range n, ‖v (i + 1) - v i‖ := by
    rw [← Finset.sum_range_sub v n]
    exact norm_sum_le _ _
  calc
    _ ≤ (∑ i ∈ Finset.range n, ‖v (i + 1) - v i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (n : ℝ) * ∑ i ∈ Finset.range n, ‖v (i + 1) - v i‖ ^ 2 := by
      simpa only [Finset.card_range] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun i => ‖v (i + 1) - v i‖))
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Sum the squared endpoint differences of paths of length at most N.
Each step is assigned a target carrying its squared difference.
Congestion counts each index of a path that visits the target. -/
theorem weightedPaths_le_of_congestion
    (length : S → ℕ) (N : ℕ) (hN : ∀ s, length s ≤ N)
    (v : S → ℕ → Y) (target : S → ℕ → T)
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (W cost : T → ℝ) (hcost : ∀ t, 0 ≤ cost t) (C : ℝ)
    (hstep : ∀ s i, i < length s → ‖v s (i + 1) - v s i‖ ^ 2 = cost (target s i))
    (hcong : ∀ t, (∑ s, ∑ i ∈ Finset.range (length s), if target s i = t then q s else 0)
      ≤ C * W t) :
    (∑ s, q s * ‖v s (length s) - v s 0‖ ^ 2) ≤ (N : ℝ) * C * ∑ t, W t * cost t := by
  have hpoint (s : S) :
      ‖v s (length s) - v s 0‖ ^ 2 ≤ (N : ℝ) * ∑ i ∈ Finset.range (length s),
        cost (target s i) := by
    have h := telescoping_norm_sq (v s) (length s) N (hN s)
    rw [show (∑ i ∈ Finset.range (length s), ‖v s (i + 1) - v s i‖ ^ 2) =
        ∑ i ∈ Finset.range (length s), cost (target s i) from
      Finset.sum_congr rfl fun i hi => hstep s i (Finset.mem_range.mp hi)] at h
    exact h
  have hsingle (s : S) (i : ℕ) :
      q s * cost (target s i) = ∑ t, if target s i = t then q s * cost t else 0 := by
    symm
    rw [Finset.sum_eq_single (target s i)]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  have hsum : (∑ s, q s * ∑ i ∈ Finset.range (length s), cost (target s i)) =
      ∑ t, (∑ s, ∑ i ∈ Finset.range (length s), if target s i = t then q s else 0) * cost t := by
    calc
      _ = ∑ s, ∑ i ∈ Finset.range (length s), ∑ t,
          if target s i = t then q s * cost t else 0 := by
        simp only [Finset.mul_sum, hsingle]
      _ = ∑ s, ∑ t, ∑ i ∈ Finset.range (length s),
          if target s i = t then q s * cost t else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t, ∑ s, ∑ i ∈ Finset.range (length s),
          if target s i = t then q s * cost t else 0 := Finset.sum_comm
      _ = _ := by simp only [Finset.sum_mul, ite_mul, zero_mul]
  calc
    _ ≤ ∑ s, (N : ℝ) * (q s * ∑ i ∈ Finset.range (length s), cost (target s i)) :=
      Finset.sum_le_sum fun s _ => by
        rw [mul_left_comm (N : ℝ) (q s)]
        exact mul_le_mul_of_nonneg_left (hpoint s) (hq s)
    _ = (N : ℝ) * ∑ s, q s * ∑ i ∈ Finset.range (length s), cost (target s i) :=
      (Finset.mul_sum ..).symm
    _ ≤ (N : ℝ) * (C * ∑ t, W t * cost t) := by
      rw [hsum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t _
      rw [← mul_assoc C (W t) (cost t)]
      exact mul_le_mul_of_nonneg_right (hcong t) (hcost t)
    _ = _ := (mul_assoc ..).symm

end PaperA
-/
-- P1 END PaperA.WeightedPaths
