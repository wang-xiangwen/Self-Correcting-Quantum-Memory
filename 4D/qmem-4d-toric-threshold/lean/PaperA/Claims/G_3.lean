module

public import PaperA.LogicalSignDecomposition
public import PaperA.PauliKilledReduction
public import PaperA.PauliSlabKilledBridge
public import PaperA.PauliSlabSpectralReduction

/-!
# G.3 · Killed-to-fiber reduction

Paper label: ae:thm:reduction.

Checked Lean declarations:
- `PaperA.PauliKilledReduction.syndromeModulus_normSq_and_energy`
- `PaperA.PauliKilledReduction.pauliTranslationForm_eq_four_of_odd`
- `PaperA.PauliKilledReduction.pauliDirichletForm_ge_half_of_sign_mode`
- `PaperA.LogicalSignDecomposition.logicalMembraneBasis`
- `PaperA.LogicalSignDecomposition.pauliDirichletForm_ge_half_of_killed`
- `PaperA.PauliSlabScan.pauliFiberGap_of_physicalKilled`
- `PaperA.PauliSlabScan.isComplexLogicalCentered_iff`
- `PaperA.PauliSlabScan.nativeKilledBottom_mul_normSq_le`
- `PaperA.PauliSlabScan.nativeLogicalFiberGap_ge_half_minKilled`
- `PaperA.PauliSlabScan.nativeLogicalFiberGap_ge_polynomial_of_killed`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.LogicalSignDecomposition block
/-
module

public import PaperA.PauliKilledReduction
public import Mathlib.LinearAlgebra.Basis.Prod

/-! Orthogonal even/odd splitting along a finite spanning family of
logical translations. -/

@[expose] public section
namespace PaperA.LogicalSignDecomposition
noncomputable section

open scoped BigOperators Classical Matrix
open Matrix PaperA.PauliQuotient PaperA.LogicalFiber PaperA.PauliGibbs
open PaperA.PauliFiberDecay PaperA.Cubical.Grid

variable {L : ℕ} [NeZero L]

/-- The two groups of six coordinate directions form a basis of the logical kernel. -/
def logicalMembraneBasis (hL : 5 ≤ L) :
    Module.Basis (MembraneDirection ⊕ MembraneDirection) (ZMod 2) (logicalKernel hL) :=
  ((Pi.basisFun (ZMod 2) MembraneDirection).prod
    (Pi.basisFun (ZMod 2) MembraneDirection)).map (logicalKernelCoordinates hL).symm

private def signSplit (hL : 5 ≤ L) (k : logicalKernel hL) (a : ℝ)
    (f : PauliClass L → ℝ) : PauliClass L → ℝ :=
  (1 / 2 : ℝ) • (f + a • translate hL k f)

private def HasSign (hL : 5 ≤ L) (k : logicalKernel hL) (f : PauliClass L → ℝ) : Prop :=
  ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x, f (x + k.val) = a * f x

private theorem signSplit_hasSign (hL : 5 ≤ L) (k : logicalKernel hL) (a : ℝ)
    (ha : a = 1 ∨ a = -1) (f : PauliClass L → ℝ) :
    HasSign hL k (signSplit hL k a f) := by
  refine ⟨a, ha, fun x => ?_⟩
  change (1 / 2 : ℝ) * (f (x + k.val) + a * f (x + k.val + k.val)) =
    a * ((1 / 2 : ℝ) * (f x + a * f (x + k.val)))
  rw [add_assoc x, ZModModule.add_self, add_zero]
  rcases ha with rfl | rfl <;> ring

private theorem signSplit_preserves_sign (hL : 5 ≤ L) (k l : logicalKernel hL) (a : ℝ)
    (f : PauliClass L → ℝ) (hf : HasSign hL l f) :
    HasSign hL l (signSplit hL k a f) := by
  obtain ⟨b, hb, he⟩ := hf
  refine ⟨b, hb, fun x => ?_⟩
  change (1 / 2 : ℝ) * (f (x + l.val) + a * f (x + l.val + k.val)) =
    b * ((1 / 2 : ℝ) * (f x + a * f (x + k.val)))
  rw [he x, add_right_comm x l.val k.val, he (x + k.val)]
  ring

private theorem logicalAverage_translate (hL : 5 ≤ L) (k : logicalKernel hL)
    (f : PauliClass L → ℝ) : logicalAverage hL (translate hL k f) = logicalAverage hL f := by
  funext x
  have hl := Equiv.sum_comp (Equiv.addRight k) (fun l : logicalKernel hL => f (x + l.val))
  simp only [logicalAverage, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, translate, LinearMap.funLeft_apply, add_assoc]
  exact congrArg (fun a : ℝ => (4096 : ℝ)⁻¹ * a) hl

private theorem signSplit_centered (hL : 5 ≤ L) (k : logicalKernel hL) (a : ℝ)
    (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) :
    logicalAverage hL (signSplit hL k a f) = 0 := by
  rw [signSplit, map_smul, map_add, map_smul, logicalAverage_translate, hf, smul_zero, add_zero, smul_zero]

private def weightedPair (hL : 5 ≤ L) (w : ℝ) (f g : PauliClass L → ℝ) : ℝ :=
  ∑ x, pauliGibbsWeight hL w x * f x * g x

private theorem weightedPair_translate (hL : 5 ≤ L) (w : ℝ) (k : logicalKernel hL)
    (f g : PauliClass L → ℝ) :
    weightedPair hL w (translate hL k f) (translate hL k g) = weightedPair hL w f g := by
  have h := Equiv.sum_comp (Equiv.addRight k.val) (fun x => pauliGibbsWeight hL w x * f x * g x)
  have hν (x : PauliClass L) : pauliGibbsWeight hL w (x + k.val) = pauliGibbsWeight hL w x := by
    unfold pauliGibbsWeight
    rw [syndrome_add_kernel]
  change (∑ x, pauliGibbsWeight hL w (x + k.val) * f (x + k.val) * g (x + k.val)) =
    (∑ x, pauliGibbsWeight hL w x * f x * g x) at h
  simpa only [hν, weightedPair, translate, LinearMap.funLeft_apply] using h

private theorem weightedPair_signSplit (hL : 5 ≤ L) (w : ℝ) (k : logicalKernel hL)
    (f g : PauliClass L → ℝ) :
    weightedPair hL w (signSplit hL k 1 f) (signSplit hL k 1 g) +
      weightedPair hL w (signSplit hL k (-1) f) (signSplit hL k (-1) g) =
        weightedPair hL w f g := by
  calc
    _ = (weightedPair hL w f g +
        weightedPair hL w (translate hL k f) (translate hL k g)) / 2 := by
      unfold weightedPair
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      simp only [signSplit, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    _ = _ := by rw [weightedPair_translate]; ring

private theorem generator_mulVec_signSplit (hL : 5 ≤ L) (w γ : ℝ)
    (k : logicalKernel hL) (a : ℝ) (f : PauliClass L → ℝ) :
    generator hL w γ *ᵥ signSplit hL k a f =
      signSplit hL k a (generator hL w γ *ᵥ f) := by
  let Q := (generator hL w γ).mulVecLin
  have h := congrArg (fun F : (PauliClass L → ℝ) →ₗ[ℝ] PauliClass L → ℝ => F f)
    (generator_comp_translate hL w γ k)
  change Q (translate hL k f) = translate hL k (Q f) at h
  change Q (signSplit hL k a f) = signSplit hL k a (Q f)
  rw [signSplit, signSplit, map_smul, map_add, map_smul, h]

private theorem weightedNormSq_signSplit (hL : 5 ≤ L) (w : ℝ) (k : logicalKernel hL)
    (f : PauliClass L → ℝ) :
    pauliWeightedNormSq hL w (signSplit hL k 1 f) +
      pauliWeightedNormSq hL w (signSplit hL k (-1) f) = pauliWeightedNormSq hL w f := by
  simpa only [weightedPair, pauliWeightedNormSq, pow_two, mul_assoc] using
    weightedPair_signSplit hL w k f f

private theorem dirichletForm_signSplit (hL : 5 ≤ L) (w γ : ℝ) (k : logicalKernel hL)
    (f : PauliClass L → ℝ) :
    pauliDirichletForm hL w γ (signSplit hL k 1 f) +
      pauliDirichletForm hL w γ (signSplit hL k (-1) f) = pauliDirichletForm hL w γ f := by
  simp only [pauliDirichletForm_eq_neg_weighted]
  change -(weightedPair hL w (signSplit hL k 1 f) (generator hL w γ *ᵥ signSplit hL k 1 f)) +
    -(weightedPair hL w (signSplit hL k (-1) f) (generator hL w γ *ᵥ signSplit hL k (-1) f)) =
      -weightedPair hL w f (generator hL w γ *ᵥ f)
  rw [generator_mulVec_signSplit hL w γ k 1 f, generator_mulVec_signSplit hL w γ k (-1) f,
    ← neg_add, weightedPair_signSplit]

private theorem invariant_of_generators {J A : Type*} (hL : 5 ≤ L)
    (ell : J → logicalKernel hL) (hspan : Submodule.span (ZMod 2) (Set.range ell) = ⊤)
    (g : PauliClass L → A) (hg : ∀ j x, g (x + (ell j).val) = g x) :
    ∀ (k : logicalKernel hL) (x : PauliClass L), g (x + k.val) = g x := by
  intro k
  have hk : k ∈ Submodule.span (ZMod 2) (Set.range ell) := by rw [hspan]; exact Submodule.mem_top
  induction hk using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨j, rfl⟩ := hl
    exact hg j
  | zero =>
    intro x
    change g (x + 0) = g x
    rw [add_zero]
  | add k l _ _ hk hl =>
    intro x
    change g (x + (k.val + l.val)) = g x
    rw [← add_assoc, hl, hk]
  | smul r k _ hk =>
    by_cases h : r = 0
    · rw [h, zero_smul]
      intro x
      change g (x + 0) = g x
      rw [add_zero]
    · rw [PaperA.NativeChecks.zmod_two_eq_one_of_ne_zero r h, one_smul]
      exact hk

private theorem eq_zero_of_all_even {J : Type*} (hL : 5 ≤ L)
    (ell : J → logicalKernel hL) (hspan : Submodule.span (ZMod 2) (Set.range ell) = ⊤)
    (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0)
    (he : ∀ j x, f (x + (ell j).val) = f x) : f = 0 := by
  have hfull := invariant_of_generators hL ell hspan f he
  have hcard : Fintype.card (logicalKernel hL) = 4096 :=
    Nat.card_eq_fintype_card.symm.trans (logicalKernel_card hL)
  have heq : logicalAverage hL f = f := by
    funext x
    simp only [logicalAverage, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, translate, LinearMap.funLeft_apply, hfull,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
    ring
  exact heq.symm.trans hf

private theorem gap_of_simultaneous_signs {J : Type*} [Fintype J] (hL : 5 ≤ L)
    (ell : J → logicalKernel hL) (w γ gap : ℝ)
    (hgap : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      (∀ j, HasSign hL (ell j) f) →
      gap * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f) :
    ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      gap * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f := by
  classical
  have hstep (S : Finset J) :
      ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
        (∀ j, j ∉ S → HasSign hL (ell j) f) →
        gap * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f := by
    induction S using Finset.induction_on with
    | empty =>
      intro f hf hs
      exact hgap f hf (fun j => hs j (Finset.notMem_empty j))
    | @insert j S hj ih =>
      intro f hf hs
      have hpart (a : ℝ) (ha : a = 1 ∨ a = -1) :
          gap * pauliWeightedNormSq hL w (signSplit hL (ell j) a f) ≤
            pauliDirichletForm hL w γ (signSplit hL (ell j) a f) := by
        apply ih _ (signSplit_centered hL (ell j) a f hf)
        intro i hi
        by_cases hij : i = j
        · subst i
          exact signSplit_hasSign hL (ell j) a ha f
        · exact signSplit_preserves_sign hL (ell j) (ell i) a f
            (hs i (fun hi' => (Finset.mem_insert.mp hi').elim hij hi))
      have ht := add_le_add (hpart 1 (Or.inl rfl)) (hpart (-1) (Or.inr rfl))
      rw [← mul_add, weightedNormSq_signSplit, dirichletForm_signSplit] at ht
      exact ht
  intro f hf
  exact hstep Finset.univ f hf (fun i hi => (hi (Finset.mem_univ i)).elim)

open PaperA.PauliKilledReduction

/-- The killed-to-fiber bound on the full kernel of logical averaging.
The geometry enters through the orbit-integrated potential and the
native syndrome killed-form hypotheses. -/
theorem pauliDirichletForm_ge_half_of_killed {J : Type*} [Fintype J]
    (hL : 5 ≤ L) (w γ Γ bottom : ℝ) (hγ : 0 ≤ γ) (hΓ : 0 ≤ Γ)
    (ell : J → logicalKernel hL) (hspan : Submodule.span (ZMod 2) (Set.range ell) = ⊤)
    (v : J → PaperA.ThermalFrame.Syndrome (L := L) → ℝ) (hv : ∀ j s, 0 ≤ v j s)
    (hpotential : ∀ f : PauliClass L → ℝ,
      Γ / 4 * (∑ j, pauliTranslationForm hL w (ell j) (v j) f) ≤ pauliDirichletForm hL w γ f)
    (hkilled : ∀ j (g : PaperA.ThermalFrame.Syndrome (L := L) → ℝ),
      bottom * syndromeWeightedNormSq w g ≤ syndromeDirichletForm hL w γ g +
        Γ * syndromePotentialForm w (v j) g)
    (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) :
    (bottom / 2) * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f := by
  refine gap_of_simultaneous_signs hL ell w γ (bottom / 2) ?_ f hf
  intro g hg hs
  have habs : ∀ (x : PauliClass L) (k : logicalKernel hL), |g (x + k.val)| = |g x| := by
    have h := invariant_of_generators hL ell hspan (fun x => |g x|) ?_
    · exact fun x k => h k x
    · intro j x
      obtain ⟨a, ha, he⟩ := hs j
      rw [he x, abs_mul]
      rcases ha with rfl | rfl <;> simp
  by_cases hodd : ∃ j, ∀ x, g (x + (ell j).val) = -g x
  · obtain ⟨j, hj⟩ := hodd
    exact pauliDirichletForm_ge_half_of_sign_mode hL w γ Γ bottom hγ hΓ ell v hv hpotential
      hkilled g habs j hj
  · have he (j : J) (x : PauliClass L) : g (x + (ell j).val) = g x := by
      obtain ⟨a, ha, htrans⟩ := hs j
      rcases ha with rfl | rfl
      · simpa only [one_mul] using htrans x
      · exact (hodd ⟨j, fun y => by simpa only [neg_mul, one_mul] using htrans y⟩).elim
    rw [eq_zero_of_all_even hL ell hspan g hg he]
    simp [pauliDirichletForm, pauliWeightedNormSq]

end
end PaperA.LogicalSignDecomposition
-/
-- P1 END PaperA.LogicalSignDecomposition

-- P1 SOURCE PaperA.NativeCodeIsometry block
/-
module

public import PaperA.NativeCodeSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A rank-64 native code projector supplies the code-space isometry
required by the block-channel construction. -/

@[expose] public section
namespace PaperA.NativePauli

noncomputable section
open scoped Classical ComplexConjugate Matrix
open PaperA.NativeCheckAlgebra PaperA.NativeCodeSpace PaperA.ThermalFrame

variable {L : ℕ} [NeZero L]

theorem exists_nativeCodeIsometry (hL : 5 ≤ L) :
    ∃ V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ,
      Vᴴ * V = 1 ∧ nativeSyndromeProjector hL zeroSyndrome * V = V := by
  let I := PhysicalConfig (L := L)
  let P := nativeSyndromeProjector hL zeroSyndrome
  let e : (I → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ I := (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm
  let S := (LinearMap.range P.mulVecLin).map e.toLinearMap
  let es := Submodule.equivMapOfInjective e.toLinearMap e.injective (LinearMap.range P.mulVecLin)
  have hdim : Module.finrank ℂ S = 64 := es.finrank_eq.symm.trans (nativeZeroProjector_rank hL)
  let b := (stdOrthonormalBasis ℂ S).reindex (finCongr hdim)
  let V : Matrix I (Fin 64) ℂ := Matrix.of fun i j => WithLp.ofLp (b j).val i
  refine ⟨V, ?_, ?_⟩
  · ext i j
    have h := (orthonormal_iff_ite.mp b.orthonormal) i j
    change inner ℂ (b i).val (b j).val = _ at h
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc
      _ = WithLp.ofLp (b j).val ⬝ᵥ star (WithLp.ofLp (b i).val) := by
        apply Finset.sum_congr rfl
        intro x _
        exact mul_comm _ _
      _ = _ := h
  · have hfixed (j : Fin 64) : P *ᵥ (fun i => V i j) = fun i => V i j := by
      obtain ⟨u, ⟨x, hx⟩, hu⟩ := (b j).property
      have hy : P *ᵥ x = fun i => V i j := hx.trans (congrArg e.symm hu)
      have hP : P * P = P := nativeSyndromeProjector_mul_self hL zeroSyndrome
      rw [← hy, Matrix.mulVec_mulVec, hP]
    ext i j
    exact congrFun (hfixed j) i

end
end PaperA.NativePauli
-/
-- P1 END PaperA.NativeCodeIsometry

-- P1 SOURCE PaperA.PauliCommonDeadline block
/-
module

public import PaperA.PauliSourceBound

/-! The explicit common deadline of G.12, given the polynomial logical-fiber bound. -/

@[expose] public section
namespace PaperA.PauliCommonDeadline
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.PauliSourceBound PaperA.PauliFiberDecay PaperA.PauliGibbs PaperA.LogicalFiber
open PaperA.PauliQuotient PaperA.DiagonalPauliComparison PaperA.DaviesComparison
open PaperA.CoherenceTime PaperA.PairChainSurvival PaperA.LocalAgreement
open PaperA.ThermalFrame PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra
open PaperA.SyndromePreparation PaperA.DiamondNorm PaperA.QuantumChannels

variable {L : ℕ} [NeZero L]

/-- The logarithm of the prefactor in the uniform diagonal error envelope. -/
def diagonalLogPrefactor (L : ℕ) (w : ℝ) : ℝ :=
  Real.log 4095 / 2 + 4 * (L : ℝ) ^ 4 * Real.log (1 + Real.exp w)

/-- The gap obtained by halving the paper's polynomial killed-form bound. -/
def polynomialFiberGap (L : ℕ) (γ A r : ℝ) : ℝ :=
  γ / (2 * A * (L : ℝ) ^ r)

/-- The diagonal deadline in the original rate scale. -/
def diagonalDeadline (L : ℕ) (w γ A r η : ℝ) : ℝ :=
  2 * A * γ⁻¹ * (L : ℝ) ^ r * (diagonalLogPrefactor L w + Real.log (1 / η))

/-- The common deadline takes the maximum of the two half-budget times. -/
def commonDeadline (L : ℕ) (w γ A r δ : ℝ) : ℝ :=
  max (diagonalDeadline L w γ A r (δ / 2)) (coherenceTime L w γ (δ / 2))

private theorem diagonalErrorEnvelope_eq_exp (L : ℕ) (w gap t : ℝ) :
    diagonalErrorEnvelope L w gap t = Real.exp (diagonalLogPrefactor L w - gap * t) := by
  have hroot : Real.sqrt 4095 = Real.exp (Real.log 4095 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4095)]
    congr 1
    ring
  have hpow : (1 + Real.exp w) ^ (4 * L ^ 4) =
      Real.exp (4 * (L : ℝ) ^ 4 * Real.log (1 + Real.exp w)) := by
    rw [← Real.exp_log (by positivity : 0 < 1 + Real.exp w), ← Real.exp_nat_mul]
    rw [Real.log_exp]
    push_cast
    rfl
  rw [diagonalErrorEnvelope, hroot, hpow, ← Real.exp_add, ← Real.exp_add]
  unfold diagonalLogPrefactor
  congr 1
  ring

private theorem diagonalDeadline_eq_div_gap (L : ℕ) (w γ A r η : ℝ) :
    diagonalDeadline L w γ A r η =
      (diagonalLogPrefactor L w + Real.log (1 / η)) / polynomialFiberGap L γ A r := by
  unfold diagonalDeadline polynomialFiberGap
  rw [div_div_eq_mul_div, div_eq_mul_inv]
  ring

/-- At and after the diagonal deadline the diagonal envelope fits its budget. -/
theorem diagonalEnvelope_le_of_deadline (L : ℕ) (hL : 0 < L)
    (w γ A r η : ℝ) (hγ : 0 < γ) (hA : 0 < A) (hη : 0 < η)
    (t : ℝ) (ht : diagonalDeadline L w γ A r η ≤ t) :
    diagonalErrorEnvelope L w (polynomialFiberGap L γ A r) t ≤ η := by
  have hpower : 0 < (L : ℝ) ^ r := Real.rpow_pos_of_pos (by exact_mod_cast hL) _
  have hgap : 0 < polynomialFiberGap L γ A r := by unfold polynomialFiberGap; positivity
  rw [diagonalDeadline_eq_div_gap] at ht
  have hprod := (div_le_iff₀ hgap).1 ht
  rw [mul_comm t] at hprod
  rw [diagonalErrorEnvelope_eq_exp]
  calc
    _ ≤ Real.exp (-Real.log (1 / η)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / η)]
      simp

private theorem diagonalDeadline_nonneg (L : ℕ) (w γ A r η : ℝ)
    (hγ : 0 < γ) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) :
    0 ≤ diagonalDeadline L w γ A r η := by
  have hlog : 0 < Real.log (1 / η) := Real.log_pos ((lt_div_iff₀ hη0).mpr (by linarith))
  have hlogW : 0 ≤ Real.log (1 + Real.exp w) :=
    Real.log_nonneg (by linarith [Real.exp_pos w])
  unfold diagonalDeadline diagonalLogPrefactor
  positivity

/-- The physical and arbitrary-encoding conclusions of G.12 at the
paper's explicit common deadline, given the polynomial fiber gap. -/
theorem native_common_deadline_of_polynomial_gap (hL : 5 ≤ L) (w γ A r : ℝ)
    (hw : 0 < w) (hγ : 0 < γ) (hA : 0 < A)
    (hgap : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      polynomialFiberGap L γ A r * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (D : R1BData (L := L))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℝ) (ht : commonDeadline L w γ A r δ ≤ t) :
    diamondNorm (nativeEvolutionMap hL w γ HLS t - nativeComparisonMap hL w γ t) ≤ δ ∧
      ∀ (m : ℕ), 0 < m → ∀ (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] NativeOperator L), IsChannel E →
        ∀ (F : NativeOperator L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ), IsChannel F →
          2 * (1 - (m : ℝ)⁻¹) - δ ≤
            diamondNorm (F.comp ((nativeEvolutionMap hL w γ HLS t).comp E) - LinearMap.id) := by
  have htd : diagonalDeadline L w γ A r (δ / 2) ≤ t := (le_max_left _ _).trans ht
  have htc : coherenceTime L w γ (δ / 2) ≤ t := (le_max_right _ _).trans ht
  have hη0 : 0 < δ / 2 := by positivity
  have hη1 : δ / 2 < 1 := by linarith
  have ht0 : 0 ≤ t := (diagonalDeadline_nonneg L w γ A r (δ / 2) hγ hA hη0 hη1).trans htd
  have henvelope := diagonalEnvelope_le_of_deadline L (by omega) w γ A r (δ / 2) hγ hA hη0 t htd
  exact native_deadline_of_pauli_row_bound hL w γ hw hγ HLS ha hs V hV hcode D δ hδ0 hδ1 t htc
    (fun s => (centeredPauliRow_l1_le_envelope hL w γ (polynomialFiberGap L γ A r) hw.le hgap
      t ht0 (correctionRepresentative hL D s).val).trans henvelope)

private theorem qw_eq_at_one (w γ : ℝ) (hγ : 0 < γ) : qw w γ = qw w 1 := by
  have hrate (j : ℕ) : heatBathRate w γ j = γ * heatBathRate w 1 j := by
    unfold heatBathRate
    rw [mul_one_div]
  have hkw : kw w γ = kw w 1 := by
    calc
      _ = γ * (heatBathRate w 1 0 + heatBathRate w 1 1) / (2 * γ) := by
        rw [kw, hrate 0, hrate 1, mul_add]
      _ = (heatBathRate w 1 0 + heatBathRate w 1 1) / 2 := by
        rw [mul_comm (2 : ℝ) γ, mul_div_mul_left _ _ hγ.ne']
      _ = _ := by rw [kw, mul_one]
  simp only [qw, hkw]

/-- A finite common-deadline constant independent of system size, rate scale
and target accuracy. Here A is the killed-form constant at the chosen w. -/
def commonDeadlineConstant (w A : ℝ) : ℝ :=
  max (2 * A * (Real.log 4095 / 2 + 4 * Real.log (1 + Real.exp w) + 1))
    ((1 + (6 * Real.log 2 + 1) / qw w 1) / 20)

/-- The common deadline has the polynomial and logarithmic scaling in G.12. -/
theorem commonDeadline_le_polynomial (L : ℕ) (hL : 0 < L) (w γ A r δ : ℝ)
    (hγ : 0 < γ) (hA : 0 < A) (hr : 0 ≤ r) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    commonDeadline L w γ A r δ ≤
      commonDeadlineConstant w A * γ⁻¹ * (L : ℝ) ^ r *
        ((L : ℝ) ^ 4 + Real.log (2 / δ)) := by
  let P := (L : ℝ) ^ 4
  let R := (L : ℝ) ^ r
  let B := Real.log (2 / δ)
  let M := P + B
  let q := qw w 1
  let a := Real.log 4095 / 2
  let b := 4 * Real.log (1 + Real.exp w)
  let c := 6 * Real.log 2
  have hL1 : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hP : 1 ≤ P := one_le_pow₀ hL1
  have hR : 1 ≤ R := Real.one_le_rpow hL1 hr
  have hB : 0 ≤ B := (Real.log_pos ((lt_div_iff₀ hδ0).mpr (by linarith))).le
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hPM : P ≤ M := by dsimp [M]; linarith
  have hBM : B ≤ M := by dsimp [M]; linarith
  have hq : 0 < q := (qw_bounds w 1 zero_lt_one).1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Real.exp_pos w]))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have htol : Real.log (1 / (δ / 2)) = B := by rw [show 1 / (δ / 2) = 2 / δ by ring]
  have hdiaglog : a + P * b + B ≤ (a + b + 1) * M := by
    have h1 : a ≤ a * M := le_mul_of_one_le_right ha hM
    have h2 : P * b ≤ b * M := by rw [mul_comm P b]; exact mul_le_mul_of_nonneg_left hPM hb
    linarith
  have hcohlog : 1 + (c * P + B) / q ≤ (1 + (c + 1) / q) * M := by
    have hlin : c * P + B ≤ (c + 1) * M := by
      have h := mul_le_mul_of_nonneg_left hPM hc
      linarith
    have hdiv : (c * P + B) / q ≤ ((c + 1) / q) * M := by
      calc
        _ ≤ ((c + 1) * M) / q := div_le_div_of_nonneg_right hlin hq.le
        _ = _ := by ring
    rw [add_mul, one_mul]
    exact add_le_add hM hdiv
  have hscale : 0 ≤ γ⁻¹ * R * M := by positivity
  have hdiag : diagonalDeadline L w γ A r (δ / 2) ≤
      (2 * A * (a + b + 1)) * (γ⁻¹ * R * M) := by
    calc
      _ = 2 * A * γ⁻¹ * R * (a + P * b + B) := by
        unfold diagonalDeadline diagonalLogPrefactor
        rw [htol]
        change 2 * A * γ⁻¹ * R * (a + 4 * P * Real.log (1 + Real.exp w) + B) = _
        dsimp only [b]
        ring
      _ ≤ 2 * A * γ⁻¹ * R * ((a + b + 1) * M) :=
        mul_le_mul_of_nonneg_left hdiaglog (by positivity)
      _ = _ := by ring
  have hcoh : coherenceTime L w γ (δ / 2) ≤
      ((1 + (c + 1) / q) / 20) * (γ⁻¹ * R * M) := by
    unfold coherenceTime
    rw [qw_eq_at_one w γ hγ, htol]
    change (1 + (6 * P * Real.log 2 + B) / q) / (20 * γ) ≤ _
    rw [show 6 * P * Real.log 2 = c * P by dsimp [c]; ring]
    calc
      _ ≤ ((1 + (c + 1) / q) * M) / (20 * γ) :=
        div_le_div_of_nonneg_right hcohlog (by positivity)
      _ = ((1 + (c + 1) / q) / 20) * (γ⁻¹ * M) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_mul_of_one_le_left (by positivity) hR
  change max (diagonalDeadline L w γ A r (δ / 2)) (coherenceTime L w γ (δ / 2)) ≤
    commonDeadlineConstant w A * γ⁻¹ * R * M
  rw [mul_assoc (commonDeadlineConstant w A), mul_assoc (commonDeadlineConstant w A)]
  exact max_le
    (hdiag.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hscale))
    (hcoh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hscale))

end
end PaperA.PauliCommonDeadline
-/
-- P1 END PaperA.PauliCommonDeadline

-- P1 SOURCE PaperA.PauliFiberDecay block
/-
module

public import PaperA.DiagonalPauliComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Weighted decay on the kernel of logical averaging from a lower bound
on the native Pauli Dirichlet form. -/

@[expose] public section
namespace PaperA.PauliFiberDecay
noncomputable section

open scoped BigOperators Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.PauliQuotient PaperA.PauliGibbs PaperA.LogicalFiber
open PaperA.FiniteChainEvolution PaperA.ThermalDynamics PaperA.DiagonalPauliComparison

variable {L : ℕ} [NeZero L]

/-- The paper's finite Dirichlet form on real observables of the Pauli quotient. -/
def pauliDirichletForm (hL : 5 ≤ L) (w γ : ℝ) (f : PauliClass L → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, ∑ a : SingleFaceLabel L,
    pauliGibbsWeight hL w x * rate hL w γ x a * (f (move hL a x) - f x) ^ 2

/-- The labeled-jump Dirichlet form equals the negative weighted generator pairing. -/
theorem pauliDirichletForm_eq_neg_weighted (hL : 5 ≤ L) (w γ : ℝ) (f : PauliClass L → ℝ) :
    pauliDirichletForm hL w γ f =
      -(∑ x, pauliGibbsWeight hL w x * f x * (generator hL w γ *ᵥ f) x) := by
  let ν := pauliGibbsWeight hL w
  let r := rate hL w γ
  let T := move hL
  let first (x : PauliClass L) (a : SingleFaceLabel L) :=
    ν x * f x * (r x a * (f (T a x) - f x))
  let correction (x : PauliClass L) (a : SingleFaceLabel L) :=
    (1 / 2 : ℝ) * (ν x * r x a * ((f (T a x)) ^ 2 - (f x) ^ 2))
  have hcancel : (∑ x, ∑ a, correction x a) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    have h := involutive_weighted_transport_cancel (T a) (move_involutive hL a)
      (fun x => ν x * r x a) (fun x => move_detailedBalance hL w γ x a) (fun x => (f x) ^ 2)
    change (∑ x, ν x * r x a * ((f (T a x)) ^ 2 - (f x) ^ 2)) = 0 at h
    simp only [correction, ← Finset.mul_sum, h, mul_zero]
  have hsum : (∑ x, ν x * f x * (generator hL w γ *ᵥ f) x) = ∑ x, ∑ a, first x a := by
    apply Finset.sum_congr rfl
    intro x _
    rw [generator_mulVec, Finset.mul_sum]
    rfl
  calc
    _ = ∑ x, ∑ a, (-first x a + correction x a) := by
      simp only [pauliDirichletForm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro a _
      change (1 / 2 : ℝ) * (ν x * r x a * (f (T a x) - f x) ^ 2) = _
      dsimp only [first, correction]
      ring
    _ = _ := by
      rw [hsum]
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, hcancel, add_zero]

private theorem hasDerivAt_evolve_apply {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (f : I → ℝ) (x : I) (t : ℝ) :
    HasDerivAt (fun s => evolve Q s f x) ((Q *ᵥ evolve Q t f) x) t := by
  let A : Matrix I I ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => (M *ᵥ f) x
        map_add' := by intro M N; simp [Matrix.add_mulVec]
        map_smul' := by intro c M; simp [Matrix.smul_mulVec] }
  have h := A.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' Q t)
  change HasDerivAt (fun s => evolve Q s f x) (((Q * NormedSpace.exp (t • Q)) *ᵥ f) x) t at h
  rw [← Matrix.mulVec_mulVec] at h
  exact h

private theorem hasDerivAt_weightedNormSq (hL : 5 ≤ L) (w γ : ℝ) (f : PauliClass L → ℝ) (t : ℝ) :
    HasDerivAt (fun s => pauliWeightedNormSq hL w (evolve (generator hL w γ) s f))
      (-2 * pauliDirichletForm hL w γ (evolve (generator hL w γ) t f)) t := by
  let Q := generator hL w γ
  let u (s : ℝ) := evolve Q s f
  let ν := pauliGibbsWeight hL w
  have ht (x : PauliClass L) :
      HasDerivAt (fun s => ν x * (u s x) ^ 2)
        (2 * (ν x * u t x * (Q *ᵥ u t) x)) t := by
    have h := ((hasDerivAt_evolve_apply Q f x t).pow 2).const_mul (ν x)
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  rw [pauliDirichletForm_eq_neg_weighted, neg_mul_neg, Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun x _ => ht x)

/-- A lower bound on the real Dirichlet form on the kernel of logical
averaging gives exponential decay of the squared weighted norm. -/
theorem weightedNormSq_evolve_le_of_gap (hL : 5 ≤ L) (w γ gap : ℝ)
    (hgap : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      gap * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f)
    (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) (t : ℝ) (ht : 0 ≤ t) :
    pauliWeightedNormSq hL w (evolve (generator hL w γ) t f) ≤
      Real.exp (-(2 * gap * t)) * pauliWeightedNormSq hL w f := by
  let Q := generator hL w γ
  let u (s : ℝ) := evolve Q s f
  let N (s : ℝ) := pauliWeightedNormSq hL w (u s)
  let E (s : ℝ) := pauliDirichletForm hL w γ (u s)
  let G (s : ℝ) := Real.exp (2 * gap * s) * N s
  have hD (s : ℝ) :
      HasDerivAt G (Real.exp (2 * gap * s) * (2 * gap * N s - 2 * E s)) s := by
    have hExp := ((hasDerivAt_id s).const_mul (2 * gap)).exp
    have h := hExp.mul (hasDerivAt_weightedNormSq hL w γ f s)
    change HasDerivAt G ((Real.exp (2 * gap * s) * (2 * gap * 1)) * N s +
      Real.exp (2 * gap * s) * (-2 * E s)) s at h
    convert h using 1
    ring
  have hAnti : AntitoneOn G (Set.Ici 0) := by
    have hd : Differentiable ℝ G := fun s => (hD s).differentiableAt
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hd.continuous.continuousOn hd.differentiableOn
    intro s _
    rw [(hD s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
    have hzero : logicalAverage hL (u s) = 0 := by
      change logicalAverage hL (evolve Q s f) = 0
      rw [logicalAverage_evolve, hf, evolve, Matrix.mulVec_zero]
    have hbound : gap * N s ≤ E s := hgap (u s) hzero
    linarith
  have h := hAnti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  change Real.exp (2 * gap * t) * N t ≤ Real.exp (2 * gap * 0) *
    pauliWeightedNormSq hL w (evolve Q 0 f) at h
  simp only [mul_zero, Real.exp_zero, one_mul, evolve_zero] at h
  change N t ≤ Real.exp (-(2 * gap * t)) * pauliWeightedNormSq hL w f
  rw [Real.exp_neg, mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using h)

/-- The row error required by the diagonal comparison, assuming the
Dirichlet-form bound on the centered subspace. -/
theorem centeredPauliRow_l1_le_of_gap (hL : 5 ≤ L) (w γ gap : ℝ)
    (hgap : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      gap * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f)
    (t : ℝ) (ht : 0 ≤ t) (x : PauliClass L) :
    (∑ y, |centeredPauliRow hL w γ t x y|) ≤
      Real.sqrt (4095 / PaperA.ThermalDynamics.syndromeGibbsWeight
        (fun _ => w) (fun _ => w) (syndrome hL x)) * Real.exp (-gap * t) := by
  let ν := pauliGibbsWeight hL w
  let h0 := centeredPointMassDensity hL w x
  let u := evolve (generator hL w γ) t h0
  have hν (y : PauliClass L) : 0 ≤ ν y := (pauliGibbsWeight_pos hL w y).le
  have hrow (y : PauliClass L) : |centeredPauliRow hL w γ t x y| = ν y * |u y| := by
    rw [centeredPauliRow_eq_weight_mul_evolve, abs_mul, abs_of_nonneg (hν y)]
  have hterm (y : PauliClass L) :
      Real.sqrt (ν y) * (Real.sqrt (ν y) * |u y|) = ν y * |u y| := by
    rw [← mul_assoc, Real.mul_self_sqrt (hν y)]
  have hsq (y : PauliClass L) : (Real.sqrt (ν y) * |u y|) ^ 2 = ν y * (u y) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hν y), sq_abs]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun y => Real.sqrt (ν y)) (fun y => Real.sqrt (ν y) * |u y|)
  simp only [hterm, Real.sq_sqrt (hν _), hsq, show (∑ y, ν y) = 1 from pauliGibbsWeight_sum hL w,
    Real.sqrt_one, one_mul] at hcs
  have hdecay := weightedNormSq_evolve_le_of_gap hL w γ gap hgap h0
    (logicalAverage_centeredPointMassDensity hL w x) t ht
  rw [show h0 = centeredPointMassDensity hL w x from rfl, centeredPointMassDensity_normSq] at hdecay
  have hexp : Real.exp (-(2 * gap * t)) = Real.exp (-gap * t) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hrow]
  exact hcs.trans <| (Real.sqrt_le_sqrt hdecay).trans_eq (by
    rw [Real.sqrt_mul (Real.exp_nonneg _), hexp, Real.sqrt_sq (Real.exp_nonneg _), mul_comm])

end
end PaperA.PauliFiberDecay
-/
-- P1 END PaperA.PauliFiberDecay

-- P1 SOURCE PaperA.PauliKilledReduction block
/-
module

public import PaperA.PauliFiberDecay

/-! The modulus comparison and the killed-to-fiber estimate in a single
real logical character sector. -/

@[expose] public section
namespace PaperA.PauliKilledReduction
noncomputable section

open scoped BigOperators Classical
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient
open PaperA.LogicalFiber PaperA.PauliGibbs PaperA.PauliFiberDecay

variable {L : ℕ} [NeZero L]

/-- The native syndrome Dirichlet form, with all original heat-bath labels. -/
def syndromeDirichletForm (hL : 5 ≤ L) (w γ : ℝ) (g : Syndrome (L := L) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s, ∑ a : SingleFaceLabel L,
    syndromeGibbsWeight (fun _ => w) (fun _ => w) s *
      (γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a s))) *
        (g (updateSyndrome hL a s) - g s) ^ 2

/-- Squared norm for the native Gibbs law on syndromes. -/
def syndromeWeightedNormSq (w : ℝ) (g : Syndrome (L := L) → ℝ) : ℝ :=
  ∑ s, syndromeGibbsWeight (fun _ => w) (fun _ => w) s * (g s) ^ 2

/-- The weighted quadratic form of a syndrome potential. -/
def syndromePotentialForm (w : ℝ) (v g : Syndrome (L := L) → ℝ) : ℝ :=
  ∑ s, syndromeGibbsWeight (fun _ => w) (fun _ => w) s * v s * (g s) ^ 2

/-- The quadratic form of the discrepancy under one logical translation. -/
def pauliTranslationForm (hL : 5 ≤ L) (w : ℝ) (k : logicalKernel hL)
    (v : Syndrome (L := L) → ℝ) (f : PauliClass L → ℝ) : ℝ :=
  ∑ x, pauliGibbsWeight hL w x * v (syndrome hL x) * (f x - f (x + k.val)) ^ 2

/-- A modulus invariant under logical translations descends to syndromes. -/
theorem exists_syndrome_modulus (hL : 5 ≤ L) (f : PauliClass L → ℝ)
    (habs : ∀ (x : PauliClass L) (k : logicalKernel hL), |f (x + k.val)| = |f x|) :
    ∃ g : Syndrome (L := L) → ℝ, ∀ x, g (syndrome hL x) = |f x| := by
  choose b hb using syndrome_surjective (L := L) hL
  refine ⟨fun s => |f (b s)|, ?_⟩
  intro x
  let z := b (syndrome hL x)
  let k : logicalKernel hL := ⟨x - z, (syndrome_eq_iff_sub_mem hL x z).1 (hb _).symm⟩
  have h := habs z k
  change |f (z + (x - z))| = |f z| at h
  rw [add_sub_cancel] at h
  exact h.symm

/-- The modulus loses no weighted norm and has no larger syndrome energy. -/
theorem syndromeModulus_normSq_and_energy (hL : 5 ≤ L) (w γ : ℝ) (hγ : 0 ≤ γ)
    (f : PauliClass L → ℝ) (g : Syndrome (L := L) → ℝ)
    (hg : ∀ x, g (syndrome hL x) = |f x|) :
    pauliWeightedNormSq hL w f = syndromeWeightedNormSq w g ∧
      syndromeDirichletForm hL w γ g ≤ pauliDirichletForm hL w γ f := by
  constructor
  · calc
      _ = ∑ x, pauliGibbsWeight hL w x * (g (syndrome hL x)) ^ 2 := by
        unfold pauliWeightedNormSq
        simp only [hg, sq_abs]
      _ = _ := pauliGibbsWeight_sum_pullback hL w (fun s => (g s) ^ 2)
  · let r (s : Syndrome (L := L)) (a : SingleFaceLabel L) :=
      γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a s))
    let b (s : Syndrome (L := L)) :=
      ∑ a : SingleFaceLabel L, r s a * (g (updateSyndrome hL a s) - g s) ^ 2
    unfold syndromeDirichletForm pauliDirichletForm
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hsum : (∑ s, ∑ a : SingleFaceLabel L,
        syndromeGibbsWeight (fun _ => w) (fun _ => w) s * r s a *
          (g (updateSyndrome hL a s) - g s) ^ 2) =
        ∑ x, pauliGibbsWeight hL w x * b (syndrome hL x) := by
      rw [pauliGibbsWeight_sum_pullback hL w b]
      simp only [b, Finset.mul_sum, mul_assoc]
    change (∑ s, ∑ a : SingleFaceLabel L,
      syndromeGibbsWeight (fun _ => w) (fun _ => w) s * r s a *
        (g (updateSyndrome hL a s) - g s) ^ 2) ≤ _
    rw [hsum]
    apply Finset.sum_le_sum
    intro x _
    rw [show b (syndrome hL x) = ∑ a : SingleFaceLabel L,
      r (syndrome hL x) a * (g (updateSyndrome hL a (syndrome hL x)) - g (syndrome hL x)) ^ 2 from rfl,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [← syndrome_move, hg, hg, ← mul_assoc]
    have hsq :
        (|f (move hL a x)| - |f x|) ^ 2 ≤ (f (move hL a x) - f x) ^ 2 :=
      sq_le_sq.mpr (abs_abs_sub_abs_le _ _)
    have hr : 0 ≤ r (syndrome hL x) a := by
      unfold r
      positivity
    exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (pauliGibbsWeight_pos hL w x).le hr)

/-- The squared discrepancy for an odd translation is four times the
syndrome potential evaluated on the descended modulus. -/
theorem pauliTranslationForm_eq_four_of_odd (hL : 5 ≤ L) (w : ℝ) (k : logicalKernel hL)
    (v g : Syndrome (L := L) → ℝ) (f : PauliClass L → ℝ)
    (hg : ∀ x, g (syndrome hL x) = |f x|) (hodd : ∀ x, f (x + k.val) = -f x) :
    pauliTranslationForm hL w k v f = 4 * syndromePotentialForm w v g := by
  calc
    _ = 4 * ∑ x, pauliGibbsWeight hL w x *
        (v (syndrome hL x) * (g (syndrome hL x)) ^ 2) := by
      unfold pauliTranslationForm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [hg, sq_abs, hodd]
      ring
    _ = _ := by
      rw [pauliGibbsWeight_sum_pullback hL w (fun s => v s * (g s) ^ 2)]
      simp only [syndromePotentialForm, mul_assoc]

/-- Killed-to-fiber comparison in one real character sector. The
translation-invariant modulus and the odd direction are the two
character properties used by the comparison. -/
theorem pauliDirichletForm_ge_half_of_sign_mode {J : Type*} [Fintype J]
    (hL : 5 ≤ L) (w γ Γ bottom : ℝ) (hγ : 0 ≤ γ) (hΓ : 0 ≤ Γ)
    (ell : J → logicalKernel hL) (v : J → Syndrome (L := L) → ℝ) (hv : ∀ j s, 0 ≤ v j s)
    (hpotential : ∀ f : PauliClass L → ℝ,
      Γ / 4 * (∑ j, pauliTranslationForm hL w (ell j) (v j) f) ≤ pauliDirichletForm hL w γ f)
    (hkilled : ∀ j (g : Syndrome (L := L) → ℝ),
      bottom * syndromeWeightedNormSq w g ≤ syndromeDirichletForm hL w γ g +
        Γ * syndromePotentialForm w (v j) g)
    (f : PauliClass L → ℝ)
    (habs : ∀ (x : PauliClass L) (k : logicalKernel hL), |f (x + k.val)| = |f x|)
    (j : J) (hodd : ∀ x, f (x + (ell j).val) = -f x) :
    (bottom / 2) * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f := by
  obtain ⟨g, hg⟩ := exists_syndrome_modulus hL f habs
  obtain ⟨hnorm, henergy⟩ := syndromeModulus_normSq_and_energy hL w γ hγ f g hg
  have hsingle : pauliTranslationForm hL w (ell j) (v j) f ≤
      ∑ i, pauliTranslationForm hL w (ell i) (v i) f := by
    apply Finset.single_le_sum _ (Finset.mem_univ j)
    intro i _
    unfold pauliTranslationForm
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (pauliGibbsWeight_pos hL w x).le (hv i _)) (sq_nonneg _)
  have hp : Γ * syndromePotentialForm w (v j) g ≤ pauliDirichletForm hL w γ f := by
    calc
      _ = Γ / 4 * pauliTranslationForm hL w (ell j) (v j) f := by
        rw [pauliTranslationForm_eq_four_of_odd hL w (ell j) (v j) g f hg hodd]
        ring
      _ ≤ Γ / 4 * (∑ i, pauliTranslationForm hL w (ell i) (v i) f) :=
        mul_le_mul_of_nonneg_left hsingle (div_nonneg hΓ (by norm_num))
      _ ≤ _ := hpotential f
  rw [hnorm]
  have hkill := hkilled j g
  linarith

end
end PaperA.PauliKilledReduction
-/
-- P1 END PaperA.PauliKilledReduction

-- P1 SOURCE PaperA.PauliSlabKilledBridge block
/-
module

public import PaperA.PauliSlabIntegratedPotential
public import PaperA.PauliCommonDeadline
public import PaperA.NativeCodeIsometry

/-! Connect the actual syndrome potential to the killed-to-fiber reduction
and the native quantum deadline. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped BigOperators Classical Matrix
open PaperA.FK PaperA.FK.Slab PaperA.LogicalFiber PaperA.LogicalSignDecomposition
open PaperA.PauliCommonDeadline PaperA.PauliFiberDecay PaperA.PauliKilledReduction PaperA.PauliQuotient
open PaperA.PauliGibbs
open PaperA.PauliSlabPotential PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra
open PaperA.DiamondNorm PaperA.QuantumChannels PaperA.SyndromePreparation PaperA.DaviesComparison

variable {L k : ℕ} [NeZero L]

theorem physicalAveragedSlabPotential_nonneg (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ) (hw : 0 ≤ w)
    (j : SlabDirection) (s : Syndrome (L := L)) :
    0 ≤ physicalAveragedSlabPotential hL hk hsize r hr hmesh w j s := by
  apply averagedSlabPotential_nonneg
  intro j B s
  change 0 ≤ slabSyndromeGoodMass j B w (physicalSlabGood hL j B hk hsize r hr hmesh) s
  unfold slabSyndromeGoodMass
  apply Finset.sum_nonneg
  intro η _
  split
  · rw [bernoulliMass_eq_pow]
    have hu := Real.exp_pos (-w)
    have hu' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
    exact mul_nonneg (pow_nonneg hu.le _) (pow_nonneg (sub_nonneg.mpr hu') _)
  · exact le_rfl

/-- Apply the killed-to-fiber reduction with the original network
potential and the slab coupling multiplicity included. -/
theorem pauliFiberGap_of_physicalKilled
    (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r)
    (hmesh : 6 * r < L) (w γ bottom : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ)
    (hkilled : ∀ j (g : Syndrome (L := L) → ℝ),
      bottom * syndromeWeightedNormSq w g ≤ syndromeDirichletForm hL w γ g +
        filmGamma L k r w γ * syndromePotentialForm w
          (physicalAveragedSlabPotential hL hk hsize r hr hmesh w j) g)
    (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) :
    (bottom / 2) * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f := by
  have hΓ : 0 ≤ filmGamma L k r w γ := by
    unfold filmGamma filmKappa filmPathScale
    positivity
  exact pauliDirichletForm_ge_half_of_killed hL w γ (filmGamma L k r w γ) bottom hγ hΓ
    (logicalMembraneBasis hL) (logicalMembraneBasis hL).span_eq
    (physicalAveragedSlabPotential hL hk hsize r hr hmesh w)
    (physicalAveragedSlabPotential_nonneg hL hk hsize r hr hmesh w hw)
    (pauliDirichletForm_ge_physicalAveragedSlabPotential hL hk hsize r hr hmesh w γ hw hγ)
    hkilled f hf

/-- G.12 at a fixed size, assuming the polynomial killed inequality of
Appendix U for its actual syndrome potential. -/
theorem native_common_deadline_of_physicalKilled
    (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r)
    (hmesh : 6 * r < L) (w γ A p : ℝ) (hw : 0 < w) (hγ : 0 < γ) (hA : 0 < A) (hp : 0 ≤ p)
    (hkilled : ∀ j (g : Syndrome (L := L) → ℝ),
      (γ / (A * (L : ℝ) ^ p)) * syndromeWeightedNormSq w g ≤ syndromeDirichletForm hL w γ g +
        filmGamma L k r w γ * syndromePotentialForm w
          (physicalAveragedSlabPotential hL hk hsize r hr hmesh w j) g)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℝ) (ht : commonDeadline L w γ A p δ ≤ t) :
    (diamondNorm (nativeEvolutionMap hL w γ HLS t - nativeComparisonMap hL w γ t) ≤ δ ∧
      ∀ (m : ℕ), 2 ≤ m → ∀ (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] NativeOperator L), IsChannel E →
        ∀ (F : NativeOperator L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ), IsChannel F →
          2 * (1 - (m : ℝ)⁻¹) - δ ≤
            diamondNorm (F.comp ((nativeEvolutionMap hL w γ HLS t).comp E) - LinearMap.id)) ∧
    commonDeadline L w γ A p δ ≤
      commonDeadlineConstant w A * γ⁻¹ * (L : ℝ) ^ p * ((L : ℝ) ^ 4 + Real.log (2 / δ)) := by
  have hgap (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) :
      polynomialFiberGap L γ A p * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f := by
    have hg := pauliFiberGap_of_physicalKilled hL hk hsize r hr hmesh w γ
      (γ / (A * (L : ℝ) ^ p)) hw.le hγ.le hkilled f hf
    have he : polynomialFiberGap L γ A p = (γ / (A * (L : ℝ) ^ p)) / 2 := by
      unfold polynomialFiberGap
      rw [div_div]
      ring_nf
    rwa [he]
  obtain ⟨V, hV, hcode⟩ := exists_nativeCodeIsometry hL
  obtain ⟨hphy, hrec⟩ := native_common_deadline_of_polynomial_gap hL w γ A p hw hγ hA hgap
    HLS ha hs V hV hcode (canonicalR1BShortBranchDataExtension hL) δ hδ0 hδ1 t ht
  exact ⟨⟨hphy, fun m hm => hrec m (by omega)⟩,
    commonDeadline_le_polynomial L (by omega) w γ A p δ hγ hA hp hδ0 hδ1⟩

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.PauliSlabKilledBridge

-- P1 SOURCE PaperA.PauliSlabSpectralReduction block
/-
module

public import PaperA.PauliSlabKilledBridge

/-! The variational statement of the killed-to-fiber reduction in Appendix V. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical.Grid PaperA.FK PaperA.FK.Slab PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.PauliSlabPotential PaperA.PauliKilledReduction PaperA.PauliGibbs
open PaperA.LogicalFiber PaperA.PauliFiberDecay PaperA.PauliCommonDeadline

variable {L k : ℕ} [NeZero L]

private theorem syndromeNormSq_pos (w : ℝ) (g : Syndrome (L := L) → ℝ) (hg : g ≠ 0) :
    0 < syndromeWeightedNormSq w g := by
  have hex : ∃ s, g s ≠ 0 := by
    by_contra hn
    apply hg
    funext s
    by_contra hs
    exact hn ⟨s, hs⟩
  have hw (s : Syndrome (L := L)) :
      0 < syndromeGibbsWeight (fun _ => w) (fun _ => w) s :=
    div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)
  obtain ⟨s, hs⟩ := hex
  unfold syndromeWeightedNormSq
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hw y).le (sq_nonneg _))
    ⟨s, Finset.mem_univ _, mul_pos (hw s) (sq_pos_of_ne_zero hs)⟩

def killedRayleighSet (hL : 5 ≤ L) (w γ Γ : ℝ)
    (v : Syndrome (L := L) → ℝ) : Set ℝ :=
  Set.range fun g : {g : Syndrome (L := L) → ℝ // g ≠ 0} =>
    (syndromeDirichletForm hL w γ g.val + Γ * syndromePotentialForm w v g.val) /
      syndromeWeightedNormSq w g.val

/-- The infimum is taken over all nonzero syndrome functions, including constants. -/
def nativeKilledBottom (hL : 5 ≤ L) (w γ Γ : ℝ) (v : Syndrome (L := L) → ℝ) : ℝ :=
  sInf (killedRayleighSet hL w γ Γ v)

private theorem killedRayleighSet_bddBelow (hL : 5 ≤ L) (w γ Γ : ℝ)
    (hγ : 0 ≤ γ) (hΓ : 0 ≤ Γ) (v : Syndrome (L := L) → ℝ) (hv : ∀ s, 0 ≤ v s) :
    BddBelow (killedRayleighSet hL w γ Γ v) := by
  refine ⟨0, ?_⟩
  rintro z ⟨g, rfl⟩
  have hν (s : Syndrome (L := L)) : 0 ≤ syndromeGibbsWeight (fun _ => w) (fun _ => w) s :=
    (div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)).le
  have hE : 0 ≤ syndromeDirichletForm hL w γ g.val := by
    unfold syndromeDirichletForm
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro s _
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (mul_nonneg (hν s) (div_nonneg hγ (by positivity))) (sq_nonneg _)
  have hV : 0 ≤ syndromePotentialForm w v g.val := by
    unfold syndromePotentialForm
    exact Finset.sum_nonneg fun s _ => mul_nonneg (mul_nonneg (hν s) (hv s)) (sq_nonneg _)
  exact div_nonneg (add_nonneg hE (mul_nonneg hΓ hV)) (syndromeNormSq_pos w g.val g.property).le

theorem nativeKilledBottom_mul_normSq_le (hL : 5 ≤ L) (w γ Γ : ℝ)
    (hγ : 0 ≤ γ) (hΓ : 0 ≤ Γ) (v : Syndrome (L := L) → ℝ) (hv : ∀ s, 0 ≤ v s)
    (g : Syndrome (L := L) → ℝ) :
    nativeKilledBottom hL w γ Γ v * syndromeWeightedNormSq w g ≤
      syndromeDirichletForm hL w γ g + Γ * syndromePotentialForm w v g := by
  by_cases hg : g = 0
  · subst g
    simp [syndromeWeightedNormSq, syndromeDirichletForm, syndromePotentialForm]
  · have hh := csInf_le (killedRayleighSet_bddBelow hL w γ Γ hγ hΓ v hv)
      (show _ ∈ killedRayleighSet hL w γ Γ v from ⟨⟨g, hg⟩, rfl⟩)
    exact (le_div_iff₀ (syndromeNormSq_pos w g hg)).mp hh

/-- The complex extension of the weighted squared norm. -/
def pauliComplexWeightedNormSq (hL : 5 ≤ L) (w : ℝ) (f : PauliClass L → ℂ) : ℝ :=
  ∑ x, pauliGibbsWeight hL w x * ‖f x‖ ^ 2

def IsComplexLogicalCentered (hL : 5 ≤ L) (f : PauliClass L → ℂ) : Prop :=
  logicalAverage hL (fun x => (f x).re) = 0 ∧ logicalAverage hL (fun x => (f x).im) = 0

/-- This predicate means zero complex mean on each actual syndrome fiber. -/
theorem isComplexLogicalCentered_iff (hL : 5 ≤ L) (f : PauliClass L → ℂ) :
    IsComplexLogicalCentered hL f ↔
      ∀ x, (∑ y : SyndromeFiber hL (syndrome hL x), f y.val) = 0 := by
  constructor
  · rintro ⟨hr, hi⟩ x
    have hrx := congrFun hr x
    have hix := congrFun hi x
    rw [logicalAverage_eq_fiber_average] at hrx hix
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re]
      exact (mul_eq_zero.mp hrx).resolve_left (by norm_num)
    · rw [Complex.im_sum, Complex.zero_im]
      exact (mul_eq_zero.mp hix).resolve_left (by norm_num)
  · intro h
    constructor <;> funext x <;> rw [logicalAverage_eq_fiber_average]
    · have he := congrArg Complex.re (h x)
      rw [Complex.re_sum, Complex.zero_re] at he
      simp only [he, mul_zero, Pi.zero_apply]
    · have he := congrArg Complex.im (h x)
      rw [Complex.im_sum, Complex.zero_im] at he
      simp only [he, mul_zero, Pi.zero_apply]

theorem pauliComplexWeightedNormSq_eq (hL : 5 ≤ L) (w : ℝ) (f : PauliClass L → ℂ) :
    pauliComplexWeightedNormSq hL w f =
      pauliWeightedNormSq hL w (fun x => (f x).re) + pauliWeightedNormSq hL w (fun x => (f x).im) := by
  unfold pauliComplexWeightedNormSq pauliWeightedNormSq
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem pauliComplexWeightedNormSq_pos (hL : 5 ≤ L) (w : ℝ) (f : PauliClass L → ℂ) (hf : f ≠ 0) :
    0 < pauliComplexWeightedNormSq hL w f := by
  have hex : ∃ x, f x ≠ 0 := by
    by_contra hn
    apply hf
    funext x
    by_contra hx
    exact hn ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hex
  unfold pauliComplexWeightedNormSq
  exact Finset.sum_pos' (fun y _ => mul_nonneg (pauliGibbsWeight_pos hL w y).le (sq_nonneg _))
    ⟨x, Finset.mem_univ _, mul_pos (pauliGibbsWeight_pos hL w x) (pow_pos (norm_pos_iff.mpr hx) _)⟩

def fiberRayleighSet (hL : 5 ≤ L) (w γ : ℝ) : Set ℝ :=
  Set.range fun f : {f : PauliClass L → ℂ // f ≠ 0 ∧ IsComplexLogicalCentered hL f} =>
    pauliComplexDirichletForm hL w γ f.val / pauliComplexWeightedNormSq hL w f.val

/-- The bottom of the native Pauli form on the orthogonal complement of
the syndrome functions, using the manuscript's complex Rayleigh quotient. -/
def nativeLogicalFiberGap (hL : 5 ≤ L) (w γ : ℝ) : ℝ :=
  sInf (fiberRayleighSet hL w γ)

private theorem fiberRayleighSet_nonempty (hL : 5 ≤ L) (w γ : ℝ) :
    (fiberRayleighSet hL w γ).Nonempty := by
  let g := centeredPointMassDensity hL w 0
  let f (x : PauliClass L) : ℂ := (g x : ℂ)
  have hg : logicalAverage hL g = 0 := logicalAverage_centeredPointMassDensity hL w 0
  have hf : f ≠ 0 := by
    intro h
    have he : g = 0 := by
      funext x
      exact congrArg Complex.re (congrFun h x)
    have hn := centeredPointMassDensity_normSq hL w (0 : PauliClass L)
    change pauliWeightedNormSq hL w g = _ at hn
    rw [he] at hn
    have hz : pauliWeightedNormSq hL w 0 = 0 := by simp [pauliWeightedNormSq]
    rw [hz] at hn
    have hp : 0 < syndromeGibbsWeight (fun _ => w) (fun _ => w) (syndrome hL 0) :=
      div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)
    exact (div_pos (by norm_num : (0 : ℝ) < 4095) hp).ne' hn.symm
  have hc : IsComplexLogicalCentered hL f := by
    constructor
    · exact hg
    · change logicalAverage hL 0 = 0
      exact map_zero _
  exact ⟨_, ⟨⟨f, hf, hc⟩, rfl⟩⟩

theorem nativeLogicalFiberGap_ge_of_realForm (hL : 5 ≤ L) (w γ lower : ℝ)
    (h : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      lower * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f) :
    lower ≤ nativeLogicalFiberGap hL w γ := by
  apply le_csInf (fiberRayleighSet_nonempty hL w γ)
  rintro y ⟨f, rfl⟩
  apply (le_div_iff₀ (pauliComplexWeightedNormSq_pos hL w _ f.property.1)).mpr
  rw [pauliComplexWeightedNormSq_eq, pauliComplexDirichletForm_eq, mul_add]
  exact add_le_add (h _ f.property.2.1) (h _ f.property.2.2)

theorem slabDirections_nonempty : (Finset.univ : Finset SlabDirection).Nonempty :=
  ⟨Sum.inl ⟨{0, 1}, by decide⟩, Finset.mem_univ _⟩

/-- The smallest killed bottom over the twelve logical directions. -/
def minSlabKilledBottom (hL : 5 ≤ L) (w γ Γ : ℝ)
    (v : SlabDirection → Syndrome (L := L) → ℝ) : ℝ :=
  (Finset.univ.image (fun j => nativeKilledBottom hL w γ Γ (v j))).min'
    (slabDirections_nonempty.image _)

private theorem minSlabKilledBottom_le (hL : 5 ≤ L) (w γ Γ : ℝ)
    (v : SlabDirection → Syndrome (L := L) → ℝ) (j : SlabDirection) :
    minSlabKilledBottom hL w γ Γ v ≤ nativeKilledBottom hL w γ Γ (v j) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- The unconditional killed-to-fiber spectral inequality for the original
syndrome potential. -/
theorem nativeLogicalFiberGap_ge_half_minKilled (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) :
    let Γ := filmGamma L k r w γ
    let v := physicalAveragedSlabPotential hL hk hsize r hr hmesh w
    minSlabKilledBottom hL w γ Γ v / 2 ≤ nativeLogicalFiberGap hL w γ := by
  let Γ := filmGamma L k r w γ
  let v := physicalAveragedSlabPotential hL hk hsize r hr hmesh w
  have hΓ : 0 ≤ Γ := by dsimp [Γ, filmGamma, filmKappa, filmPathScale]; positivity
  have hv := physicalAveragedSlabPotential_nonneg hL hk hsize r hr hmesh w hw
  change minSlabKilledBottom hL w γ Γ v / 2 ≤ _
  apply nativeLogicalFiberGap_ge_of_realForm
  apply pauliFiberGap_of_physicalKilled hL hk hsize r hr hmesh w γ _ hw hγ
  intro j g
  have hn : 0 ≤ syndromeWeightedNormSq w g := by
    by_cases hz : g = 0
    · subst g
      simp [syndromeWeightedNormSq]
    · exact (syndromeNormSq_pos w g hz).le
  exact (mul_le_mul_of_nonneg_right (minSlabKilledBottom_le hL w γ Γ v j) hn).trans
    (nativeKilledBottom_mul_normSq_le hL w γ Γ hγ hΓ (v j) (hv j) g)

/-- The polynomial consequence of Appendix V when the killed estimate of
Appendix U is supplied at the same parameters. -/
theorem nativeLogicalFiberGap_ge_polynomial_of_killed (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w γ A p : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ)
    (hkilled : ∀ j (g : Syndrome (L := L) → ℝ),
      (γ / (A * (L : ℝ) ^ p)) * syndromeWeightedNormSq w g ≤ syndromeDirichletForm hL w γ g +
        filmGamma L k r w γ * syndromePotentialForm w
          (physicalAveragedSlabPotential hL hk hsize r hr hmesh w j) g) :
    polynomialFiberGap L γ A p ≤ nativeLogicalFiberGap hL w γ := by
  rw [show polynomialFiberGap L γ A p = (γ / (A * (L : ℝ) ^ p)) / 2 by
    unfold polynomialFiberGap
    rw [div_div]
    ring_nf]
  exact nativeLogicalFiberGap_ge_of_realForm hL w γ _
    (pauliFiberGap_of_physicalKilled hL hk hsize r hr hmesh w γ _ hw hγ hkilled)

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.PauliSlabSpectralReduction

-- P1 SOURCE PaperA.PauliSourceBound block
/-
module

public import PaperA.PauliFiberDecay
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Uniform Gibbs source bound and the diagonal envelope from a fiber gap. -/

@[expose] public section
namespace PaperA.PauliSourceBound
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.Incidence PaperA.LocalAgreement PaperA.SurvivalGeometry
open PaperA.PauliGibbs PaperA.LogicalFiber PaperA.PauliFiberDecay PaperA.DiagonalPauliComparison
open PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.DaviesComparison
open PaperA.SyndromePreparation PaperA.DiamondNorm PaperA.NativePauli

variable {L : ℕ} [NeZero L]

private def legalChecks (hL : 5 ≤ L) : Finset (Check (L := L)) :=
  Finset.univ.map (nativeCheckEmbedding hL)

private theorem legalChecks_card (hL : 5 ≤ L) : (legalChecks hL).card = 8 * L ^ 4 := by
  have hkind : Fintype.card PauliKind = 2 := by decide
  rw [legalChecks, Finset.card_map, Finset.card_univ]
  simp only [CheckIndex, EdgeIndex, Fintype.card_prod, hkind, Axis, Vertex, Fintype.card_fun,
    Fintype.card_fin]
  ring

private theorem syndromeChecks_subset (hL : 5 ≤ L) (s : Syndrome (L := L)) :
    syndromeChecks s ⊆ legalChecks hL := by
  intro c hc
  obtain ⟨i, hi⟩ := (range_nativeCheckAt hL c).2 (syndromeChecks_legal s c hc)
  exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩

private theorem binaryChain_eq_of_support_eq {A : Type*} {a b : A →₀ ZMod 2}
    (h : a.support = b.support) : a = b := by
  apply Finsupp.ext
  intro i
  have he : a i ≠ 0 ↔ b i ≠ 0 := by
    rw [← Finsupp.mem_support_iff, ← Finsupp.mem_support_iff, h]
  by_cases ha : a i = 0
  · have hb : b i = 0 := by
      by_contra hb
      exact (he.mpr hb) ha
    rw [ha, hb]
  · rw [PaperA.NativeChecks.zmod_two_eq_one_of_ne_zero _ ha,
      PaperA.NativeChecks.zmod_two_eq_one_of_ne_zero _ (he.mp ha)]

private theorem syndromeChecks_injective : Function.Injective (syndromeChecks (L := L)) := by
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · apply binaryChain_eq_of_support_eq
    ext e
    have he := congrArg (fun F : Finset (Check (L := L)) => Sum.inl e ∈ F) h
    simpa only [syndromeChecks, Finset.inl_mem_disjSum] using he.to_iff
  · apply binaryChain_eq_of_support_eq
    ext e
    have he := congrArg (fun F : Finset (Check (L := L)) => Sum.inr e ∈ F) h
    simpa only [syndromeChecks, Finset.inr_mem_disjSum] using he.to_iff

private theorem homogeneousPartitionFunction_le (hL : 5 ≤ L) (w : ℝ) :
    partitionFunction (syndromeEnergy (L := L) (fun _ => w) (fun _ => w)) ≤
      (1 + Real.exp (-w)) ^ (8 * L ^ 4) := by
  let F := legalChecks hL
  let u := Real.exp (-w)
  let S := (Finset.univ : Finset (Syndrome (L := L))).image syndromeChecks
  have hsub : S ⊆ F.powerset := by
    intro C hC
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_powerset.mpr (syndromeChecks_subset hL s)
  have hterm (s : Syndrome (L := L)) :
      Real.exp (-syndromeEnergy (fun _ => w) (fun _ => w) s) =
        u ^ (syndromeChecks s).card := by
    rw [homogeneousEnergy, show u = Real.exp (-w) from rfl, ← Real.exp_nat_mul]
    congr 1
    ring
  unfold partitionFunction
  simp_rw [hterm]
  calc
    _ = ∑ C ∈ S, u ^ C.card := by
      symm
      unfold S
      apply Finset.sum_image
      exact (syndromeChecks_injective (L := L)).injOn
    _ ≤ ∑ C ∈ F.powerset, u ^ C.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun C _ _ => pow_nonneg (Real.exp_nonneg _) _)
    _ = (1 + u) ^ F.card := by
      simpa only [Finset.prod_const] using (Finset.prod_one_add (f := fun _ => u) F).symm
    _ = _ := by rw [show F.card = 8 * L ^ 4 from legalChecks_card hL]

/-- The reciprocal Gibbs mass of each native source syndrome is bounded
by the full product sum over subsets of the original checks. -/
theorem inv_syndromeGibbsWeight_le (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w) (s : Syndrome (L := L)) :
    1 / syndromeGibbsWeight (fun _ => w) (fun _ => w) s ≤
      (1 + Real.exp w) ^ (8 * L ^ 4) := by
  let E := syndromeEnergy (L := L) (fun _ => w) (fun _ => w)
  let Z := partitionFunction E
  let N := 8 * L ^ 4
  have hc : (syndromeChecks s).card ≤ N :=
    (Finset.card_le_card (syndromeChecks_subset hL s)).trans_eq (legalChecks_card hL)
  have hE : E s ≤ (N : ℝ) * w := by
    change syndromeEnergy (fun _ => w) (fun _ => w) s ≤ _
    rw [homogeneousEnergy]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hw
  change 1 / (Real.exp (-E s) / Z) ≤ (1 + Real.exp w) ^ N
  rw [one_div, inv_div, Real.exp_neg, div_inv_eq_mul]
  calc
    _ ≤ (1 + Real.exp (-w)) ^ N * Real.exp ((N : ℝ) * w) :=
      mul_le_mul (homogeneousPartitionFunction_le hL w) (Real.exp_le_exp.mpr hE)
        (Real.exp_nonneg _) (by positivity)
    _ = ((1 + Real.exp (-w)) * Real.exp w) ^ N := by rw [Real.exp_nat_mul, mul_pow]
    _ = _ := by
      have h : (1 + Real.exp (-w)) * Real.exp w = 1 + Real.exp w := by
        rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
      rw [h]

/-- The uniform diagonal envelope used in the paper. -/
def diagonalErrorEnvelope (L : ℕ) (w gap t : ℝ) : ℝ :=
  Real.sqrt 4095 * (1 + Real.exp w) ^ (4 * L ^ 4) * Real.exp (-gap * t)

/-- The source estimate makes the conditional row error uniform in the input. -/
theorem centeredPauliRow_l1_le_envelope (hL : 5 ≤ L) (w γ gap : ℝ) (hw : 0 ≤ w)
    (hgap : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      gap * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f)
    (t : ℝ) (ht : 0 ≤ t) (x : PauliClass L) :
    (∑ y, |centeredPauliRow hL w γ t x y|) ≤ diagonalErrorEnvelope L w gap t := by
  refine (centeredPauliRow_l1_le_of_gap hL w γ gap hgap t ht x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  calc
    _ ≤ Real.sqrt (4095 * (1 + Real.exp w) ^ (8 * L ^ 4)) := by
      apply Real.sqrt_le_sqrt
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_div] using inv_syndromeGibbsWeight_le hL w hw (syndrome hL x))
        (by norm_num)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4095),
        show 8 * L ^ 4 = (4 * L ^ 4) * 2 by ring, pow_mul,
        Real.sqrt_sq (by positivity)]

/-- The physical diagonal error is bounded by the paper's explicit
envelope when the logical fiber Dirichlet bound holds. -/
theorem nativeDiagonal_error_le_envelope (hL : 5 ≤ L) (w γ gap : ℝ) (hw : 0 ≤ w)
    (hgap : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      gap * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w γ f)
    (t : ℝ) (ht : 0 ≤ t) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hcode : nativeSyndromeProjector hL zeroSyndrome * V = V) (D : R1BData (L := L)) :
    diamondNorm (nativeDiagonalMap hL w γ HLS t - nativeComparisonMap hL w γ t) ≤
      diagonalErrorEnvelope L w gap t :=
  nativeDiagonal_error_le_of_row_bound hL w γ t HLS ha hs V hV hcode D _
    (fun s => centeredPauliRow_l1_le_envelope hL w γ gap hw hgap t ht
      (correctionRepresentative hL D s).val)

end
end PaperA.PauliSourceBound
-/
-- P1 END PaperA.PauliSourceBound
