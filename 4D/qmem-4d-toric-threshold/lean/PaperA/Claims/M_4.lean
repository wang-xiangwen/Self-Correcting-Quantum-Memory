module

public import PaperA.IsingXiActualCertificate
public import PaperA.IsingXiCanonicalFreeLimit
public import PaperA.NativeXiPaperCertificate

/-!
# M.4 · Actual first-crossing certificate and all costs

Paper label: prop:B-xi-certificate.

Checked Lean declarations:
- `PaperA.Ising.Xi.canonical_cube_first_crossing`
- `PaperA.Ising.Xi.actual_cube_exact_memory_bounds`
- `PaperA.Ising.Xi.native_xi_paper_axial_limit`
- `PaperA.Ising.Xi.native_xi_paper_certificate_costs`
- `PaperA.Ising.Xi.native_xi_paper_certificate_errors`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.GibbsRegionalKrausContraction block
/-
module

public import PaperA.GibbsRegionalTraceDecomposition
public import PaperA.NativeProtectionDecoder

/-! The original encoding and prescribed recovery contract the trace
norm on arbitrary complex inputs, uniformly with an untouched reference. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical Kronecker Matrix
open Matrix PaperA.TraceNorm PaperA.DiamondNorm PaperA.PauliBlockChannel
open PaperA.ThermalFrame PaperA.CompletePauliLift

variable {I J R K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K]

omit [DecidableEq J] in
theorem sum_squared_lengths_of_kraus (U : K → Matrix J I ℂ)
    (complete : ∑ k, (U k)ᴴ * U k = 1) (u : I → ℂ) :
    (∑ k, vectorLength (U k *ᵥ u) ^ 2) = vectorLength u ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← dotProduct_star_self_length,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
  rw [← dotProduct_sum,← Matrix.sum_mulVec,complete,Matrix.one_mulVec]

omit [DecidableEq I] [DecidableEq J] [Fintype K] in
theorem sandwich_dyad (U : Matrix J I ℂ) (u v : I → ℂ) :
    sandwich U (dyad u v) = dyad (U *ᵥ u) (U *ᵥ v) := by
  change U * Matrix.vecMulVec u (star v) * Uᴴ = Matrix.vecMulVec (U *ᵥ u) (star (U *ᵥ v))
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]

theorem traceNorm_kraus_le (U : K → Matrix J I ℂ)
    (complete : ∑ k, (U k)ᴴ * U k = 1) (Y : Matrix I I ℂ) :
    traceNorm ((∑ k, sandwich (U k)) Y) ≤ traceNorm Y := by
  let M := ∑ k, sandwich (U k)
  have simple (u v : I → ℂ) : traceNorm (M (dyad u v)) ≤ vectorLength u * vectorLength v := by
    simp only [M,LinearMap.sum_apply,sandwich_dyad]
    apply (traceNorm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun k _ => traceNorm_dyad_le (U k *ᵥ u) (U k *ᵥ v))).trans
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k => vectorLength (U k *ᵥ u)) (fun k => vectorLength (U k *ᵥ v))).trans_eq ?_
    rw [sum_squared_lengths_of_kraus U complete u,sum_squared_lengths_of_kraus U complete v,
      Real.sqrt_sq (vectorLength_nonneg _),Real.sqrt_sq (vectorLength_nonneg _)]
  obtain ⟨u,v,hY,hNorm⟩ := exists_dyad_decomposition Y
  change traceNorm (M Y) ≤ traceNorm Y
  conv_lhs => rw [hY,map_sum]
  rw [← hNorm]
  exact (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => simple (u k) (v k))

variable [Fintype R] [DecidableEq R]

theorem traceNorm_amplified_kraus_le (U : K → Matrix J I ℂ)
    (complete : ∑ k, (U k)ᴴ * U k = 1) (Y : Matrix (I × R) (I × R) ℂ) :
    traceNorm (amplify R (∑ k, sandwich (U k)) Y) ≤ traceNorm Y := by
  rw [amplify_sum_apply]
  simp only [amplify_sandwich,← LinearMap.sum_apply]
  let Id : Matrix R R ℂ := 1
  let V (k : K) := U k ⊗ₖ Id
  change traceNorm ((∑ k, sandwich (V k)) Y) ≤ traceNorm Y
  apply traceNorm_kraus_le
  let T : Matrix I I ℂ →ₗ[ℂ] Matrix (I × R) (I × R) ℂ :=
    { toFun := fun X => X ⊗ₖ Id
      map_add' := fun X X' => Matrix.add_kronecker X X' _
      map_smul' := fun z X => Matrix.smul_kronecker z X _ }
  have each (k : K) : (V k)ᴴ * V k = T ((U k)ᴴ * U k) := by
    change (U k ⊗ₖ Id)ᴴ * (U k ⊗ₖ Id) = ((U k)ᴴ * U k) ⊗ₖ Id
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
    simp [Id]
  simp only [each,← map_sum T,complete]
  change ((1 : Matrix I I ℂ) ⊗ₖ (1 : Matrix R R ℂ)) = _
  exact Matrix.one_kronecker_one

variable {S C : Type*} [Fintype S] [Fintype C]

/-- Linear form of the thermal frame encoder with its prescribed Kraus operators. -/
def thermalEncoderKrausMap (F : FrameGeometry S C I J) (q : GibbsWeights S) :
    Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ :=
  ∑ s, sandwich (encoderKraus F q s)

omit [Fintype K] [Fintype R] [DecidableEq R] in
theorem thermalEncoderKrausMap_apply (F : FrameGeometry S C I J) (q : GibbsWeights S)
    (Y : Matrix I I ℂ) : thermalEncoderKrausMap F q Y = thermalEncode F q Y := by
  rw [thermalEncode_has_kraus_form]
  simp only [thermalEncoderKrausMap,LinearMap.sum_apply,krausMap,sandwich,LinearMap.coe_mk,
    AddHom.coe_mk,encoderKraus,encoderKrausAdj,Matrix.conjTranspose_smul,frameOperatorAdj_is_adjoint]

omit [Fintype K] [Fintype R] [DecidableEq R] in
theorem thermalDecoderMap_comp_thermalEncoderKrausMap (F : FrameGeometry S C I J)
    (q : GibbsWeights S) :
    (thermalDecoderMap F).comp (thermalEncoderKrausMap F q) = LinearMap.id := by
  apply LinearMap.ext
  intro Y
  rw [LinearMap.comp_apply,LinearMap.id_apply,thermalEncoderKrausMap_apply,thermalDecoderMap_apply]
  exact decoder_left_inverse F q Y

omit [Fintype K] in
theorem traceNorm_amplify_thermalEncoderKrausMap (F : FrameGeometry S C I J) (q : GibbsWeights S)
    (Y : Matrix (I × R) (I × R) ℂ) :
    traceNorm (amplify R (thermalEncoderKrausMap F q) Y) ≤ traceNorm Y := by
  apply traceNorm_amplified_kraus_le
  have h := encoder_kraus_complete F q
  simpa only [KrausComplete,encoderKraus,encoderKrausAdj,Matrix.conjTranspose_smul,
    frameOperatorAdj_is_adjoint] using h

omit [Fintype K] in
theorem traceNorm_amplify_thermalDecoderMap (F : FrameGeometry S C I J)
    (Y : Matrix (J × R) (J × R) ℂ) :
    traceNorm (amplify R (thermalDecoderMap F) Y) ≤ traceNorm Y := by
  apply traceNorm_amplified_kraus_le
  have h := decoder_kraus_complete F
  simpa only [KrausComplete,decoderKraus,decoderKrausAdj,frameOperatorAdj_is_adjoint,
    Matrix.conjTranspose_conjTranspose] using h

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalKrausContraction

-- P1 SOURCE PaperA.GibbsRegionalOrderedBath block
/-
module

public import PaperA.GibbsRegionalNativeLocalExponential
public import PaperA.GibbsRegionalQuasilocalNative
public import PaperA.RelayLatticePlusSharpness

/-! Strict subcriticality gives the finite certificate needed by the
actual normalized local and exponentially quasilocal Gibbs baths. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical Matrix
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.NativePauli
open PaperA.NativeDavies PaperA.NativeCheckAlgebra PaperA.CompletePauliLift
open PaperA.DiamondNorm PaperA.QuantumChannels PaperA.RegionUpdate PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

theorem regional_ordered_decay {w : ℝ} (hw : 0 < w)
    (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling) :
    FreeLimitSubcriticalDecay (Real.exp (-w)) :=
  freeLimitSubcriticalDecay_of_paper_sharpness hw
    (latticeSharpnessInput_of_strict_cold_coupling hw cold)

theorem native_local_gibbs_memory_exponential_of_ordered_coupling (hL : 5 ≤ L)
    {r : ℕ} {w : ℝ} (hw : 0 < w) (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling)
    (size : max (startingSize (nativeRegionalCertificateRadius hw (regional_ordered_decay hw cold)))
      (2*r+4) ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    {wX wZ : Edge (Fin L) → ℝ}
    (hX : ∀ e : PaperA.FK.Torus.Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wX e)
    (hZ : ∀ e : PaperA.FK.Torus.Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wZ e)
    {ι : Type*} [Fintype ι] (B : NativeRegionalBath hL r wX wZ ι)
    {J t : ℝ} (hJ : 0 ≤ J) (ht : 0 ≤ t) (strength : B.strength ≤ J * (L : ℝ)^4) :
    let F := canonicalRegionalFrame hL V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let T := linearExponential B.generator t
    let radius := nativeRegionalCertificateRadius hw (regional_ordered_decay hw cold)
    let α := cubeCoefficient (Real.exp (-w)) radius
    let lam := isingDecay α (radiusParameter radius)
    let bound := 4096 * regionalTailConstant α lam r * J * t * (L : ℝ)^8 *
      Real.exp (-(lam * (L : ℝ) / 8))
    diamondNorm (T.comp E - E) ≤ min 2 (4096*t*B.strength*regionalBadWeight wX wZ (regionalCutoff L r)) ∧
    diamondNorm (T.comp E - E) ≤ min 2 bound ∧
    diamondNorm (D.comp (T.comp E) - LinearMap.id) ≤ min 2 bound :=
  native_local_gibbs_memory_exponential_of_free_decay hL hw (regional_ordered_decay hw cold)
    size V hV hCode hX hZ B hJ ht strength

theorem native_quasilocal_memory_exponential_of_ordered_coupling (hL : 5 ≤ L)
    {r : ℕ} {w : ℝ} (hw : 0 < w) (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling)
    (size : max (startingSize (nativeRegionalCertificateRadius hw (regional_ordered_decay hw cold)))
      (4*r+8) ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hCode : V * Vᴴ = nativeSyndromeProjector hL zeroSyndrome)
    (wX wZ : Edge (Fin L) → ℝ)
    (hX : ∀ e : PaperA.FK.Torus.Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wX e)
    (hZ : ∀ e : PaperA.FK.Torus.Bond L, w ≤ PaperA.Ising.Torus.sectorPenalties wZ e)
    (H : NativeOperator L) (hH : H ∈ nativeStabilizerAlgebra hL) (hHa : Hᴴ = H)
    {ι : Type*} [Fintype ι]
    (M K : ι → NativeOperator L →ₗ[ℂ] NativeOperator L) (κ : ι → ℝ)
    {A a J t : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hJ : 0 ≤ J) (ht : 0 ≤ t)
    (strength : ∑ j, κ j ≤ J * (L : ℝ)^4)
    (hM : ∀ j, inducedTraceBound (M j) (κ j))
    (hrem : ∀ j, inducedTraceBound (M j - K j) (κ j * (A * Real.exp (-a * ((L / 8 : ℕ) : ℝ)))))
    (localExpansion : ∀ j, ∃ (m : ℕ) (P Q : Fin m → RegionPauli L (r + 2 * (L / 8))) (u : Fin m → ℂ),
      K j = ∑ i, u i • leftRightLinear ((P i).operator hL) ((Q i).operator hL))
    (stationary : ((-Complex.I) • commutatorLinear H + ∑ j, M j)
      (gibbsBlockPart hL (syndromeGibbsLaw wX wZ) Finset.univ) = 0)
    (channels : ∀ s ≥ 0, IsChannel (linearExponential ((-Complex.I) • commutatorLinear H + ∑ j, M j) s)) :
    let F := canonicalRegionalFrame hL V hV hCode
    let E := thermalEncoderKrausMap F (syndromeGibbsLaw wX wZ)
    let D := thermalDecoderMap F
    let T := linearExponential ((-Complex.I) • commutatorLinear H + ∑ j, M j) t
    let radius := nativeRegionalCertificateRadius hw (regional_ordered_decay hw cold)
    let α := cubeCoefficient (Real.exp (-w)) radius
    let lam := isingDecay α (radiusParameter radius)
    let bound := 8192 * (A * Real.exp a + (1 + A) * regionalTailConstant α lam r) *
      J * t * (L : ℝ)^8 * Real.exp (-(min (lam / 16) (a / 8) * (L : ℝ)))
    diamondNorm (T.comp E - E) ≤ min 2 bound ∧
    diamondNorm (D.comp (T.comp E) - LinearMap.id) ≤ min 2 bound :=
  native_quasilocal_memory_exponential_of_free_decay hL hw (regional_ordered_decay hw cold)
    size V hV hCode wX wZ hX hZ H hH hHa M K κ hA ha hJ ht strength hM hrem localExpansion stationary channels

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalOrderedBath

-- P1 SOURCE PaperA.GibbsRegionalTraceDecomposition block
/-
module

public import PaperA.GibbsRegionalDrift
public import PaperA.EntanglementWitness

/-! A trace-norm decomposition valid for complex matrices of arbitrary
reference dimension, including non-Hermitian inputs. -/

@[expose] public section
namespace PaperA.GibbsRegional
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator
open Matrix PaperA.TraceNorm PaperA.EntanglementWitness

variable {n : Type*} [Fintype n]

def vectorLength (u : n → ℂ) : ℝ := Real.sqrt (∑ i, ‖u i‖ ^ 2)

theorem vectorLength_nonneg (u : n → ℂ) : 0 ≤ vectorLength u :=
  Real.sqrt_nonneg _

theorem vectorLength_sq (u : n → ℂ) : vectorLength u ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem vectorLength_eq_norm (u : n → ℂ) :
    vectorLength u = ‖(EuclideanSpace.equiv n ℂ).symm u‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

theorem dotProduct_star_self_length (u : n → ℂ) :
    star u ⬝ᵥ u = ((vectorLength u ^ 2 : ℝ) : ℂ) := by
  rw [vectorLength_sq]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

theorem vectorLength_productVector {R : Type*} [Fintype R] (u : n → ℂ) (v : R → ℂ) :
    vectorLength (productVector u v) = vectorLength u * vectorLength v := by
  simp only [vectorLength, productVector, Fintype.sum_prod_type, norm_mul, mul_pow,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Rank-one matrix |u⟩⟨v|, with reciprocal indexing independent of the ambient basis. -/
def dyad {n : Type*} (u v : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec u (star v)

theorem dyad_kronecker {R : Type*} (u v : n → ℂ) (a b : R → ℂ) :
    dyad u v ⊗ₖ dyad a b = dyad (productVector u a) (productVector v b) := by
  ext i j
  simp only [dyad, productVector, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, star_mul']
  ring

variable [DecidableEq n]

theorem traceNorm_dyad_le (u v : n → ℂ) :
    traceNorm (dyad u v) ≤ vectorLength u * vectorLength v := by
  obtain ⟨W,hW,hpair⟩ := exists_contraction_tracePairing (dyad u v)
  have hc : vectorLength (W *ᵥ v) ≤ vectorLength v := by
    rw [vectorLength_eq_norm,vectorLength_eq_norm]
    have h := Matrix.l2_opNorm_mulVec W ((EuclideanSpace.equiv n ℂ).symm v)
    exact h.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (isContraction_norm_le_one hW) (norm_nonneg ((EuclideanSpace.equiv n ℂ).symm v)))
  have ht : tracePairing W (dyad u v) = (star (W *ᵥ v) ⬝ᵥ u).re := by
    unfold tracePairing dyad
    rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm,dotProduct_mulVec,← Matrix.star_mulVec]
  have hr : (star (W *ᵥ v) ⬝ᵥ u).re ≤ vectorLength (W *ᵥ v) * vectorLength u := by
    unfold vectorLength
    calc
      _ = ∑ i, (star ((W *ᵥ v) i) * u i).re := by
        simpa only [dotProduct,Pi.star_apply,Complex.reCLM_apply] using
          map_sum Complex.reCLM (fun i => star ((W *ᵥ v) i) * u i) Finset.univ
      _ ≤ ∑ i, ‖(W *ᵥ v) i‖ * ‖u i‖ :=
        Finset.sum_le_sum fun i _ => by
          simpa only [norm_mul,Complex.star_def,Complex.norm_conj] using
            Complex.re_le_norm (star ((W *ᵥ v) i) * u i)
      _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
  rw [← hpair,ht]
  exact hr.trans ((mul_le_mul_of_nonneg_right hc (vectorLength_nonneg u)).trans_eq (mul_comm _ _))

/-- The diagonalizing right unitary of the Gram matrix gives a rank-one
expansion whose vector length budget is exactly the trace norm. -/
theorem exists_dyad_decomposition (Y : Matrix n n ℂ) :
    ∃ (u v : n → n → ℂ), Y = ∑ k, dyad (u k) (v k) ∧
      (∑ k, vectorLength (u k) * vectorLength (v k)) = traceNorm Y := by
  let h := Matrix.isHermitian_conjTranspose_mul_self Y
  let U : Matrix n n ℂ := h.eigenvectorUnitary
  let u := fun k i => (Y * U) i k
  let v := fun k i => U i k
  have Uleft : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have Uright : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  refine ⟨u,v,?_,?_⟩
  · have eq : ∑ k, dyad (u k) (v k) = (Y * U) * Uᴴ := by
      ext i j
      simp only [dyad,Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.mul_apply,
        Matrix.conjTranspose_apply,u,v]
    rw [eq,mul_assoc,Uright,mul_one]
  · have gram : (Y * U)ᴴ * (Y * U) = Matrix.diagonal (fun k => (h.eigenvalues k : ℂ)) := by
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Yᴴ Y U]
      simpa only [U,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,
        Function.comp_def,RCLike.ofReal_eq_complex_ofReal,mul_assoc] using h.conjStarAlgAut_star_eigenvectorUnitary
    have length_at_col (M : Matrix n n ℂ) (k : n) :
        vectorLength (fun i => M i k) ^ 2 = ((Mᴴ * M) k k).re := by
      rw [vectorLength_sq,Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_mul',
        ← Complex.ofReal_pow,← Complex.ofReal_sum,Complex.ofReal_re]
    have hv (k : n) : vectorLength (v k) = 1 := by
      have hh := length_at_col U k
      rw [Uleft,Matrix.one_apply_eq,Complex.one_re] at hh
      have hnon := vectorLength_nonneg (v k)
      change vectorLength (v k) ^ 2 = 1 at hh
      nlinarith
    have hu (k : n) : vectorLength (u k) = Real.sqrt (h.eigenvalues k) := by
      have hh := length_at_col (Y*U) k
      rw [gram,Matrix.diagonal_apply_eq,Complex.ofReal_re] at hh
      calc
        _ = Real.sqrt (vectorLength (u k) ^ 2) := (Real.sqrt_sq (vectorLength_nonneg _)).symm
        _ = _ := congrArg Real.sqrt hh
    simp only [hv,hu,mul_one,traceNorm]

theorem traceNorm_kronecker_dyad_le {R : Type*} [Fintype R] [DecidableEq R]
    (M : Matrix n n ℂ) (a b : R → ℂ) :
    traceNorm (M ⊗ₖ dyad a b) ≤ traceNorm M * (vectorLength a * vectorLength b) := by
  obtain ⟨u,v,hM,hBudget⟩ := exists_dyad_decomposition M
  let K : Matrix n n ℂ →ₗ[ℂ] Matrix (n × R) (n × R) ℂ :=
    { toFun := fun X => X ⊗ₖ dyad a b
      map_add' := fun X X' => Matrix.add_kronecker X X' _
      map_smul' := fun r X => Matrix.smul_kronecker r X _ }
  change traceNorm (K M) ≤ _
  conv_lhs => rw [hM,map_sum]
  rw [← hBudget,Finset.sum_mul]
  apply (traceNorm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  change traceNorm (dyad (u k) (v k) ⊗ₖ dyad a b) ≤ _
  rw [dyad_kronecker]
  refine (traceNorm_dyad_le _ _).trans_eq ?_
  rw [vectorLength_productVector,vectorLength_productVector]
  ring

end
end PaperA.GibbsRegional
-/
-- P1 END PaperA.GibbsRegionalTraceDecomposition

-- P1 SOURCE PaperA.IsingStaticCoverCut block
/-
module

public import PaperA.IsingStaticCoverComponents
public import PaperA.IsingStaticTorusWalkDistance

/-! For separated deck copies the projection pairs every ambient cut bond
with one lift. An incident chord counts even when it is unoccupied. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus
open PaperA.Relay.Exchange PaperA.Relay.Marked

variable {V E : Type*} [Fintype E]

def componentCut (G : Graph V E) (A : Finset E) : Finset E := Finset.univ \ cavity G A

theorem mem_componentCut (G : Graph V E) (A : Finset E) (e : E) :
    e ∈ componentCut G A ↔ Hits G (markedVertices G A) e := by
  simp [componentCut,Finset.mem_sdiff,mem_cavity]

section Cover
variable {L : ℕ} [NeZero L] [NeZero (2*L)]

theorem bond_anchored_oriented (hL : 5 ≤ L) (e : Bond L) :
    OrientedEnds (graph L) e (bondAnchor e).2 (forwardVertex (bondAnchor e).1 (bondAnchor e).2) := by
  have hh := anchoredBond_ends hL (bondAnchor e).1 (bondAnchor e).2
  rwa [show bondOfAnchor hL (bondAnchor e).1 (bondAnchor e).2 = e from bondOfAnchor_bondAnchor hL e] at hh

theorem hits_iff_anchored (hL : 5 ≤ L) (e : Bond L) (S : Set (Vertex L)) :
    Hits (graph L) S e ↔
      (bondAnchor e).2 ∈ S ∨ forwardVertex (bondAnchor e).1 (bondAnchor e).2 ∈ S := by
  rcases bond_anchored_oriented hL e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [Hits,h₁,h₂]
  · simp [Hits,h₁,h₂,or_comm]

theorem coverBondBase_anchor (hL : 5 ≤ L) (e : Bond (2*L)) :
    bondAnchor (coverBondBase hL e) = ((bondAnchor e).1,coverBase (bondAnchor e).2) := by
  simp only [coverBondBase,bondAnchor_bondOfAnchor]

theorem coverBase_forward (hL : 5 ≤ L) (d : Axis) (v : Vertex (2*L)) :
    coverBase (forwardVertex d v) = forwardVertex d (coverBase v) := by
  conv_lhs => rw [← coverVertex_base_sheet v,coverVertex_forward hL,coverBase_vertex]

omit [NeZero (2*L)] in
theorem torus_distance_symm (u v : Vertex L) : distance u v = distance v u := by
  unfold distance
  exact Finset.sum_congr rfl fun j _ => coordDistance_symm _ _

theorem coverVertex_as_deck (s : Vertex L → Bits Axis) (v : Vertex (2*L)) :
    coverSectionVertex s (s (coverBase v)+coverSheet v) (coverBase v) = v := by
  unfold coverSectionVertex
  rw [← add_assoc,ZModModule.add_self,zero_add,coverVertex_base_sheet]

theorem far_vertex_mem_own_deck (hL : 5 ≤ L) {A : Finset (Bond L)} {a : Vertex L}
    {s : Vertex L → Bits Axis} (hS : DoubleSection (componentBondSet A a) s)
    (hC : (componentBondSet A a).Nonempty) {r : ℕ} (hFar : ¬ deckCopiesNear A a s r)
    {u v : Vertex (2*L)} (hu : u ∈ markedVertices (graph (2*L))
      (coverSectionEdges hL s 0 (componentBondSet A a))) (hd : distance u v ≤ r)
    (hv : coverBase v ∈ markedVertices (graph L) (componentBondSet A a)) :
    v ∈ markedVertices (graph (2*L)) (coverSectionEdges hL s 0 (componentBondSet A a)) := by
  obtain ⟨b,hb,rfl⟩ := (coverSectionEdges_markedVertices hL hS 0 u).mp hu
  let t := s (coverBase v)+coverSheet v
  have ht : coverSectionVertex s t (coverBase v) = v := coverVertex_as_deck s v
  have hz : t = 0 := by
    by_contra hn
    exact hFar ⟨b,coverBase v,(componentBondSet_markedVertices A a hC b).mp hb,
      (componentBondSet_markedVertices A a hC _).mp hv,t,hn,ht.symm ▸ hd⟩
  apply (coverSectionEdges_markedVertices hL hS 0 v).mpr
  exact ⟨_,hv,hz ▸ ht⟩

private theorem coverBase_marked_of_section_marked (hL : 5 ≤ L) {A : Finset (Bond L)}
    {s : Vertex L → Bits Axis} (hS : DoubleSection A s) {v : Vertex (2*L)}
    (hv : v ∈ markedVertices (graph (2*L)) (coverSectionEdges hL s 0 A)) :
    coverBase v ∈ markedVertices (graph L) A := by
  obtain ⟨b,hb,rfl⟩ := (coverSectionEdges_markedVertices hL hS 0 v).mp hv
  rwa [coverBase_section]

private theorem coverBase_inj_marked (hL : 5 ≤ L) {A : Finset (Bond L)}
    {s : Vertex L → Bits Axis} (hS : DoubleSection A s)
    {u v : Vertex (2*L)}
    (hu : u ∈ markedVertices (graph (2*L)) (coverSectionEdges hL s 0 A))
    (hv : v ∈ markedVertices (graph (2*L)) (coverSectionEdges hL s 0 A))
    (he : coverBase u = coverBase v) : u = v := by
  obtain ⟨a,_,rfl⟩ := (coverSectionEdges_markedVertices hL hS 0 u).mp hu
  obtain ⟨b,_,rfl⟩ := (coverSectionEdges_markedVertices hL hS 0 v).mp hv
  rw [coverBase_section,coverBase_section] at he
  rw [he]

private theorem forwardVertex_injective_local (d : Axis) :
    Function.Injective (forwardVertex (L := L) d) := by
  intro u v h
  funext j
  have hj := congrFun h j
  by_cases he : j = d
  · subst j
    simp only [forwardVertex,Function.update_self] at hj
    exact add_right_cancel hj
  · simpa only [forwardVertex,Function.update_of_ne he] using hj

theorem cover_cut_projection_bijective (hL : 5 ≤ L) (A : Finset (Bond L)) (a : Vertex L)
    (s : Vertex L → Bits Axis) (hS : DoubleSection (componentBondSet A a) s)
    (hC : (componentBondSet A a).Nonempty) {r : ℕ} (hr : 1 ≤ r)
    (hFar : ¬ deckCopiesNear A a s r) :
    Set.BijOn (coverBondBase hL)
      (↑(componentCut (graph (2*L)) (coverSectionEdges hL s 0 (componentBondSet A a))) :
        Set (Bond (2*L)))
      (↑(componentCut (graph L) (componentBondSet A a)) : Set (Bond L)) := by
  let C := componentBondSet A a
  let C₂ := coverSectionEdges hL s 0 C
  let U := markedVertices (graph L) C
  let U₂ := markedVertices (graph (2*L)) C₂
  let p := coverBondBase hL
  let v (e : Bond (2*L)) := (bondAnchor e).2
  let w (e : Bond (2*L)) := forwardVertex (bondAnchor e).1 (v e)
  have hc (e : Bond (2*L)) (he : e ∈ componentCut (graph (2*L)) C₂) :
      v e ∈ U₂ ∨ w e ∈ U₂ :=
    (hits_iff_anchored (by omega) e U₂).mp ((mem_componentCut _ _ _).mp he)
  have hwd (e : Bond (2*L)) : distance (v e) (w e) ≤ 1 :=
    step_distance_le_one (by omega) ⟨e,Finset.mem_univ _,bond_anchored_oriented (by omega) e⟩
  have hpr (e : Bond (2*L)) : coverBase (v e) = (bondAnchor (p e)).2 ∧
      coverBase (w e) = forwardVertex (bondAnchor (p e)).1 (bondAnchor (p e)).2 := by
    rw [show bondAnchor (p e) = ((bondAnchor e).1,coverBase (v e)) from coverBondBase_anchor hL e]
    exact ⟨rfl,coverBase_forward hL _ _⟩
  refine ⟨?_,?_,?_⟩
  · intro e he
    apply (mem_componentCut _ _ _).mpr
    apply (hits_iff_anchored hL (p e) U).mpr
    rcases hc e he with h | h
    · exact Or.inl ((hpr e).1 ▸ coverBase_marked_of_section_marked hL hS h)
    · exact Or.inr ((hpr e).2 ▸ coverBase_marked_of_section_marked hL hS h)
  · intro e he f hf hpf
    have hp : p e = p f := hpf
    have ha : coverBase (v e) = coverBase (v f) := by rw [(hpr e).1,(hpr f).1,hp]
    have hb : coverBase (w e) = coverBase (w f) := by rw [(hpr e).2,(hpr f).2,hp]
    have hdir : (bondAnchor e).1 = (bondAnchor f).1 := by
      have hh := congrArg (fun z => (bondAnchor z).1) hpf
      simpa only [p, coverBondBase_anchor] using hh
    have eqOfAnchor (h : v e = v f) : e = f :=
      (bondAnchorEquiv (L := 2*L) (by omega)).injective (Prod.ext hdir h)
    by_cases hA : coverBase (v e) ∈ U
    · have hFor (g : Bond (2*L)) (hg : g ∈ componentCut (graph (2*L)) C₂)
          (hb : coverBase (v g) ∈ U) : v g ∈ U₂ := by
        rcases hc g hg with h | h
        · exact h
        · exact far_vertex_mem_own_deck hL hS hC hFar h
            ((by rw [torus_distance_symm]; exact hwd g : distance (w g) (v g) ≤ 1).trans hr) hb
      exact eqOfAnchor (coverBase_inj_marked hL hS (hFor e he hA) (hFor f hf (ha ▸ hA)) ha)
    · have hu : w e ∈ U₂ := (hc e he).resolve_left (fun h => hA (coverBase_marked_of_section_marked hL hS h))
      have hv : w f ∈ U₂ := (hc f hf).resolve_left (fun h =>
        hA (ha.symm ▸ coverBase_marked_of_section_marked hL hS h))
      have hh := coverBase_inj_marked hL hS hu hv hb
      change forwardVertex (bondAnchor e).1 (v e) = forwardVertex (bondAnchor f).1 (v f) at hh
      rw [← hdir] at hh
      exact eqOfAnchor (forwardVertex_injective_local _ hh)
  · intro e he
    have h := (hits_iff_anchored hL e U).mp ((mem_componentCut _ _ _).mp he)
    let b := (bondAnchor e).2
    let d := (bondAnchor e).1
    let c := forwardVertex d b
    have hlift (t : Bits Axis) :
        (bondAnchor (coverBond hL e t)).2 = coverVertex b t ∧
        forwardVertex (bondAnchor (coverBond hL e t)).1 (bondAnchor (coverBond hL e t)).2 =
          coverVertex c (t+seamCharge e) := by
      simp only [coverBond,bondAnchor_bondOfAnchor]
      exact ⟨rfl,coverBond_anchor_target hL e t⟩
    rcases h with hb | hc'
    · let f := coverBond hL e (s b)
      have hh : v f = coverSectionVertex s 0 b := by
        rw [show v f = coverVertex b (s b) from (hlift (s b)).1]
        simp [coverSectionVertex]
      have hm : v f ∈ U₂ := (coverSectionEdges_markedVertices hL hS 0 _).mpr ⟨b,hb,hh.symm⟩
      exact ⟨f,(mem_componentCut _ _ _).mpr ((hits_iff_anchored (by omega) f U₂).mpr (.inl hm)),
        coverBondBase_coverBond hL e _⟩
    · let t := s c + seamCharge e
      let f := coverBond hL e t
      have hh : w f = coverSectionVertex s 0 c := by
        rw [show w f = coverVertex c (t+seamCharge e) from (hlift t).2]
        simp [coverSectionVertex,t,add_assoc,ZModModule.add_self]
      have hm : w f ∈ U₂ := (coverSectionEdges_markedVertices hL hS 0 _).mpr ⟨c,hc',hh.symm⟩
      exact ⟨f,(mem_componentCut _ _ _).mpr ((hits_iff_anchored (by omega) f U₂).mpr (.inr hm)),
        coverBondBase_coverBond hL e _⟩

end Cover
end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCoverCut

-- P1 SOURCE PaperA.IsingStaticFarMass block
/-
module

public import PaperA.IsingStaticCoverRoot
public import PaperA.IsingStaticFarCavity
public import PaperA.RelayDensityStaticBridge

/-! At a fixed root lift, distinct projected far components give
disjoint whole-component events. The factor counting roots enters once. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.Torus PaperA.Ising.Xi
open PaperA.FiniteBadEvents PaperA.Relay PaperA.Relay.Current PaperA.Relay.Marked
open PaperA.Relay.Exchange PaperA.Relay.Tube

private theorem sum_eventMass_le_of_unique {Ω I : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ : ∀ S, 0 ≤ μ S) (indices : Finset I) (P : I → Ω → Prop) (Q : Ω → Prop)
    (hQ : ∀ i ∈ indices, ∀ S, P i S → Q S)
    (hUnique : ∀ i ∈ indices, ∀ j ∈ indices, ∀ S, P i S → P j S → i = j) :
    (∑ i ∈ indices, eventMass μ (P i)) ≤ eventMass μ Q := by
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  by_cases hex : ∃ i ∈ indices, P i S
  · obtain ⟨i,hi,hP⟩ := hex
    have hsum : (∑ j ∈ indices, if P j S then μ S else 0) = (if P i S then μ S else 0) :=
      Finset.sum_eq_single i (fun j hj hji =>
        ite_eq_right (fun h => hji (hUnique j hj i hi S h hP))) (fun hn => False.elim (hn hi))
    rw [hsum,ite_eq_left hP,ite_eq_left (hQ i hi S hP)]
  · have zero : ∑ i ∈ indices, (if P i S then μ S else 0) = 0 := by
      exact Finset.sum_eq_zero fun i hi => ite_eq_right (fun h => hex ⟨i,hi,h⟩)
    rw [zero]
    split
    · exact hμ S
    · exact le_rfl

variable {L : ℕ} [NeZero L] [NeZero (2*L)]

def FarRootWitness (r : ℕ) (a : Vertex L) (C : Finset (Bond L)) : Prop :=
  ∃ (A : Finset (Bond L)) (s : Vertex L → Bits Axis),
    C = componentBondSet A a ∧ even (graph L) (edgeBits A) ∧ ¬ hasNonzeroChargedSubchain A ∧
      NonliftableSupport C ∧ DoubleSection C s ∧ ¬ deckCopiesNear A a s r

def farRootCatalogue (r : ℕ) (a : Vertex L) : Finset (Finset (Bond L)) :=
  Finset.univ.filter (FarRootWitness r a)

theorem farRootWitness_fixed_sheet {r : ℕ} {a : Vertex L} {C : Finset (Bond L)}
    (h : FarRootWitness r a C) :
    ∃ (A : Finset (Bond L)) (s : Vertex L → Bits Axis),
      C = componentBondSet A a ∧ even (graph L) (edgeBits A) ∧ ¬ hasNonzeroChargedSubchain A ∧
        NonliftableSupport C ∧ DoubleSection C s ∧ ¬ deckCopiesNear A a s r ∧ s a = 0 := by
  obtain ⟨A,s,hC,he,hNo,hN,hs,hf⟩ := h
  refine ⟨A,fun v => s v+s a,hC,he,hNo,hN,doubleSection_shift hs _,?_,ZModModule.add_self _⟩
  exact fun h => hf ((deckCopiesNear_shift A a s (s a) r).mp h)

private theorem far_root_mass_le (hL : 5 ≤ L) {r : ℕ} (hr : 1 ≤ r)
    {x δ : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hδ : 0 ≤ δ)
    (hLocal : FarCavityLocality hL r x δ) (a : Vertex L) :
    (∑ C ∈ (farRootCatalogue r a).attach,
      eventMass (PaperA.Relay.sectorLaw L x) (fun S => Whole (graph L) S C.val)) ≤
      16*Real.exp (4*δ*(L : ℝ)^4) *
        eventMass (nullSubgraphLaw (graph (2*L)) (fun _ => x)
          (0 : Bits (Bond (2*L)) →ₗ[Bit] Bits Axis)) NonliftableSupport := by
  let indices := farRootCatalogue (L := L) r a
  let μ := nullSubgraphLaw (graph (2*L)) (fun _ => x) (0 : Bits (Bond (2*L)) →ₗ[Bit] Bits Axis)
  let K := 16*Real.exp (4*δ*(L : ℝ)^4)
  have hw (C : {C // C ∈ indices}) := farRootWitness_fixed_sheet (Finset.mem_filter.mp C.property).2
  choose A s hC hE hNo hN hS hFar hRoot using hw
  let lift (C : {C // C ∈ indices}) := coverSectionEdges hL (s C) 0 C.val
  have hproj (C : {C // C ∈ indices}) : (lift C).image (coverBondBase hL) = C.val :=
    coverSectionEdges_project hL (s C) 0 C.val
  have hinj : Function.Injective lift := by
    intro C B he
    apply Subtype.ext
    rw [← hproj C,← hproj B,he]
  have hroot (C : {C // C ∈ indices}) :
      coverVertex a 0 ∈ markedVertices (graph (2*L)) (lift C) := by
    unfold lift
    rw [hC C]
    exact coverSectionEdges_contains_root hL (A C) a (hC C ▸ hS C)
      (nonliftable_component_nonempty (hC C ▸ hN C)) (hRoot C)
  have hLiftN (C : {C // C ∈ indices}) : NonliftableSupport (lift C) :=
    coverSectionEdges_nonliftable hL (hS C) 0 (hN C)
  change (∑ C ∈ indices.attach, eventMass (PaperA.Relay.sectorLaw L x) (fun S => Whole (graph L) S C.val)) ≤
    K * eventMass μ NonliftableSupport
  calc
    _ ≤ ∑ C ∈ indices.attach, K * eventMass μ (fun S => Whole (graph (2*L)) S (lift C)) := by
      apply Finset.sum_le_sum
      intro C _
      unfold lift
      rw [hC C]
      exact far_whole_component_mass_le hL hr hx hx₁ hδ hLocal (A C) a (s C)
        (hE C) (hNo C) (hC C ▸ hN C) (hC C ▸ hS C) (hFar C)
    _ = K * ∑ C ∈ indices.attach, eventMass μ (fun S => Whole (graph (2*L)) S (lift C)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by unfold K; positivity)
      exact sum_eventMass_le_of_unique μ (nullSubgraphLaw_nonneg _ _ (fun _ => hx) _)
        indices.attach (fun C S => Whole (graph (2*L)) S (lift C)) NonliftableSupport
        (fun C _ _ hm => (hLiftN C).mono hm.subset)
        (fun C _ B _ _ hm hn => hinj (whole_eq_of_shared_vertex hm hn (hroot C) (hroot B)))

theorem even_nonliftable_eventMass_eq (w : ℝ) :
    eventMass (nullSubgraphLaw (graph L) (fun _ => Real.exp (-w))
      (0 : Bits (Bond L) →ₗ[Bit] Bits Axis)) NonliftableSupport = nonliftableEvenProbability L w := by
  unfold nullSubgraphLaw nonliftableEvenProbability
  rw [eventMass_div,nullPartition_zero_windingMap]
  congr 1
  unfold eventMass nonliftableEvenMass nullPoint sourcePoint
  apply Finset.sum_congr rfl
  intro S _
  by_cases he : (incident (graph L)).mulVecLin (edgeBits S) = 0 <;>
    by_cases hn : NonliftableSupport S <;> simp only [LinearMap.zero_apply,he,hn,and_self,ite_true,
      ite_false,true_and,false_and]

theorem far_probability_le_of_cavity_locality (hL : 5 ≤ L) {r : ℕ} (hr : 1 ≤ r)
    {w δ : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ)
    (hLocal : FarCavityLocality hL r (Real.exp (-w)) δ) :
    zeroClassSupportProbability L w (protectionFarEvent r) ≤
      16*(L : ℝ)^4*Real.exp (4*δ*(L : ℝ)^4)*nonliftableEvenProbability (2*L) w := by
  let x := Real.exp (-w)
  have hx : 0 ≤ x := (Real.exp_pos _).le
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  let μ := PaperA.Relay.sectorLaw L x
  let P (a : Vertex L) (S : Finset (Bond L)) :=
    ∃ C ∈ (farRootCatalogue r a).attach, Whole (graph L) S C.val
  have hμ : ∀ S, 0 ≤ μ S := sectorLaw_nonneg L hx
  have hev : eventMass μ (protectionFarEvent r) =
      eventMass μ (fun S => even (graph L) (edgeBits S) ∧ protectionFarEvent r S) := by
    unfold eventMass
    apply Finset.sum_congr rfl
    intro S _
    by_cases he : even (graph L) (edgeBits S)
    · simp [he]
    · have hp : μ S = 0 := by
        unfold μ PaperA.Relay.sectorLaw nullSubgraphLaw
        rw [nullPoint_eq_weight_ite,ite_eq_right (fun hn : NullSubgraph (graph L) h S => he hn.1),zero_div]
      simp [hp,he]
  have hs : ∀ S, (even (graph L) (edgeBits S) ∧ protectionFarEvent r S) →
      ∃ a ∈ (Finset.univ : Finset (Vertex L)), P a S := by
    intro S h
    obtain ⟨he,hNo,a,s,hN,hS,hFar⟩ := h
    let C := componentBondSet S a
    have hsec : DoubleSection C s := fun e he => hS e (componentBondSet_subset S a he)
    have hm : C ∈ farRootCatalogue r a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,S,s,rfl,he,hNo,hN,hsec,hFar⟩
    exact ⟨a,Finset.mem_univ _,⟨C,hm⟩,Finset.mem_attach _ _,
      componentBondSet_whole S a (nonliftable_component_nonempty hN)⟩
  rw [← eventMass_sector_eq_zeroClassSupportProbability,show
    PaperA.Relay.sectorLaw L (Real.exp (-w)) = μ from rfl,hev]
  calc
    _ ≤ ∑ a : Vertex L, eventMass μ (P a) :=
      eventMass_le_sum hμ Finset.univ _ _ hs
    _ ≤ ∑ a : Vertex L, 16*Real.exp (4*δ*(L : ℝ)^4)*nonliftableEvenProbability (2*L) w := by
      apply Finset.sum_le_sum
      intro a _
      have h := far_root_mass_le hL hr hx hx₁ hδ hLocal a
      rw [even_nonliftable_eventMass_eq (L := 2*L) w] at h
      exact (eventMass_le_sum hμ (farRootCatalogue r a).attach (P a) _ (fun _ h => h)).trans h
    _ = _ := by
      simp [Finset.sum_const,Fintype.card_pi,Vertex,Axis]
      ring

theorem native_protection_residual_of_cavity_locality (hL : 5 ≤ L)
    (hr : 1 ≤ protectionRadius L) {w C c : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hLocal : FarCavityLocality hL (protectionRadius L) (Real.exp (-w))
      (C/4 * Real.exp (-(c*((protectionRadius L/4 : ℕ) : ℝ))))) :
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    zeroClassSupportProbability L w NonliftableSupport ≤ staticProtectionEnvelope w m C c L := by
  apply native_protection_residual_of_far_cavity hL hw hDecay
  have h := far_probability_le_of_cavity_locality hL hr hw (by positivity) hLocal
  have hcost : 4*(C/4 * Real.exp (-(c*((protectionRadius L/4 : ℕ) : ℝ))))*(L : ℝ)^4 =
      protectionCavityCost C c L := by unfold protectionCavityCost; ring
  rwa [hcost] at h

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticFarMass

-- P1 SOURCE PaperA.IsingXiActualCertificate block
/-
module

public import PaperA.IsingXiCorrelationLength
public import PaperA.IsingXiMemory

/-! The selected first crossing is computed from actual free cubes.
Its coefficient is transported to the native torus without a separate
torus certificate hypothesis. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical ENNReal
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.FreeLatticeBox

theorem actual_cube_first_crossing {x x0 : ℝ} (D : FreeIsingLimitInput x)
    (hx0 : 0 < x0) (hx : x0 ≤ x) (hx1 : x ≤ 1) :
    Nonempty (FirstCrossing D.correlationLength x0 (cubeCoefficient x)) :=
  first_crossing_certificate D.correlationLength_pos hx0 hx hx1 (cubeCoefficient x)
    (cube_coefficient_zero x (hx0.le.trans hx)) (cube_coefficient_growth (hx0.le.trans hx) hx1)
    (cube_coefficient_upper (hx0.le.trans hx) D.cube_boundary_envelope)

theorem latticeSharpnessInput_of_free_limit {K : ℝ} (hK : 0 < K)
    (D : FreeIsingLimitInput (Real.tanh K)) : LatticeSharpnessInput K := by
  have hx : 0 < Real.tanh K := by
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  obtain ⟨C⟩ := actual_cube_first_crossing D hx (le_refl _) (Real.tanh_lt_one _).le
  refine ⟨radiusParameter C.radius, cubeCoefficient (Real.tanh K) C.radius, ?_, ?_, ?_,
    ⟨cubeFreeCertificate (Real.tanh K) C.radius⟩⟩
  · unfold radiusParameter
    omega
  · exact (by positivity : 0 < Real.tanh K / 2).trans_le C.alpha_low
  · exact C.alpha_high.trans_lt (by norm_num)

variable {L : ℕ} [NeZero L]

def cubeTorusCertificate {ξ x0 w : ℝ} (C : FirstCrossing ξ x0 (cubeCoefficient (Real.exp (-w))))
    (hL : startingSize C.radius ≤ L) :
    Torus.FiniteCertificate L w (radiusParameter C.radius) (cubeCoefficient (Real.exp (-w)) C.radius) :=
  (cubeFreeCertificate (Real.exp (-w)) C.radius).toFiniteCertificate
    (by have := (le_max_left 32 (4*radiusParameter C.radius+4)).trans hL; omega)
    ((le_max_right 32 (4*radiusParameter C.radius+4)).trans hL)

theorem actual_cube_exact_memory_bounds {ξ x0 w γ : ℝ}
    (hx0 : 0 < x0) (hw : 0 ≤ w) (hγ : 0 ≤ γ)
    (C : FirstCrossing ξ x0 (cubeCoefficient (Real.exp (-w)))) (hL : startingSize C.radius ≤ L)
    (wX wZ : Edge (Fin L) → ℝ)
    (hX : ∀ e : Bond L, w ≤ Torus.sectorPenalties wX e)
    (hZ : ∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e)
    (physical decoded : ℝ → ℝ)
    (hInterface : ∀ t ≥ 0, max (physical t) (decoded t) ≤
      min 2 (24 * γ * t * (L : ℝ)^4 * Torus.nativeBadMass wX wZ (Torus.orderedCutoff L))) :
    ∀ t ≥ 0, let α := cubeCoefficient (Real.exp (-w)) C.radius
      let R := radiusParameter C.radius
      let k := Torus.orderedCutoff L + 1
      let lam := GibbsRegional.isingDecay α R
      max (physical t) (decoded t) ≤ min 2 (768 * γ * t * (L : ℝ)^8 *
        GibbsRegional.shell k * α^(k/R)) ∧
      max (physical t) (decoded t) ≤ min 2 (Torus.orderedConstant α lam * γ * t *
        (L : ℝ)^8 * Real.exp (-(lam * (L : ℝ) / 8))) := by
  have hL32 := (le_max_left 32 (4 * radiusParameter C.radius + 4)).trans hL
  have hα := (by positivity : 0 < x0 / 2).trans_le C.alpha_low
  have hα1 := C.alpha_high.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hR : 0 < radiusParameter C.radius := by unfold radiusParameter; omega
  exact Torus.ordered_phase_thermal_memory hL32 hw hα hα1 hR (cubeTorusCertificate C hL)
    wX wZ hX hZ (fun t => max (physical t) (decoded t)) hγ hInterface

theorem actual_cube_prescribed_lifetime {ξ x0 w γ ε : ℝ}
    (hξ : 0 < ξ) (hx0 : 0 < x0) (hw : 0 ≤ w) (hγ : 0 < γ) (hε : 0 < ε)
    (C : FirstCrossing ξ x0 (cubeCoefficient (Real.exp (-w)))) (hL : startingSize C.radius ≤ L)
    (wX wZ : Edge (Fin L) → ℝ)
    (hX : ∀ e : Bond L, w ≤ Torus.sectorPenalties wX e)
    (hZ : ∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e)
    (physical decoded : ℝ → ℝ)
    (hInterface : ∀ t ≥ 0, max (physical t) (decoded t) ≤
      min 2 (24 * γ * t * (L : ℝ)^4 * Torus.nativeBadMass wX wZ (Torus.orderedCutoff L))) :
    ENNReal.ofReal (ε / (constant x0 * γ * scale ξ ^ 3 * (L : ℝ)^8) *
      Real.exp (memoryRate ξ * (L : ℝ))) ≤ PaperA.Targets.lifetime decoded ε :=
  correlation_length_prescribed_lifetime hξ hx0 hw hγ hε C hL (cubeTorusCertificate C hL)
    wX wZ hX hZ physical decoded hInterface

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiActualCertificate

-- P1 SOURCE PaperA.IsingXiCanonicalFreeLimit block
/-
module

public import PaperA.IsingXiFreeBoxSymmetries
public import PaperA.IsingXiActualCertificate

/-! Instantiate the infinite-volume data from the actual free-cube limit.
Only the subcritical axial decay estimate is supplied externally. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Ising.FreeLatticeBox

private theorem freeLimitPair_preserved_by (x : ℝ) (T : LatticeVertex → LatticeVertex)
    (f : ∀ r, GraphRelabel (boxGraph r) (boxGraph r))
    (hMem : ∀ r z, InFreeCube r (T z) ↔ InFreeCube r z)
    (hPts : ∀ r (v : BoxVertex r), cubeLatticePoint r ((f r).vertex v) = T (cubeLatticePoint r v))
    (u v : LatticeVertex) :
    freeLimitPair x (T u) (T v) = freeLimitPair x u v := by
  have hv (r : ℕ) (z : LatticeVertex) (h : InFreeCube r z) :
      (f r).vertex (vertexOfLatticePoint h) = vertexOfLatticePoint ((hMem r z).mpr h) := by
    apply cubeLatticePoint_injective r
    rw [hPts, cubeLatticePoint_vertexOfLatticePoint, cubeLatticePoint_vertexOfLatticePoint]
  unfold freeLimitPair
  congr 1
  funext r
  by_cases h : InFreeCube r u ∧ InFreeCube r v
  · rw [freeVolumePair_eq h.1 h.2, freeVolumePair_eq ((hMem r u).mpr h.1) ((hMem r v).mpr h.2),
      ← hv r u h.1, ← hv r v h.2]
    exact cubeCorrelation_relabel x r (f r) _ _
  · have hn : ¬ (InFreeCube r (T u) ∧ InFreeCube r (T v)) :=
      fun hT => h ⟨(hMem r u).mp hT.1,(hMem r v).mp hT.2⟩
    simp only [freeVolumePair, dite_eq_right h, dite_eq_right hn]

def flipLattice (b : Axis → Bool) (z : LatticeVertex) : LatticeVertex :=
  fun j => if b j then -z j else z j

def permLattice (p : Equiv.Perm Axis) (z : LatticeVertex) : LatticeVertex :=
  z ∘ p.symm

theorem freeLimitPair_flip (x : ℝ) (b : Axis → Bool) (u v : LatticeVertex) :
    freeLimitPair x (flipLattice b u) (flipLattice b v) = freeLimitPair x u v := by
  apply freeLimitPair_preserved_by x (flipLattice b) (fun r => flipBox r b) _ _ u v
  · intro r z
    constructor <;> intro hz j <;> have h := hz j
    · by_cases hb : b j = true
      · simp [flipLattice, hb] at h
        omega
      · simpa [flipLattice, hb] using h
    · by_cases hb : b j = true
      · simp [flipLattice, hb]
        omega
      · simpa [flipLattice, hb] using h
  · intro r z
    funext j
    change (↑(flipVertex b z j).val : ℤ) - r =
      (if b j then -((z j).val - (r : ℤ)) else (z j).val - (r : ℤ))
    have h := (z j).isLt
    by_cases hb : b j = true
    · simp [hb]
      omega
    · simp [hb]

theorem freeLimitPair_permute (x : ℝ) (p : Equiv.Perm Axis) (u v : LatticeVertex) :
    freeLimitPair x (permLattice p u) (permLattice p v) = freeLimitPair x u v := by
  apply freeLimitPair_preserved_by x (permLattice p) (fun r => permBox r p) _ _ u v
  · intro r z
    constructor
    · intro hz j
      simpa [permLattice] using hz (p j)
    · intro hz j
      exact hz (p.symm j)
  · intro r z
    rfl

def freeLimitCorrelation (x : ℝ) (z : LatticeVertex) : ℝ :=
  freeLimitPair x 0 z

theorem freeLimitCorrelation_reflect_except (x : ℝ) (i : Axis) (z : LatticeVertex) :
    freeLimitCorrelation x (latticeReflectionExcept i z) = freeLimitCorrelation x z := by
  let b (j : Axis) := decide (j ≠ i)
  have he : flipLattice b z = latticeReflectionExcept i z := by
    funext j
    by_cases h : j = i <;> simp [flipLattice, latticeReflectionExcept, b, h]
  have h0 : flipLattice b (0 : LatticeVertex) = 0 := by
    funext j
    by_cases h : j = i <;> simp [flipLattice, b, h]
  have h := freeLimitPair_flip x b 0 z
  rw [h0, he] at h
  exact h

theorem freeLimitCorrelation_association {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v : LatticeVertex) :
    freeLimitCorrelation x u * freeLimitCorrelation x v ≤ freeLimitCorrelation x (u+v) := by
  have h := freeLimitPair_ge_mul hx hx1 0 u (u+v)
  have he : freeLimitPair x u (u+v) = freeLimitCorrelation x v := by
    simpa [freeLimitCorrelation, add_comm v u] using freeLimitPair_translate hx hx1 0 v u
  rw [he] at h
  exact h

theorem freeLimitCorrelation_neg {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u : LatticeVertex) :
    freeLimitCorrelation x (-u) = freeLimitCorrelation x u := by
  have h := freeLimitPair_translate hx hx1 0 (-u) u
  rw [zero_add, neg_add_cancel, freeLimitPair_symm x u 0] at h
  exact h.symm

theorem permLattice_axisPoint (p : Equiv.Perm Axis) (d : Axis) (n : ℤ) :
    permLattice p (latticeAxisPoint d n) = latticeAxisPoint (p d) n := by
  funext j
  have he : p.symm j = d ↔ j = p d := by
    constructor
    · intro h
      simpa using congrArg p h
    · rintro rfl
      simp
  by_cases hj : j = p d
  · subst j
    simp [permLattice, latticeAxisPoint]
  · have hn : p.symm j ≠ d := fun h => hj (he.mp h)
    simp [permLattice, latticeAxisPoint, hj, hn]

theorem latticeAxisPoint_neg (d : Axis) (n : ℤ) :
    latticeAxisPoint d (-n) = -latticeAxisPoint d n := by
  funext j
  by_cases hj : j = d <;> simp [latticeAxisPoint, hj]

theorem freeLimitCorrelation_change_axis {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (i : Axis) (n : ℤ) :
    freeLimitCorrelation x (latticeAxisPoint i n) =
      freeLimitCorrelation x (latticeAxisPoint (0 : Axis) n.natAbs) := by
  let p := Equiv.swap i (0 : Axis)
  have h := freeLimitPair_permute x p 0 (latticeAxisPoint i n)
  rw [permLattice_axisPoint, show p i = (0 : Axis) by simp [p]] at h
  have h0 : permLattice p (0 : LatticeVertex) = 0 := rfl
  rw [h0] at h
  change freeLimitCorrelation x (latticeAxisPoint (0 : Axis) n) =
    freeLimitCorrelation x (latticeAxisPoint i n) at h
  rw [← h, Int.natCast_natAbs]
  by_cases hn : 0 ≤ n
  · rw [abs_of_nonneg hn]
  · rw [abs_of_nonpos (le_of_not_ge hn), latticeAxisPoint_neg, freeLimitCorrelation_neg hx hx1]

theorem freeLimitCorrelation_origin {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    freeLimitCorrelation x 0 = 1 := by
  have h := cubeCorrelation_le_freeLimitPair hx hx1 0 (center 0) (center 0)
  have hself : cubeCorrelation x 0 (center 0) (center 0) = 1 :=
    sourceCorrelation_self _ _ (fun _ => hx) _
  rw [hself, cubeLatticePoint_center] at h
  exact le_antisymm (freeLimitPair_le_one hx hx1 _ _) h

theorem freeLimitCorrelation_axis_unit_ge {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (i : Axis) :
    x ≤ freeLimitCorrelation x (latticeAxisPoint i 1) := by
  let e : BoxBond 1 := ⟨(i, center 1), by change 1 < 2; omega⟩
  have he : cubeLatticePoint 1 ((boxGraph 1).dst e) = latticeAxisPoint i 1 := by
    funext j
    by_cases h : j = i
    · subst j
      simp [cubeLatticePoint, latticeAxisPoint, boxGraph_dst_val, center, e]
    · simp [cubeLatticePoint, latticeAxisPoint, boxGraph_dst_val, center, e, h]
  have hcorr := cubeCorrelation_le_freeLimitPair hx hx1 1 (center 1) ((boxGraph 1).dst e)
  rw [cubeLatticePoint_center, he] at hcorr
  exact (sourceCorrelation_ge_edge (boxGraph 1) (fun _ => x) (fun _ => ⟨hx,hx1⟩) e).trans hcorr

theorem freeLimitCorrelation_axis_path_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (i : Axis) (n : ℕ) :
    x^n ≤ freeLimitCorrelation x (latticeAxisPoint i n) := by
  induction n with
  | zero =>
    have h0 : latticeAxisPoint i 0 = 0 := by simp [latticeAxisPoint]
    simp only [pow_zero, Nat.cast_zero, h0, freeLimitCorrelation_origin hx hx1, le_rfl]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, latticeAxisPoint_add]
    exact (mul_le_mul ih (freeLimitCorrelation_axis_unit_ge hx hx1 i) hx
      (freeLimitPair_nonneg hx hx1 _ _)).trans (freeLimitCorrelation_association hx hx1 _ _)

def FreeLimitSubcriticalDecay (x : ℝ) : Prop :=
  ∃ ρ > 0, ∃ A > 0, ∀ n : ℕ,
    freeLimitCorrelation x (latticeAxisPoint (0 : Axis) n) ≤ A * Real.exp (-(ρ * n))

def canonicalFreeIsingLimit {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hDecay : FreeLimitSubcriticalDecay x) : FreeIsingLimitInput x where
  correlation := freeLimitCorrelation x
  nonnegative z := freeLimitPair_nonneg hx.le hx1 0 z
  at_most_one z := freeLimitPair_le_one hx.le hx1 0 z
  axial_positive n := (pow_pos hx n).trans_le (freeLimitCorrelation_axis_path_lower hx.le hx1 0 n)
  association := freeLimitCorrelation_association hx.le hx1
  reflect := freeLimitCorrelation_reflect_except x
  change_axis := freeLimitCorrelation_change_axis hx.le hx1
  finite_le r u := by
    have h := cubeCorrelation_le_freeLimitPair hx.le hx1 r (center r) u
    rw [cubeLatticePoint_center] at h
    exact h
  subcritical_decay := hDecay

theorem canonical_cube_first_crossing {x x0 : ℝ} (hx0 : 0 < x0) (hx : x0 ≤ x) (hx1 : x ≤ 1)
    (hDecay : FreeLimitSubcriticalDecay x) :
    Nonempty (FirstCrossing (canonicalFreeIsingLimit (hx0.trans_le hx) hx1 hDecay).correlationLength
      x0 (cubeCoefficient x)) :=
  actual_cube_first_crossing (canonicalFreeIsingLimit (hx0.trans_le hx) hx1 hDecay) hx0 hx hx1

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiCanonicalFreeLimit

-- P1 SOURCE PaperA.IsingXiCorrelationLength block
/-
module

public import PaperA.IsingXiCubeCoefficient
public import Mathlib.Analysis.Subadditive

/-! The boundary envelope from the standard infinite-volume axial mass.
The infinite-volume comparison and subcritical decay are explicit inputs. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.Ising.FreeLatticeBox

abbrev LatticeVertex := Axis → ℤ

def latticeAxisPoint (i : Axis) (n : ℤ) : LatticeVertex := Function.update 0 i n

def latticeReflectionExcept (i : Axis) (z : LatticeVertex) : LatticeVertex :=
  fun j => if j = i then z j else -z j

def cubeLatticePoint (r : ℕ) (u : BoxVertex r) : LatticeVertex :=
  fun j => ((u j).val : ℤ) - r

theorem latticeAxisPoint_add (i : Axis) (a b : ℤ) :
    latticeAxisPoint i (a+b) = latticeAxisPoint i a + latticeAxisPoint i b := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [latticeAxisPoint]
  · simp [latticeAxisPoint, hj]

theorem add_latticeReflectionExcept (i : Axis) (z : LatticeVertex) :
    z + latticeReflectionExcept i z = latticeAxisPoint i (2*z i) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [latticeReflectionExcept, latticeAxisPoint, two_mul]
  · simp [latticeReflectionExcept, latticeAxisPoint, hj]

/-- Properties of the infinite-volume free-limit correlation used in the
paper. An instantiation supplies these properties at the specified activity. -/
structure FreeIsingLimitInput (x : ℝ) where
  correlation : LatticeVertex → ℝ
  nonnegative : ∀ z, 0 ≤ correlation z
  at_most_one : ∀ z, correlation z ≤ 1
  axial_positive : ∀ n : ℕ, 0 < correlation (latticeAxisPoint (0 : Axis) n)
  association : ∀ u v, correlation u * correlation v ≤ correlation (u+v)
  reflect : ∀ i z, correlation (latticeReflectionExcept i z) = correlation z
  change_axis : ∀ i (n : ℤ),
    correlation (latticeAxisPoint i n) = correlation (latticeAxisPoint (0 : Axis) n.natAbs)
  finite_le : ∀ r (u : BoxVertex r), cubeCorrelation x r (center r) u ≤ correlation (cubeLatticePoint r u)
  subcritical_decay : ∃ ρ > 0, ∃ A > 0, ∀ n : ℕ,
    correlation (latticeAxisPoint (0 : Axis) n) ≤ A * Real.exp (-(ρ * n))

namespace FreeIsingLimitInput

variable {x : ℝ} (D : FreeIsingLimitInput x)

def axisCost (n : ℕ) : ℝ := -Real.log (D.correlation (latticeAxisPoint (0 : Axis) n))

private theorem axisCost_nonneg (n : ℕ) : 0 ≤ D.axisCost n :=
  neg_nonneg.mpr (Real.log_nonpos (D.axial_positive n).le (D.at_most_one _))

theorem axisCost_subadditive : Subadditive D.axisCost := by
  intro m n
  have ho := D.association (latticeAxisPoint (0 : Axis) m) (latticeAxisPoint (0 : Axis) n)
  rw [← latticeAxisPoint_add, ← Int.natCast_add] at ho
  have h := Real.log_le_log (mul_pos (D.axial_positive m) (D.axial_positive n)) ho
  rw [Real.log_mul (D.axial_positive m).ne' (D.axial_positive n).ne'] at h
  unfold axisCost
  linarith

private theorem axisCost_div_bdd :
    BddBelow (Set.range fun n : ℕ => D.axisCost n / (n : ℝ)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (axisCost_nonneg D n) (by positivity)⟩

def mass : ℝ := (axisCost_subadditive D).lim

def correlationLength : ℝ := D.mass⁻¹

theorem axisCost_div_tendsto :
    Tendsto (fun n : ℕ => D.axisCost n / (n : ℝ)) atTop (𝓝 D.correlationLength⁻¹) := by
  simpa only [correlationLength, inv_inv, mass] using
    (axisCost_subadditive D).tendsto_lim (axisCost_div_bdd D)

theorem mass_pos : 0 < D.mass := by
  obtain ⟨ρ, hρ, A, hA, hd⟩ := D.subcritical_decay
  have hRate : Tendsto (fun n : ℕ => D.axisCost n / (n : ℝ)) atTop (𝓝 D.mass) := by
    simpa only [correlationLength, inv_inv] using D.axisCost_div_tendsto
  have hconst : Tendsto (fun n : ℕ => Real.log A / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hLower : Tendsto (fun n : ℕ => ρ - Real.log A / (n : ℝ)) atTop (𝓝 ρ) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hconst
  apply hρ.trans_le (le_of_tendsto_of_tendsto hLower hRate ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have h := Real.log_le_log (D.axial_positive n) (hd n)
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  apply (le_div_iff₀ hn').mpr
  have he : (ρ - Real.log A / (n : ℝ)) * (n : ℝ) = ρ * n - Real.log A := by field_simp
  rw [he]
  unfold axisCost
  linarith

theorem correlationLength_pos : 0 < D.correlationLength := inv_pos.mpr D.mass_pos

theorem axis_correlation_le_exp (n : ℕ) :
    D.correlation (latticeAxisPoint (0 : Axis) n) ≤ Real.exp (-(D.mass * n)) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simpa using D.at_most_one (latticeAxisPoint (0 : Axis) 0)
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := (le_div_iff₀ hn').mp ((axisCost_subadditive D).lim_le_div (axisCost_div_bdd D) hn.ne')
    rw [← Real.exp_log (D.axial_positive n)]
    apply Real.exp_le_exp.mpr
    change D.mass * (n : ℝ) ≤ - Real.log (D.correlation (latticeAxisPoint (0 : Axis) n)) at h
    linarith

theorem correlation_le_coordinate_exp (z : LatticeVertex) (i : Axis) :
    D.correlation z ≤ Real.exp (-(D.mass * ((z i).natAbs : ℝ))) := by
  have h := D.association z (latticeReflectionExcept i z)
  rw [D.reflect, add_latticeReflectionExcept, D.change_axis] at h
  have he := h.trans (D.axis_correlation_le_exp (2*z i).natAbs)
  rw [Int.natAbs_mul] at he
  have hs : Real.exp (-(D.mass * ((Int.natAbs 2 * (z i).natAbs : ℕ) : ℝ))) =
      (Real.exp (-(D.mass * ((z i).natAbs : ℝ))))^2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    ring
  rw [hs, ← pow_two] at he
  exact (sq_le_sq₀ (D.nonnegative _) (Real.exp_pos _).le).mp he

theorem cube_boundary_envelope (r : ℕ) (a : CubeExit r) :
    cubeCorrelation x r (center r) a.2.2.val ≤
      Real.exp (-((r : ℝ) / D.correlationLength)) := by
  let z := cubeLatticePoint r a.2.2.val
  have ha : (z a.1).natAbs = r := by
    have h := a.2.2.property
    by_cases hp : a.2.1 = true
    · have h' : z a.1 = (r : ℤ) := by
        change ((a.2.2.val a.1).val : ℤ) - r = r
        have hv : (a.2.2.val a.1).val = 2*r := h.trans (ite_eq_left hp)
        omega
      rw [h']
      simp
    · have h' : z a.1 = -(r : ℤ) := by
        change ((a.2.2.val a.1).val : ℤ) - r = -r
        have hv : (a.2.2.val a.1).val = 0 := h.trans (ite_eq_right hp)
        omega
      rw [h']
      simp
  apply (D.finite_le r a.2.2.val).trans
  have h := D.correlation_le_coordinate_exp z a.1
  rw [ha] at h
  convert h using 2
  rw [correlationLength, div_eq_mul_inv, inv_inv]
  ring

end FreeIsingLimitInput

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiCorrelationLength

-- P1 SOURCE PaperA.IsingXiCubeCoefficient block
/-
module

public import PaperA.IsingXiExitGrowth
public import PaperA.IsingFiniteGraphGKS
public import PaperA.IsingFiniteLatticeCertificate
public import PaperA.IsingXiFirstCrossing

/-! The free-cube coefficient of Appendix B, its one-step comparison,
and its exact transfer to the periodic finite-set certificate. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Cubical PaperA.Ising.FreeLatticeBox

def cubeCorrelation (x : ℝ) (r : ℕ) (u v : BoxVertex r) : ℝ :=
  sourceCorrelation (boxGraph r) (fun _ => x) u v

def cubeCoefficient (x : ℝ) (r : ℕ) : ℝ :=
  ∑ a : CubeExit r, x * cubeCorrelation x r (center r) a.2.2.val

theorem cube_coefficient_eq_exitWeight (x : ℝ) (r : ℕ) :
    (∑ j, exitWeight (boxGraph (r+1)) (fun _ => x) (cubeInNext r) (center (r+1)) j) =
      cubeCoefficient x r := by
  unfold cubeCoefficient
  symm
  apply Fintype.sum_of_injective (exitTriple (r := r)) (exitTriple_injective r)
  · rintro ⟨e,u,v⟩ h
    have hn : ¬ Crosses (boxGraph (r+1)) (cubeInNext r) e u v := by
      intro hc
      exact h (exists_exitTriple_of_crosses hc)
    simp [exitWeight, hn]
  · intro a
    have hc := exitTriple_crosses a
    unfold exitWeight
    rw [ite_eq_left hc]
    let i := centerEmbedding (Nat.le_succ r)
    have hi := i.sourceCorrelationOn_map (fun _ => x) Finset.univ (center r) a.2.2.val
    change sourceCorrelationOn (boxGraph (r+1)) (fun _ => x)
      (Finset.univ.map (centerEdges (Nat.le_succ r)))
      (centerVertices (Nat.le_succ r) (center r)) (exitInside a) =
        sourceCorrelationOn (boxGraph r) (fun _ => x) Finset.univ (center r) a.2.2.val at hi
    rw [centerVertices_center, sourceCorrelationOn_univ] at hi
    change x * cubeCorrelation x r (center r) a.2.2.val =
      x * sourceCorrelationOn (boxGraph (r+1)) (fun _ => x)
        (internalEdges (boxGraph (r+1)) (centeredCube (Nat.le_succ r)))
        (center (r+1)) (exitInside a)
    rw [centeredCube_internalEdges, hi]
    rfl

theorem cube_coefficient_zero (x : ℝ) (hx : 0 ≤ x) : cubeCoefficient x 0 = 8*x := by
  have ho (u : BoxVertex 0) : u = center 0 := by
    funext j
    apply Fin.ext
    have hu : (u j).val < 1 := (u j).isLt
    have hc : (center 0 j).val < 1 := (center 0 j).isLt
    omega
  have hc (a : CubeExit 0) : cubeCorrelation x 0 (center 0) a.2.2.val = 1 := by
    rw [ho a.2.2.val]
    exact sourceCorrelation_self _ _ (fun _ => hx) _
  simp [cubeCoefficient, hc]

private theorem cubeCorrelation_center_le_next {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (a : CubeExit r) :
    cubeCorrelation x r (center r) a.2.2.val ≤
      cubeCorrelation x (r+1) (center (r+1)) (exitInside a) := by
  have h := sourceCorrelation_le_embedding (centerEmbedding (Nat.le_succ r))
    (fun _ => x) (fun _ => ⟨hx,hx1⟩) (center r) a.2.2.val
  change cubeCorrelation x r (center r) a.2.2.val ≤
    cubeCorrelation x (r+1) (centerVertices (Nat.le_succ r) (center r)) (exitInside a) at h
  simpa only [centerVertices_center] using h

private theorem exit_endpoints_correlation_ge_activity {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (a : CubeExit r) : x ≤ cubeCorrelation x (r+1) (exitInside a) (exitOutside a) := by
  have h := sourceCorrelation_ge_edge (boxGraph (r+1)) (fun _ => x) (fun _ => ⟨hx,hx1⟩) (exitBond a)
  unfold cubeCorrelation
  rcases (exitTriple_crosses a).2.2 with he | he
  · have hs : (boxGraph (r+1)).src (exitBond a) = exitInside a := he.1
    have hd : (boxGraph (r+1)).dst (exitBond a) = exitOutside a := he.2
    rwa [hs, hd] at h
  · rw [sourceCorrelation_symm]
    have hs : (boxGraph (r+1)).src (exitBond a) = exitOutside a := he.1
    have hd : (boxGraph (r+1)).dst (exitBond a) = exitInside a := he.2
    rwa [hs, hd] at h

/-- Continue each exit one step outwards. Association applies to the
two connections in the larger cube. -/
theorem cube_coefficient_growth {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) :
    x * cubeCoefficient x r ≤ cubeCoefficient x (r+1) := by
  let w (a : CubeExit (r+1)) := x * cubeCorrelation x (r+1) (center (r+1)) a.2.2.val
  have hpoint (a : CubeExit r) :
      x * (x * cubeCorrelation x r (center r) a.2.2.val) ≤ w (nextExit a) := by
    have hGKS := sourceCorrelation_ge_mul (boxGraph (r+1)) (fun _ => x)
      (fun _ => ⟨hx,hx1⟩) (center (r+1)) (exitInside a) (exitOutside a)
    have h₁ := cubeCorrelation_center_le_next hx hx1 a
    have h₂ := exit_endpoints_correlation_ge_activity hx hx1 a
    have hn : 0 ≤ cubeCorrelation x (r+1) (center (r+1)) (exitInside a) :=
      sourceCorrelation_nonneg _ _ (fun _ => hx) _ _
    have hc : x * cubeCorrelation x r (center r) a.2.2.val ≤
        cubeCorrelation x (r+1) (center (r+1)) (exitOutside a) := by
      rw [mul_comm]
      exact (mul_le_mul h₁ h₂ hx hn).trans hGKS
    exact mul_le_mul_of_nonneg_left (nextExit_vertex_eq a ▸ hc) hx
  unfold cubeCoefficient
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ a : CubeExit r, w (nextExit a) := Finset.sum_le_sum fun a _ => hpoint a
    _ = ∑ b ∈ Finset.univ.image (nextExit (r := r)), w b := by
      rw [Finset.sum_image (fun _ _ _ _ h => nextExit_injective r h)]
    _ ≤ ∑ b, w b := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro a _ _
      exact mul_nonneg hx (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _)

theorem cube_coefficient_upper {x ξ : ℝ} (hx : 0 ≤ x)
    (hBoundary : ∀ r (a : CubeExit r),
      cubeCorrelation x r (center r) a.2.2.val ≤ Real.exp (-((r : ℝ) / ξ))) (r : ℕ) :
    cubeCoefficient x r ≤ 8*x*(2*(r : ℝ)+1)^3*Real.exp (-((r : ℝ) / ξ)) := by
  unfold cubeCoefficient
  calc
    _ ≤ ∑ _a : CubeExit r, x * Real.exp (-((r : ℝ) / ξ)) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hBoundary r a) hx
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, cubeExit_card]
      push_cast
      ring

private theorem cube_mem_interior_next {r : ℕ} (u : BoxVertex (r+1)) (hu : u ∈ cubeInNext r)
    (j : Axis) : 0 < (u j).val ∧ (u j).val < 2*(r+1) := by
  have h := (mem_cubeInNext u).mp hu j
  omega

theorem cube_exitWeight_in_larger_box (x : ℝ) (r R : ℕ) (hR : r+1 ≤ R) :
    (∑ j, exitWeight (boxGraph R) (fun _ => x) (centeredCube (show r ≤ R by omega)) (center R) j) =
      cubeCoefficient x r := by
  let i := centerEmbedding hR
  have hcover (e : BoxBond R) :
      (boxGraph R).src e ∈ (cubeInNext r).map i.vertex ∨
      (boxGraph R).dst e ∈ (cubeInNext r).map i.vertex → e ∈ Set.range i.edge :=
    centerEmbedding_covers_interior hR (cubeInNext r) cube_mem_interior_next e
  have he := i.sum_exitWeight_map (fun _ => x) (cubeInNext r) (center (r+1)) hcover
  change (∑ j, exitWeight (boxGraph R) (fun _ => x)
      ((centeredCube (Nat.le_succ r)).map (centerVertices hR))
      (centerVertices hR (center (r+1))) j) =
    ∑ j, exitWeight (boxGraph (r+1)) (fun _ => x) (cubeInNext r) (center (r+1)) j at he
  rw [centeredCube_nested, centerVertices_center] at he
  exact he.trans (cube_coefficient_eq_exitWeight x r)

def cubeFreeCertificate (x : ℝ) (r : ℕ) :
    FreeCertificate x (radiusParameter r) (cubeCoefficient x r) where
  neighbourhood := centeredCube (by unfold radiusParameter; omega)
  root_mem := by
    have he := centerVertices_center (show r ≤ radiusParameter r by unfold radiusParameter; omega)
    exact Finset.mem_map.mpr ⟨center r, Finset.mem_univ _, he⟩
  within_radius := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hu
    have he := centerVertices_radialDistance (show r ≤ radiusParameter r by unfold radiusParameter; omega) v
    rw [he]
    have h := radialDistance_le_four_mul r v
    unfold radiusParameter
    omega
  crossing_sum := (cube_exitWeight_in_larger_box x r (radiusParameter r) (by unfold radiusParameter; omega)).le

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiCubeCoefficient

-- P1 SOURCE PaperA.IsingXiCubeExits block
/-
module

public import PaperA.IsingXiBoxEmbedding

/-! The individual directed exits of a free cube, including separate
directions at corners and at the one-vertex cube. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising.FreeLatticeBox

abbrev CubeExit (r : ℕ) :=
  Σ d : Axis, Σ positive : Bool, {v : BoxVertex r // (v d).val = if positive then 2*r else 0}

instance (r : ℕ) : Fintype (CubeExit r) := inferInstanceAs (Fintype (Σ d : Axis,
  Σ positive : Bool, {v : BoxVertex r // (v d).val = if positive then 2*r else 0}))

variable {r : ℕ}

def cubeInNext (r : ℕ) : Finset (BoxVertex (r+1)) :=
  centeredCube (Nat.le_succ r)

theorem mem_cubeInNext (v : BoxVertex (r+1)) :
    v ∈ cubeInNext r ↔ ∀ j, 1 ≤ (v j).val ∧ (v j).val ≤ 2*r+1 := by
  have ho : r+1-r = 1 := by omega
  simp only [cubeInNext, mem_centeredCube, ho, Nat.add_comm 1]

def exitInside (a : CubeExit r) : BoxVertex (r+1) :=
  centerVertices (Nat.le_succ r) a.2.2.val

theorem exitInside_mem (a : CubeExit r) : exitInside a ∈ cubeInNext r :=
  Finset.mem_map_of_mem (centerVertices (Nat.le_succ r)) (Finset.mem_univ _)

@[simp] theorem exitInside_val (a : CubeExit r) (j : Axis) :
    (exitInside a j).val = (a.2.2.val j).val + 1 := by
  have ho : r+1-r = 1 := by omega
  simp only [exitInside, centerVertices_val, ho]

def exitAnchor (a : CubeExit r) : BoxVertex (r+1) :=
  if a.2.1 then exitInside a else Function.update (exitInside a) a.1 0

@[simp] theorem exitAnchor_axis_val (a : CubeExit r) :
    (exitAnchor a a.1).val = if a.2.1 then 2*r+1 else 0 := by
  by_cases ha : a.2.1 = true
  · have h := a.2.2.property
    simp [exitAnchor, ha] at h ⊢
    omega
  · simp [exitAnchor, ha]

def exitBond (a : CubeExit r) : BoxBond (r+1) :=
  ⟨(a.1, exitAnchor a), by
    change (exitAnchor a a.1).val < 2*(r+1)
    rw [exitAnchor_axis_val]
    split <;> omega⟩

def exitOutside (a : CubeExit r) : BoxVertex (r+1) :=
  if a.2.1 then (boxGraph (r+1)).dst (exitBond a) else (boxGraph (r+1)).src (exitBond a)

theorem exitBond_positive_src (a : CubeExit r) (ha : a.2.1 = true) :
    (boxGraph (r+1)).src (exitBond a) = exitInside a := by
  change exitAnchor a = _
  simp [exitAnchor, ha]

theorem exitBond_negative_dst (a : CubeExit r) (ha : a.2.1 ≠ true) :
    (boxGraph (r+1)).dst (exitBond a) = exitInside a := by
  funext j
  apply Fin.ext
  rw [boxGraph_dst_val]
  change (exitAnchor a j).val + (if j = a.1 then 1 else 0) = (exitInside a j).val
  by_cases hj : j = a.1
  · subst j
    have h := a.2.2.property
    simp [exitAnchor, ha] at h ⊢
    omega
  · simp [exitAnchor, ha, hj]

theorem exitOutside_not_mem (a : CubeExit r) : exitOutside a ∉ cubeInNext r := by
  intro hm
  have h := (mem_cubeInNext _).mp hm a.1
  by_cases ha : a.2.1 = true
  · simp only [exitOutside, ha, ite_true, boxGraph_dst_val] at h
    have hn := h.2
    change (exitAnchor a a.1).val + (if a.1 = a.1 then 1 else 0) ≤ 2*r+1 at hn
    simp [ha] at hn
  · have hn := h.1
    have hsrc : exitOutside a = (boxGraph (r+1)).src (exitBond a) := by simp [exitOutside, ha]
    rw [hsrc] at hn
    change 1 ≤ (exitAnchor a a.1).val at hn
    simp [ha] at hn

def exitTriple (a : CubeExit r) :
    BoxBond (r+1) × BoxVertex (r+1) × BoxVertex (r+1) :=
  (exitBond a, exitInside a, exitOutside a)

theorem exitTriple_crosses (a : CubeExit r) :
    Crosses (boxGraph (r+1)) (cubeInNext r) (exitTriple a).1 (exitTriple a).2.1 (exitTriple a).2.2 := by
  refine ⟨exitInside_mem _, exitOutside_not_mem _, ?_⟩
  by_cases h : a.2.1 = true
  · exact Or.inl ⟨exitBond_positive_src a h, by simp [exitTriple, exitOutside, h]⟩
  · exact Or.inr ⟨by simp [exitTriple, exitOutside, h], exitBond_negative_dst a h⟩

private theorem exitBond_src_mem_iff (a : CubeExit r) :
    (boxGraph (r+1)).src (exitBond a) ∈ cubeInNext r ↔ a.2.1 = true := by
  by_cases h : a.2.1 = true
  · simp only [h, iff_true]
    rw [exitBond_positive_src a h]
    exact exitInside_mem a
  · have hh : exitOutside a = (boxGraph (r+1)).src (exitBond a) := by simp [exitOutside, h]
    rw [← hh]
    exact ⟨fun hm => (exitOutside_not_mem a hm).elim, fun hc => (h hc).elim⟩

theorem exitTriple_injective (r : ℕ) : Function.Injective (exitTriple (r := r)) := by
  intro a b hab
  have he := congrArg Prod.fst hab
  have hd : a.1 = b.1 := congrArg (fun e : BoxBond (r+1) => e.val.1) he
  have hp : a.2.1 = b.2.1 := by
    have h := (exitBond_src_mem_iff a).symm.trans
      (Iff.trans (by rw [show exitBond a = exitBond b from he]) (exitBond_src_mem_iff b))
    cases ha : a.2.1 <;> cases hb : b.2.1 <;> simp_all
  have hu : a.2.2.val = b.2.2.val :=
    (centerVertices (Nat.le_succ r)).injective
      (congrArg (fun t : BoxBond (r+1) × BoxVertex (r+1) × BoxVertex (r+1) => t.2.1) hab)
  rcases a with ⟨d,p,u⟩
  rcases b with ⟨j,q,v⟩
  dsimp only at hd hp hu
  subst j
  subst q
  rw [show u = v from Subtype.ext hu]

theorem exists_exitTriple_of_crosses {e : BoxBond (r+1)} {u v : BoxVertex (r+1)}
    (hc : Crosses (boxGraph (r+1)) (cubeInNext r) e u v) :
    ∃ a : CubeExit r, exitTriple a = (e,u,v) := by
  obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hc.1
  change centerVertices (Nat.le_succ r) z = u at hz
  let d := e.val.1
  have hs (j : Axis) : (centerVertices (Nat.le_succ r) z j).val = (z j).val + 1 := by
    rw [centerVertices_val, show r+1-r = 1 by omega]
  rcases hc.2.2 with he | he
  · have ha : e.val.2 = centerVertices (Nat.le_succ r) z := he.1.trans hz.symm
    have hfar : (z d).val = 2*r := by
      have h := (z d).isLt
      by_contra hn
      apply hc.2.1
      rw [← he.2]
      apply (mem_cubeInNext _).mpr
      intro j
      rw [boxGraph_dst_val, ha, hs]
      have hj := (z j).isLt
      by_cases hj' : j = d
      · subst j
        have hstep : (if d = e.val.1 then (1 : ℕ) else 0) = 1 := ite_eq_left rfl
        rw [hstep]
        omega
      · have : j ≠ e.val.1 := hj'
        simp only [ite_eq_right this]
        omega
    let a : CubeExit r := ⟨d, true, ⟨z, hfar⟩⟩
    have hb : exitBond a = e := by
      refine Subtype.ext (Prod.ext rfl ?_)
      change exitAnchor a = e.val.2
      rw [ha]
      simp [exitAnchor, a, exitInside]
    refine ⟨a, Prod.ext hb (Prod.ext hz ?_)⟩
    change exitOutside a = v
    simpa [exitOutside, a, hb] using he.2
  · have ha : (boxGraph (r+1)).dst e = centerVertices (Nat.le_succ r) z := he.2.trans hz.symm
    have heq (j : Axis) : (e.val.2 j).val + (if j = d then 1 else 0) = (z j).val + 1 := by
      have h := congrArg (fun w : BoxVertex (r+1) => (w j).val) ha
      rwa [boxGraph_dst_val, hs] at h
    have hfar : (z d).val = 0 := by
      by_contra hn
      apply hc.2.1
      rw [← he.1]
      apply (mem_cubeInNext _).mpr
      intro j
      have hj := (z j).isLt
      have hh := heq j
      simp only [boxGraph_src_val]
      by_cases hj' : j = d
      · subst j
        simp at hh
        omega
      · simp only [ite_eq_right hj'] at hh
        omega
    let a : CubeExit r := ⟨d, false, ⟨z, hfar⟩⟩
    have hb : exitBond a = e := by
      refine Subtype.ext (Prod.ext rfl ?_)
      change exitAnchor a = e.val.2
      funext j
      apply Fin.ext
      have hh := heq j
      by_cases hj : j = d
      · subst j
        simp [exitAnchor, a]
        simp at hh
        omega
      · simp [exitAnchor, a, hj, exitInside, hs]
        simp only [ite_eq_right hj] at hh
        omega
    refine ⟨a, Prod.ext hb (Prod.ext hz ?_)⟩
    change exitOutside a = v
    simpa [exitOutside, a, hb] using he.1

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiCubeExits

-- P1 SOURCE PaperA.IsingXiExitGrowth block
/-
module

public import PaperA.IsingXiCubeExits

/-! Count the directed exits and embed one cube's exits into the next
cube by continuing in the original outward normal direction. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising.FreeLatticeBox

variable {r : ℕ}

def faceVertexEquiv (r : ℕ) (d : Axis) (p : Bool) :
    {v : BoxVertex r // (v d).val = if p then 2*r else 0} ≃
      ({j : Axis // j ≠ d} → Fin (2*r+1)) where
  toFun v j := v.val j.val
  invFun v := ⟨fun j => if h : j = d then ⟨if p then 2*r else 0, by cases p <;> simp⟩
      else v ⟨j,h⟩, by simp⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    by_cases hj : j = d
    · subst j
      apply Fin.ext
      simp [v.property]
    · simp [hj]
  right_inv v := by
    funext j
    simp [j.property]

theorem cubeExit_card (r : ℕ) : Fintype.card (CubeExit r) = 8 * (2*r+1)^3 := by
  have hdim (d : Axis) : Fintype.card {i : Axis // i ≠ d} = 3 := by
    rw [Fintype.card_subtype_compl (fun i : Axis => i = d)]
    simp [Axis]
  have hface (d : Axis) (p : Bool) :
      Fintype.card {v : BoxVertex r // (v d).val = if p then 2*r else 0} = (2*r+1)^3 := by
    rw [Fintype.card_congr (faceVertexEquiv r d p), Fintype.card_fun, Fintype.card_fin, hdim]
  change Fintype.card (Σ d : Axis, Σ p : Bool, {v : BoxVertex r // (v d).val = if p then 2*r else 0}) = _
  simp only [Fintype.card_sigma, hface, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, Axis, Fintype.card_fin]
  ring

def nextExit (a : CubeExit r) : CubeExit (r+1) :=
  ⟨a.1, a.2.1, ⟨Function.update (exitInside a) a.1
    ⟨if a.2.1 then 2*(r+1) else 0, by split <;> omega⟩, by simp⟩⟩

theorem nextExit_vertex_eq (a : CubeExit r) : (nextExit a).2.2.val = exitOutside a := by
  funext j
  apply Fin.ext
  by_cases hp : a.2.1 = true
  · simp only [exitOutside, hp, ite_true, boxGraph_dst_val]
    change (Function.update (exitInside a) a.1
      ⟨if a.2.1 then 2*(r+1) else 0, _⟩ j).val =
      (exitAnchor a j).val + if j = a.1 then 1 else 0
    by_cases hj : j = a.1
    · subst j
      simp only [Function.update_self, hp, ite_true, exitAnchor_axis_val]
      omega
    · simp [Function.update_of_ne hj, exitAnchor, hp, hj]
  · simp only [exitOutside, hp, ite_false, boxGraph_src_val]
    change (Function.update (exitInside a) a.1
      ⟨if a.2.1 then 2*(r+1) else 0, _⟩ j).val = (exitAnchor a j).val
    simp [exitAnchor, hp]

theorem nextExit_injective (r : ℕ) : Function.Injective (nextExit (r := r)) := by
  rintro ⟨d,p,u⟩ ⟨j,q,v⟩ h
  have hd : d = j := congrArg (fun a : CubeExit (r+1) => a.1) h
  have hp : p = q := congrArg (fun a : CubeExit (r+1) => a.2.1) h
  have hv := congrArg (fun a : CubeExit (r+1) => a.2.2.val) h
  subst j
  subst q
  have he : u = v := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    by_cases hj : j = d
    · subst j
      exact u.property.trans v.property.symm
    · have hval := congrArg (fun x : BoxVertex (r+1) => (x j).val) hv
      simp [nextExit, hj, exitInside_val] at hval
      exact hval
  rw [he]

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiExitGrowth

-- P1 SOURCE PaperA.IsingXiFirstCrossing block
/-
module

public import PaperA.IsingOrderedMemory
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The integer first crossing and all scalar costs in prop:B-xi-certificate.
The supplied sequence is intended to be the finite free-cube coefficient
sum. Its correlation-length upper envelope and its GKS one-step lower
comparison are explicit inputs. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical

def scale (ξ : ℝ) : ℝ := (1 + ξ) * Real.log (2 + ξ)

def radiusLimit (ξ : ℝ) : ℕ := ⌈32 * scale ξ⌉₊

def radiusParameter (r : ℕ) : ℕ := 4 * r + 1

def startingSize (r : ℕ) : ℕ := max 32 (4 * radiusParameter r + 4)

def constant (x0 : ℝ) : ℝ :=
  61440 * (2 / x0) ^ (5 / 4 : ℝ) * (816 / (Real.exp 1 * Real.log 2)) ^ 3

theorem scale_ge_two_thirds {ξ : ℝ} (hξ : 0 < ξ) : 2 / 3 ≤ scale ξ := by
  have hlog : Real.log 2 ≤ Real.log (2 + ξ) := Real.log_le_log (by norm_num) (by linarith)
  have hlow : 2 / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold scale
  nlinarith only [hlog, hlow, mul_nonneg hξ.le (show 0 ≤ Real.log (2 + ξ) by linarith)]

private theorem last_cube_crosses {ξ x : ℝ} (hξ : 0 < ξ) (_hx : 0 < x) (hx1 : x ≤ 1)
    (cube : ℕ → ℝ)
    (upper : ∀ r : ℕ, cube r ≤ 8 * x * (2 * (r : ℝ) + 1) ^ 3 *
      Real.exp (-((r : ℝ) / ξ))) :
    cube (radiusLimit ξ) ≤ 1 / 2 := by
  let H := scale ξ
  let r := radiusLimit ξ
  have hH : (2 / 3 : ℝ) ≤ H := scale_ge_two_thirds hξ
  have hH0 : 0 < H := by linarith
  have hlo : 32 * H ≤ (r : ℝ) := Nat.le_ceil _
  have hhi : (r : ℝ) < 32 * H + 1 := Nat.ceil_lt_add_one (by positivity)
  have hwidth : 2 * (r : ℝ) + 1 ≤ 70 * H := by linarith
  have ht : 2 ≤ 2 + ξ := by linarith
  have hlog0 : 0 ≤ Real.log (2 + ξ) := Real.log_nonneg (by linarith)
  have hHupper : H ≤ (2 + ξ) ^ 2 := by
    unfold H scale
    calc
      _ ≤ (1 + ξ) * (1 + ξ) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (show 0 < 2 + ξ by linarith)])
          (by positivity)
      _ ≤ _ := by nlinarith
  have hdecay : Real.exp (-((r : ℝ) / ξ)) ≤ ((2 + ξ) ^ 32)⁻¹ := by
    rw [← Real.exp_log (show 0 < 2 + ξ by positivity), ← Real.exp_nat_mul, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hr : 32 * Real.log (2 + ξ) ≤ (r : ℝ) / ξ := by
      apply (le_div_iff₀ hξ).mpr
      unfold H scale at hlo
      nlinarith only [hlo, hlog0]
    norm_num
    linarith
  have hblock : (2 * (r : ℝ) + 1) ^ 3 ≤ (70 * (2 + ξ) ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity)
      (hwidth.trans (mul_le_mul_of_nonneg_left hHupper (by norm_num))) 3
  have hlarge : (2 : ℝ) ^ 26 ≤ (2 + ξ) ^ 26 := pow_le_pow_left₀ (by norm_num) ht _
  calc
    cube r ≤ _ := upper r
    _ ≤ 8 * (70 * (2 + ξ) ^ 2) ^ 3 * ((2 + ξ) ^ 32)⁻¹ := by
      have h := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx1 (by norm_num : 0 ≤ (8 : ℝ)))
        hblock (by positivity) (by positivity)) hdecay (Real.exp_pos _).le (by positivity)
      simpa only [mul_one] using h
    _ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ (by positivity : 0 < (2 + ξ) ^ 32)).mpr
      rw [show (32 : ℕ) = 26 + 6 by decide, pow_add]
      have h := mul_le_mul_of_nonneg_right
        (show (2744000 : ℝ) ≤ (1 / 2) * (2 + ξ) ^ 26 by norm_num at hlarge ⊢; linarith)
        (show 0 ≤ (2 + ξ) ^ 6 by positivity)
      convert h using 1 <;> ring

structure FirstCrossing (ξ x0 : ℝ) (cube : ℕ → ℝ) where
  radius : ℕ
  radius_le : radius ≤ radiusLimit ξ
  first : ∀ r < radius, 1 / 2 < cube r
  alpha_low : x0 / 2 ≤ cube radius
  alpha_high : cube radius ≤ 1 / 2
  R_bound : (radiusParameter radius : ℝ) ≤ 136 * scale ξ
  L_bound : (startingSize radius : ℝ) ≤ 550 * scale ξ

theorem first_crossing_certificate {ξ x0 x : ℝ} (hξ : 0 < ξ) (hx0 : 0 < x0)
    (hx : x0 ≤ x) (hx1 : x ≤ 1) (cube : ℕ → ℝ)
    (hzero : cube 0 = 8 * x)
    (hstep : ∀ r, x * cube r ≤ cube (r + 1))
    (hUpper : ∀ r : ℕ, cube r ≤ 8 * x * (2 * (r : ℝ) + 1) ^ 3 *
      Real.exp (-((r : ℝ) / ξ))) :
    Nonempty (FirstCrossing ξ x0 cube) := by
  have hlast := last_cube_crosses hξ (hx0.trans_le hx) hx1 cube hUpper
  have hex : ∃ r : ℕ, cube r ≤ 1 / 2 := ⟨radiusLimit ξ, hlast⟩
  let r := Nat.find hex
  have hr : r ≤ radiusLimit ξ := Nat.find_min' hex hlast
  have hfirst (m : ℕ) (hm : m < r) : 1 / 2 < cube m := not_le.mp (Nat.find_min hex hm)
  have hα : x0 / 2 ≤ cube r := by
    cases hr0 : r with
    | zero => rw [hzero]; linarith
    | succ m =>
      have hb := hfirst m (by omega)
      have hM := hstep m
      nlinarith only [hM, mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hb.le), hx]
  let H := scale ξ
  have hH : (2 / 3 : ℝ) ≤ H := scale_ge_two_thirds hξ
  have hH0 : 0 < H := by linarith
  have hrReal : (r : ℝ) ≤ (radiusLimit ξ : ℝ) := by exact_mod_cast hr
  have hhi : (r : ℝ) < 32 * H + 1 := hrReal.trans_lt (Nat.ceil_lt_add_one (by positivity))
  refine ⟨⟨r, hr, hfirst, hα, Nat.find_spec hex, ?_, ?_⟩⟩
  · unfold radiusParameter
    push_cast
    linarith
  · unfold startingSize radiusParameter
    push_cast
    have h₁ : (32 : ℝ) ≤ 550 * H := by linarith
    have h₂ : (4 : ℝ) * (4 * (r : ℝ) + 1) + 4 ≤ 550 * H := by linarith
    exact max_le h₁ h₂

theorem first_crossing_decay_bounds {ξ x0 : ℝ} {cube : ℕ → ℝ}
    (hξ : 0 < ξ) (hx0 : 0 < x0) (C : FirstCrossing ξ x0 cube) :
    let R := radiusParameter C.radius
    let α := cube C.radius
    let lam := GibbsRegional.isingDecay α R
    Real.log 2 / (136 * scale ξ) ≤ lam ∧
      lam ≤ Real.log (2 / x0) / (R : ℝ) := by
  intro R α lam
  have hH : 0 < scale ξ := by linarith [scale_ge_two_thirds hξ]
  have hR : 0 < (R : ℝ) := by dsimp [R, radiusParameter]; positivity
  have hα : 0 < α := (by positivity : 0 < x0 / 2).trans_le C.alpha_low
  have hlog1 := Real.log_le_log hα C.alpha_high
  have hlog2 := Real.log_le_log (by positivity : 0 < x0 / 2) C.alpha_low
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1' : Real.log 2 ≤ -Real.log α := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlog1
    linarith
  have hlog2' : -Real.log α ≤ Real.log (2 / x0) := by
    rw [Real.log_div hx0.ne' (by norm_num)] at hlog2
    rw [Real.log_div (by norm_num) hx0.ne']
    linarith
  refine ⟨?_, div_le_div_of_nonneg_right hlog2' hR.le⟩
  calc
    _ ≤ Real.log 2 / (R : ℝ) := div_le_div_of_nonneg_left hl2.le hR C.R_bound
    _ ≤ _ := div_le_div_of_nonneg_right hlog1' hR.le

theorem first_crossing_prefactor_bound {ξ x0 : ℝ} {cube : ℕ → ℝ}
    (hξ : 0 < ξ) (hx0 : 0 < x0) (C : FirstCrossing ξ x0 cube) :
    let lam := GibbsRegional.isingDecay (cube C.radius) (radiusParameter C.radius)
    Torus.orderedConstant (cube C.radius) lam ≤ constant x0 * scale ξ ^ 3 := by
  intro lam
  let α := cube C.radius
  let R := radiusParameter C.radius
  let H := scale ξ
  have hH : 0 < H := by dsimp [H]; linarith [scale_ge_two_thirds hξ]
  have hR : 1 ≤ (R : ℝ) := by
    exact_mod_cast (show 1 ≤ R by dsimp [R, radiusParameter]; omega)
  have hα : 0 < α := (by positivity : 0 < x0 / 2).trans_le C.alpha_low
  have hxpos : 0 < 2 / x0 := by positivity
  have hxone : 1 ≤ 2 / x0 := by
    apply (le_div_iff₀ hx0).mpr
    linarith [C.alpha_low, C.alpha_high]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hlo, hup⟩ := first_crossing_decay_bounds hξ hx0 C
  have hlam : 0 < lam := (by positivity : 0 < (Real.log 2) / (136 * H)).trans_le hlo
  have hInv : α⁻¹ ≤ 2 / x0 := by
    have h := inv_anti₀ (show 0 < x0 / 2 by positivity) C.alpha_low
    rwa [inv_div] at h
  have hLamBound : lam ≤ Real.log (2 / x0) :=
    hup.trans (div_le_self (Real.log_nonneg hxone) hR)
  have hE : Real.exp (lam / 4) ≤ Real.exp (Real.log (2 / x0) / 4) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hLamBound (by norm_num))
  have hFactor : α⁻¹ * Real.exp (lam / 4) ≤ (2 / x0) ^ (5 / 4 : ℝ) := by
    refine (mul_le_mul hInv hE (by positivity) hxpos.le).trans_eq ?_
    conv_lhs => arg 1; rw [← Real.exp_log hxpos]
    rw [← Real.exp_add, Real.rpow_def_of_pos hxpos]
    congr 1
    ring
  have hFrac : 6 / (Real.exp 1 * lam) ≤ (816 / (Real.exp 1 * Real.log 2)) * H := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := (div_le_iff₀ (show 0 < 136 * H by positivity)).mp hlo
    apply (le_of_mul_le_mul_right ?_ (mul_pos (Real.exp_pos 1) hl2))
    calc
      _ ≤ 6 * (Real.exp 1 * (lam * (136 * H))) := by gcongr
      _ = _ := by field_simp; ring
  have hCube := pow_le_pow_left₀ (show 0 ≤ 6 / (Real.exp 1 * lam) by positivity) hFrac 3
  change Torus.orderedConstant α lam ≤ constant x0 * H ^ 3
  unfold Torus.orderedConstant constant
  calc
    _ = 61440 * ((α⁻¹ * Real.exp (lam / 4)) * (6 / (Real.exp 1 * lam)) ^ 3) := by ring
    _ ≤ 61440 * ((2 / x0) ^ (5 / 4 : ℝ) *
        ((816 / (Real.exp 1 * Real.log 2)) * H) ^ 3) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hFactor hCube (by positivity) (by positivity)) (by norm_num)
    _ = _ := by rw [mul_pow]; ring

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiFirstCrossing

-- P1 SOURCE PaperA.IsingXiFreeVolume block
/-
module

public import PaperA.IsingXiCorrelationLength
public import PaperA.IsingXiBoxOffsets
public import Mathlib.Topology.Order.MonotoneConvergence

/-! The free infinite-volume two-point function as the monotone limit
over centered lattice cubes. Translation invariance follows by placing
a translated finite cube inside a larger free cube. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.Cubical PaperA.Ising.FreeLatticeBox

def InFreeCube (r : ℕ) (u : LatticeVertex) : Prop :=
  ∀ j, -(r : ℤ) ≤ u j ∧ u j ≤ r

theorem inFreeCube_mono {r R : ℕ} (h : r ≤ R) {u : LatticeVertex} (hu : InFreeCube r u) :
    InFreeCube R u := by
  intro j
  obtain ⟨hl, hh⟩ := hu j
  omega

theorem cubeLatticePoint_mem (r : ℕ) (v : BoxVertex r) :
    InFreeCube r (cubeLatticePoint r v) := by
  intro j
  have := (v j).isLt
  unfold cubeLatticePoint
  omega

theorem cubeLatticePoint_center (r : ℕ) : cubeLatticePoint r (center r) = 0 := by
  funext j
  simp [cubeLatticePoint, center]

theorem cubeLatticePoint_injective (r : ℕ) : Function.Injective (cubeLatticePoint r) := by
  intro u v h
  funext j
  apply Fin.ext
  have hj := congrFun h j
  simp only [cubeLatticePoint] at hj
  omega

def vertexOfLatticePoint {r : ℕ} {u : LatticeVertex} (h : InFreeCube r u) : BoxVertex r :=
  fun j => ⟨(u j + r).toNat, by
    obtain ⟨hl, hh⟩ := h j
    have hc := Int.toNat_of_nonneg (show 0 ≤ u j + (r : ℤ) by omega)
    omega⟩

theorem cubeLatticePoint_vertexOfLatticePoint {r : ℕ} {u : LatticeVertex} (h : InFreeCube r u) :
    cubeLatticePoint r (vertexOfLatticePoint h) = u := by
  funext j
  have hc := Int.toNat_of_nonneg (show 0 ≤ u j + (r : ℤ) by have := (h j).1; omega)
  change (((u j + (r : ℤ)).toNat : ℤ) - r) = u j
  omega

theorem vertexOfLatticePoint_cubeLatticePoint {r : ℕ} (v : BoxVertex r) (h : InFreeCube r (cubeLatticePoint r v)) :
    vertexOfLatticePoint h = v :=
  (cubeLatticePoint_injective r) (cubeLatticePoint_vertexOfLatticePoint h)

def volumePadding (u : LatticeVertex) : ℕ := ∑ j : Axis, (u j).natAbs

theorem latticePoint_in_padding (u : LatticeVertex) : InFreeCube (volumePadding u) u := by
  intro j
  have hi : (u j).natAbs ≤ volumePadding u :=
    Finset.single_le_sum (f := fun i : Axis => (u i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hh : |u j| ≤ (volumePadding u : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  exact abs_le.mp hh

theorem eventually_in_free_cube (u : LatticeVertex) : ∀ᶠ r in atTop, InFreeCube r u :=
  (eventually_ge_atTop (volumePadding u)).mono fun _ hr => inFreeCube_mono hr (latticePoint_in_padding u)

def freeVolumePair (x : ℝ) (r : ℕ) (u v : LatticeVertex) : ℝ :=
  if h : InFreeCube r u ∧ InFreeCube r v then
    cubeCorrelation x r (vertexOfLatticePoint h.1) (vertexOfLatticePoint h.2) else 0

theorem freeVolumePair_eq {x : ℝ} {r : ℕ} {u v : LatticeVertex}
    (hu : InFreeCube r u) (hv : InFreeCube r v) :
    freeVolumePair x r u v = cubeCorrelation x r (vertexOfLatticePoint hu) (vertexOfLatticePoint hv) := by
  unfold freeVolumePair
  exact dite_eq_left ⟨hu,hv⟩

theorem freeVolumePair_nonneg {x : ℝ} (hx : 0 ≤ x) (r : ℕ) (u v : LatticeVertex) :
    0 ≤ freeVolumePair x r u v := by
  unfold freeVolumePair
  split
  · exact sourceCorrelation_nonneg _ _ (fun _ => hx) _ _
  · rfl

theorem freeVolumePair_le_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) (u v : LatticeVertex) :
    freeVolumePair x r u v ≤ 1 := by
  unfold freeVolumePair
  split
  · exact sourceCorrelation_le_one _ _ (fun _ => ⟨hx,hx1⟩) _ _
  · norm_num

theorem freeVolumePair_symm (x : ℝ) (r : ℕ) (u v : LatticeVertex) :
    freeVolumePair x r u v = freeVolumePair x r v u := by
  by_cases h : InFreeCube r u ∧ InFreeCube r v
  · rw [freeVolumePair_eq h.1 h.2, freeVolumePair_eq h.2 h.1, cubeCorrelation, cubeCorrelation]
    exact sourceCorrelation_symm _ _ _ _
  · unfold freeVolumePair
    have hv : ¬(InFreeCube r v ∧ InFreeCube r u) := fun hs => h ⟨hs.2, hs.1⟩
    simp only [dite_eq_right h, dite_eq_right hv]

theorem freeVolumePair_le_translated {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    {r R : ℕ} (hr : r ≤ R) (u v s : LatticeVertex) (hs : InFreeCube (R-r) s) :
    freeVolumePair x r u v ≤ freeVolumePair x R (u+s) (v+s) := by
  by_cases h : InFreeCube r u ∧ InFreeCube r v
  · let off (j : Axis) := (((R-r : ℕ) : ℤ) + s j).toNat
    have ho (j : Axis) : (off j : ℤ) = ((R-r : ℕ) : ℤ) + s j :=
      Int.toNat_of_nonneg (by have := (hs j).1; omega)
    have hh (j : Axis) : off j + 2*r ≤ 2*R := by
      have h := ho j
      have := (hs j).2
      omega
    let i := offsetEmbedding off hh
    have hpt (a : LatticeVertex) (ha : InFreeCube r a) :
        cubeLatticePoint R (i.vertex (vertexOfLatticePoint ha)) = a+s := by
      funext j
      have hv := congrFun (cubeLatticePoint_vertexOfLatticePoint ha) j
      change ((vertexOfLatticePoint ha j).val : ℤ) - r = a j at hv
      change (((vertexOfLatticePoint ha j).val + off j : ℕ) : ℤ) - R = a j + s j
      rw [Int.natCast_add, ho]
      omega
    have hmem (a : LatticeVertex) (ha : InFreeCube r a) : InFreeCube R (a+s) :=
      hpt a ha ▸ cubeLatticePoint_mem R (i.vertex (vertexOfLatticePoint ha))
    have hav (a : LatticeVertex) (ha : InFreeCube r a) :
        i.vertex (vertexOfLatticePoint ha) = vertexOfLatticePoint (hmem a ha) :=
      (cubeLatticePoint_injective R) ((hpt a ha).trans (cubeLatticePoint_vertexOfLatticePoint _).symm)
    rw [freeVolumePair_eq h.1 h.2, freeVolumePair_eq (hmem u h.1) (hmem v h.2), ← hav u h.1, ← hav v h.2]
    exact sourceCorrelation_le_embedding i (fun _ => x) (fun _ => ⟨hx,hx1⟩) _ _
  · rw [freeVolumePair, dite_eq_right h]
    exact freeVolumePair_nonneg hx _ _ _

theorem freeVolumePair_monotone {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v : LatticeVertex) :
    Monotone (fun r : ℕ => freeVolumePair x r u v) := by
  intro r R hr
  have h0 : InFreeCube (R-r) (0 : LatticeVertex) := by
    intro j
    simp
  simpa only [add_zero] using freeVolumePair_le_translated hx hx1 hr u v 0 h0

def freeLimitPair (x : ℝ) (u v : LatticeVertex) : ℝ := ⨆ r, freeVolumePair x r u v

private theorem bounded_volumePairs {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v : LatticeVertex) :
    BddAbove (Set.range fun r : ℕ => freeVolumePair x r u v) :=
  ⟨1, by rintro _ ⟨r,rfl⟩; exact freeVolumePair_le_one hx hx1 r u v⟩

theorem freeVolumePair_le_limit {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) (u v : LatticeVertex) :
    freeVolumePair x r u v ≤ freeLimitPair x u v :=
  le_ciSup (bounded_volumePairs hx hx1 u v) r

theorem freeLimitPair_nonneg {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v : LatticeVertex) :
    0 ≤ freeLimitPair x u v :=
  (freeVolumePair_nonneg hx 0 u v).trans (freeVolumePair_le_limit hx hx1 0 u v)

theorem freeLimitPair_le_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v : LatticeVertex) :
    freeLimitPair x u v ≤ 1 :=
  ciSup_le fun r => freeVolumePair_le_one hx hx1 r u v

theorem freeVolumePair_tendsto {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v : LatticeVertex) :
    Tendsto (fun r : ℕ => freeVolumePair x r u v) atTop (𝓝 (freeLimitPair x u v)) :=
  tendsto_atTop_ciSup (freeVolumePair_monotone hx hx1 u v) (bounded_volumePairs hx hx1 u v)

theorem freeLimitPair_symm (x : ℝ) (u v : LatticeVertex) : freeLimitPair x u v = freeLimitPair x v u := by
  unfold freeLimitPair
  congr 1
  funext r
  exact freeVolumePair_symm x r u v

private theorem freeLimitPair_translate_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v s : LatticeVertex) :
    freeLimitPair x u v ≤ freeLimitPair x (u+s) (v+s) := by
  apply ciSup_le
  intro r
  let R := r + volumePadding s
  have hr : r ≤ R := Nat.le_add_right _ _
  have hs : InFreeCube (R-r) s := by
    simpa [R] using latticePoint_in_padding s
  exact (freeVolumePair_le_translated hx hx1 hr u v s hs).trans
    (freeVolumePair_le_limit hx hx1 R (u+s) (v+s))

theorem freeLimitPair_translate {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v s : LatticeVertex) :
    freeLimitPair x (u+s) (v+s) = freeLimitPair x u v := by
  apply le_antisymm _ (freeLimitPair_translate_le hx hx1 u v s)
  simpa only [add_neg_cancel_right] using freeLimitPair_translate_le hx hx1 (u+s) (v+s) (-s)

theorem freeLimitPair_ge_mul {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (u v w : LatticeVertex) :
    freeLimitPair x u v * freeLimitPair x v w ≤ freeLimitPair x u w := by
  apply le_of_tendsto_of_tendsto ((freeVolumePair_tendsto hx hx1 u v).mul (freeVolumePair_tendsto hx hx1 v w))
    (freeVolumePair_tendsto hx hx1 u w)
  filter_upwards [eventually_in_free_cube u, eventually_in_free_cube v, eventually_in_free_cube w] with r hu hv hw
  rw [freeVolumePair_eq hu hv, freeVolumePair_eq hv hw, freeVolumePair_eq hu hw]
  exact sourceCorrelation_ge_mul _ _ (fun _ => ⟨hx,hx1⟩) _ _ _

theorem cubeCorrelation_le_freeLimitPair {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ)
    (u v : BoxVertex r) :
    cubeCorrelation x r u v ≤ freeLimitPair x (cubeLatticePoint r u) (cubeLatticePoint r v) := by
  have h := freeVolumePair_le_limit hx hx1 r (cubeLatticePoint r u) (cubeLatticePoint r v)
  rw [freeVolumePair_eq (cubeLatticePoint_mem r u) (cubeLatticePoint_mem r v),
    vertexOfLatticePoint_cubeLatticePoint u, vertexOfLatticePoint_cubeLatticePoint v] at h
  exact h

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiFreeVolume

-- P1 SOURCE PaperA.IsingXiMemory block
/-
module

public import PaperA.IsingXiFirstCrossing
public import PaperA.GibbsRegionalLifetime

/-! The physical and decoded error budget and the lifetime lower bound from
the actual radius chosen by the first-crossing certificate. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical ENNReal
open PaperA.Cubical PaperA.FK.Torus

def memoryRate (ξ : ℝ) : ℝ := Real.log 2 / (1088 * scale ξ)

theorem constant_pos {x0 : ℝ} (hx0 : 0 < x0) : 0 < constant x0 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold constant
  positivity

theorem correlation_length_error_of_first_crossing
    {L : ℕ} [NeZero L] {ξ x0 w γ : ℝ} {cube : ℕ → ℝ}
    (hξ : 0 < ξ) (hx0 : 0 < x0) (hw : 0 ≤ w) (hγ : 0 ≤ γ)
    (C : FirstCrossing ξ x0 cube) (hL : startingSize C.radius ≤ L)
    (transport : Torus.FiniteCertificate L w (radiusParameter C.radius) (cube C.radius))
    (wX wZ : Edge (Fin L) → ℝ)
    (hx : ∀ e : Bond L, w ≤ Torus.sectorPenalties wX e)
    (hz : ∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e)
    (physical decoded : ℝ → ℝ)
    (hInterface : ∀ t ≥ 0, max (physical t) (decoded t) ≤
      min 2 (24 * γ * t * (L : ℝ) ^ 4 * Torus.nativeBadMass wX wZ (Torus.orderedCutoff L))) :
    ∀ t ≥ 0, max (physical t) (decoded t) ≤
      min 2 (constant x0 * γ * t * scale ξ ^ 3 * (L : ℝ) ^ 8 *
        Real.exp (-(memoryRate ξ * (L : ℝ)))) := by
  intro t ht
  let α := cube C.radius
  let R := radiusParameter C.radius
  let lam := GibbsRegional.isingDecay α R
  have hα : 0 < α := (by positivity : 0 < x0 / 2).trans_le C.alpha_low
  have hα1 : α < 1 := C.alpha_high.trans_lt (by norm_num)
  have hR : 0 < R := by dsimp [R, radiusParameter]; omega
  have hL32 : 32 ≤ L := (le_max_left 32 (4 * R + 4)).trans hL
  have h := (Torus.ordered_phase_thermal_memory hL32 hw hα hα1 hR transport wX wZ hx hz
    (fun t => max (physical t) (decoded t)) hγ hInterface t ht).2
  have hC := first_crossing_prefactor_bound hξ hx0 C
  have hc : memoryRate ξ ≤ lam / 8 := by
    have h := (first_crossing_decay_bounds hξ hx0 C).1
    have hH : 0 < scale ξ := by linarith [scale_ge_two_thirds hξ]
    have he : Real.log 2 / (136 * scale ξ) / 8 = memoryRate ξ := by
      unfold memoryRate
      field_simp
      norm_num
    rw [← he]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hE : Real.exp (-(lam * (L : ℝ) / 8)) ≤ Real.exp (-(memoryRate ξ * (L : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg L)
    linarith
  apply h.trans
  apply min_le_min_left
  calc
    _ = (γ * t * (L : ℝ) ^ 8) * (Torus.orderedConstant α lam * Real.exp (-(lam * (L : ℝ) / 8))) := by
      change Torus.orderedConstant α lam * γ * t * (L : ℝ) ^ 8 * Real.exp (-(lam * (L : ℝ) / 8)) = _
      ring
    _ ≤ (γ * t * (L : ℝ) ^ 8) * (constant x0 * scale ξ ^ 3 *
          Real.exp (-(memoryRate ξ * (L : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hC hE (by positivity) (by
        have hH : 0 < scale ξ := by linarith [scale_ge_two_thirds hξ]
        have hpos := constant_pos hx0
        positivity)) (by positivity)
    _ = _ := by ring

/-- The lifetime in the fixed frame is the supremum of all protected
initial intervals. The claimed lower interval is included in that set. -/
theorem correlation_length_lifetime_lower {L : ℕ} (hL : 0 < L)
    {ξ x0 γ ε : ℝ} (hξ : 0 < ξ) (hx0 : 0 < x0) (hγ : 0 < γ) (hε : 0 < ε)
    (decoded : ℝ → ℝ)
    (hError : ∀ t ≥ 0, decoded t ≤
      min 2 (constant x0 * γ * t * scale ξ ^ 3 * (L : ℝ) ^ 8 *
        Real.exp (-(memoryRate ξ * (L : ℝ))))) :
    ENNReal.ofReal (ε / (constant x0 * γ * scale ξ ^ 3 * (L : ℝ) ^ 8) *
      Real.exp (memoryRate ξ * (L : ℝ))) ≤ PaperA.Targets.lifetime decoded ε := by
  have hH : 0 < scale ξ := by linarith [scale_ge_two_thirds hξ]
  have hA := constant_pos hx0
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hL
  let b := constant x0 * γ * scale ξ ^ 3 * (L : ℝ) ^ 8
  let T := (ε / b) * Real.exp (memoryRate ξ * (L : ℝ))
  have hb : 0 < b := by dsimp [b]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  apply GibbsRegional.lifetime_lower_of_interval_bound decoded ε T hT
  intro t ht
  calc
    decoded t ≤ _ := hError t ht.1
    _ ≤ constant x0 * γ * t * scale ξ ^ 3 * (L : ℝ) ^ 8 *
        Real.exp (-(memoryRate ξ * (L : ℝ))) := min_le_right _ _
    _ = b * t * Real.exp (-(memoryRate ξ * (L : ℝ))) := by dsimp [b]; ring
    _ ≤ b * T * Real.exp (-(memoryRate ξ * (L : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hb.le) (Real.exp_pos _).le
    _ = ε := by
      dsimp [T]
      rw [Real.exp_neg]
      field_simp

theorem correlation_length_prescribed_lifetime
    {L : ℕ} [NeZero L] {ξ x0 w γ ε : ℝ} {cube : ℕ → ℝ}
    (hξ : 0 < ξ) (hx0 : 0 < x0) (hw : 0 ≤ w) (hγ : 0 < γ) (hε : 0 < ε)
    (C : FirstCrossing ξ x0 cube) (hL : startingSize C.radius ≤ L)
    (transport : Torus.FiniteCertificate L w (radiusParameter C.radius) (cube C.radius))
    (wX wZ : Edge (Fin L) → ℝ)
    (hx : ∀ e : Bond L, w ≤ Torus.sectorPenalties wX e)
    (hz : ∀ e : Bond L, w ≤ Torus.sectorPenalties wZ e)
    (physical decoded : ℝ → ℝ)
    (hInterface : ∀ t ≥ 0, max (physical t) (decoded t) ≤
      min 2 (24 * γ * t * (L : ℝ) ^ 4 * Torus.nativeBadMass wX wZ (Torus.orderedCutoff L))) :
    ENNReal.ofReal (ε / (constant x0 * γ * scale ξ ^ 3 * (L : ℝ) ^ 8) *
      Real.exp (memoryRate ξ * (L : ℝ))) ≤ PaperA.Targets.lifetime decoded ε := by
  have h0 := (show 0 < startingSize C.radius from
    (by decide : 0 < 32).trans_le (le_max_left _ _)).trans_le hL
  apply correlation_length_lifetime_lower h0 hξ hx0 hγ hε
  intro t ht
  exact (le_max_right _ _).trans
    (correlation_length_error_of_first_crossing hξ hx0 hw hγ.le C hL transport wX wZ hx hz
      physical decoded hInterface t ht)

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.IsingXiMemory

-- P1 SOURCE PaperA.NativeLowTemperatureCoordinateArcs block
/-
module

public import PaperA.NativeLowTemperatureCoordinateRange
public import PaperA.RelayEndpointComponentFilling

/-! A short connected null chain is carried by coordinate arcs whose
widths are bounded by half the occupied edge count in each direction. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.Components PaperA.ThermalFrame
open PaperA.ThermalFrameBridge PaperA.CompletePauliLift
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.Ising
open PaperA.Ising.StaticWinding PaperA.Relay.Tube PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

theorem bounded_arc_of_empty_cut (hL : 5 ≤ L) (A : Finset (Bond L)) (i : Axis)
    (cut : Fin L) (empty : ∀ e ∈ A, ¬ crossesLayer i cut e)
    (evenA : even (graph L) (edgeBits A)) (null : h (edgeBits A) i = 0)
    (root : Vertex L) (reach : ∀ e ∈ A, Reach (graph L) A root ((graph L).src e)) :
    ∃ B : Arc L, 2 * B.width ≤ (parallelBonds A i).card ∧
      ∀ e ∈ A, insideTile B (tiles (edgeKey e.val) i) := by
  let G := graph L
  let V := A.biUnion fun e => {G.src e,G.dst e}
  let coord := openedCoordinate i cut
  let S := V.image coord
  have reached (v : Vertex L) (hv : v ∈ V) : Reach G A root v := by
    obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
    rcases Finset.mem_insert.mp hv with eq | eq
    · exact eq.symm ▸ reach e he
    · rw [Finset.mem_singleton] at eq
      exact eq.symm ▸ (reach e he).tail ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩
  by_cases present : S.Nonempty
  · let lo := S.min' present
    let hi := S.max' present
    obtain ⟨u,hu,low⟩ := Finset.mem_image.mp (Finset.min'_mem S present)
    obtain ⟨v,hv,high⟩ := Finset.mem_image.mp (Finset.max'_mem S present)
    have hi_lt : hi < L := by
      change S.max' present < L
      rw [← high]
      exact (v i - (cut+1)).isLt
    let B : Arc L := ⟨cut+1+(lo : Fin L),hi-lo,by omega⟩
    have both : Reach G A u v := by
      have back : Reach G A u root := (componentOf_eq_iff_reach G A _ _).mp
        ((componentOf_eq_iff_reach G A _ _).mpr (reached u hu)).symm
      exact back.trans (reached v hv)
    have budget := twice_opened_difference_le_parallel_card hL A i cut empty evenA null both
    change 2 * (coord v - coord u) ≤ _ at budget
    rw [low,high] at budget
    refine ⟨B,budget,?_⟩
    have span (x : Vertex L) (hx : x ∈ V) : lo ≤ coord x ∧ coord x ≤ hi := by
      have m : coord x ∈ S := Finset.mem_image.mpr ⟨x,hx,rfl⟩
      exact ⟨Finset.min'_le S _ m,Finset.le_max' S _ m⟩
    have offset (x : Vertex L) (hx : x ∈ V) : (x i - B.start).val = coord x - lo := by
      have eq : (coord x : Fin L) = x i - (cut+1) := Fin.cast_val_eq_self _
      have form : x i - B.start = (coord x : Fin L) - (lo : Fin L) := by
        dsimp [B]
        rw [eq]
        abel
      rw [form,← Arc.cast_diff (span x hx).1,Fin.val_natCast,Nat.mod_eq_of_lt]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (span x hx).2 hi_lt)
    intro e he
    let x := (bondAnchor e).2
    let d := (bondAnchor e).1
    let y := PaperA.Ising.Torus.forwardVertex d x
    have b : bondOfAnchor hL d x = e := bondOfAnchor_bondAnchor hL e
    have ends := anchoredBond_ends hL d x
    rw [b] at ends
    have endsIn : x ∈ V ∧ y ∈ V := by
      have src : G.src e ∈ V := Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_self _ _⟩
      have dst : G.dst e ∈ V :=
        Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · exact ⟨(show G.src e = x from hs) ▸ src,(show G.dst e = y from hd) ▸ dst⟩
      · exact ⟨(show G.dst e = x from hd) ▸ dst,(show G.src e = y from hs) ▸ src⟩
    rw [edgeKey_bond_anchor hL e]
    change insideTile B (tiles (native {d} x) i)
    simp only [native,tiles_four,Finset.mem_singleton]
    by_cases dir : i = d
    · rw [ite_eq_left dir]
      have miss : x i ≠ cut := fun eq => empty e he ⟨dir.symm,eq⟩
      have step : coord y = coord x + 1 := by
        simpa [y,← dir,coord] using opened_anchor_succ hL i cut x miss
      change (x i - B.start).val + 1 ≤ hi-lo
      have bounds := span y endsIn.2
      have lower := (span x endsIn.1).1
      rw [offset x endsIn.1]
      omega
    · rw [ite_eq_right dir]
      change (x i - B.start).val ≤ hi-lo
      rw [offset x endsIn.1]
      exact Nat.sub_le_sub_right (span x endsIn.1).2 lo
  · refine ⟨⟨cut+1,0,by omega⟩,by simp,?_⟩
    intro e he
    have reached : G.src e ∈ V := Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_self _ _⟩
    exact (present ⟨coord (G.src e),Finset.mem_image.mpr ⟨G.src e,reached,rfl⟩⟩).elim

theorem short_connected_null_has_bounded_arcs (hL : 5 ≤ L) (A : Finset (Bond L))
    (evenA : even (graph L) (edgeBits A)) (null : ∀ i, h (edgeBits A) i = 0)
    (short : A.card ≤ 2*L) (root : Vertex L)
    (reach : ∀ e ∈ A, Reach (graph L) A root ((graph L).src e)) :
    ∃ B : Axis → Arc L, (∀ i, 2 * (B i).width ≤ (parallelBonds A i).card) ∧
      ∀ e ∈ A, ∀ i, insideTile (B i) (tiles (edgeKey e.val) i) := by
  have arc (i : Axis) :
      ∃ B : Arc L, 2 * B.width ≤ (parallelBonds A i).card ∧
        ∀ e ∈ A, insideTile B (tiles (edgeKey e.val) i) := by
    obtain ⟨k,empty⟩ := short_connected_null_has_empty_cut hL A i evenA (null i) short root reach
    exact bounded_arc_of_empty_cut hL A i k empty evenA (null i) root reach
  choose B hB inside using arc
  exact ⟨B,hB,fun e he i => inside i e he⟩

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureCoordinateArcs

-- P1 SOURCE PaperA.NativeLowTemperatureEndpointSweep block
/-
module

public import PaperA.NativeLowTemperatureCoordinateArcs

/-! Sweeping to the two endpoints of a cyclic arc gives complementary
area budgets. The local formulas apply uniformly across the torus seam. -/

@[expose] public section
namespace PaperA.LowTemperature
noncomputable section

open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L : ℕ} [NeZero L]

def arcSweepEndpoint (A : Arc L) (upper : Bool) : Fin L :=
  if upper then A.endpoint else A.start

def arcSweepLength (A : Arc L) (upper : Bool) (x : Fin L) : ℕ :=
  if upper then A.width - (x-A.start).val else (x-A.start).val

def arcSweep {n : ℕ} (A : Arc L) (upper : Bool) (x : Fin L) :
    Map (Word L n) (Word L (n+1)) :=
  sweep (if upper then x else A.start) (arcSweepLength A upper x)

private theorem sweep_append {n : ℕ} (o : Fin L) (a b : ℕ) (c : Chain (Word L n)) :
    sweep o (a+b) c = sweep o a c + sweep (o+(a : Fin L)) b c := by
  simp only [sweep,LinearMap.sum_apply]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_add,add_assoc]

theorem d_arcSweep {n : ℕ} (A : Arc L) (upper : Bool) (x : Fin L) (inside : A.contains x)
    (c : Chain (Word L n)) :
    d (n+1) (arcSweep A upper x c) = arcSweep A upper x (d n c) +
      cons (vertex (arcSweepEndpoint A upper)) c + cons (vertex x) c := by
  cases upper
  · simp only [arcSweep,arcSweepLength,arcSweepEndpoint,Bool.false_eq_true,ite_false]
    rw [d_sweep,Fin.cast_val_eq_self,add_sub_cancel]
  · change (x-A.start).val ≤ A.width at inside
    have endEq : x + ((A.width - (x-A.start).val : ℕ) : Fin L) = A.endpoint := by
      rw [Arc.cast_diff inside, Fin.cast_val_eq_self,Arc.endpoint]
      abel
    simp only [arcSweep,arcSweepLength,arcSweepEndpoint,ite_true]
    rw [d_sweep,endEq]
    ac_rfl

theorem arcSweep_step {n : ℕ} (A : Arc L) (upper : Bool) (x : Fin L)
    (hi : insideTile A (edge x)) (c : Chain (Word L n)) :
    arcSweep A upper x c + arcSweep A upper (x+1) c = cons (edge x) c := by
  change (x-A.start).val + 1 ≤ A.width at hi
  have next : (x+1-A.start).val = (x-A.start).val+1 := by
    rw [show x+1-A.start = (x-A.start)+1 by abel]
    exact Fin.val_add_one_of_lt' (hi.trans_lt A.width_lt)
  cases upper
  · simp only [arcSweep,arcSweepLength,Bool.false_eq_true,ite_false,next]
    rw [sweep_succ,Fin.cast_val_eq_self,add_sub_cancel]
    simp only [← add_assoc,ZModModule.add_self,zero_add]
  · simp only [arcSweep,arcSweepLength,ite_true,next]
    let k := A.width - ((x-A.start).val+1)
    have split : A.width - (x-A.start).val = 1+k := by
      dsimp [k]
      omega
    rw [split,sweep_append]
    change sweep x 1 c + sweep (x+1) k c + sweep (x+1) k c = _
    rw [add_assoc,ZModModule.add_self,add_zero]
    simp [sweep]

theorem arcSweep_atom_card_le {n : ℕ} (A : Arc L) (upper : Bool) (x : Fin L) (w : Word L n) :
    (arcSweep A upper x (atom w)).support.card ≤ arcSweepLength A upper x := by
  unfold arcSweep
  generalize arcSweepLength A upper x = len
  generalize (if upper = true then x else A.start) = base
  induction len with
  | zero => simp [sweep]
  | succ len IH =>
    rw [sweep_succ,cons_atom]
    have unit : (atom (edge (base + (len : Fin L)),w) : Chain (Word L (n+1))).support.card ≤ 1 :=
      (Finset.card_le_card Finsupp.support_single_subset).trans_eq (Finset.card_singleton _)
    exact ((Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add IH unit)

theorem arcSweep_lengths_add (A : Arc L) (x : Fin L) (inside : A.contains x) :
    arcSweepLength A false x + arcSweepLength A true x = A.width := by
  have h : (x-A.start).val ≤ A.width := inside
  simp [arcSweepLength,Nat.add_sub_of_le h]

theorem choose_shorter_endpoint {I : Type*} (T : Finset I) (atCoord : I → Fin L)
    (A : Arc L) (inside : ∀ i ∈ T, A.contains (atCoord i)) :
    ∃ upper : Bool, 2 * (∑ i ∈ T, arcSweepLength A upper (atCoord i)) ≤ T.card * A.width := by
  have total : (∑ i ∈ T, arcSweepLength A false (atCoord i)) +
      (∑ i ∈ T, arcSweepLength A true (atCoord i)) = T.card * A.width := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ T, A.width := Finset.sum_congr rfl (fun i hi => arcSweep_lengths_add A _ (inside i hi))
      _ = _ := by simp
  by_cases lower : 2 * (∑ i ∈ T, arcSweepLength A false (atCoord i)) ≤ T.card * A.width
  · exact ⟨false,lower⟩
  · exact ⟨true,by omega⟩

end
end PaperA.LowTemperature
-/
-- P1 END PaperA.NativeLowTemperatureEndpointSweep

-- P1 SOURCE PaperA.NativeProtectionComponentGauge block
/-
module

public import PaperA.NativeProtectionCanonicalR1B
public import PaperA.NativeProtectionR1BComponentBridge

/-! A gauge specified by componentwise logical offsets supported on the
large integer-liftable components has the paper's mismatch event support.
The geometric compatibility of these offsets with face flips is explicit. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open Filter PaperA.Cubical PaperA.Components PaperA.ThermalFrame PaperA.LogicalFiber
open PaperA.Relay PaperA.ThermalFrameBridge PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.Targets

variable {L : ℕ} [NeZero L]

def largeLiftableRawComponents (s : EC L) : Finset (Finset (Edge (Fin L))) :=
  (allParts meet s.support).filter fun C =>
    L ≤ C.card ∧ ∃ sheets, ConsistentBondLift (readBondSupport C) sheets

def r1bLargeLiftableGauge (hL : 5 ≤ L)
    (zOffset xOffset : Finset (Edge (Fin L)) → logicalKernel hL) : SyndromeSection hL :=
  shiftSection hL (correctionRepresentative hL (canonicalR1BFullData hL)) fun s =>
    (∑ C ∈ largeLiftableRawComponents s.val.1, zOffset C) +
      (∑ C ∈ largeLiftableRawComponents s.val.2, xOffset C)

theorem r1bLargeLiftableGauge_mismatch_support (hL : 5 ≤ L)
    (zOffset xOffset : Finset (Edge (Fin L)) → logicalKernel hL) :
    NativeFillingMismatchSupport hL (canonicalR1BFullData hL)
      (r1bLargeLiftableGauge hL zOffset xOffset) := by
  intro s hm
  by_contra hn
  have empty (c : EC L) (hc : FillableSector c) (hNo : ¬LargeOccupiedComponent (readBondSupport c.support)) :
      largeLiftableRawComponents c = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro C hC
    obtain ⟨hC,hbig,_⟩ := Finset.mem_filter.mp hC
    exact hNo (raw_component_large_implies_bond_component_large c hc C hC hbig)
  obtain ⟨hz,hx⟩ := nativeSectorSupport_readBondSupport s
  have hzEmpty := empty s.val.1 s.property.1 (fun h => hn (.inl (hz.symm ▸ h)))
  have hxEmpty := empty s.val.2 s.property.2 (fun h => hn (.inr (hx.symm ▸ h)))
  unfold sectionMismatch r1bLargeLiftableGauge shiftSection at hm
  simp [hzEmpty,hxEmpty] at hm

/-- The canonical R1-B physical lifetime under the remaining requirement
that the selected component offsets admit the face-flip filling comparison. -/
theorem canonical_r1b_referenceLife_liminf_of_component_gauge (F : NativeProtectionFamily)
    {w γ ε : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hε : 0 < ε)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (hGHS : NonnegativeFieldMagnetizationConcavity)
    (hDecoder : CanonicalR1BProtectionFamily F)
    (hGauge : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L),
      ∃ (zOffset xOffset : Finset (Edge (Fin L)) → logicalKernel hL),
        (F L hL).filling = r1bLargeLiftableGauge hL zOffset xOffset)
    (hCompat : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L),
      NativeFillingCompatibility hL (F L hL).filling)
    (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤
      liminf (protectionLogRate (fun L => ENNReal.ofReal γ * nativeReferenceLife F w hγ ε X L)) atTop := by
  apply canonical_r1b_referenceLife_liminf F hw hγ hε hDecay hGHS hDecoder hCompat _ X
  filter_upwards [hGauge] with L hL'
  intro _ hL
  obtain ⟨dz,dx,hFill⟩ := hL' hL
  rw [hFill]
  exact r1bLargeLiftableGauge_mismatch_support hL dz dx

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionComponentGauge

-- P1 SOURCE PaperA.NativeProtectionIntegerIncrement block
/-
module

public import PaperA.NativeProtectionIntegerIncident

/-! The increment of the actual primal or shifted-dual label reduces
exactly to the two incident component sums and the flipped face. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components
open PaperA.PauliQuotient PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.Relay PaperA.LogicalFiber PaperA.Ising.StaticWinding PaperA.NativePauli

variable {L : ℕ} [NeZero L]

def selectedRawSyndrome (kind : PauliKind) (s : Syndrome (L := L)) : EC L :=
  match kind with
  | .z => s.val.1
  | .x => s.val.2

def selectedPhysicalFace (hL : 5 ≤ L) (a : SingleFaceLabel L) : PhysicalFace (L := L) :=
  match a.kind with
  | .z => ⟨a.face,a.legal⟩
  | .x => (dualToPhysicalFace hL).symm ⟨a.face,a.legal⟩

theorem selectedRawSyndrome_update (hL : 5 ≤ L) (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    selectedRawSyndrome a.kind (updateSyndrome hL a s) =
      selectedRawSyndrome a.kind s + boundaryFace (selectedPhysicalFace hL a).val := by
  cases h : a.kind <;> simp [selectedRawSyndrome,updateSyndrome,singleFaceSyndromeDelta,selectedPhysicalFace,h]

theorem selectedPhysicalFace_labelClass (hL : 5 ≤ L) (a : SingleFaceLabel L) :
    labelClass hL a = relaySector a.kind (sectorClass (faceChain hL (selectedPhysicalFace hL a))) := by
  cases h : a.kind <;> simp [selectedPhysicalFace,labelClass,relaySector,h]

/-- Every component meeting a vertex of the selected face is liftable. -/
def NativeIncidentLiftable (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) : Prop :=
  ∀ C ∈ faceIncidentRawComponents (selectedRawSyndrome a.kind s) (selectedPhysicalFace hL a).val,
    RawComponentLiftable C

def nativeIncidentClass (hL : 5 ≤ L) (a : SingleFaceLabel L) (s : Syndrome (L := L)) : SectorClass L :=
  ∑ C ∈ faceIncidentRawComponents (selectedRawSyndrome a.kind s) (selectedPhysicalFace hL a).val,
    r1bIntegerComponentClass hL C

theorem nativeIntegerResidualSyndrome_eq_of_incident_liftable (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s)) :
    nativeIntegerResidualSyndrome hL (updateSyndrome hL a s) = nativeIntegerResidualSyndrome hL s := by
  let f := selectedPhysicalFace hL a
  let t := updateSyndrome hL a s
  have act := selectedRawSyndrome_update hL s a
  have hNew : ∀ C ∈ faceIncidentRawComponents (selectedRawSyndrome a.kind s + boundaryFace f.val) f.val,
      RawComponentLiftable C := by
    rw [← act]
    exact new
  have hRes := nonliftableRawResidual_eq_of_incident_liftable (selectedRawSyndrome a.kind s) f.val old hNew
  have hAct : nonliftableRawResidual (selectedRawSyndrome a.kind t) =
      nonliftableRawResidual (selectedRawSyndrome a.kind s) := by
    rw [act]
    exact hRes.symm
  apply Subtype.ext
  cases hk : a.kind with
  | z =>
    have inactive : t.val.2 = s.val.2 := by simp [t,updateSyndrome,singleFaceSyndromeDelta,hk]
    rw [hk] at hAct
    exact Prod.ext hAct (congrArg nonliftableRawResidual inactive)
  | x =>
    have inactive : t.val.1 = s.val.1 := by simp [t,updateSyndrome,singleFaceSyndromeDelta,hk]
    rw [hk] at hAct
    exact Prod.ext (congrArg nonliftableRawResidual inactive) hAct

theorem nativeIncidentLiftable_of_selected_liftable (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (s : Syndrome (L := L)) (h : ¬ selectedNonliftable a s) :
    NativeIncidentLiftable hL a s := by
  have enc : nativeSectorSupport a.kind s = readBondSupport (selectedRawSyndrome a.kind s).support := by
    obtain ⟨hz,hx⟩ := nativeSectorSupport_readBondSupport s
    cases hk : a.kind with
    | z => exact hz
    | x => exact hx
  unfold selectedNonliftable NonliftableSupport at h
  obtain ⟨sheets,valid⟩ := not_not.mp h
  rw [enc] at valid
  intro C hc
  have hC := (Finset.mem_filter.mp hc).1
  have sub : C ⊆ (selectedRawSyndrome a.kind s).support := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hC
    exact Finset.filter_subset _ _
  exact ⟨sheets,fun e he => valid e ((mem_readBondSupport _ _).mpr (sub ((mem_readBondSupport _ _).mp he)))⟩

private theorem shared_sector_cancel (D u v p : SectorClass L) :
    (D+u)+p+(D+v) = (u+v)+p := by
  calc
    _ = (D+D)+((u+v)+p) := by ac_rfl
    _ = _ := by rw [ZModModule.add_self,zero_add]

/-- The first equality in le:eq:Kincrement after cancellation of the
unchanged background and the unselected CSS sector. -/
theorem nativeIntegerFilling_increment_eq_incident_sum (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s)) :
    (sectionIncrement hL (nativeIntegerFilling hL) s a).val =
      relaySector a.kind (nativeIncidentClass hL a s +
        nativeIncidentClass hL a (updateSyndrome hL a s) +
        sectorClass (faceChain hL (selectedPhysicalFace hL a))) := by
  let t := updateSyndrome hL a s
  let f := selectedPhysicalFace hL a
  let D := correctionRepresentative hL (canonicalR1BFullData hL) (nativeIntegerResidualSyndrome hL s)
  let A (q : EC L) := ∑ C ∈ liftableRawComponents q, r1bIntegerComponentClass hL C
  let p := sectorClass (faceChain hL f)
  have act := selectedRawSyndrome_update hL s a
  have hNew : ∀ C ∈ faceIncidentRawComponents (selectedRawSyndrome a.kind s + boundaryFace f.val) f.val,
      RawComponentLiftable C := by
    rw [← act]
    exact new
  have hSum : A (selectedRawSyndrome a.kind s) + A (selectedRawSyndrome a.kind t) =
      nativeIncidentClass hL a s + nativeIncidentClass hL a t := by
    unfold A nativeIncidentClass
    rw [act]
    exact r1bIntegerClass_cancel_exterior hL _ f.val old hNew
  change (nativeIntegerFilling hL s).val + labelClass hL a - (nativeIntegerFilling hL t).val = _
  rw [sub_eq_add_neg,ZModModule.neg_eq_self,nativeIntegerFilling_residual_plus_components,
    nativeIntegerFilling_residual_plus_components hL t,
    nativeIntegerResidualSyndrome_eq_of_incident_liftable hL s a old new,
    selectedPhysicalFace_labelClass hL a]
  cases hk : a.kind with
  | z =>
    have inactive : t.val.2 = s.val.2 := by simp [t,updateSyndrome,singleFaceSyndromeDelta,hk]
    rw [hk] at hSum
    change A s.val.1 + A t.val.1 = _ at hSum
    apply Prod.ext
    · change (D.val.1+A s.val.1)+p+(D.val.1+A t.val.1) = _
      rw [shared_sector_cancel,hSum]
      rfl
    · change (D.val.2+A s.val.2)+0+(D.val.2+A t.val.2) = 0
      rw [inactive,add_zero,ZModModule.add_self]
  | x =>
    have inactive : t.val.1 = s.val.1 := by simp [t,updateSyndrome,singleFaceSyndromeDelta,hk]
    rw [hk] at hSum
    change A s.val.2 + A t.val.2 = _ at hSum
    apply Prod.ext
    · change (D.val.1+A s.val.1)+0+(D.val.1+A t.val.1) = 0
      rw [inactive,add_zero,ZModModule.add_self]
    · change (D.val.2+A s.val.2)+p+(D.val.2+A t.val.2) = _
      rw [shared_sector_cancel,hSum]
      rfl

theorem nativeIntegerFilling_increment_zero_of_incident_class_sum (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s))
    (hIncident : nativeIncidentClass hL a s + nativeIncidentClass hL a (updateSyndrome hL a s) +
      sectorClass (faceChain hL (selectedPhysicalFace hL a)) = 0) :
    sectionIncrement hL (nativeIntegerFilling hL) s a = 0 := by
  apply Subtype.ext
  rw [nativeIntegerFilling_increment_eq_incident_sum hL s a old new,hIncident,map_zero]
  rfl

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIntegerIncrement

-- P1 SOURCE PaperA.NativeProtectionMismatchGeometry block
/-
module

public import PaperA.IsingStaticNearFarGeometry
public import PaperA.RelayFreeLimitDecay

/-! A large occupied torus component has endpoints far apart. The
cardinality argument counts each actual seam-inclusive bond once. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.Xi PaperA.Relay.Current PaperA.FiniteBadEvents

variable {L : ℕ} [NeZero L]

def LargeOccupiedComponent (A : Finset (Bond L)) : Prop :=
  ∃ a : Vertex L, L ≤ (componentBondSet A a).card

private theorem bondAnchor_snd_reachable (hL : 5 ≤ L) (A : Finset (Bond L))
    (a : Vertex L) (e : Bond L) (he : e ∈ componentBondSet A a) :
    Reach (graph L) A a (bondAnchor e).2 := by
  obtain ⟨heA,hcomponent⟩ := Finset.mem_filter.mp he
  have hSrc := (componentOf_eq_iff_reach (graph L) A a ((graph L).src e)).mp hcomponent.symm
  have hp : (bondAnchor e).2 ∈ ({(graph L).src e,(graph L).dst e} : Finset (Vertex L)) := by
    let d := (bondAnchor e).1
    let u := (bondAnchor e).2
    have hex : bondOfAnchor hL d u = e := bondOfAnchor_bondAnchor hL e
    change u ∈ _
    rw [← hex,graph_endpoints_bondOfAnchor]
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hp with heq | hd
  · rw [heq]
    exact hSrc
  · rw [Finset.mem_singleton.mp hd]
    exact hSrc.trans (.single ⟨e,heA,.inl ⟨rfl,rfl⟩⟩)

theorem large_occupied_component_has_far_pair (hL : 5 ≤ L) {R : ℕ}
    (hR : 2*R < L) (hvol : 4*(2*R+1)^4 < L) {A : Finset (Bond L)}
    (hLarge : LargeOccupiedComponent A) : Large (graph L) supDistance (R+1) A := by
  obtain ⟨a,ha⟩ := hLarge
  by_contra hNo
  let C := componentBondSet A a
  let ψ := (bondAnchorEquiv hL).toEmbedding
  have sub : C.map ψ ⊆ (Finset.univ : Finset Axis) ×ˢ supBall a R := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hp
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change (bondAnchor e).2 ∈ supBall a R
    have hr := bondAnchor_snd_reachable hL A a e he
    have hd : supDistance a (bondAnchor e).2 ≤ R := by
      by_contra h
      exact hNo ⟨a,(bondAnchor e).2,by omega,hr⟩
    apply mem_supBall.mpr
    intro i
    exact (Finset.le_sup (f := fun j : Axis => coordDistance (a j) ((bondAnchor e).2 j))
      (Finset.mem_univ i)).trans hd
  have hcard := Finset.card_le_card sub
  rw [Finset.card_map, Finset.card_product,Finset.card_univ,show Fintype.card Axis = 4 by decide,
    supBall_card a hR] at hcard
  change L ≤ C.card at ha
  omega

theorem physical_component_mass_le_far_fk (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w)
    {R : ℕ} (hR : 2*R < L) (hvol : 4*(2*R+1)^4 < L) :
    physicalGibbs (fun _ : Bond L => w) (fun s => LargeOccupiedComponent (edgeSupport s)) ≤
      16*graphEvent (graph L) (parameter (fun _ => w)) (Large (graph L) supDistance (R+1)) := by
  apply physical_event_le_sixteen hL _ (fun _ => hw)
  intro ω s _ hs
  obtain ⟨u,v,hd,hr⟩ := large_occupied_component_has_far_pair hL hR hvol hs
  refine ⟨u,v,hd,reach_mono _ ?_ hr⟩
  intro e he
  by_contra hn
  have hzero : s.val e = 0 := s.property.2 e hn
  exact (mem_edgeSupport.mp he) hzero

theorem physical_component_mass_le_of_correlations (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) {R : ℕ}
    (hR : 2*R < L) (hvol : 4*(2*R+1)^4 < L)
    (decay : ∀ u v : Vertex L, sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v ≤
      C*Real.exp (-c*(supDistance u v : ℝ))) :
    physicalGibbs (fun _ : Bond L => w) (fun s => LargeOccupiedComponent (edgeSupport s)) ≤
      16*C*(L : ℝ)^8*Real.exp (-c*((R+1 : ℕ) : ℝ)) := by
  let p := parameter (fun _ : Bond L => w)
  let μ := graphLaw (graph L) p
  let b := C*Real.exp (-c*((R+1 : ℕ) : ℝ))
  have hp := parameter_mem (fun _ : Bond L => hw)
  have cap (u v : Vertex L) (hsep : R+1 ≤ supDistance u v) :
      eventMass μ (fun A => Reach (graph L) A u v) ≤ b := by
    have hx : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
    have hFk := sourceCorrelation_eq_fk_connected (graph L) (fun _ => Real.exp (-w))
      (fun _ => ⟨Real.exp_nonneg _,hx⟩) u v
    change sourceCorrelation (graph L) (fun _ => Real.exp (-w)) u v =
      eventMass μ (fun A => Reach (graph L) A u v) at hFk
    rw [← hFk]
    apply (decay u v).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hsep) (neg_nonpos.mpr hc))) hC
  have h := far_pair_event_le μ (graphLaw_nonneg _ hp) supDistance (R+1)
    (fun u v A => Reach (graph L) A u v) b (mul_nonneg hC (Real.exp_nonneg _)) cap
  have hCard : Fintype.card (Vertex L) = L^4 := by simp [Vertex,Axis]
  rw [hCard,Nat.cast_pow,← pow_mul] at h
  have hdom := physical_component_mass_le_far_fk hL w hw hR hvol
  exact hdom.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by unfold b; ring))

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.NativeProtectionMismatchGeometry

-- P1 SOURCE PaperA.NativeProtectionR1BComponentBridge block
/-
module

public import PaperA.NativeProtectionLiftBox
public import PaperA.NativeProtectionMismatch
public import PaperA.R1BComponentRemoval
public import PaperA.RelayNativeMaskLift

/-! The decoder's connected edge parts agree with the occupied-bond
geometry used in the Gibbs mismatch estimate. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.ThermalFrameBridge PaperA.Relay.Scan PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

def readBondSupport (C : Finset (Edge (Fin L))) : Finset (Bond L) :=
  Finset.univ.filter fun e => e.val ∈ C

@[simp] theorem mem_readBondSupport (C : Finset (Edge (Fin L))) (e : Bond L) :
    e ∈ readBondSupport C ↔ e.val ∈ C := by simp [readBondSupport]

theorem readBondSupport_projects (C : Finset (Edge (Fin L))) (hC : ∀ e ∈ C, legalEdge e) :
    (readBondSupport C).map ⟨Subtype.val,Subtype.val_injective⟩ = C := by
  ext e
  constructor
  · intro he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp he
    exact (mem_readBondSupport _ _).mp hb
  · intro he
    exact Finset.mem_map.mpr ⟨⟨e,hC e he⟩,(mem_readBondSupport _ _).mpr he,rfl⟩

private theorem component_edges_legal {s : EC L} (hs : FillableSector s) {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet s.support) : ∀ e ∈ C, legalEdge e := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hC
  exact fun e he => (fillable_sector_geometry hs).1 e (Finset.mem_filter.mp he).1

private theorem raw_bond_corner_endpoint (e : Bond L) {v : Vertex L}
    (hv : corner e.val.shape v) : v = (graph L).src e ∨ v = (graph L).dst e := by
  rcases hv e.val.axis with h₁ | h₂
  · left
    funext j
    by_cases hj : j = e.val.axis
    · subst j; exact h₁
    · have hEq := (e.property j).2.2 hj
      exact (hv j).elim id (fun h => h.trans hEq.symm)
  · right
    funext j
    by_cases hj : j = e.val.axis
    · subst j; exact h₂
    · have hEq := (e.property j).2.2 hj
      exact (hv j).elim (fun h => h.trans hEq) id

private theorem reach_to_raw_corner {C : Finset (Edge (Fin L))} (e : Bond L)
    (he : e.val ∈ C) {v : Vertex L} (hv : corner e.val.shape v) :
    Reach (graph L) (readBondSupport C) ((graph L).src e) v := by
  rcases raw_bond_corner_endpoint e hv with rfl | rfl
  · exact .refl
  · exact .single ⟨e,(mem_readBondSupport _ _).mpr he,.inl ⟨rfl,rfl⟩⟩

private theorem raw_connectivity_reaches_sources (C : Finset (Edge (Fin L)))
    (legal : ∀ e ∈ C, legalEdge e) {a b : Edge (Fin L)} (h : Connected meet C a b) :
    Reach (graph L) (readBondSupport C) (fun j => (a.shape j).1) (fun j => (b.shape j).1) := by
  let A := readBondSupport C
  have rev {u v : Vertex L} (h : Reach (graph L) A u v) : Reach (graph L) A v u :=
    (componentOf_eq_iff_reach (graph L) A v u).mp
      ((componentOf_eq_iff_reach (graph L) A u v).mpr h).symm
  induction h with
  | rel a b h =>
    obtain ⟨ha,hb,v,hvₐ,hvᵦ⟩ := h
    let x : Bond L := ⟨a,legal a ha⟩
    let y : Bond L := ⟨b,legal b hb⟩
    exact (reach_to_raw_corner x ha hvₐ).trans (rev (reach_to_raw_corner y hb hvᵦ))
  | refl => exact .refl
  | symm _ _ _ ih => exact rev ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem raw_component_has_bond_root (s : EC L) (hs : FillableSector s)
    (C : Finset (Edge (Fin L))) (hC : C ∈ allParts meet s.support) :
    ∃ root : Vertex L, ∀ e ∈ readBondSupport C,
      Reach (graph L) (readBondSupport C) root ((graph L).src e) := by
  have hleg := component_edges_legal hs hC
  obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp hC
  refine ⟨fun j => (a.shape j).1,?_⟩
  intro e he
  have haC : a ∈ C := heq ▸ Finset.mem_filter.mpr ⟨ha,.refl _⟩
  have hc : e.val ∈ C := (mem_readBondSupport _ _).mp he
  have hConn : Connected meet s.support a e.val := (Finset.mem_filter.mp (heq.symm ▸ hc)).2
  exact raw_connectivity_reaches_sources C hleg ((connected_restrict_to_part hC hConn).2 haC)

theorem readBondSupport_eq_encoding (C : Finset (Edge (Fin L))) (hC : ∀ e ∈ C, legalEdge e) :
    edgeEncoding (edgeBits (readBondSupport C)) = edgeChain C := by
  rw [← support_edgeChain (edgeEncoding (edgeBits (readBondSupport C))),
    edgeEncoding_support_map,readBondSupport_projects C hC]

theorem raw_component_liftable_null_and_small_box (hL : 5 ≤ L) (s : EC L) (hs : FillableSector s)
    (C : Finset (Edge (Fin L))) (hC : C ∈ allParts meet s.support)
    (sheets : Vertex L → Axis → ℤ) (hLift : ConsistentBondLift (readBondSupport C) sheets) :
    componentZeroWinding C ∧ (C.card < L → ∃ B : ShortBox L, covers B C) := by
  let A := readBondSupport C
  have hLgl := component_edges_legal hs hC
  have hproj := readBondSupport_projects C hLgl
  have hEven : even (graph L) (edgeBits A) := (even_iff _).mpr (by
    rw [readBondSupport_eq_encoding C hLgl]
    exact component_closed s (fillable_sector_geometry hs).2 C hC)
  have cycle : edgeBits A ∈ cycles (graph L) A := by
    refine ⟨hEven,?_⟩
    intro e he
    simp [edgeBits,he]
  have hw := supported_winding_eq_zero_of_consistent_lift hL A sheets hLift ⟨edgeBits A,cycle⟩
  constructor
  · intro j
    have hh := congrFun hw j
    change winding j (edgeEncoding (edgeBits A)) = 0 at hh
    rwa [readBondSupport_eq_encoding C hLgl] at hh
  · intro hSmall
    have hcard := congrArg Finset.card hproj
    rw [Finset.card_map] at hcard
    obtain ⟨a,hRoot⟩ := raw_component_has_bond_root s hs C hC
    obtain ⟨B,hB⟩ := shortBox_of_small_consistentLift hL A (hEven) (hcard.trans_lt hSmall)
      sheets hLift a hRoot
    exact ⟨B,hproj ▸ hB⟩

theorem raw_component_large_implies_bond_component_large (s : EC L) (hs : FillableSector s)
    (C : Finset (Edge (Fin L))) (hC : C ∈ allParts meet s.support) (hbig : L ≤ C.card) :
    LargeOccupiedComponent (readBondSupport s.support) := by
  obtain ⟨a,hRoot⟩ := raw_component_has_bond_root s hs C hC
  have hLegal := component_edges_legal hs hC
  have hcard := congrArg Finset.card (readBondSupport_projects C hLegal)
  rw [Finset.card_map] at hcard
  have hSub : readBondSupport C ⊆ readBondSupport s.support := by
    intro e he
    have hm := (mem_readBondSupport _ _).mp he
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hC
    exact (mem_readBondSupport _ _).mpr (Finset.mem_filter.mp hm).1
  refine ⟨a,?_⟩
  apply (hbig.trans_eq hcard.symm).trans
  apply Finset.card_le_card
  intro e he
  refine Finset.mem_filter.mpr ⟨hSub he,?_⟩
  exact ((componentOf_eq_iff_reach (graph L) (readBondSupport s.support) a ((graph L).src e)).mpr
    (reach_mono _ hSub (hRoot e he))).symm

theorem nativeSectorSupport_readBondSupport (s : Syndrome (L := L)) :
    nativeSectorSupport .z s = readBondSupport s.val.1.support ∧
      nativeSectorSupport .x s = readBondSupport s.val.2.support := by
  constructor
  · ext e
    rw [mem_readBondSupport,Finsupp.mem_support_iff]
    change e ∈ edgeSupport (fun b : Bond L => s.val.1 b.val) ↔ _
    exact mem_edgeSupport
  · ext e
    rw [mem_readBondSupport,Finsupp.mem_support_iff]
    change e ∈ edgeSupport (fun b : Bond L => s.val.2 b.val) ↔ _
    exact mem_edgeSupport

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionR1BComponentBridge

-- P1 SOURCE PaperA.NativeProtectionStationary block
/-
module

public import PaperA.NativeAllDecoder

/-! The native Pauli evolution started at any section with a Gibbs
syndrome marginal preserves that marginal, including the prescribed
thermal source and its auxiliary filling shifts. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped BigOperators Classical Matrix Matrix.Norms.Operator
open Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

def warmPairExpectation (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (origin : Syndrome (L := L) → PauliClass L) (t : ℝ)
    (f : Syndrome (L := L) → PauliClass L → ℝ) : ℝ :=
  ∑ s, syndromeGibbsWeight wX wZ s * evolve (generator hL wX wZ r) t (f s) (origin s)

theorem warmPairExpectation_final (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (origin : Syndrome (L := L) → PauliClass L) (t : ℝ) (g : PauliClass L → ℝ) :
    warmPairExpectation hL wX wZ r origin t (fun _ x => g x) =
      ∑ x, warmLaw hL wX wZ r origin t x * g x := by
  simp only [warmPairExpectation,warmLaw,evolve,Matrix.mulVec,dotProduct,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem warmPairExpectation_initial (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (origin : Syndrome (L := L) → PauliClass L) (t : ℝ) (g : Syndrome (L := L) → ℝ) :
    warmPairExpectation hL wX wZ r origin t (fun s _ => g s) =
      ∑ s, syndromeGibbsWeight wX wZ s * g s := by
  unfold warmPairExpectation
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  let Q := generator hL wX wZ r
  have hrow : (∑ x, NormedSpace.exp (t • Q) (origin s) x) = 1 := by
    simpa only [evolve, Matrix.mulVec,dotProduct,mul_one] using
      evolve_of_mulVec_zero Q (fun _ => 1) (generator_mulVec_one hL wX wZ r) t (origin s)
  change (∑ x, NormedSpace.exp (t • Q) (origin s) x * g s) = g s
  rw [← Finset.sum_mul,hrow,one_mul]

theorem warmPairExpectation_mono (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (origin : Syndrome (L := L) → PauliClass L) (t : ℝ) (ht : 0 ≤ t)
    {f g : Syndrome (L := L) → PauliClass L → ℝ} (h : ∀ s x, f s x ≤ g s x) :
    warmPairExpectation hL wX wZ r origin t f ≤ warmPairExpectation hL wX wZ r origin t g := by
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ ((syndromeGibbsLaw wX wZ).weight_nonneg s)
  simp only [evolve,Matrix.mulVec,dotProduct]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h s x) ((kernel_probability hL wX wZ r hr t ht (origin s)).1 x)

theorem warmPairExpectation_add (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (origin : Syndrome (L := L) → PauliClass L) (t : ℝ)
    (f g : Syndrome (L := L) → PauliClass L → ℝ) :
    warmPairExpectation hL wX wZ r origin t (fun s x => f s x + g s x) =
      warmPairExpectation hL wX wZ r origin t f + warmPairExpectation hL wX wZ r origin t g := by
  simp only [warmPairExpectation,evolve,Matrix.mulVec,dotProduct,Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

private theorem weighted_sum_constant_on_syndromes (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s)
    (f : PauliClass L → ℝ) (hf : ∀ x y, syndrome hL x = syndrome hL y → f x = f y) :
    (∑ x, weight hL wX wZ x * f x) = ∑ s, syndromeGibbsWeight wX wZ s * f (origin s) := by
  rw [← Finset.sum_fiberwise Finset.univ (syndrome hL) (fun x => weight hL wX wZ x * f x)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_subtype (p := fun x => syndrome hL x = s)
    (F := inferInstanceAs (Fintype (SyndromeFiber hL s))) _ (by simp)]
  simp_rw [fun x : SyndromeFiber hL s => hf x.val (origin s) (x.property.trans (ho s).symm)]
  rw [← Finset.sum_mul,weight_sum_fiber]

private theorem logicalAverage_syndrome_pullback (hL : 5 ≤ L) (g : Syndrome (L := L) → ℝ) :
    logicalAverage hL (fun x => g (syndrome hL x)) = fun x => g (syndrome hL x) := by
  funext x
  rw [logicalAverage_eq_fiber_average]
  have hcard : Fintype.card (SyndromeFiber hL (syndrome hL x)) = 4096 :=
    Nat.card_eq_fintype_card.symm.trans (syndromeFiber_card hL _)
  simp_rw [fun y : SyndromeFiber hL (syndrome hL x) => y.property,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcard]
  ring

/-- Exact stationarity of the syndrome marginal of the initially encoded
source. The class distribution inside a syndrome can evolve. -/
theorem warmPairExpectation_final_syndrome (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω)
    (origin : Syndrome (L := L) → PauliClass L) (ho : ∀ s, syndrome hL (origin s) = s)
    (t : ℝ) (g : Syndrome (L := L) → ℝ) :
    warmPairExpectation hL wX wZ r origin t (fun _ x => g (syndrome hL x)) =
      ∑ s, syndromeGibbsWeight wX wZ s * g s := by
  let Q := generator hL wX wZ r
  let f (x : PauliClass L) := g (syndrome hL x)
  have he : logicalAverage hL (evolve Q t f) = evolve Q t f := by
    rw [logicalAverage_evolve, show logicalAverage hL f = f from logicalAverage_syndrome_pullback hL g]
  have hConst (x y : PauliClass L) (hxy : syndrome hL x = syndrome hL y) :
      evolve Q t f x = evolve Q t f y := by
    rw [← congrFun he x, ← congrFun he y]
    exact logicalAverage_eq_of_syndrome_eq hL _ x y hxy
  change (∑ s, syndromeGibbsWeight wX wZ s * evolve Q t f (origin s)) = _
  rw [← weighted_sum_constant_on_syndromes hL wX wZ origin ho _ hConst]
  calc
    _ = ∑ y, weight hL wX wZ y * f y := by
      simp only [evolve, Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, Q, weight_stationary hL wX wZ r hkms t]
    _ = _ := by
      rw [weighted_sum_constant_on_syndromes hL wX wZ origin ho f (fun x y h => congrArg g h)]
      simp only [f,ho]

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionStationary

-- P1 SOURCE PaperA.NativeXiOrderedCertificate block
/-
module

public import PaperA.NativeLowTemperatureLifetime
public import PaperA.IsingXiNativeMemory
public import PaperA.GibbsRegionalOrderedBath

/-! The correlation-length certificate is selected in the strict
subcritical regime. The remaining operational input is the good-set
bad-mass bound for the actual native channel. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section

open scoped ENNReal Matrix
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.CompletePauliLift PaperA.DiamondNorm PaperA.LowTemperature PaperA.Targets
open PaperA.GibbsRegional

theorem ordered_cube_first_crossing_costs {w x₀ : ℝ}
    (hw : 0 < w) (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling)
    (hx₀ : 0 < x₀) (lower : x₀ ≤ Real.exp (-w)) :
    let decay := regional_ordered_decay hw cold
    let ξ := nativeCorrelationLength hw decay
    let cert := nativeFirstCrossing hw hx₀ lower decay
    let R := radiusParameter cert.radius
    let α := cubeCoefficient (Real.exp (-w)) cert.radius
    let lam := isingDecay α R
    (R : ℝ) ≤ 136*scale ξ ∧
      (startingSize cert.radius : ℝ) ≤ 550*scale ξ ∧
      Real.log 2/(136*scale ξ) ≤ lam ∧ lam ≤ Real.log (2/x₀)/(R : ℝ) ∧
      Torus.orderedConstant α lam ≤ constant x₀*scale ξ^3 := by
  intro decay ξ cert R α lam
  have pos : 0 < ξ := (canonicalFreeIsingLimit (Real.exp_pos (-w))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) decay).correlationLength_pos
  obtain ⟨hl,hu⟩ := first_crossing_decay_bounds pos hx₀ cert
  exact ⟨cert.R_bound,cert.L_bound,hl,hu,first_crossing_prefactor_bound pos hx₀ cert⟩

variable {L : ℕ} [NeZero L]

def nativeXiPhysicalError (hL : 5 ≤ L) (F : NativeLowTemperatureData hL) (w t : ℝ) : ℝ :=
  diamondNorm (nativeLowTemperatureEncoded hL F w t -
    thermalEncoder hL (canonicalR1BFullData hL) (fun _ => w) (fun _ => w) F.basis)

theorem native_xi_prescribed_lifetime_of_ordered_coupling_and_bad_mass (hL : 5 ≤ L)
    (F : NativeLowTemperatureData hL) {w x₀ ε : ℝ}
    (hw : 0 < w) (cold : Real.artanh (Real.exp (-w)) < plusCriticalCoupling)
    (hx₀ : 0 < x₀) (lower : x₀ ≤ Real.exp (-w)) (hε : 0 < ε)
    (size : startingSize (nativeFirstCrossing hw hx₀ lower (regional_ordered_decay hw cold)).radius ≤ L)
    (badMass : ∀ t ≥ 0,
      max (nativeXiPhysicalError hL F w t) (nativeLowTemperatureError hL F w .prescribed t) ≤
        min 2 (24*F.rates.gamma0*t*(L : ℝ)^4 *
          Torus.nativeBadMass (L := L) (fun _ => w) (fun _ => w) (Torus.orderedCutoff L))) :
    let ξ := nativeCorrelationLength hw (regional_ordered_decay hw cold)
    ENNReal.ofReal (ε/(constant x₀*F.rates.gamma0*scale ξ^3*(L : ℝ)^8) *
      Real.exp (memoryRate ξ*(L : ℝ))) ≤
        lifetime (nativeLowTemperatureError hL F w .prescribed) ε :=
  native_xi_prescribed_lifetime hw hx₀ lower (regional_ordered_decay hw cold) F.rates.gamma0_pos
    hε size (fun _ => w) (fun _ => w) (fun _ => le_rfl) (fun _ => le_rfl)
    (nativeXiPhysicalError hL F w) (nativeLowTemperatureError hL F w .prescribed) badMass

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.NativeXiOrderedCertificate

-- P1 SOURCE PaperA.RelayPaperStrictCold block
/-
module

public import PaperA.RelayLatticePlusSharpness
public import PaperA.RelayPaperColdEstimates

/-! The strict-cold temperature condition supplies the relay's
finite-set input through the plus-magnetization critical coupling. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open PaperA.Ising.FreeLatticeBox

def plusCriticalPenalty : ℝ := -Real.log (Real.tanh plusCriticalCoupling)

theorem latticeSharpnessInput_of_strict_cold_penalty {w : ℝ}
    (criticalPos : 0 < plusCriticalCoupling) (cold : plusCriticalPenalty < w) :
    0 < w ∧ LatticeSharpnessInput (Real.artanh (Real.exp (-w))) := by
  let x := Real.tanh plusCriticalCoupling
  have xPos : 0 < x := by
    change 0 < Real.tanh plusCriticalCoupling
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have xOne : x < 1 := Real.tanh_lt_one _
  have hw : 0 < w := (neg_pos.mpr (Real.log_neg xPos xOne)).trans cold
  have activity : Real.exp (-w) < x := by
    have h : -w < Real.log x := by change -Real.log x < w at cold; linarith
    exact (Real.exp_lt_exp.mpr h).trans_eq (Real.exp_log xPos)
  have interval : Real.exp (-w) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [Real.exp_pos (-w)],activity.trans xOne⟩
  have criticalInterval : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith,xOne⟩
  have hlt : Real.artanh (Real.exp (-w)) < plusCriticalCoupling := by
    simpa only [x,Real.artanh_tanh] using
      (Real.artanh_lt_artanh_iff interval criticalInterval).mpr activity
  exact ⟨hw,latticeSharpnessInput_of_strict_cold_coupling hw hlt⟩

end
end PaperA.Ising.Xi

namespace PaperA.Relay.Scan
noncomputable section
open PaperA.Ising.Xi PaperA.Relay.Tube

theorem relay_actual_global_slot_density_eventually_of_strict_cold {w α δ : ℝ}
    (criticalPos : 0 < plusCriticalCoupling) (cold : plusCriticalPenalty < w)
    (hα : 0 < α) (hδ : 0 < δ) (f : Directions) :
    ActualNativeGlobalDensity (latticeSharpnessInput_of_strict_cold_penalty criticalPos cold).1 α δ f :=
  relay_actual_global_slot_density_eventually_of_free_limit
    (latticeSharpnessInput_of_strict_cold_penalty criticalPos cold).1
    (freeLimitSubcriticalDecay_of_paper_sharpness
      (latticeSharpnessInput_of_strict_cold_penalty criticalPos cold).1
      (latticeSharpnessInput_of_strict_cold_penalty criticalPos cold).2) hα hδ f

end
end PaperA.Relay.Scan



-/
-- P1 END PaperA.RelayPaperStrictCold
