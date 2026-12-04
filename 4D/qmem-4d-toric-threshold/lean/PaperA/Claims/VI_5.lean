module

public import PaperA.NativeKMSSectorLoss
public import PaperA.ModifiedCouplingConjugation
public import PaperA.NativeDressedCouplingGeometry
public import PaperA.NativeRestrictedBath

/-!
# VI.5 · Loss with a hot or critical sector under KMS rates

Paper label: kms:thm:sector.

Checked Lean declarations:
- `PaperA.NativeKMSSectorRows.native_paper_kms_sectorwise_loss`
- `PaperA.NativeCheckAlgebra.native_dressed_coupling_conjugation_eq`
- `PaperA.NativeCheckAlgebra.native_dressed_x_coupling_support`
- `PaperA.NativeCheckAlgebra.native_dressed_z_coupling_support`
- `PaperA.NativeCheckAlgebra.primalEdgeXSupport_card_six`
- `PaperA.NativeCheckAlgebra.dualEdgeZSupport_card_six`
- `PaperA.NativeCheckAlgebra.native_x_coupling_has_five_face_representative`
- `PaperA.NativeCheckAlgebra.native_z_coupling_has_five_face_representative`
- `PaperA.NativeCheckAlgebra.native_thermal_encoder_commutes_check`
- `PaperA.NativeDavies.native_removed_zero_one_orientation_trace_fixed`
- `PaperA.NativeCheckAlgebra.native_removed_zero_one_orientation_fixed_logical_qubit`
- `PaperA.NativeCheckAlgebra.native_thermal_dressed_conjugation_eq`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.NativeKMSPairChain block
/-
module

public import PaperA.PairChainSurvival
public import PaperA.NativeSectorWarmLaw

/-! The killed pair chain for unequal sector penalties and frequency-aggregated
single-face rates. Its local agreement event is independent of the two
positive sector penalties, while its jumps and killing use the actual rates. -/

@[expose] public section
namespace PaperA.NativeKMSPairChain
noncomputable section

open scoped Classical Matrix
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LocalAgreement
open PaperA.NativeDavies PaperA.PairChainSurvival PaperA.SurvivalGeometry

variable {L : ℕ} [NeZero L]

theorem bohrDrop_mixed_eq_homogeneous (hL : 5 ≤ L) (wX wZ : ℝ)
    (a : SingleFaceLabel L) (s : Syndrome (L := L)) :
    let w := if a.kind = .z then wX else wZ
    bohrDrop hL (fun _ => wX) (fun _ => wZ) a s =
      bohrDrop hL (fun _ => w) (fun _ => w) a s := by
  cases hk : a.kind
  · have fixed : (updateSyndrome hL a s).val.1 = s.val.1 := by
      change (s.val + singleFaceSyndromeDelta hL a).1 = s.val.1
      simp [singleFaceSyndromeDelta, hk]
    simp only [reduceCtorEq, ite_false, bohrDrop, syndromeEnergy, fixed]
    ring
  · have fixed : (updateSyndrome hL a s).val.2 = s.val.2 := by
      change (s.val + singleFaceSyndromeDelta hL a).2 = s.val.2
      simp [singleFaceSyndromeDelta, hk]
    simp only [ite_true, bohrDrop, syndromeEnergy, fixed]
    ring

theorem mixed_agreement_iff_unit (hL : 5 ≤ L) {wX wZ : ℝ} (hX : 0 < wX) (hZ : 0 < wZ)
    (a : SingleFaceLabel L) (s d : Syndrome (L := L)) :
    bohrDrop hL (fun _ => wX) (fun _ => wZ) a s =
      bohrDrop hL (fun _ => wX) (fun _ => wZ) a (addSyndromes s d) ↔
      agrees hL 1 a s d := by
  let w := if a.kind = .z then wX else wZ
  have hw : 0 < w := by dsimp [w]; split_ifs <;> assumption
  have eqv (x : Syndrome (L := L)) :
      bohrDrop hL (fun _ => wX) (fun _ => wZ) a x =
        bohrDrop hL (fun _ => w) (fun _ => w) a x :=
    bohrDrop_mixed_eq_homogeneous hL wX wZ a x
  rw [eqv s, eqv (addSyndromes s d), agrees]
  simp only [bohrDrop_eq_localCount, one_mul]
  exact ⟨mul_left_cancel₀ hw.ne', congrArg (fun x : ℝ => w * x)⟩

def realizedRate (hL : 5 ≤ L) (wX wZ : ℝ) (r : SingleFaceKMSRates (L := L))
    (s : Syndrome (L := L)) (a : SingleFaceLabel L) : ℝ :=
  r.rate a (bohrDrop hL (fun _ => wX) (fun _ => wZ) a s)

def jumpRate (hL : 5 ≤ L) (wX wZ : ℝ) (r : SingleFaceKMSRates (L := L))
    (d s : Syndrome (L := L)) (a : SingleFaceLabel L) : ℝ :=
  if agrees hL 1 a s d then realizedRate hL wX wZ r s a else 0

def killingRate (hL : 5 ≤ L) (wX wZ : ℝ) (r : SingleFaceKMSRates (L := L))
    (d s : Syndrome (L := L)) (a : SingleFaceLabel L) : ℝ :=
  if agrees hL 1 a s d then 0 else
    (realizedRate hL wX wZ r s a + realizedRate hL wX wZ r (addSyndromes s d) a) / 2

def killing (hL : 5 ≤ L) (wX wZ : ℝ) (r : SingleFaceKMSRates (L := L))
    (d s : Syndrome (L := L)) : ℝ :=
  ∑ a, killingRate hL wX wZ r d s a

def RealizedRateFloor (hL : 5 ≤ L) (wX wZ : ℝ) (r : SingleFaceKMSRates (L := L)) (g : ℝ) : Prop :=
  ∀ s a, g ≤ realizedRate hL wX wZ r s a

private theorem heatBathRate_zero_one_le {u γ g : ℝ} (hg : 0 < g) (hu : 0 ≤ u)
    (hRatio : γ ≤ u * g) {j : ℕ} (hj : j ≤ 1) :
    heatBathRate u γ j ≤ g := by
  have hj' : (j : ℝ) ≤ 1 := by exact_mod_cast hj
  have ex : u ≤ Real.exp (u * (4 - 2 * (j : ℝ))) := by
    have := Real.add_one_le_exp (u * (4 - 2 * (j : ℝ)))
    nlinarith only [this, mul_nonneg hu (sub_nonneg.mpr hj'), hu]
  rw [heatBathRate, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right ex hg.le
  linarith only [hRatio, this, hg]

theorem mean_eq_jump_add_killing (hL : 5 ≤ L) {wX wZ : ℝ} (hX : 0 < wX) (hZ : 0 < wZ)
    (r : SingleFaceKMSRates (L := L)) (d s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    (realizedRate hL wX wZ r s a + realizedRate hL wX wZ r (addSyndromes s d) a) / 2 =
      jumpRate hL wX wZ r d s a + killingRate hL wX wZ r d s a := by
  by_cases ha : agrees hL 1 a s d
  · have same := congrArg (r.rate a) ((mixed_agreement_iff_unit hL hX hZ a s d).2 ha)
    unfold jumpRate killingRate realizedRate
    rw [ite_eq_left ha, ite_eq_left ha, ← same]
    ring
  · simp [jumpRate, killingRate, ha]

/-- The parameter u supplies uniform scalar bounds for the generic local survival
lemma whenever the cap-to-floor ratio is at most u. -/
def nativePairModel (hL : 5 ≤ L) {wX wZ g u : ℝ} (hg : 0 < g) (hu : 0 ≤ u)
    (r : SingleFaceKMSRates (L := L)) (hRatio : r.gamma0 ≤ u * g)
    (floor : RealizedRateFloor hL wX wZ r g) (d : Syndrome (L := L)) :
    PaperA.PairSurvivalModel.LocalModel (Syndrome (L := L)) (SingleFaceLabel L)
      (Finset (Check (L := L))) u r.gamma0 where
  observe a s := syndromeChecks s ∩ couplingChecks hL a
  move := updateSyndrome hL
  neighbors := nativeNeighbors hL
  agrees a s := agrees hL 1 a s d
  jump := jumpRate hL wX wZ r d
  killing := killing hL wX wZ r d
  agreement_local a s s' eq := agrees_congr hL 1 zero_lt_one a s d s' d eq rfl
  move_local a b s s' eq := native_restrict_update_congr hL a b s s' eq
  move_outside a b s ha := native_restrict_update_of_not_mem_neighbors hL a b s ha
  neighbors_card := nativeNeighbors_card_le hL
  jump_nonneg s a := by
    unfold jumpRate realizedRate
    split
    · exact r.rate_nonneg _ _
    · exact le_rfl
  jump_le s a := by
    unfold jumpRate realizedRate
    split
    · exact r.rate_cap _ _
    · exact r.gamma0_pos.le
  jump_ge s a ha := by
    rw [jumpRate, ite_eq_left ha, show r.gamma0 * gw u = heatBathRate u r.gamma0 0 by
      simp [gw, heatBathRate, div_eq_mul_inv, mul_comm 4 u]]
    exact (heatBathRate_zero_one_le hg hu hRatio (by decide : 0 ≤ 1)).trans (floor s a)
  killing_nonneg s := by
    unfold killing
    apply Finset.sum_nonneg
    intro a _
    unfold killingRate realizedRate
    split
    · exact le_rfl
    · exact div_nonneg (add_nonneg (r.rate_nonneg _ _) (r.rate_nonneg _ _)) (by norm_num)
  killing_ge s b hb := by
    have h₀ := heatBathRate_zero_one_le hg hu hRatio (by decide : 0 ≤ 1)
    have h₁ := heatBathRate_zero_one_le hg hu hRatio (by decide : 1 ≤ 1)
    have cancel : kw u r.gamma0 * r.gamma0 =
        (heatBathRate u r.gamma0 0 + heatBathRate u r.gamma0 1) / 2 := by
      unfold kw
      field_simp [r.gamma0_pos.ne']
    have sufficient : g ≤ killingRate hL wX wZ r d s b := by
      rw [killingRate, ite_eq_right hb]
      linarith only [floor s b, floor (addSyndromes s d) b]
    rw [cancel]
    apply (show (heatBathRate u r.gamma0 0 + heatBathRate u r.gamma0 1) / 2 ≤ g by
      linarith only [h₀, h₁]).trans
    apply sufficient.trans
    unfold killing
    apply Finset.single_le_sum _ (Finset.mem_univ b)
    intro a _
    unfold killingRate realizedRate
    split
    · exact le_rfl
    · exact div_nonneg (add_nonneg (r.rate_nonneg _ _) (r.rate_nonneg _ _)) (by norm_num)

theorem native_kms_pair_survival (hL : 5 ≤ L) {wX wZ g u : ℝ} (hg : 0 < g) (hu : 0 ≤ u)
    (r : SingleFaceKMSRates (L := L)) (hRatio : r.gamma0 ≤ u * g)
    (floor : RealizedRateFloor hL wX wZ r g) (d : Syndrome (L := L)) (hd : d ≠ zeroSyndrome)
    (t : ℝ) (ht : 0 ≤ t) (s : Syndrome (L := L)) :
    PaperA.PairSurvivalModel.survive (nativePairModel hL hg hu r hRatio floor d) t s ≤
      (1 - qw u r.gamma0) ^ Nat.floor (20 * r.gamma0 * t) := by
  apply (PaperA.PairSurvivalModel.uniformSurvival (nativePairModel hL hg hu r hRatio floor d)
    r.gamma0_pos ?_).2 t ht s
  intro s' hagree
  obtain ⟨a, b, _, hdisagree, hcard⟩ :=
    native_exists_update_creating_disagreement hL 1 zero_lt_one s' d hd hagree
  exact ⟨a, b, hdisagree, hcard⟩

end
end PaperA.NativeKMSPairChain

-/
-- P1 END PaperA.NativeKMSPairChain

-- P1 SOURCE PaperA.NativeKMSSectorLoss block
/-
module

public import PaperA.NativeKMSPairChain
public import PaperA.SyndromeCoherence
public import PaperA.GibbsRegionalExponentialFlow
public import PaperA.NativeKMSSectorPinching
public import PaperA.CoherenceTime

section NativeKMSCoherence

/-! The off-diagonal diamond estimate for the actual complete-frequency
generator, with two fixed penalties and general capped KMS rates. -/

@[expose] public section
namespace PaperA.NativeKMSPairChain
noncomputable section

open scoped Classical Kronecker Matrix Matrix.Norms.Operator
open PaperA.Cubical PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LocalAgreement PaperA.SyndromeSectors
open PaperA.DiamondNorm PaperA.TraceNorm PaperA.SyndromeCoherence PaperA.NativeSyndromeCount
open PaperA.FiniteBlockMajorant PaperA.PairSurvivalModel PaperA.PairChainSurvival PaperA.GibbsRegional

variable {L : ℕ} [NeZero L]

theorem amplify_nativeDaviesLinear {R : Type*} [Fintype R] [DecidableEq R]
    (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (HLS : NativeOperator L)
    (r : SingleFaceLabel L → ℝ → ℝ) :
    amplify R (nativeDaviesLinear hL wX wZ HLS r) =
      referenceDaviesLinear hL wX wZ HLS r := by
  apply amplify_eq_of_kronecker
  intro X Y
  rw [referenceDaviesLinear_apply, nativeDaviesLinear_apply, referenceDaviesGenerator_kronecker]

theorem amplify_nativeEvolution {R : Type*} [Fintype R] [DecidableEq R]
    (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ) (HLS : NativeOperator L)
    (r : SingleFaceLabel L → ℝ → ℝ) (t : ℝ) :
    amplify R (PaperA.CompletePauliLift.nativeEvolution hL wX wZ r HLS t) =
      linearExponential (referenceDaviesLinear hL wX wZ HLS r) t := by
  change amplify R (linearExponential (nativeDaviesLinear hL wX wZ HLS r) t) = _
  rw [amplify_linearExponential, amplify_nativeDaviesLinear]

private theorem reference_pairBlock_action {R : Type*} [Fintype R] [DecidableEq R]
    (hL : 5 ≤ L) {wX wZ : ℝ} (hX : 0 < wX) (hZ : 0 < wZ)
    (r : SingleFaceKMSRates (L := L)) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS) :
    ∃ (phase : Syndrome (L := L) → Syndrome (L := L) → ℝ),
      ∀ (d s : Syndrome (L := L)) (Y : RefOperator L R),
      referenceProjector R hL s * Y * referenceProjector R hL (addSyndromes s d) = Y →
        referenceDaviesGenerator hL (fun _ => wX) (fun _ => wZ) HLS r.rate Y =
          (∑ a : SingleFaceLabel L, (jumpRate hL wX wZ r d s a : ℂ) •
            (referenceCoupling R a * Y * (referenceCoupling R a)ᴴ)) -
          (((((∑ a, jumpRate hL wX wZ r d s a) + killing hL wX wZ r d s : ℝ) : ℂ)) +
            Complex.I * (phase d s : ℂ)) • Y := by
  obtain ⟨h, _, block, _⟩ :=
    daviesBlockReduction (R := R) hL (fun _ => wX) (fun _ => wZ) HLS ha hs r.rate
  let energy (s : Syndrome (L := L)) := syndromeEnergy (fun _ => wX) (fun _ => wZ) s + h s
  refine ⟨fun d s => energy s - energy (addSyndromes s d), fun d s Y hY => ?_⟩
  rw [block s (addSyndromes s d) Y hY]
  unfold syndromeBlockAction
  dsimp only [energy]
  rw [Finset.sum_sub_distrib]
  have jump_eq (a : SingleFaceLabel L) :
      (if bohrDrop hL (fun _ => wX) (fun _ => wZ) a s =
          bohrDrop hL (fun _ => wX) (fun _ => wZ) a (addSyndromes s d) then
        (r.rate a (bohrDrop hL (fun _ => wX) (fun _ => wZ) a s) : ℂ) •
          (referenceCoupling R a * Y * (referenceCoupling R a)ᴴ) else 0) =
        (jumpRate hL wX wZ r d s a : ℂ) • (referenceCoupling R a * Y * (referenceCoupling R a)ᴴ) := by
    have eq := mixed_agreement_iff_unit hL hX hZ a s d
    by_cases ha' : agrees hL 1 a s d
    · rw [ite_eq_left (eq.mpr ha'), jumpRate, ite_eq_left ha']
      rfl
    · rw [ite_eq_right (fun k => ha' (eq.mp k)), jumpRate, ite_eq_right ha']
      simp
  simp_rw [jump_eq]
  have mean_eq (a : SingleFaceLabel L) :
      (r.rate a (bohrDrop hL (fun _ => wX) (fun _ => wZ) a s) +
        r.rate a (bohrDrop hL (fun _ => wX) (fun _ => wZ) a (addSyndromes s d))) / 2 =
        jumpRate hL wX wZ r d s a + killingRate hL wX wZ r d s a :=
    mean_eq_jump_add_killing hL hX hZ r d s a
  simp_rw [mean_eq]
  simp only [killing, ← Finset.sum_add_distrib, Complex.ofReal_sum,
    ← Finset.sum_smul, add_smul, neg_mul, neg_smul]
  abel

theorem reference_kms_evolution_pairBlock {R : Type*} [Fintype R] [DecidableEq R]
    (hL : 5 ≤ L) {wX wZ g u : ℝ} (hX : 0 < wX) (hZ : 0 < wZ) (hg : 0 < g) (hu : 0 ≤ u)
    (r : SingleFaceKMSRates (L := L)) (hRatio : r.gamma0 ≤ u * g)
    (floor : RealizedRateFloor hL wX wZ r g) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (d s : Syndrome (L := L)) (t : ℝ) (ht : 0 ≤ t) (Y : RefOperator L R)
    (hl : referenceProjector R hL s * Y = Y)
    (hr : Y * referenceProjector R hL (addSyndromes s d) = Y) :
    traceNorm (linearExponential (referenceDaviesLinear hL (fun _ => wX) (fun _ => wZ) HLS r.rate) t Y) ≤
      survive (nativePairModel hL hg hu r hRatio floor d) t s * traceNorm Y := by
  obtain ⟨phase, action⟩ := reference_pairBlock_action (R := R) hL hX hZ r HLS ha hs
  let inBlock (s : Syndrome (L := L)) (X : RefOperator L R) :=
    referenceProjector R hL s * X = X ∧
      X * referenceProjector R hL (addSyndromes s d) = X
  let jump (_ : Syndrome (L := L)) (a : SingleFaceLabel L) (X : RefOperator L R) :=
    referenceCoupling R a * X * (referenceCoupling R a)ᴴ
  have moveBound (s : Syndrome (L := L)) (a : SingleFaceLabel L) (X : RefOperator L R)
      (hX : inBlock s X) :
      inBlock (updateSyndrome hL a s) (jump s a X) ∧ traceNorm (jump s a X) ≤ traceNorm X := by
    refine ⟨PaperA.PairChain.referenceCoupling_pairBlock hL a d s X hX.1 hX.2, ?_⟩
    let U : Matrix.unitaryGroup _ ℂ :=
      ⟨referenceCoupling R a, Matrix.mem_unitaryGroup_iff'.mpr (referenceCoupling_unitary a)⟩
    exact (traceNorm_unitary_conj U X).le
  let M := nativePairModel hL hg hu r hRatio floor d
  let loss (s : Syndrome (L := L)) := (∑ a, M.jump s a) + M.killing s
  let G := referenceDaviesLinear (R := R) hL (fun _ => wX) (fun _ => wZ) HLS r.rate
  have generator_action (s : Syndrome (L := L)) (X : RefOperator L R) (hX : inBlock s X) :
      matrixEndOfLinear G X = (∑ a, (M.jump s a : ℂ) • jump s a X) -
        ((loss s : ℂ) + Complex.I * (phase d s : ℂ)) • X := by
    change G X = _
    rw [referenceDaviesLinear_apply]
    exact action d s X (by rw [hX.1, hX.2])
  have majorized := exponential_majorized (fun s a => updateSyndrome hL a s) M.jump
    loss (phase d) (matrixEndOfLinear G) inBlock jump M.jump_nonneg moveBound generator_action
    t ht s Y ⟨hl, hr⟩
  have survive_eq : survive M t s =
      exponentialRowSum (rowGenerator (fun s a => updateSyndrome hL a s) M.jump loss) t s := by
    simp [survive, generator, exponentialRowSum, PaperA.FiniteChainEvolution.evolve,
      Matrix.mulVec, dotProduct, M, loss, nativePairModel]
  change traceNorm ((NormedSpace.exp ((t : ℂ) • matrixEndOfLinear G)) Y) ≤
    survive M t s * traceNorm Y
  rw [survive_eq]
  exact majorized.2

private theorem pinching_amplify {R : Type*} [Fintype R] [DecidableEq R]
    (hL : 5 ≤ L) :
    amplify R (pinchingMap (nativeSyndromeProjector hL)) =
      pinchingMap (referenceProjector R hL) := by
  apply amplify_eq_of_kronecker
  intro A B
  change pinchingMap (referenceProjector R hL) (A ⊗ₖ B) = _
  rw [pinchingMap_apply, pinchingMap_apply]
  exact syndromePinching_kronecker hL A B

theorem native_kms_coherence_decay (hL : 5 ≤ L) {wX wZ g u : ℝ}
    (hX : 0 < wX) (hZ : 0 < wZ) (hg : 0 < g) (hu : 0 ≤ u)
    (r : SingleFaceKMSRates (L := L)) (hRatio : r.gamma0 ≤ u * g)
    (floor : RealizedRateFloor hL wX wZ r g) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS) (t : ℝ) (ht : 0 ≤ t) :
    diamondNorm ((PaperA.CompletePauliLift.nativeEvolution hL (fun _ => wX) (fun _ => wZ) r.rate HLS t).comp
      (LinearMap.id - pinchingMap (nativeSyndromeProjector hL))) ≤
      ((2 ^ (6 * L ^ 4 - 6) - 1 : ℕ) : ℝ) * (1 - qw u r.gamma0) ^ Nat.floor (20 * r.gamma0 * t) := by
  let Ds := (Finset.univ : Finset (Syndrome (L := L))).erase zeroSyndrome
  let c := (1 - qw u r.gamma0) ^ Nat.floor (20 * r.gamma0 * t)
  have hc : 0 ≤ c := pow_nonneg (sub_nonneg.mpr (qw_bounds u r.gamma0 r.gamma0_pos).2.le) _
  apply diamondNorm_le
  intro n Y hY
  let E := linearExponential
    (referenceDaviesLinear (R := Fin n) hL (fun _ => wX) (fun _ => wZ) HLS r.rate) t
  have off : Y - pinchingMap (referenceProjector (Fin n) hL) Y =
      ∑ d ∈ Ds, sectorProjection hL d Y := by
    rw [pinchingMap_apply]
    have h := Finset.sum_erase_add (Finset.univ : Finset (Syndrome (L := L)))
      (fun d => sectorProjection hL d Y) (Finset.mem_univ zeroSyndrome)
    rw [sectorProjection_sum, sectorProjection_zero] at h
    exact sub_eq_of_eq_add h.symm
  have idAmp : amplify (Fin n) (LinearMap.id : NativeOperator L →ₗ[ℂ] NativeOperator L) Y = Y := by
    ext i j
    rfl
  rw [amplify_comp, amplify_nativeEvolution, LinearMap.comp_apply, amplify_sub, LinearMap.sub_apply,
    idAmp, pinching_amplify, off]
  change traceNorm (E (∑ d ∈ Ds, sectorProjection hL d Y)) ≤ _
  rw [map_sum]
  have component (d : Syndrome (L := L)) (hd : d ∈ Ds) :
      traceNorm (E (sectorProjection hL d Y)) ≤ c * traceNorm Y := by
    let M := nativePairModel hL hg hu r hRatio floor d
    refine PaperA.PairChain.sector_majorant_of_blockBounds hL d E Y (survive M t) c hc
      (fun s => native_kms_pair_survival hL hg hu r hRatio floor d (Finset.mem_erase.mp hd).1 t ht s) ?_
    intro s
    exact reference_kms_evolution_pairBlock hL hX hZ hg hu r hRatio floor HLS ha hs d s t ht _
      (block_fixed hL s (addSyndromes s d) Y).1 (block_fixed hL s (addSyndromes s d) Y).2
  calc
    _ ≤ ∑ d ∈ Ds, traceNorm (E (sectorProjection hL d Y)) := traceNorm_sum_le _ _
    _ ≤ ∑ d ∈ Ds, c := Finset.sum_le_sum fun d hd =>
      (component d hd).trans ((mul_le_mul_of_nonneg_left hY hc).trans_eq (mul_one _))
    _ = _ := by
      have count : Ds.card = 2 ^ (6 * L ^ 4 - 6) - 1 := by
        dsimp only [Ds]
        rw [Finset.card_erase_of_mem (Finset.mem_univ zeroSyndrome), Finset.card_univ, nativeSyndrome_card hL]
      rw [Finset.sum_const, nsmul_eq_mul, count]

end
end PaperA.NativeKMSPairChain

end
end NativeKMSCoherence

section NativeKMSSectorComparison

/-! The diagonal row bound and the syndrome-coherence bound combine into
one diamond estimate for the actual physical KMS channel. -/

@[expose] public section
namespace PaperA.NativeKMSSectorRows
noncomputable section

open scoped Classical ComplexOrder Kronecker Matrix Matrix.Norms.Operator
open PaperA.Cubical PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeSyndromeResolution
open PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics PaperA.NativeDavies
open PaperA.CompletePauliLift PaperA.PauliBlockChannel PaperA.PauliDiamondNorm
open PaperA.PauliQuotient PaperA.DiagonalPauliComparison PaperA.LogicalSubcode
open PaperA.QuantumChannels PaperA.MeasurePrepare PaperA.DiamondNorm PaperA.DiamondBounds
open PaperA.NativeKMSPairChain PaperA.SyndromeCoherence PaperA.SyndromeSectors
open PaperA.SyndromeTraceNorm PaperA.TraceNorm PaperA.RecoveryComparison
open PaperA.EntanglementWitness

variable {L : ℕ} [NeZero L]

private theorem isometry_conj_traceNorm_ge {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (U : Matrix J I ℂ) (hU : Uᴴ * U = 1) (A : Matrix I I ℂ) :
    traceNorm A ≤ traceNorm (U * A * Uᴴ) := by
  obtain ⟨W, hW, hpair⟩ := exists_contraction_tracePairing A
  let P := U * Uᴴ
  let T := U * W * Uᴴ
  have Pstar : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have Psq : P * P = P := by
    change (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have pcomp : (1 - P).PosSemidef := by
    have eq : (1 - P)ᴴ * (1 - P) = 1 - P := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Pstar, Psq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [← eq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have gram : Tᴴ * T = U * (Wᴴ * W) * Uᴴ := by
    simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have defect : 1 - Tᴴ * T = (1 - P) + U * (1 - Wᴴ * W) * Uᴴ := by
    rw [gram]
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  have hT : IsContraction T := by
    unfold IsContraction at hW ⊢
    rw [defect]
    exact pcomp.add (hW.mul_mul_conjTranspose_same U)
  have tr : tracePairing T (U * A * Uᴴ) = tracePairing W A := by
    unfold tracePairing
    congr 1
    have eq : Tᴴ * (U * A * Uᴴ) = U * (Wᴴ * A) * Uᴴ := by
      simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    rw [eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [← hpair, ← tr]
  exact tracePairing_le_traceNorm _ _ hT

private theorem channel_of_trace_and_eb {I : Type*} [Fintype I]
    (M : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (traceM : ∀ X, Matrix.trace (M X) = Matrix.trace X)
    (eb : IsEntanglementBreaking M) : IsChannel M := by
  refine ⟨traceM, fun d Y hY => ?_⟩
  by_cases zero : Y = 0
  · rw [zero, map_zero]
    exact .zero
  obtain ⟨m, hm, eq⟩ := (RCLike.nonneg_iff_exists_ofReal (K := ℂ)).mp hY.trace_nonneg
  change (m : ℂ) = Matrix.trace Y at eq
  have mne : m ≠ 0 := by
    intro hz
    exact zero (hY.trace_eq_zero_iff.mp (by simpa only [hz, Complex.ofReal_zero] using eq.symm))
  let Z := ((m⁻¹ : ℝ) : ℂ) • Y
  have hZ : Z.PosSemidef := hY.smul (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hm))
  have zTrace : Matrix.trace Z = 1 := by
    dsimp only [Z]
    rw [Matrix.trace_smul, smul_eq_mul, ← eq, ← Complex.ofReal_mul,
      inv_mul_cancel₀ mne, Complex.ofReal_one]
  have back : (m : ℂ) • Z = Y := by
    dsimp only [Z]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ mne, Complex.ofReal_one, one_smul]
  rw [← back, map_smul]
  exact (separable_posSemidef (eb d Z hZ zTrace)).smul (RCLike.ofReal_nonneg.mpr hm)

def NativeSectorLossAt (hL : 5 ≤ L) (wX wZ : ℝ) (r : SingleFaceKMSRates (L := L))
    (HLS : NativeOperator L) (t δ : ℝ) : Prop :=
  let T := nativeEvolution hL (fun _ => wX) (fun _ => wZ) r.rate HLS t
  (∃ M, IsChannel M ∧ IsEntanglementBreaking M ∧ diamondNorm (T - M) ≤ δ) ∧
  ∀ m : ℕ, 2 ≤ m →
    ∀ (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] NativeOperator L), IsChannel E →
      ∀ (D : NativeOperator L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ), IsChannel D →
        2 * (1 - (m : ℝ)⁻¹) - δ ≤ diamondNorm (D.comp (T.comp E) - LinearMap.id)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
/-- A bound for the uniform sector row and for the off-diagonal evolution
suffices for a physical entanglement-breaking comparison. -/
theorem native_sector_loss_of_row_and_coherence (hL : 5 ≤ L) (wX wZ : ℝ)
    (r : SingleFaceKMSRates (L := L)) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS) (t : ℝ) (ht : 0 ≤ t)
    (k : PauliKind) {dRow dCoh : ℝ}
    (rows : ∀ x : PauliClass L,
      let row := fun y => NormedSpace.exp (t • generator hL (fun _ => wX) (fun _ => wZ) r.rate) x y
      (∑ y, |row y - rowSectorAverage hL k row y|) ≤ dRow)
    (coherence : diamondNorm ((nativeEvolution hL (fun _ => wX) (fun _ => wZ) r.rate HLS t).comp
      (LinearMap.id - pinchingMap (nativeSyndromeProjector hL))) ≤ dCoh) :
    NativeSectorLossAt hL wX wZ r HLS t (dRow + dCoh) := by
  obtain ⟨V, hV, hCode⟩ := exists_nativeCodeIsometry hL
  let T := nativeEvolution hL (fun _ => wX) (fun _ => wZ) r.rate HLS t
  let x (s : Syndrome (L := L)) := correctionOrigin hL (canonicalR1BFullData hL) s
  let U (s : Syndrome (L := L)) := blockEmbedding hL V (x s)
  let W := sectorDiagonalBasis hL k V
  let B (s : Syndrome (L := L)) := U s * W
  let P (p : Syndrome (L := L) × MessageBits) := basisProjector (B p.1) p.2
  let σ (p : Syndrome (L := L) × MessageBits) := T (P p)
  let M := measurePrepare P σ
  have hT : IsChannel T := nativeEvolution_isChannel hL _ _ r.rate r.rate_nonneg HLS hs ht
  have hU (s) : (U s)ᴴ * U s = 1 := blockEmbedding_isometry hL V hV (x s)
  have image (s) : U s * (U s)ᴴ = nativeSyndromeProjector hL s :=
    (blockEmbedding_mul_adjoint hL V hV hCode (x s)).trans (congrArg (nativeSyndromeProjector hL)
      (syndrome_correctionOrigin hL (canonicalR1BFullData hL) s))
  have hW := sectorDiagonalBasis_unitary hL k V hV hCode
  have hB (s) : (B s)ᴴ * B s = 1 := by
    change (U s * W)ᴴ * (U s * W) = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U s)ᴴ, hU,
      Matrix.one_mul]
    exact hW.1
  have allP : ∑ p, P p = 1 := by
    rw [Fintype.sum_prod_type]
    have local_sum (s) : (∑ a, P (s, a)) = nativeSyndromeProjector hL s := by
      change ∑ a, basisProjector (B s) a = _
      rw [basisProjector_sum]
      change U s * W * (U s * W)ᴴ = _
      have hW' : W * Wᴴ = 1 := hW.2
      calc
        _ = U s * (W * Wᴴ) * (U s)ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hW', Matrix.mul_one, image]
    simp_rw [local_sum]
    exact nativeSyndromeProjectors_complete hL
  have hP (p) : (P p)ᴴ = P p := basisProjector_selfAdjoint _ _
  have hPP (p) : P p * P p = P p := basisProjector_idempotent _ (hB p.1) _
  have σpos (p) : (σ p).PosSemidef := hT.posSemidef (basisProjector_posSemidef _ _)
  have σtrace (p) : Matrix.trace (σ p) = 1 := (hT.1 _).trans (basisProjector_trace _ (hB p.1) _)
  have hM : IsEntanglementBreaking M := measurePrepare_entanglementBreaking P σ hP hPP allP σpos σtrace
  let K (s : Syndrome (L := L)) := sandwich (U s)ᴴ
  let G (s : Syndrome (L := L)) := T.comp (blockChannel hL V (x s))
  let F (s : Syndrome (L := L)) := G s - (G s).comp (sectorTwirl hL k V)
  have compare_apply (X : NativeOperator L) : M X = ∑ s, G s (sectorTwirl hL k V (K s X)) := by
    unfold M
    rw [measurePrepare_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    have eq : blockChannel hL V (x s) (sectorTwirl hL k V (K s X)) =
        ∑ a, Matrix.trace (P (s,a) * X) • P (s,a) :=
      blockChannel_twirl_eq_basisProjectors hL k V hV hCode (x s) X
    change (∑ a, Matrix.trace (P (s,a) * X) • T (P (s,a))) =
      T (blockChannel hL V (x s) (sectorTwirl hL k V (K s X)))
    rw [eq, map_sum]
    simp only [map_smul]
  let Q := pinchingMap (nativeSyndromeProjector hL)
  have diagonal : T.comp Q - M = ∑ s, (F s).comp (K s) := by
    apply LinearMap.ext
    intro X
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, Q, pinchingMap_apply,
      map_sum, compare_apply, F, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    have flatten : (blockChannel hL V (x s)).comp (K s) =
        sandwich (nativeSyndromeProjector hL s) := by
      change (sandwich (U s)).comp (sandwich (U s)ᴴ) = _
      rw [sandwich_comp, image]
    have same := LinearMap.congr_fun flatten X
    change T (nativeSyndromeProjector hL s * X * nativeSyndromeProjector hL s) -
      G s (sectorTwirl hL k V (K s X)) =
      T (blockChannel hL V (x s) (K s X)) - G s (sectorTwirl hL k V (K s X))
    change blockChannel hL V (x s) (K s X) =
      nativeSyndromeProjector hL s * X * (nativeSyndromeProjector hL s)ᴴ at same
    rw [nativeSyndromeProjector_selfAdjoint hL s] at same
    rw [same]
  have diagonal_bound : diamondNorm (T.comp Q - M) ≤ dRow := by
    have budget : 0 ≤ dRow :=
      (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (rows (x zeroSyndrome))
    apply diamondNorm_le
    intro d Y hY
    have compressed (s) : traceNorm (amplify (Fin d) (K s) Y) ≤
        traceNorm (referenceProjector (Fin d) hL s * Y * referenceProjector (Fin d) hL s) := by
      let S := U s ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
      let Z := amplify (Fin d) (K s) Y
      have iso : Sᴴ * S = 1 := reference_isometry _ (hU s)
      have proj : S * Sᴴ = referenceProjector (Fin d) hL s := by
        simp only [S, referenceProjector, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, image, Matrix.one_mul]
      have hZ : Z = Sᴴ * Y * S := by
        change amplify (Fin d) (sandwich (U s)ᴴ) Y = _
        rw [amplify_sandwich]
        simp only [S, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          sandwich, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_conjTranspose]
      have back : S * Z * Sᴴ =
          referenceProjector (Fin d) hL s * Y * referenceProjector (Fin d) hL s := by
        rw [hZ, ← proj]
        simp only [Matrix.mul_assoc]
      rw [← back]
      exact isometry_conj_traceNorm_ge S iso Z
    have signed (s : Syndrome (L := L)) :
        ∀ X : Matrix (Fin 64 × Fin d) (Fin 64 × Fin d) ℂ,
          traceNorm (amplify (Fin d) (F s) X) ≤ dRow * traceNorm X := by
      intro X
      let row := fun y => NormedSpace.exp (t • generator hL (fun _ => wX) (fun _ => wZ) r.rate) (x s) y
      have eq : F s = ∑ y,
          ((row y - rowSectorAverage hL k row y : ℝ) : ℂ) • blockChannel hL V y := by
        change G s - (G s).comp (sectorTwirl hL k V) = _
        rw [show (G s).comp (sectorTwirl hL k V) =
            ∑ y, (rowSectorAverage hL k row y : ℂ) • blockChannel hL V y from
          averagedEvolution_blockChannel hL k _ _ r.rate HLS ha hs V hV hCode t (x s)]
        rw [show G s = ∑ y, (row y : ℂ) • blockChannel hL V y from
          nativeEvolution_comp_blockChannel hL _ _ r.rate HLS ha hs V hCode t (x s)]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro y _
        rw [Complex.ofReal_sub]
        exact (sub_smul (row y : ℂ) (rowSectorAverage hL k row y : ℂ) (blockChannel hL V y)).symm
      rw [eq]
      exact (traceNorm_amplify_signed_blockChannel_le hL V hV _ X).trans
        (mul_le_mul_of_nonneg_right (rows (x s)) (traceNorm_nonneg X))
    have sum_blocks : (∑ s, traceNorm
        (referenceProjector (Fin d) hL s * Y * referenceProjector (Fin d) hL s)) ≤ traceNorm Y := by
      simpa only [addSyndromes_zero] using
        referenceSyndromeBlockTraceNorm_le hL zeroSyndrome Y
    rw [diagonal, amplify_sum_apply]
    calc
      _ ≤ ∑ s, traceNorm (amplify (Fin d) ((F s).comp (K s)) Y) := traceNorm_sum_le _ _
      _ ≤ ∑ s, dRow * traceNorm
          (referenceProjector (Fin d) hL s * Y * referenceProjector (Fin d) hL s) := by
        apply Finset.sum_le_sum
        intro s _
        rw [amplify_comp, LinearMap.comp_apply]
        exact (signed s _).trans (mul_le_mul_of_nonneg_left (compressed s) budget)
      _ ≤ dRow := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right budget (sum_blocks.trans hY)
  have split : T - M = (T.comp Q - M) + T.comp (LinearMap.id - Q) := by
    apply LinearMap.ext
    intro X
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub]
    abel
  have bound : diamondNorm (T - M) ≤ dRow + dCoh := by
    rw [split]
    exact (diamondNorm_add_le _ _).trans (add_le_add diagonal_bound coherence)
  exact ⟨⟨M, channel_of_trace_and_eb M (measurePrepare_trace P σ allP σtrace) hM, hM, bound⟩,
    fun m hm E hE D hD => recovery_error_ge_of_measurePrepare m (by omega) T hT
      P σ hP hPP allP σpos σtrace E hE D hD _ bound⟩

end
end PaperA.NativeKMSSectorRows

end
end NativeKMSSectorComparison

section NativeKMSSectorLoss

/-! The two physical deadlines in VI.5. The constants are selected
before the system size, bath, coherent shift, and tolerance. -/

@[expose] public section
namespace PaperA.NativeKMSSectorRows
noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator Topology
open Filter PaperA.Cubical PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.ThermalFrameBridge
open PaperA.CompletePauliLift PaperA.LogicalFiber PaperA.PauliQuotient
open PaperA.PauliGibbs PaperA.PauliFiberDecay PaperA.PauliSlabScan PaperA.PauliCommonDeadline
open PaperA.PauliSourceBound PaperA.NativeCellGap PaperA.Ising PaperA.Ising.Xi PaperA.Relay
open PaperA.Relay.Tube PaperA.NativeCriticalEncoding PaperA.NativeKMSPairChain
open PaperA.LocalAgreement PaperA.PairChainSurvival PaperA.CoherenceTime
open PaperA.DiamondNorm PaperA.SyndromeCoherence

variable {L : ℕ} [NeZero L]

private theorem qw_fixed_clock (u γ : ℝ) (hγ : 0 < γ) : qw u γ = qw u 1 := by
  have rate (j : ℕ) : heatBathRate u γ j = γ * heatBathRate u 1 j := by
    unfold heatBathRate
    rw [mul_one_div]
  have changeClock : kw u γ = kw u 1 := by
    unfold kw
    rw [rate 0, rate 1, ← mul_add, mul_comm 2 γ, mul_div_mul_left _ _ hγ.ne', mul_one]
  simp only [qw, changeClock]

private theorem coherence_envelope_lt (L : ℕ) (u γ η t : ℝ)
    (hγ : 0 < γ) (hη0 : 0 < η) (hη1 : η < 1)
    (ht : coherenceTime L u γ η ≤ t) :
    ((2 ^ (6 * L ^ 4 - 6) - 1 : ℕ) : ℝ) * (1 - qw u γ) ^ Nat.floor (20 * γ * t) < η := by
  let q := qw u γ
  let A : ℝ := 6 * (L : ℝ)^4 * Real.log 2
  let B : ℝ := Real.log (1 / η)
  let n := Nat.floor (20 * γ * t)
  obtain ⟨hq0, hq1⟩ := qw_bounds u γ hγ
  have hB : 0 < B := Real.log_pos ((lt_div_iff₀ hη0).mpr (by linarith))
  have countdown : A + B < q * (n : ℝ) := by
    have window := (div_le_iff₀ (show 0 < 20 * γ by positivity)).mp ht
    have next : 20 * γ * t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    change 1 + (A + B) / q ≤ t * (20 * γ) at window
    rw [mul_comm t] at window
    have h := (div_lt_iff₀ hq0).mp (show (A + B) / q < (n : ℝ) by linarith)
    simpa only [mul_comm] using h
  have count : ((2 ^ (6 * L ^ 4 - 6) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (6 * L ^ 4) := by
    have h : (2 : ℕ) ^ (6 * L ^ 4 - 6) - 1 ≤ 2 ^ (6 * L ^ 4) :=
      (Nat.sub_le _ _).trans (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (Nat.sub_le _ _))
    exact_mod_cast h
  have power : (1 - q) ^ n ≤ Real.exp (-q * (n : ℝ)) := by
    calc
      _ ≤ Real.exp (-q) ^ n :=
        pow_le_pow_left₀ (sub_nonneg.mpr hq1.le) (Real.one_sub_le_exp_neg q) n
      _ = _ := by rw [← Real.exp_nat_mul, mul_comm]
  have expA : (2 : ℝ) ^ (6 * L ^ 4) = Real.exp A := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    simp [A]
  have expB : Real.exp (-B) = η := by
    dsimp [B]
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / η)]
    simp
  calc
    _ ≤ (2 : ℝ) ^ (6 * L ^ 4) * (1 - q) ^ n :=
      mul_le_mul_of_nonneg_right count (pow_nonneg (sub_nonneg.mpr hq1.le) _)
    _ ≤ Real.exp A * Real.exp (-q * (n : ℝ)) := by
      rw [expA]
      exact mul_le_mul_of_nonneg_left power (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm
    _ < Real.exp (-B) := Real.exp_lt_exp.mpr (by linarith only [countdown])
    _ = η := expB

private theorem floor_le_cap (hL : 5 ≤ L) (wX wZ g : ℝ) (r : SingleFaceKMSRates (L := L))
    (floor : RealizedRateFloor hL wX wZ r g) : g ≤ r.gamma0 := by
  have haveLabels : 0 < Fintype.card (SingleFaceLabel L) := by
    rw [native_singleFaceLabel_card hL]
    positivity
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp haveLabels
  exact (floor zeroSyndrome a).trans (r.rate_cap _ _)

private theorem constant_scaled_le {w A S : ℝ} (hS : 1 ≤ S) :
    commonDeadlineConstant w (A*S) ≤ commonDeadlineConstant w A * S := by
  unfold commonDeadlineConstant
  apply max_le
  · calc
      _ = (2 * A * (Real.log 4095 / 2 + 4 * Real.log (1 + Real.exp w) + 1)) * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · have right_nonneg : 0 ≤ (1 + (6 * Real.log 2 + 1) / qw w 1) / 20 := by
      positivity [(qw_bounds w 1 zero_lt_one).1]
    exact (le_mul_of_one_le_right right_nonneg hS).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

private def sectorDeadlineConstant (w u A : ℝ) : ℝ :=
  max (commonDeadlineConstant w A) (commonDeadlineConstant u A)

private theorem sectorDeadlineConstant_pos (w u A : ℝ) : 0 < sectorDeadlineConstant w u A := by
  have pos : 0 < (1 + (6 * Real.log 2 + 1) / qw w 1) / 20 := by
    positivity [(qw_bounds w 1 zero_lt_one).1]
  exact pos.trans_le ((le_max_right _ _).trans (le_max_left _ _))

private theorem native_sector_loss_from_scaled_gap (hL : 5 ≤ L) {wX wZ g u A S : ℝ}
    (hX : 0 < wX) (hZ : 0 < wZ) (hg : 0 < g) (hu : 0 ≤ u) (hA : 0 < A) (hS : 1 ≤ S)
    (k : PauliKind) (r : SingleFaceKMSRates (L := L)) (hRatio : r.gamma0 ≤ u * g)
    (floor : RealizedRateFloor hL wX wZ r g)
    (gap : let w := if k = .z then wX else wZ
      ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
        (g / (2 * A * S)) * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w g f)
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    {δ t : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (ht : let w := if k = .z then wX else wZ
      sectorDeadlineConstant w u A * g⁻¹ * S * ((L : ℝ)^4 + Real.log (2 / δ)) ≤ t) :
    NativeSectorLossAt hL wX wZ r HLS t δ := by
  let w := if k = .z then wX else wZ
  let C := sectorDeadlineConstant w u A
  let P := (L : ℝ)^4 + Real.log (2 / δ)
  let η := δ / 2
  let A' := A * S
  have η0 : 0 < η := by dsimp [η]; positivity
  have η1 : η < 1 := by dsimp [η]; linarith
  have hLog : 0 < Real.log (2 / δ) := Real.log_pos ((lt_div_iff₀ hδ).2 (by simpa using (by linarith : δ < 2)))
  have ht0 : 0 ≤ t := (show 0 ≤ C * g⁻¹ * S * P by dsimp [P]; positivity [sectorDeadlineConstant_pos w u A]).trans ht
  have hA' : 0 < A' := by dsimp [A']; positivity
  have size : 0 < L := by omega
  have comparison (v : ℝ) (h : commonDeadlineConstant v A ≤ C) :
      commonDeadline L v g A' 0 δ ≤ t := by
    calc
      _ ≤ commonDeadlineConstant v A' * g⁻¹ * P := by
        simpa only [Real.rpow_zero, mul_one, P] using
          commonDeadline_le_polynomial L size v g A' 0 δ hg hA' le_rfl hδ hδ₁
      _ ≤ (C*S) * g⁻¹ * P := by
        have c := (constant_scaled_le hS (w := v) (A := A)).trans
          (mul_le_mul_of_nonneg_right h (by linarith))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (inv_nonneg.mpr hg.le))
          (by dsimp [P]; positivity)
      _ = C * g⁻¹ * S * P := by ring
      _ ≤ t := ht
  have diag := (le_max_left _ _).trans (comparison w (le_max_left _ _))
  have coh := (le_max_right _ _).trans (comparison u (le_max_right _ _))
  have cohtime : coherenceTime L u r.gamma0 η ≤ coherenceTime L u g η := by
    unfold coherenceTime
    rw [qw_fixed_clock u _ r.gamma0_pos, qw_fixed_clock u _ hg]
    have logEta : 0 < Real.log (1 / η) := Real.log_pos ((lt_div_iff₀ η0).2 (by simpa using η1))
    have cap := floor_le_cap hL wX wZ g r floor
    exact div_le_div_of_nonneg_left (by positivity [(qw_bounds u 1 zero_lt_one).1])
      (by positivity) (mul_le_mul_of_nonneg_left cap (by norm_num))
  have row_bound (x : PauliClass L) :
      let row := fun y => NormedSpace.exp (t • generator hL (fun _ => wX) (fun _ => wZ) r.rate) x y
      (∑ y, |row y - rowSectorAverage hL k row y|) ≤ η := by
    have gap_eq : polynomialFiberGap L g A' 0 = g / (2*A*S) := by
      rw [polynomialFiberGap, Real.rpow_zero, mul_one]
      dsimp [A']
      ring
    have estimate := native_sector_row_le_of_reference_gap hL hX hZ hg r floor k
      (g / (2*A*S)) gap t ht0 x
    rw [← gap_eq] at estimate
    exact estimate.trans (diagonalEnvelope_le_of_deadline L size w g A' 0 η hg hA' η0 t diag)
  have coherence := (native_kms_coherence_decay hL hX hZ hg hu r hRatio floor HLS ha hs t ht0).trans
    (coherence_envelope_lt L u r.gamma0 η t r.gamma0_pos η0 η1 (cohtime.trans coh)).le
  simpa only [show η + η = δ by dsimp [η]; ring] using
    native_sector_loss_of_row_and_coherence hL wX wZ r HLS ha hs t ht0 k row_bound coherence

private theorem deadline_log_le {L : ℕ} (hL : 1 ≤ (L : ℝ)) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) :
    (L : ℝ)^4 + Real.log (2 / δ) ≤ 2 * (L : ℝ)^4 * (1 + Real.log (1 / δ)) := by
  let P := (L : ℝ)^4
  let U := Real.log (1 / δ)
  have oneP : 1 ≤ P := one_le_pow₀ hL
  have hU : 0 ≤ U := (Real.log_pos ((lt_div_iff₀ hδ).2 (by simpa using hδ₁))).le
  have log2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hδ.ne']
  change P + (Real.log 2 - Real.log δ) ≤ 2 * P * (1 + U)
  have identity : U = -Real.log δ := by dsimp [U]; rw [Real.log_div one_ne_zero hδ.ne', Real.log_one, zero_sub]
  nlinarith only [identity, oneP, log2, hU, mul_nonneg (sub_nonneg.mpr oneP) hU]

omit [NeZero L] in
theorem native_sector_loss_strict_hot {wX wZ u : ℝ} (hX : 0 < wX) (hZ : 0 < wZ)
    (hu : 1 ≤ u) (k : PauliKind) (hot : (if k = .z then wX else wZ) < plusCriticalPenalty) :
    ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ hN : 5 ≤ n,
      ∀ g > 0, ∀ (r : SingleFaceKMSRates (L := n)), r.gamma0 ≤ u*g →
        RealizedRateFloor hN wX wZ r g →
      ∀ (HLS : NativeOperator n), HLS ∈ nativeStabilizerAlgebra hN → HLSᴴ = HLS →
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ t ≥ C * g⁻¹ * (n : ℝ)^p * (1 + Real.log (1 / δ)),
        NativeSectorLossAt hN wX wZ r HLS t δ := by
  let w := if k = .z then wX else wZ
  have hw : 0 < w := by dsimp [w]; split_ifs <;> assumption
  obtain ⟨q, ell, rMin, c, _, L₀, hA, hp, estimate⟩ := native_strict_hot_heat_bath_fiber_gap hw hot
  let A := 2 * filmGammaConstant q w / cellCoercivityConstant w (4 * (ell+1)^2 * q^2)
  let p := filmGammaExponent q w c
  let D := sectorDeadlineConstant w u A
  have hD : 0 < D := sectorDeadlineConstant_pos _ _ _
  refine ⟨2*D, by positivity, p+4, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop L₀] with n hn nz hN g hg r hRatio floor HLS ha hs δ hδ hδ₁ t ht
  let S := (n : ℝ)^p
  have hSize : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hOne : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨_, fiber⟩ := estimate n hn
  refine native_sector_loss_from_scaled_gap hN hX hZ hg (by linarith : 0 ≤ u) hA
    (Real.one_le_rpow hOne hp : 1 ≤ S) k r hRatio floor ?_ HLS ha hs hδ hδ₁ ?_
  · dsimp only
    intro f hf
    change polynomialFiberGap n g A p * weightedNormSq hN (fun _ => w) (fun _ => w) f ≤
      dirichletForm hN (fun _ => w) (fun _ => w) (referenceRelayRates g hg).rate f
    exact (fiber g hg).1 f hf
  · calc
      _ ≤ D * g⁻¹ * S * (2 * (n : ℝ)^4 * (1 + Real.log (1 / δ))) :=
        mul_le_mul_of_nonneg_left (deadline_log_le hOne hδ hδ₁) (by positivity)
      _ = 2*D * g⁻¹ * (n : ℝ)^(p+4) * (1 + Real.log (1 / δ)) := by
        rw [Real.rpow_add hSize, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        dsimp only [S]
        ring
      _ ≤ t := ht

omit [NeZero L] in
theorem native_sector_loss_critical {wX wZ u : ℝ} (hX : 0 < wX) (hZ : 0 < wZ)
    (hu : 1 ≤ u) (k : PauliKind) (critical : (if k = .z then wX else wZ) = plusCriticalPenalty) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ hN : 5 ≤ n,
      ∀ g > 0, ∀ (r : SingleFaceKMSRates (L := n)), r.gamma0 ≤ u*g →
        RealizedRateFloor hN wX wZ r g →
      ∀ (HLS : NativeOperator n), HLS ∈ nativeStabilizerAlgebra hN → HLSᴴ = HLS →
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∀ t ≥ C * g⁻¹ * Real.exp (C * Real.sqrt ((n : ℝ) * Real.log n)) * (1 + Real.log (1 / δ)),
          NativeSectorLossAt hN wX wZ r HLS t δ := by
  let w := if k = .z then wX else wZ
  let A := (2 * gw w)⁻¹
  let B := 6*(20790+639*plusCriticalPenalty)
  let D := sectorDeadlineConstant w u A
  let C := max (2*D) (B+4)
  have hw : 0 < w := by dsimp [w]; split_ifs <;> assumption
  have hwGc : 0 < gw w := (gw_bounds w).1
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := sectorDeadlineConstant_pos _ _ _
  have hC : 0 < C := (by positivity : 0 < 2*D).trans_le (le_max_left _ _)
  have hwc : 0 < plusCriticalPenalty := nativeXiPaperPenalty_pos plusCriticalCoupling_pos
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [nativeLogicalFiberGap_ge_through_plusCriticalPenalty_eventually] with
    n estimate nz hN g hg r hRatio floor HLS ha hs δ hδ hδ₁ t ht
  let N := Real.sqrt ((n : ℝ) * Real.log n)
  let S := Real.exp (B * N)
  have hSize : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hOne : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have log_nonneg := Real.log_nonneg hOne
  have log_le : Real.log (n : ℝ) ≤ N := by
    have log_bound := Real.log_le_sub_one_of_pos hSize
    apply (Real.le_sqrt log_nonneg (by positivity)).mpr
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith only [log_bound]) log_nonneg
  have hPo : (n : ℝ)^4 ≤ Real.exp (4*N) := by
    have exp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left log_le (by norm_num : (0 : ℝ) ≤ 4))
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hSize] at exp
    exact exp
  have hS : 1 ≤ S := Real.one_le_exp_iff.mpr (by positivity)
  have hU : 0 < 1 + Real.log (1 / δ) := by
    have log := Real.log_pos ((lt_div_iff₀ hδ).2 (by simpa using hδ₁))
    linarith
  refine native_sector_loss_from_scaled_gap hN hX hZ hg (by linarith : 0 ≤ u) hA hS k r hRatio floor
    ?_ HLS ha hs hδ hδ₁ ?_
  · dsimp only
    intro f hf
    have lower : (referenceRateFloor w g * Real.exp (-(B*N))) ≤ nativeLogicalFiberGap hN w g :=
      estimate hN hw critical.le hg
    have gap_eq : g / (2*A*S) = referenceRateFloor w g * Real.exp (-(B*N)) := by
      rw [Real.exp_neg]
      dsimp only [A, S, referenceRateFloor]
      field_simp [hwGc.ne', (Real.exp_pos (B*N)).ne']
    rw [gap_eq]
    exact native_fiber_lower_mul_normSq_le hN w g _ hg.le lower f hf
  · calc
      _ ≤ D * g⁻¹ * S * (2 * (n : ℝ)^4 * (1 + Real.log (1 / δ))) :=
        mul_le_mul_of_nonneg_left (deadline_log_le hOne hδ hδ₁) (by positivity)
      _ ≤ D * g⁻¹ * S * (2 * Real.exp (4*N) * (1 + Real.log (1 / δ))) := by gcongr
      _ = (2*D) * g⁻¹ * Real.exp ((B+4)*N) * (1 + Real.log (1 / δ)) := by
        rw [add_mul, Real.exp_add]
        dsimp only [S]
        ring
      _ ≤ C * g⁻¹ * Real.exp (C*N) * (1 + Real.log (1 / δ)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ ≤ t := ht

omit [NeZero L] in
/-- VI.5 for the complete two-sector bath, including every Hermitian
stabilizer-algebra Lamb shift and all physical input states. -/
theorem native_paper_kms_sectorwise_loss {wX wZ u : ℝ} (hX : 0 < wX) (hZ : 0 < wZ)
    (hu : 1 ≤ u) :
    ((wX < plusCriticalPenalty ∨ wZ < plusCriticalPenalty) →
      ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ hN : 5 ≤ n,
        ∀ g > 0, ∀ (r : SingleFaceKMSRates (L := n)), r.gamma0 ≤ u*g →
          RealizedRateFloor hN wX wZ r g →
        ∀ (HLS : NativeOperator n), HLS ∈ nativeStabilizerAlgebra hN → HLSᴴ = HLS →
        ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ t ≥ C * g⁻¹ * (n : ℝ)^p * (1 + Real.log (1 / δ)),
          NativeSectorLossAt hN wX wZ r HLS t δ) ∧
    ((wX = plusCriticalPenalty ∨ wZ = plusCriticalPenalty) →
      ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ hN : 5 ≤ n,
        ∀ g > 0, ∀ (r : SingleFaceKMSRates (L := n)), r.gamma0 ≤ u*g →
          RealizedRateFloor hN wX wZ r g →
        ∀ (HLS : NativeOperator n), HLS ∈ nativeStabilizerAlgebra hN → HLSᴴ = HLS →
        ∀ δ : ℝ, 0 < δ → δ < 1 →
          ∀ t ≥ C * g⁻¹ * Real.exp (C * Real.sqrt ((n : ℝ) * Real.log n)) * (1 + Real.log (1 / δ)),
            NativeSectorLossAt hN wX wZ r HLS t δ) := by
  constructor
  · intro hot
    rcases hot with hot | hot
    · exact native_sector_loss_strict_hot hX hZ hu .z hot
    · exact native_sector_loss_strict_hot hX hZ hu .x hot
  · intro critical
    rcases critical with critical | critical
    · exact native_sector_loss_critical hX hZ hu .z critical
    · exact native_sector_loss_critical hX hZ hu .x critical

end
end PaperA.NativeKMSSectorRows

end
end NativeKMSSectorLoss
-/
-- P1 END PaperA.NativeKMSSectorLoss

-- P1 SOURCE PaperA.NativeKMSSectorPinching block
/-
module

public import PaperA.CompletePauliLift
public import PaperA.GibbsRegionalLindbladFlow
public import PaperA.CompletePauliFiberDecay
public import PaperA.PauliSourceBound
public import PaperA.NativeKMSPairChain
public import PaperA.NativeGroundDualMessages
public import PaperA.NativeStrictHotFiberGap
public import PaperA.NativeCriticalEncodingDeadline
public import PaperA.RelayChamberCriticalFiberGap
public import PaperA.NativeWarmSourceDefectDecay
public import PaperA.DiagonalPauliComparison
public import PaperA.LogicalSubcodeChannel

section NativeDaviesChannel

/-! Complete positivity and trace preservation of the actual
frequency-aggregated Davies semigroup. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section

open scoped Classical ComplexOrder Matrix
open PaperA.Cubical PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.QuantumChannels PaperA.GibbsRegional

variable {L : ℕ} [NeZero L]

private theorem dissipator_scale_sqrt {n : Type*} [Fintype n] (K X : Matrix n n ℂ)
    {s : ℝ} (hs : 0 ≤ s) :
    daviesDissipator ((Real.sqrt s : ℂ) • K) X = (s : ℂ) • daviesDissipator K X := by
  let c : ℂ := Real.sqrt s
  change daviesDissipator (c • K) X = _
  have star_c : star c = c := by simp [c]
  have cc : c * c = (s : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hs]
  simp only [daviesDissipator, Matrix.conjTranspose_smul, star_c,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, cc, smul_sub, smul_add]
  simp only [mul_comm (1 / 2 : ℂ) (s : ℂ)]

theorem nativeEvolution_isChannel (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (r : Rates L) (hr : ∀ a ω, 0 ≤ r a ω)
    (HLS : NativeOperator L) (hs : HLSᴴ = HLS) {t : ℝ} (ht : 0 ≤ t) :
    IsChannel (nativeEvolution hL wX wZ r HLS t) := by
  let J := Σ a : SingleFaceLabel L, {ω : ℝ // ω ∈ bohrFrequencies hL wX wZ a}
  let H := nativeHamiltonian hL wX wZ + HLS
  let S (i : J) : NativeOperator L :=
    ((Real.sqrt (r i.1 i.2.val) : ℝ) : ℂ) • nativeDaviesJump hL wX wZ i.1 i.2.val
  have Hstar : Hᴴ = H := by
    unfold H nativeHamiltonian
    simp [hs, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, stabilizerFactor,
      Matrix.conjTranspose_add, Matrix.conjTranspose_neg, nativeStabilizerCheck_selfAdjoint]
  have generator_eq : nativeDaviesLinear hL wX wZ HLS r =
      regionalGeneratorLinear H (fun _ : J => 0) S := by
    apply LinearMap.ext
    intro X
    rw [nativeDaviesLinear_apply, regionalGeneratorLinear_apply]
    unfold nativeDaviesGenerator generatorAction
    simp only [GibbsRegional.commutator, Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add]
    congr 1
    change (∑ a : SingleFaceLabel L, ∑ ω ∈ bohrFrequencies hL wX wZ a,
      (r a ω : ℂ) • daviesDissipator (nativeDaviesJump hL wX wZ a ω) X) =
        ∑ i : J, daviesDissipator (S i) X
    rw [show (∑ i : J, daviesDissipator (S i) X) =
        ∑ a : SingleFaceLabel L, ∑ ω : {ω : ℝ // ω ∈ bohrFrequencies hL wX wZ a},
          daviesDissipator (S ⟨a, ω⟩) X by exact Fintype.sum_sigma _]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_subtype (p := fun ω => ω ∈ bohrFrequencies hL wX wZ a)
      (bohrFrequencies hL wX wZ a) (fun _ => Iff.rfl)]
    apply Finset.sum_congr rfl
    intro ω _
    exact (dissipator_scale_sqrt (nativeDaviesJump hL wX wZ a ω.val) X (hr a ω.val)).symm
  change IsChannel (linearExponential (nativeDaviesLinear hL wX wZ HLS r) t)
  rw [generator_eq]
  exact regionalGeneratorLinear_exponential_isChannel H _ S Hstar (by simp) ht

end
end PaperA.CompletePauliLift

end
end NativeDaviesChannel

section NativeKMSPauliRows

/-! A complete KMS Pauli row, after subtracting its logical average at
each syndrome, decays at the logical-fiber rate of that generator. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliGibbs PaperA.LogicalFiber PaperA.PauliQuotient PaperA.PauliSourceBound
open PaperA.FiniteChainEvolution

variable {L : ℕ} [NeZero L]

private theorem homogeneous_pointMass_evolve (hL : 5 ≤ L) (w : ℝ) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (t : ℝ) (x y : PauliClass L) :
    evolve (generator hL (fun _ => w) (fun _ => w) r) t (pointMassDensity hL w x) y =
      NormedSpace.exp (t • generator hL (fun _ => w) (fun _ => w) r) x y /
        weight hL (fun _ => w) (fun _ => w) y := by
  let K := NormedSpace.exp (t • generator hL (fun _ => w) (fun _ => w) r)
  let ν := weight hL (fun _ => w) (fun _ => w)
  change (∑ z, K y z * pointMassDensity hL w x z) = K x y / ν y
  rw [Finset.sum_eq_single x]
  · have eq := kernel_detailedBalance hL (fun _ => w) (fun _ => w) r hkms t y x
    change ν y * K y x = ν x * K x y at eq
    simp only [pointMassDensity, ite_true]
    change K y x * (1 / ν x) = K x y / ν y
    have pos (z) : 0 < ν z := weight_pos hL (fun _ => w) (fun _ => w) z
    field_simp [(pos x).ne', (pos y).ne']
    linarith only [eq]
  · intro z _ hz
    simp [pointMassDensity, hz]
  · simp

private theorem homogeneous_logicalAverage_div_weight (hL : 5 ≤ L) (w : ℝ)
    (f : PauliClass L → ℝ) (y : PauliClass L) :
    logicalAverage hL (fun z => f z / weight hL (fun _ => w) (fun _ => w) z) y =
      logicalAverage hL f y / weight hL (fun _ => w) (fun _ => w) y := by
  rw [logicalAverage_eq_fiber_average, logicalAverage_eq_fiber_average]
  have hν (z : SyndromeFiber hL (syndrome hL y)) :
      weight hL (fun _ => w) (fun _ => w) z.val = weight hL (fun _ => w) (fun _ => w) y := by
    unfold weight
    rw [z.property]
  simp_rw [hν, div_eq_mul_inv, ← Finset.sum_mul, mul_assoc]

theorem homogeneous_kms_centered_row_l1_le (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w) (r : Rates L)
    (hkms : ∀ a ω, r a (-ω) = Real.exp (-ω) * r a ω) (gap : ℝ)
    (hgap : ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
      gap * weightedNormSq hL (fun _ => w) (fun _ => w) f ≤
        dirichletForm hL (fun _ => w) (fun _ => w) r f)
    (t : ℝ) (ht : 0 ≤ t) (x : PauliClass L) :
    let row := fun y => NormedSpace.exp (t • generator hL (fun _ => w) (fun _ => w) r) x y
    (∑ y, |row y - logicalAverage hL row y|) ≤ diagonalErrorEnvelope L w gap t := by
  let Q := generator hL (fun _ => w) (fun _ => w) r
  let ν := weight hL (fun _ => w) (fun _ => w)
  let row (y : PauliClass L) := NormedSpace.exp (t • Q) x y
  let f := pointMassDensity hL w x
  let u := evolve Q t (centeredPointMassDensity hL w x)
  have he : evolve Q t f = fun y => row y / ν y :=
    funext (homogeneous_pointMass_evolve hL w r hkms t x)
  have row_eq (y : PauliClass L) : row y - logicalAverage hL row y = ν y * u y := by
    have split : evolve Q t (f - logicalAverage hL f) =
        evolve Q t f - evolve Q t (logicalAverage hL f) := Matrix.mulVec_sub _ _ _
    change _ = ν y * evolve Q t (f - logicalAverage hL f) y
    rw [split, Pi.sub_apply, ← logicalAverage_evolve, he, homogeneous_logicalAverage_div_weight,
      ← sub_div, mul_div_cancel₀ _ (weight_pos hL (fun _ => w) (fun _ => w) y).ne']
  have hν (y) : 0 ≤ ν y := (weight_pos hL (fun _ => w) (fun _ => w) y).le
  have term (y) : Real.sqrt (ν y) * (Real.sqrt (ν y) * |u y|) = ν y * |u y| := by
    rw [← mul_assoc, Real.mul_self_sqrt (hν y)]
  have square (y) : (Real.sqrt (ν y) * |u y|)^2 = ν y * (u y)^2 := by
    rw [mul_pow, Real.sq_sqrt (hν y), sq_abs]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun y => Real.sqrt (ν y)) (fun y => Real.sqrt (ν y) * |u y|)
  simp only [term, Real.sq_sqrt (hν _), square, show (∑ y, ν y) = 1 from weight_sum hL _ _,
    Real.sqrt_one, one_mul] at cs
  have dec := weightedNormSq_evolve_le_of_gap hL (fun _ => w) (fun _ => w) r hkms gap hgap
    (centeredPointMassDensity hL w x) (logicalAverage_centeredPointMassDensity hL w x) t ht
  change (∑ y, ν y * (u y)^2) ≤ Real.exp (-(2 * gap * t)) *
    pauliWeightedNormSq hL w (centeredPointMassDensity hL w x) at dec
  rw [centeredPointMassDensity_normSq] at dec
  have he2 : Real.exp (-(2 * gap * t)) = Real.exp (-gap * t)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  change (∑ y, |row y - logicalAverage hL row y|) ≤ _
  simp_rw [row_eq, abs_mul, abs_of_nonneg (hν _)]
  refine cs.trans ((Real.sqrt_le_sqrt dec).trans ?_)
  rw [Real.sqrt_mul (Real.exp_nonneg _), he2, Real.sqrt_sq (Real.exp_nonneg _), mul_comm,
    diagonalErrorEnvelope]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have source := inv_syndromeGibbsWeight_le hL w hw (syndrome hL x)
  calc
    _ ≤ Real.sqrt (4095 * (1 + Real.exp w) ^ (8 * L ^ 4)) := by
      apply Real.sqrt_le_sqrt
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using source) (by norm_num)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4095),
        show 8 * L ^ 4 = (4 * L ^ 4) * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]

end
end PaperA.CompletePauliLift

end
end NativeKMSPauliRows

section NativeKMSSectorRows

/-! The row after averaging a single logical sector. Only the penalty and
the rates of that sector enter its diagonal relaxation estimate. -/

@[expose] public section
namespace PaperA.NativeKMSSectorRows
noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.CompletePauliLift
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.NativeKMSPairChain PaperA.PauliSourceBound
open PaperA.PauliGibbs PaperA.PauliFiberDecay
open PaperA.NativeCellGap PaperA.PauliSlabScan PaperA.NativeCriticalEncoding
open PaperA.Ising PaperA.Ising.Xi PaperA.PairChainSurvival PaperA.PauliCommonDeadline
open PaperA.Relay.Tube PaperA.Relay Filter

variable {L : ℕ} [NeZero L]

def sectorLogicalClass (hL : 5 ≤ L) (k : PauliKind) (a : MessageBits) : PauliClass L :=
  match k with
  | .z => ((sectorMessageKernel hL a).val, 0)
  | .x => (0, (sectorMessageKernel hL a).val)

theorem sectorLogicalClass_in_kernel (hL : 5 ≤ L) (k : PauliKind) (a : MessageBits) :
    sectorLogicalClass hL k a ∈ logicalKernel hL := by
  cases k <;> simp [sectorLogicalClass, logicalKernel, (sectorMessageKernel hL a).property]

def sectorAverage (hL : 5 ≤ L) (f : SectorClass L → ℝ) (x : SectorClass L) : ℝ :=
  (64 : ℝ)⁻¹ * ∑ a : MessageBits, f (x + (sectorMessageKernel hL a).val)

def rowSectorAverage (hL : 5 ≤ L) (k : PauliKind) (f : PauliClass L → ℝ) (x : PauliClass L) : ℝ :=
  (64 : ℝ)⁻¹ * ∑ a : MessageBits, f (x + sectorLogicalClass hL k a)

private theorem sectorAverage_sum (hL : 5 ≤ L) (f : SectorClass L → ℝ) :
    (∑ x, sectorAverage hL f x) = ∑ x, f x := by
  simp only [sectorAverage, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have sumAt (a : MessageBits) : (∑ x, f (x + (sectorMessageKernel hL a).val)) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (sectorMessageKernel hL a).val) f
  simp only [sumAt, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, messageBits_card]
  ring

theorem rowSectorAverage_sum (hL : 5 ≤ L) (k : PauliKind) (f : PauliClass L → ℝ) :
    (∑ x, rowSectorAverage hL k f x) = ∑ x, f x := by
  simp only [rowSectorAverage, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have sumAt (a : MessageBits) : (∑ x, f (x + sectorLogicalClass hL k a)) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (sectorLogicalClass hL k a)) f
  simp only [sumAt, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, messageBits_card]
  ring

theorem rowSectorAverage_nonneg (hL : 5 ≤ L) (k : PauliKind) {f : PauliClass L → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : PauliClass L) : 0 ≤ rowSectorAverage hL k f x := by
  unfold rowSectorAverage
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => hf _)

private theorem logicalAverage_product (hL : 5 ≤ L) (f g : SectorClass L → ℝ) (x : PauliClass L) :
    logicalAverage hL (fun y => f y.1 * g y.2) x = sectorAverage hL f x.1 * sectorAverage hL g x.2 := by
  simp only [logicalAverage, translate, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, LinearMap.funLeft_apply]
  rw [← Equiv.sum_comp (logicalKernelCoordinates hL).symm.toEquiv
    (fun a : logicalKernel hL => f (x + a.val).1 * g (x + a.val).2), Fintype.sum_prod_type]
  change ((4096 : ℝ)⁻¹) * (∑ a : MessageBits, ∑ b : MessageBits,
    f (x.1 + (sectorMessageKernel hL a).val) * g (x.2 + (sectorMessageKernel hL b).val)) = _
  simp only [sectorAverage, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem rowSectorAverage_product_z (hL : 5 ≤ L) (f g : SectorClass L → ℝ) (x : PauliClass L) :
    rowSectorAverage hL .z (fun y => f y.1 * g y.2) x = sectorAverage hL f x.1 * g x.2 := by
  simp [rowSectorAverage, sectorAverage, sectorLogicalClass, Prod.fst_add, Prod.snd_add,
    ← Finset.sum_mul, mul_assoc]

private theorem rowSectorAverage_product_x (hL : 5 ≤ L) (f g : SectorClass L → ℝ) (x : PauliClass L) :
    rowSectorAverage hL .x (fun y => f y.1 * g y.2) x = f x.1 * sectorAverage hL g x.2 := by
  simp [rowSectorAverage, sectorAverage, sectorLogicalClass, Prod.fst_add, Prod.snd_add,
    ← Finset.mul_sum, mul_left_comm]

private theorem sector_l1_le_homogeneous (hL : 5 ≤ L) (w : ℝ) (r : Rates L)
    (hr : ∀ a ω, 0 ≤ r a ω) (t : ℝ) (ht : 0 ≤ t) (k : PauliKind) (x : PauliClass L) :
    let p := fun y => NormedSpace.exp (t • sectorGenerator hL (fun _ => w) r k) (sectorProjection k x) y
    let row := fun y => NormedSpace.exp (t • generator hL (fun _ => w) (fun _ => w) r) x y
    (∑ y, |p y - sectorAverage hL p y|) ≤ ∑ y, |row y - logicalAverage hL row y| := by
  let f (y : SectorClass L) := NormedSpace.exp (t • sectorGenerator hL (fun _ => w) r .z) x.1 y
  let g (y : SectorClass L) := NormedSpace.exp (t • sectorGenerator hL (fun _ => w) r .x) x.2 y
  let row (y : PauliClass L) := NormedSpace.exp (t • generator hL (fun _ => w) (fun _ => w) r) x y
  have product : row = fun y => f y.1 * g y.2 := funext
    (kernel_eq_sector_product hL (fun _ => w) (fun _ => w) r t x)
  have fMass : ∑ y, f y = 1 := (sectorKernel_probability hL _ r .z hr t ht x.1).2
  have gMass : ∑ y, g y = 1 := (sectorKernel_probability hL _ r .x hr t ht x.2).2
  have marginal (p q : SectorClass L → ℝ) (a b : ℝ)
      (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1) :
      |a - b| ≤ ∑ y, |a * p y - b * q y| := by
    have eq : (∑ y, (a * p y - b * q y)) = a - b := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp, hq, mul_one, mul_one]
    rw [← eq]
    exact Finset.abs_sum_le_sum_abs _ _
  have size :
      (∑ y, |row y - logicalAverage hL row y|) =
        ∑ y : SectorClass L, ∑ z : SectorClass L,
          |f y * g z - sectorAverage hL f y * sectorAverage hL g z| := by
    rw [product, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    rw [logicalAverage_product]
  change _ ≤ ∑ y, |row y - logicalAverage hL row y|
  rw [size]
  cases k
  · change (∑ y, |g y - sectorAverage hL g y|) ≤ _
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun y _ => by
      simpa only [mul_comm _ (g y), mul_comm _ (sectorAverage hL g y)] using
        marginal f (sectorAverage hL f) (g y) (sectorAverage hL g y) fMass
          ((sectorAverage_sum hL f).trans fMass)
  · change (∑ y, |f y - sectorAverage hL f y|) ≤ _
    exact Finset.sum_le_sum fun y _ =>
      marginal g (sectorAverage hL g) (f y) (sectorAverage hL f y) gMass
        ((sectorAverage_sum hL g).trans gMass)

/-- Keep the physical rates in one chosen sector. The auxiliary rates in
the other sector are a heat bath, used only inside the homogeneous comparison. -/
def hybridRates (r : SingleFaceKMSRates (L := L)) (k : PauliKind) (g : ℝ) : Rates L :=
  fun a ω => if a.kind = k then r.rate a ω else g / (1 + Real.exp (-ω))

private theorem hybrid_sectorGenerator_eq (hL : 5 ≤ L) (w : ℝ)
    (r : SingleFaceKMSRates (L := L)) (k : PauliKind) (g : ℝ) :
    sectorGenerator hL (fun _ => w) (hybridRates r k g) k =
      sectorGenerator hL (fun _ => w) r.rate k := by
  ext x y
  simp only [sectorGenerator, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a.kind = k <;> simp [ha, sectorRate, hybridRates]

private theorem hybrid_form_ge_reference (hL : 5 ≤ L) (wX wZ g : ℝ)
    (r : SingleFaceKMSRates (L := L)) (k : PauliKind) (hg : 0 < g)
    (floor : RealizedRateFloor hL wX wZ r g) (f : PauliClass L → ℝ) :
    let w := if k = .z then wX else wZ
    pauliDirichletForm hL w g f ≤ dirichletForm hL (fun _ => w) (fun _ => w) (hybridRates r k g) f := by
  let w := if k = .z then wX else wZ
  change pauliDirichletForm hL w g f ≤ _
  apply attemptScaledHeatBathForm_le hL w g (hybridRates r k g)
  intro x a
  let s := syndrome hL x
  let ω := bohrDrop hL (fun _ => w) (fun _ => w) a s
  change g ≤ (if a.kind = k then r.rate a ω else g / (1 + Real.exp (-ω))) * (1 + Real.exp (-ω))
  split
  · rename_i hLabel
    have hω : bohrDrop hL (fun _ => wX) (fun _ => wZ) a s = ω := by
      simpa only [hLabel, w, ω] using bohrDrop_mixed_eq_homogeneous hL wX wZ a s
    have lower : g ≤ r.rate a ω := by
      have h := floor s a
      unfold realizedRate at h
      rwa [hω] at h
    exact lower.trans (le_mul_of_one_le_right (hg.le.trans lower) (by linarith [Real.exp_pos (-ω)]))
  · rw [div_mul_cancel₀ _ (by positivity : 1 + Real.exp (-ω) ≠ 0)]

theorem native_sector_row_le_of_reference_gap (hL : 5 ≤ L) {wX wZ g : ℝ}
    (hX : 0 < wX) (hZ : 0 < wZ) (hg : 0 < g)
    (r : SingleFaceKMSRates (L := L)) (floor : RealizedRateFloor hL wX wZ r g) (k : PauliKind)
    (gap : ℝ)
    (hgap : let w := if k = .z then wX else wZ
      ∀ f : PauliClass L → ℝ, logicalAverage hL f = 0 →
        gap * pauliWeightedNormSq hL w f ≤ pauliDirichletForm hL w g f)
    (t : ℝ) (ht : 0 ≤ t) (x : PauliClass L) :
    let w := if k = .z then wX else wZ
    let row := fun y => NormedSpace.exp (t • generator hL (fun _ => wX) (fun _ => wZ) r.rate) x y
    (∑ y, |row y - rowSectorAverage hL k row y|) ≤ diagonalErrorEnvelope L w gap t := by
  let w := if k = .z then wX else wZ
  let u := hybridRates r k g
  have hw : 0 < w := by dsimp [w]; split_ifs <;> assumption
  have hu : ∀ a ω, 0 ≤ u a ω := by
    intro a ω
    unfold u hybridRates
    split
    · exact r.rate_nonneg _ _
    · positivity
  have kms : ∀ a ω, u a (-ω) = Real.exp (-ω) * u a ω := by
    intro a ω
    let ref := referenceRelayRates (L := L) g hg
    by_cases ha : a.kind = k
    · simpa only [u, hybridRates, ite_eq_left ha] using r.kms a ω
    · dsimp only [u, hybridRates]
      rw [ite_eq_right ha, ite_eq_right ha]
      exact ref.kms a ω
  have form (f : PauliClass L → ℝ) (hf : logicalAverage hL f = 0) :
      gap * weightedNormSq hL (fun _ => w) (fun _ => w) f ≤
        dirichletForm hL (fun _ => w) (fun _ => w) u f :=
    (hgap f hf).trans (hybrid_form_ge_reference hL wX wZ g r k hg floor f)
  have full := homogeneous_kms_centered_row_l1_le hL w hw.le u kms gap form t ht x
  have marginal := (sector_l1_le_homogeneous hL w u hu t ht k x).trans full
  change (∑ y, |NormedSpace.exp (t • sectorGenerator hL (fun _ => w) u k) (sectorProjection k x) y -
    sectorAverage hL (NormedSpace.exp (t • sectorGenerator hL (fun _ => w) u k) (sectorProjection k x)) y|) ≤
      diagonalErrorEnvelope L w gap t at marginal
  rw [show sectorGenerator hL (fun _ => w) u k = sectorGenerator hL (fun _ => w) r.rate k from
    hybrid_sectorGenerator_eq hL w r k g] at marginal
  let f (y : SectorClass L) := NormedSpace.exp (t • sectorGenerator hL (fun _ => wX) r.rate .z) x.1 y
  let q (y : SectorClass L) := NormedSpace.exp (t • sectorGenerator hL (fun _ => wZ) r.rate .x) x.2 y
  have fProb := sectorKernel_probability hL (fun _ => wX) r.rate .z r.rate_nonneg t ht x.1
  have qProb := sectorKernel_probability hL (fun _ => wZ) r.rate .x r.rate_nonneg t ht x.2
  have fAbs : (∑ y, |f y|) = 1 := by
    have nonneg (y) : 0 ≤ f y := fProb.1 y
    simp only [abs_of_nonneg (nonneg _)]
    exact fProb.2
  have qAbs : (∑ y, |q y|) = 1 := by
    have nonneg (y) : 0 ≤ q y := qProb.1 y
    simp only [abs_of_nonneg (nonneg _)]
    exact qProb.2
  change (∑ y, |_ - rowSectorAverage hL k _ y|) ≤ diagonalErrorEnvelope L w gap t
  simp_rw [kernel_eq_sector_product hL (fun _ => wX) (fun _ => wZ) r.rate t x]
  change (∑ y : PauliClass L, |f y.1 * q y.2 -
    rowSectorAverage hL k (fun y => f y.1 * q y.2) y|) ≤ _
  rw [Fintype.sum_prod_type]
  cases k
  · simp only [rowSectorAverage_product_x, ← mul_sub, abs_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, fAbs, one_mul]
    exact marginal
  · simp only [rowSectorAverage_product_z, ← sub_mul, abs_mul, ← Finset.mul_sum, qAbs, mul_one]
    exact marginal

end
end PaperA.NativeKMSSectorRows

end
end NativeKMSSectorRows

section NativeKMSSectorDephasing

/-! The 64 closed classes of a single Pauli sector act diagonally in
a native membrane basis. Their uniform average is rank-one pinching. -/

@[expose] public section
namespace PaperA.NativeKMSSectorRows
noncomputable section

open scoped Classical ComplexOrder Matrix
open PaperA.Cubical PaperA.Cubical.Grid PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.ThermalFrame
open PaperA.ThermalDynamics PaperA.CompletePauliLift PaperA.PauliBlockChannel
open PaperA.PauliQuotient PaperA.LogicalFiber PaperA.PauliDiamondNorm
open PaperA.DiagonalPauliComparison PaperA.ExactPauliLift

variable {L : ℕ} [NeZero L]

def sectorDiagonalBasis (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) : Matrix (Fin 64) MessageBits ℂ :=
  match k with
  | .z => logicalGroundMessageBasis hL V
  | .x => logicalGroundDualMessageBasis hL V

theorem sectorDiagonalBasis_unitary (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    let M := sectorDiagonalBasis hL k V
    Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
  cases k
  · exact logicalGroundDualMessageBasis_unitary hL V hV hCode
  · exact logicalGroundMessageBasis_unitary hL V hV hCode

private theorem sectorLogicalClass_injective (hL : 5 ≤ L) (k : PauliKind) :
    Function.Injective (sectorLogicalClass hL k) := by
  intro a b eq
  apply (sectorMessageKernel hL).injective
  apply Subtype.ext
  cases k
  · exact congrArg Prod.snd eq
  · exact congrArg Prod.fst eq

theorem sectorDiagonalBasis_has_phases (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    let M := sectorDiagonalBasis hL k V
    let B := fun a => blockEmbedding hL V (sectorLogicalClass hL k a)
    ∃ c : MessageBits → MessageBits → ℂ,
      (∀ a b, c a b * star (c a b) = 1) ∧
      ∀ a, B a * M = (V * M) * Matrix.diagonal (c a) := by
  intro M B
  have eigen (a b : MessageBits) :
      ∃ c : ℂ, c * star c = 1 ∧ B a *ᵥ M.col b = c • (V *ᵥ M.col b) := by
    let q : logicalKernel hL := ⟨sectorLogicalClass hL k a, sectorLogicalClass_in_kernel hL k a⟩
    cases k
    · have shift : logicalMessageShift hL .z q = 0 := by
        change ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L))
          (0 : LinearMap.ker (sectorBoundary hL)) = 0
        simp
      obtain ⟨c, hc, h⟩ := nativeGroundMessage_logical_action_z hL V hV hCode q b
      exact ⟨c, hc, by simpa only [shift, add_zero, B, M, sectorDiagonalBasis, q] using h⟩
    · have shift : logicalMessageShift hL .x q = 0 := by
        change ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L))
          (0 : LinearMap.ker (sectorBoundary hL)) = 0
        simp
      obtain ⟨c, hc, h⟩ := nativeGroundMessage_logical_action_x hL V hV hCode q b
      exact ⟨c, hc, by simpa only [shift, add_zero, B, M, sectorDiagonalBasis, q] using h⟩
  choose c hNorm action using eigen
  refine ⟨c, hNorm, fun a => ?_⟩
  ext i j
  have h := congrFun (action a j) i
  rw [← Matrix.col_mul_eq_mulVec_col, ← Matrix.col_mul_eq_mulVec_col] at h
  simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [Matrix.mul_diagonal, h, mul_comm]

private theorem native_phase_columns (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (c : MessageBits → MessageBits → ℂ)
    (act : ∀ a, blockEmbedding hL V (sectorLogicalClass hL k a) * sectorDiagonalBasis hL k V =
      (V * sectorDiagonalBasis hL k V) * Matrix.diagonal (c a)) :
    ∀ a b, (1 / 64 : ℂ) * (∑ j, c j a * star (c j b)) = (1 : Matrix MessageBits MessageBits ℂ) a b := by
  let M := sectorDiagonalBasis hL k V
  let B a := blockEmbedding hL V (sectorLogicalClass hL k a)
  have hM := sectorDiagonalBasis_unitary hL k V hV hCode
  have pairTrace (a b : MessageBits) :
      Matrix.trace ((B b * M)ᴴ * (B a * M)) = Matrix.trace ((B b)ᴴ * B a) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B b)ᴴ,
      Matrix.trace_mul_comm, Matrix.mul_assoc, hM.2, Matrix.mul_one]
  have hVM : (V*M)ᴴ * (V*M) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV,
      Matrix.one_mul, hM.1]
  have pair (a b : MessageBits) :
      Matrix.trace ((B b * M)ᴴ * (B a * M)) = ∑ j, c a j * star (c b j) := by
    rw [act a, act b, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (V*M)ᴴ, hVM, Matrix.one_mul,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  let C : Matrix MessageBits MessageBits ℂ := Matrix.of c
  have hRows : C * ((1 / 64 : ℂ) • Cᴴ) = 1 := by
    ext a b
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    change (1 / 64 : ℂ) * (∑ j, c a j * star (c b j)) = _
    rw [← pair a b, pairTrace]
    by_cases hab : a = b
    · subst b
      rw [blockEmbedding_isometry hL V hV, Matrix.trace_one, Matrix.one_apply_eq]
      norm_num [Fintype.card_fin]
    · rw [blockEmbedding_trace_orthogonal hL V hV hCode _ _
        (fun h => hab ((sectorLogicalClass_injective hL k h).symm)), mul_zero, Matrix.one_apply_ne hab]
  have hCols := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl MessageBits)).mp hRows
  intro a b
  rw [Matrix.smul_mul] at hCols
  have entry := congrArg (fun T : Matrix MessageBits MessageBits ℂ => T b a) hCols
  change (1 / 64 : ℂ) * (∑ j, star (c j b) * c j a) = (1 : Matrix MessageBits MessageBits ℂ) b a at entry
  simpa only [mul_comm (star (c _ b)), Matrix.one_apply, eq_comm] using entry

def sectorTwirl (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) :
    Matrix (Fin 64) (Fin 64) ℂ →ₗ[ℂ] Matrix (Fin 64) (Fin 64) ℂ :=
  (1 / 64 : ℂ) • ∑ a : MessageBits, sandwich (Vᴴ * blockEmbedding hL V (sectorLogicalClass hL k a))

theorem sectorTwirl_is_rank_one_pinching (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (X : Matrix (Fin 64) (Fin 64) ℂ) :
    let M := sectorDiagonalBasis hL k V
    sectorTwirl hL k V X = M * Matrix.diagonal (Matrix.diag (Mᴴ * X * M)) * Mᴴ := by
  intro M
  obtain ⟨c, _, action⟩ := sectorDiagonalBasis_has_phases hL k V hV hCode
  have basis := sectorDiagonalBasis_unitary hL k V hV hCode
  have hMM : M * Mᴴ = 1 := basis.2
  have cols := native_phase_columns hL k V hV hCode c action
  let D (a : MessageBits) := Matrix.diagonal (c a)
  let Y := Mᴴ * X * M
  have average : (1 / 64 : ℂ) • (∑ a : MessageBits, D a * Y * (D a)ᴴ) =
      Matrix.diagonal Y.diag := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, D, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
    have pull :
        (∑ a : MessageBits, c a i * Y i j * star (c a j)) =
          (∑ a : MessageBits, c a i * star (c a j)) * Y i j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [pull, ← mul_assoc, cols]
    by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
  have represented (a : MessageBits) : Vᴴ * blockEmbedding hL V (sectorLogicalClass hL k a) =
      M * D a * Mᴴ := by
    let B := blockEmbedding hL V (sectorLogicalClass hL k a)
    have act : B * M = (V * M) * D a := action a
    calc
      _ = (Vᴴ * (B * M)) * Mᴴ := by simp only [Matrix.mul_assoc, hMM, Matrix.mul_one, B]
      _ = _ := by
        rw [act, ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  have sandwich_eq (a : MessageBits) :
      sandwich (Vᴴ * blockEmbedding hL V (sectorLogicalClass hL k a)) X =
        M * (D a * Y * (D a)ᴴ) * Mᴴ := by
    rw [represented]
    simp only [sandwich, LinearMap.coe_mk, AddHom.coe_mk, Y, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  unfold sectorTwirl
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, sandwich_eq]
  rw [← average, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]

/-- In the physical block lift a closed input translation composes on the
logical input; any projective phase cancels in the sandwich. -/
theorem blockChannel_add_sector (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (a : MessageBits) (x : PauliClass L) :
    let q := sectorLogicalClass hL k a
    blockChannel hL V (x + q) =
      (blockChannel hL V x).comp (sandwich (Vᴴ * blockEmbedding hL V q)) := by
  intro q
  let B := blockEmbedding hL V q
  have atZero : syndrome hL q = zeroSyndrome :=
    (mem_logicalKernel_iff hL q).mp (sectorLogicalClass_in_kernel hL k a)
  have projector : B * Bᴴ = nativeSyndromeProjector hL zeroSyndrome :=
    (blockEmbedding_mul_adjoint hL V hV hCode q).trans (congrArg (nativeSyndromeProjector hL) atZero)
  have code : nativeSyndromeProjector hL zeroSyndrome * B = B := by
    rw [← projector, Matrix.mul_assoc, blockEmbedding_isometry hL V hV, Matrix.mul_one]
  refine pauliClass_induction hL (fun y => blockChannel hL V (y+q) =
    (blockChannel hL V y).comp (sandwich (Vᴴ * B))) ?_ ?_ x
  · rw [zero_add, blockChannel_zero hL V hCode, sandwich_comp, ← Matrix.mul_assoc,
      code_isometry_mul_adjoint hL V hV hCode, code]
    rfl
  · intro j y ih
    rw [show move hL j y + q = move hL j (y + q) by exact add_right_comm _ _ _,
      blockChannel_move hL V hCode, blockChannel_move hL V hCode, ih]
    rfl

end
end PaperA.NativeKMSSectorRows

end
end NativeKMSSectorDephasing

section NativeKMSSectorPinching

/-! The sector-averaged comparison measures a complete rank-one
physical basis and prepares the corresponding evolved states. -/

@[expose] public section
namespace PaperA.NativeKMSSectorRows
noncomputable section

open scoped Classical ComplexOrder Matrix Matrix.Norms.Operator
open PaperA.Cubical PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeSyndromeResolution
open PaperA.ThermalFrame PaperA.ThermalFrameBridge PaperA.ThermalDynamics PaperA.NativeDavies
open PaperA.CompletePauliLift PaperA.PauliBlockChannel PaperA.PauliDiamondNorm
open PaperA.PauliQuotient PaperA.DiagonalPauliComparison PaperA.LogicalSubcode
open PaperA.QuantumChannels PaperA.MeasurePrepare PaperA.DiamondNorm

variable {L : ℕ} [NeZero L]

def basisProjector {I : Type*} [Fintype I] (B : Matrix I MessageBits ℂ) (a : MessageBits) :
    Matrix I I ℂ := sandwich B (Matrix.single a a 1)

theorem basisProjector_selfAdjoint {I : Type*} [Fintype I] (B : Matrix I MessageBits ℂ)
    (a : MessageBits) : (basisProjector B a)ᴴ = basisProjector B a := by
  change (B * Matrix.single a a (1 : ℂ) * Bᴴ)ᴴ = _
  simp [basisProjector, sandwich, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem basisProjector_posSemidef {I : Type*} [Fintype I] (B : Matrix I MessageBits ℂ)
    (a : MessageBits) : (basisProjector B a).PosSemidef := by
  have one_pos : (Matrix.single a a (1 : ℂ)).PosSemidef := by
    have eq : Matrix.single a a (1 : ℂ) = Matrix.diagonal (Pi.single a 1) := by
      ext i j
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq]
        by_cases h : i = a
        · subst i; simp
        · rw [Matrix.single_apply_of_row_ne (Ne.symm h)]
          simp [h]
      · rw [Matrix.diagonal_apply_ne _ hij]
        have hNe : ¬(a = i ∧ a = j) := fun h => hij (h.1.symm.trans h.2)
        exact Matrix.single_apply_of_ne a a 1 i j hNe
    rw [eq, Matrix.posSemidef_diagonal_iff]
    intro i
    by_cases h : i = a <;> simp [h]
  exact one_pos.mul_mul_conjTranspose_same B

theorem basisProjector_idempotent {I : Type*} [Fintype I] (B : Matrix I MessageBits ℂ)
    (hB : Bᴴ * B = 1) (a : MessageBits) : basisProjector B a * basisProjector B a = basisProjector B a := by
  let P := (Matrix.single a a 1 : Matrix MessageBits MessageBits ℂ)
  change (B * P * Bᴴ) * (B * P * Bᴴ) = B * P * Bᴴ
  have hp : P * P = P := by dsimp [P]; simp [Matrix.single_mul_single_same]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Bᴴ B, hB, Matrix.one_mul, ← Matrix.mul_assoc P P, hp]

theorem basisProjector_sum {I : Type*} [Fintype I] (B : Matrix I MessageBits ℂ) :
    (∑ a, basisProjector B a) = B * Bᴴ := by
  have sumE : (∑ a : MessageBits, Matrix.single a a (1 : ℂ)) = 1 := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · simp [Matrix.single_apply, Matrix.one_apply]
    · intro a _ ha
      simp [ha]
    · simp
  change (∑ a : MessageBits, sandwich B (Matrix.single a a (1 : ℂ))) = _
  rw [← map_sum, sumE]
  change B * (1 : Matrix MessageBits MessageBits ℂ) * Bᴴ = _
  rw [Matrix.mul_one]

theorem basisProjector_trace {I : Type*} [Fintype I] (B : Matrix I MessageBits ℂ)
    (hB : Bᴴ * B = 1) (a : MessageBits) : Matrix.trace (basisProjector B a) = 1 :=
  (sandwich_isChannel B hB).1 _ |>.trans (Matrix.trace_single_eq_same a 1)

private theorem basisProjector_trace_mul {I : Type*} [Fintype I] (B : Matrix I MessageBits ℂ)
    (a : MessageBits) (X : Matrix I I ℂ) :
    Matrix.trace (basisProjector B a * X) = (Bᴴ * X * B) a a := by
  change Matrix.trace (B * Matrix.single a a (1 : ℂ) * Bᴴ * X) = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc (Matrix.single a a _), Matrix.trace_single_mul, one_smul]

theorem blockChannel_twirl_eq_basisProjectors (hL : 5 ≤ L) (k : PauliKind)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (q : PauliClass L) (X : NativeOperator L) :
    let U := blockEmbedding hL V q
    let B := U * sectorDiagonalBasis hL k V
    blockChannel hL V q (sectorTwirl hL k V (sandwich Uᴴ X)) =
      ∑ a, Matrix.trace (basisProjector B a * X) • basisProjector B a := by
  intro U B
  let M := sectorDiagonalBasis hL k V
  have twist := sectorTwirl_is_rank_one_pinching hL k V hV hCode (sandwich Uᴴ X)
  have local_matrix : Mᴴ * (sandwich Uᴴ X) * M = Bᴴ * X * B := by
    change Mᴴ * (Uᴴ * X * (Uᴴ)ᴴ) * M = (U * M)ᴴ * X * (U * M)
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change sectorTwirl hL k V (sandwich Uᴴ X) =
    M * Matrix.diagonal (Matrix.diag (Mᴴ * (sandwich Uᴴ X) * M)) * Mᴴ at twist
  rw [local_matrix] at twist
  rw [twist]
  have eval :
      blockChannel hL V q (M * Matrix.diagonal (Matrix.diag (Bᴴ * X * B)) * Mᴴ) =
        sandwich B (Matrix.diagonal (Matrix.diag (Bᴴ * X * B))) := by
    change (sandwich U).comp (sandwich M) (Matrix.diagonal (Matrix.diag (Bᴴ * X * B))) = _
    rw [sandwich_comp]
  rw [eval]
  simp_rw [basisProjector_trace_mul, basisProjector, ← map_smul, ← map_sum]
  congr 1
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply, Matrix.single_apply, Matrix.diag]
  · intro a _ ha
    simp [ha]
  · simp

theorem averagedEvolution_blockChannel (hL : 5 ≤ L) (k : PauliKind)
    (wX wZ : Edge (Fin L) → ℝ) (r : Rates L) (HLS : NativeOperator L)
    (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ) (hV : Vᴴ * V = 1)
    (hCode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (t : ℝ) (x : PauliClass L) :
    let row := fun y => NormedSpace.exp (t • generator hL wX wZ r) x y
    ((nativeEvolution hL wX wZ r HLS t).comp (blockChannel hL V x)).comp (sectorTwirl hL k V) =
      ∑ y, (rowSectorAverage hL k row y : ℂ) • blockChannel hL V y := by
  intro row
  have expand :
      ((nativeEvolution hL wX wZ r HLS t).comp (blockChannel hL V x)).comp (sectorTwirl hL k V) =
        (1 / 64 : ℂ) • ∑ a : MessageBits, ∑ y,
          (row y : ℂ) • blockChannel hL V (y + sectorLogicalClass hL k a) := by
    apply LinearMap.ext
    intro X
    rw [nativeEvolution_comp_blockChannel hL wX wZ r HLS ha hs V hCode t x]
    simp only [LinearMap.comp_apply, sectorTwirl, LinearMap.smul_apply, LinearMap.sum_apply,
      map_smul, map_sum]
    apply congrArg (fun A : NativeOperator L => (1 / 64 : ℂ) • A)
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro y _
    rw [blockChannel_add_sector hL k V hV hCode, LinearMap.comp_apply]
  rw [expand]
  have reindex (a : MessageBits) :
      (∑ y, (row y : ℂ) • blockChannel hL V (y + sectorLogicalClass hL k a)) =
        ∑ y, (row (y + sectorLogicalClass hL k a) : ℂ) • blockChannel hL V y := by
    let q := sectorLogicalClass hL k a
    change (∑ y, (row y : ℂ) • blockChannel hL V (y + q)) =
      ∑ y, (row (y + q) : ℂ) • blockChannel hL V y
    have hq : q + q = 0 := ZModModule.add_self _
    symm
    rw [← Equiv.sum_comp (Equiv.addRight q)
      (fun y => (row (y + q) : ℂ) • blockChannel hL V y)]
    change (∑ y, (row ((y + q) + q) : ℂ) • blockChannel hL V (y + q)) = _
    simp only [add_assoc, hq, add_zero]
  simp_rw [reindex]
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_smul, smul_smul, rowSectorAverage, Complex.ofReal_mul, Complex.ofReal_sum]
  norm_num

end
end PaperA.NativeKMSSectorRows

end
end NativeKMSSectorPinching
-/
-- P1 END PaperA.NativeKMSSectorPinching

-- P1 SOURCE PaperA.RelayChamberActivityWindow block
/-
module

public import PaperA.RelayChamberCriticalPorts

/-! Convert the finite-box natural-parameter window to the paper's
physical Ising temperature window on any positive compact interval. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical

def isingNaturalParameter (K : ℝ) : ℝ := Real.log (Real.exp (2*K)-1)

private theorem isingNaturalArgument_pos {K : ℝ} (hK : 0 < K) : 0 < Real.exp (2*K)-1 := by
  apply sub_pos.mpr
  simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show 0 < 2*K by linarith)

theorem naturalActivity_isingNaturalParameter {K : ℝ} (hK : 0 < K) :
    naturalActivity (isingNaturalParameter K) = Real.tanh K := by
  have twice : Real.exp (2*K) = Real.exp K * Real.exp K := by rw [← Real.exp_add, two_mul]
  have ep := Real.exp_pos K
  have den : 0 < Real.exp K + (Real.exp K)⁻¹ := by positivity
  have den' : 0 < 1+Real.exp K*Real.exp K := by positivity
  rw [naturalActivity, isingNaturalParameter, Real.exp_log (isingNaturalArgument_pos hK),
    Real.tanh_eq, Real.exp_neg, twice]
  rw [show 2+(Real.exp K*Real.exp K-1) = 1+Real.exp K*Real.exp K by ring]
  field_simp [ep.ne', den.ne', den'.ne']
  ring

theorem hasDerivAt_isingNaturalParameter {K : ℝ} (hK : 0 < K) :
    HasDerivAt isingNaturalParameter (2*Real.exp (2*K)/(Real.exp (2*K)-1)) K := by
  have linear : HasDerivAt (fun t : ℝ => 2*t) 2 K := by
    simpa using (hasDerivAt_id K).const_mul (2 : ℝ)
  have d := ((Real.hasDerivAt_exp (2*K)).comp K linear).sub_const 1
  have l := d.log (isingNaturalArgument_pos hK).ne'
  change HasDerivAt isingNaturalParameter (Real.exp (2*K)*2/(Real.exp (2*K)-1)) K at l
  simpa only [mul_comm (Real.exp (2*K)) (2 : ℝ)] using l

/-- In the low-K part of a fixed positive neighborhood, a width in K
controls the reflected natural-parameter displacement by an explicit
constant independent of the radius. -/
theorem isingNaturalParameter_delta {K₀ K Kc : ℝ} (pos : 0 < K₀)
    (low : K₀ ≤ K) (high : K ≤ Kc) :
    0 ≤ isingNaturalParameter Kc - isingNaturalParameter K ∧
      isingNaturalParameter Kc - isingNaturalParameter K ≤
        (2+2/(Real.exp (2*K₀)-1))*(Kc-K) := by
  by_cases same : K=Kc
  · subst Kc
    simp
  have lt : K < Kc := lt_of_le_of_ne high same
  have increasing : isingNaturalParameter K ≤ isingNaturalParameter Kc :=
    Real.log_le_log (isingNaturalArgument_pos (pos.trans_le low))
      (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) _)
  have fcont : ContinuousOn isingNaturalParameter (Set.Icc K Kc) := fun t ht =>
    (hasDerivAt_isingNaturalParameter (pos.trans_le (low.trans ht.1))).continuousAt.continuousWithinAt
  have fdiff : DifferentiableOn ℝ isingNaturalParameter (Set.Ioo K Kc) := fun t ht =>
    (hasDerivAt_isingNaturalParameter (pos.trans_le (low.trans ht.1.le))).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, slope⟩ := exists_deriv_eq_slope (f := isingNaturalParameter) lt fcont fdiff
  rw [(hasDerivAt_isingNaturalParameter (pos.trans_le (low.trans ht.1.le))).deriv] at slope
  have z₀ := isingNaturalArgument_pos pos
  have order : Real.exp (2*K₀)-1 ≤ Real.exp (2*t)-1 := by
    exact sub_le_sub_right (Real.exp_le_exp.mpr (by linarith [ht.1])) _
  have z := z₀.trans_le order
  have bound : 2*Real.exp (2*t)/(Real.exp (2*t)-1) ≤ 2+2/(Real.exp (2*K₀)-1) := by
    have eq : 2*Real.exp (2*t)/(Real.exp (2*t)-1) = 2+2/(Real.exp (2*t)-1) := by
      field_simp [z.ne']
      ring
    rw [eq]
    have reciprocals := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) z₀ order
    linarith only [reciprocals]
  exact ⟨sub_nonneg.mpr increasing, (div_le_iff₀ (sub_pos.mpr lt)).mp (slope ▸ bound)⟩

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.RelayChamberActivityWindow

-- P1 SOURCE PaperA.RelayChamberAdjacentGeometry block
/-
module

public import PaperA.RelayChamberTranslatedWitness

/-! In coordinates based at the first station, two neighboring
pinched tubes fit in one short transverse arc box, including at a seam. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L]

def chamberPinchedPairBox (d station : Axis) (gap : ℕ) (fits : 2*R+gap<L) : Axis → Arc L :=
  fun i => ⟨(tubeChannelOffset L R d i : Fin L),if i=station then 2*R+gap else 2*R,by split <;> omega⟩

theorem chamberPinchedPairBox_width (d station : Axis) (gap : ℕ)
    (fits : 2*R+gap<L) (gapLe : gap≤8*R+1) (i : Axis) :
    (chamberPinchedPairBox d station gap fits i).width≤10*R+1 := by
  change (if i=station then 2*R+gap else 2*R)≤10*R+1
  split <;> omega

theorem chamberPinchedPairBox_vertex (hL : 5 ≤ L) (d station : Axis) (short : 2*R+1<L)
    (gap shift : ℕ) (fits : 2*R+gap<L) (near : shift≤gap) (v : PinchedVertex (L := L) (R := R) d) :
    translateVertex (Pi.single station (shift : Fin L)) (pinchedNativeVertex hL d short v) ∈
      chamberPairCylinder d (chamberPinchedPairBox d station gap fits) := by
  intro i hi
  let a := (v.2 i).val
  let start := tubeChannelOffset L R d i
  let displacement := if i=station then shift else 0
  have size := (v.2 i).isLt
  change (v.2 i).val < pinchedChamberTop d v.1 i+1 at size
  simp only [pinchedChamberTop,ite_eq_right hi] at size
  have coord : pinchedNativeVertex hL d short v i = ((a+start : ℕ) : Fin L) := by
    calc
      _ = ((pinchedNativeVertex hL d short v i).val : Fin L) := (Fin.cast_val_eq_self _).symm
      _ = _ := by rw [pinchedNativeVertex_val,pinchedOffset,ite_eq_right hi,add_zero]
  have shiftAt : (Pi.single station (shift : Fin L) : Vertex L) i=(displacement : Fin L) := by
    by_cases atStation : i=station
    · subst i
      simp [displacement]
    · simp [displacement,atStation]
  change ((pinchedNativeVertex hL d short v i + (Pi.single station (shift : Fin L) : Vertex L) i) -
    (start : Fin L)).val ≤ (if i=station then 2*R+gap else 2*R)
  rw [coord,shiftAt,show ((a+start : ℕ) : Fin L)+(displacement : Fin L)-(start : Fin L) =
    ((a+displacement : ℕ) : Fin L) by push_cast; abel,Fin.val_natCast]
  apply (Nat.mod_le _ _).trans
  by_cases atStation : i=station <;> simp [displacement,atStation] <;> omega

theorem chamberPinchedPairBox_bonds (hL : 5 ≤ L) (d station : Axis) (short : 2*R+1<L)
    (gap shift : ℕ) (fits : 2*R+gap<L) (near : shift≤gap)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R) (ports : ∀ i, i≠d → u i=v i)
    (A : PinchedSupport (L := L) (R := R) d) :
    translated hL (Pi.single station (shift : Fin L)) (A.map (pinchedNativeBond hL d short u v hv)) ⊆
      chamberPairCylinderBonds d (chamberPinchedPairBox d station gap fits) := by
  let offset : Vertex L := Pi.single station (shift : Fin L)
  let box := chamberPinchedPairBox d station gap fits
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hf
  let b := pinchedNativeBond hL d short u v hv a
  let G := pinchedGraph (L := L) d u v
  have left := chamberPinchedPairBox_vertex hL d station short gap shift fits near (G.src a)
  have right := chamberPinchedPairBox_vertex hL d station short gap shift fits near (G.dst a)
  have ends := pinchedNativeBond_ends hL d short u v hu hv ports a
  have first : translateVertex offset ((graph L).src b) ∈ chamberPairCylinder d box := by
    rcases ends with ⟨eq,_⟩ | ⟨eq,_⟩
    · rw [eq]; exact left
    · rw [eq]; exact right
  have last : translateVertex offset ((graph L).dst b) ∈ chamberPairCylinder d box := by
    rcases ends with ⟨_,eq⟩ | ⟨_,eq⟩
    · rw [eq]; exact right
    · rw [eq]; exact left
  have relocated := (translationRelabel hL offset).ends b
  apply (chamberPairCylinderBonds_iff _ _ _).mpr
  change Inside (graph L) (chamberPairCylinder d box) (translateBond hL offset b)
  rcases relocated with ⟨x,y⟩ | ⟨x,y⟩
  · exact ⟨x ▸ first,y ▸ last⟩
  · exact ⟨x ▸ last,y ▸ first⟩

theorem chamberTranslated_single_zero (hL : 5 ≤ L) (station : Axis) (A : Finset (Bond L)) :
    translated hL (Pi.single station (0 : Fin L)) A=A := by
  have zero : Pi.single station (0 : Fin L) = (0 : Vertex L) := by simp
  rw [zero]
  have fixed (e : Bond L) : translateBond hL (0 : Vertex L) e=e := by
    obtain ⟨⟨i,x⟩,rfl⟩ := (bondAnchorEquiv hL).symm.surjective e
    change translateBond hL (0 : Vertex L) (bondOfAnchor hL i x)=bondOfAnchor hL i x
    rw [translateBond_ofAnchor]
    simp
  unfold translated
  ext e
  constructor
  · intro hm
    obtain ⟨f,hf,eq⟩ := Finset.mem_map.mp hm
    change translateBond hL (0 : Vertex L) f=e at eq
    rw [fixed] at eq
    exact eq ▸ hf
  · intro hm
    exact Finset.mem_map.mpr ⟨e,hm,fixed e⟩

theorem chamberPairCylinder_walk_end (d : Axis) (B : Axis → Arc L) {u v : Vertex L}
    {l : List (Bond L)} (p : BondWalk (graph L) u v l)
    (start : u ∈ chamberPairCylinder d B) (inside : ∀ e ∈ l, e ∈ chamberPairCylinderBonds d B) :
    v ∈ chamberPairCylinder d B := by
  induction p with
  | nil => exact start
  | cons ends _ ih =>
    have endpoints := chamberPairCylinder_bond_endpoints d B _ (inside _ List.mem_cons_self)
    apply ih
    · rcases ends with ⟨_,h⟩ | ⟨h,_⟩
      · exact h ▸ endpoints.2
      · exact h ▸ endpoints.1
    · exact fun e he => inside e (List.mem_cons_of_mem _ he)

def chamberPinchedPairReference (hL : 5 ≤ L) (d station : Axis) (room : 10*R+2<L)
    (gap : ℕ) (gapLe : gap≤8*R+1)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R) (ports : ∀ i, i≠d → u i=v i)
    {n : 0 < pinchedChamberCount L R} {A : PinchedSupport (L := L) (R := R) d}
    (W : pinchedWitness d u v n A) :
    ChamberPinchedBridge hL d (chamberPinchedPairBox (R := R) d station gap (by omega)) R := by
  let box := chamberPinchedPairBox (R := R) d station gap (by omega : 2*R+gap<L)
  have short : 2*R+1<L := by omega
  have native := chamberPinchedPairBox_bonds hL d station short gap 0 (by omega) (Nat.zero_le _)
    hu hv ports A
  rw [Nat.cast_zero,chamberTranslated_single_zero] at native
  refine ⟨room,fun i _ => chamberPinchedPairBox_width d station gap (by omega) gapLe i,
    u,v,hu,hv,ports,n,A,W,native,?_⟩
  intro k
  let q := pinchedNativeAnchorData hL d short hu hv ports W k
  have began := chamberPinchedPairBox_vertex hL d station short gap 0 (by omega) (Nat.zero_le _)
    ⟨pinchedAxialIndex n k,(pinchedLeftLocal d (pinchedAxialIndex n k)).vertex u⟩
  simp only [Nat.cast_zero,Pi.single_zero,translateVertex_apply,add_zero] at began
  apply chamberPairCylinder_walk_end d box q.frontWalk began
  intro e he
  apply native
  apply (pinchedNativeReferenceBlock_open hL d (by omega) hv W (pinchedAxialIndex n k) e ?_).1
  rw [q.split]
  exact List.mem_append.mpr (.inl he)

def chamberPinchedAdjacentBridge (hL : 5 ≤ L) (d station : Axis) (room : 10*R+2<L)
    (gap : ℕ) (gapLe : gap≤8*R+1)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R) (ports : ∀ i, i≠d → u i=v i)
    {n : 0 < pinchedChamberCount L R} {A A' : PinchedSupport (L := L) (R := R) d}
    (W : pinchedWitness d u v n A) (W' : pinchedWitness d u v n A') (ω : Finset (Bond L))
    (firstOpen : A.map (pinchedNativeBond hL d (by omega) u v hv) ⊆ ω)
    (nextOpen : translated hL (Pi.single station (gap : Fin L))
      (A'.map (pinchedNativeBond hL d (by omega) u v hv)) ⊆ ω) :
    ChamberOccupiedBridge hL d (chamberPinchedPairBox (R := R) d station gap (by omega)) R ω := by
  let C := chamberPinchedPairReference hL d station room gap gapLe hu hv ports W
  have short : 2*R+1<L := by omega
  let next := pinchedWitness_native_integer_winding hL d short hu hv ports n W'
  let mask := ChamberAxialWindingMask.ofSheetWalk hL next.choose_spec
  exact ChamberOccupiedBridge.ofTranslatedStation C mask (Pi.single station (gap : Fin L)) firstOpen
    (chamberPinchedPairBox_bonds hL d station short gap gap (by omega) le_rfl hu hv ports A') nextOpen

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberAdjacentGeometry

-- P1 SOURCE PaperA.RelayChamberAnchoredNative block
/-
module

public import PaperA.RelayChamberAnchoredPrefixes
public import PaperA.RelayChamberLocalPrefixCover
public import PaperA.RelayChamberWalkRecordCost

/-! Combining the native local fill with the telescoping attachments
gives a linear bound for the excess and a connected record cover at an
arbitrary slot of an anchored job. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Marked PaperA.Relay.Scan

variable {L : ℕ} [NeZero L]

theorem chamberFaceWordMask_bits_append (a b : FaceWord L) :
    edgeBits (faceWordMask (a++b)) = edgeBits (faceWordMask a) + edgeBits (faceWordMask b) := by
  simp only [faceWordMask,edgeBits_edgeSupport,faceWordChain_append,map_add]
  rfl

theorem chamberAnchoredNative_prefix_cover {I : Type*} (hL : 5 ≤ L) (B : Axis → Arc L)
    {attach : I → List (Bond L)} {reference : I → Bits (Bond L)}
    {u v w : I} {pieces : List (List (Bond L))} {masks : List (Bits (Bond L))}
    (done : ChamberAnchoredPieces attach reference u v pieces masks) (piece : List (Bond L))
    (previous : FaceWord L) (previousMask : edgeBits (faceWordMask previous) = masks.sum)
    (ω full : Finset (Bond L)) (completedOpen : ∀ e ∈ pieces.flatten, e ∈ ω) (activeOpen : ∀ e ∈ piece, e ∈ ω)
    (rail : ∀ i j e, e ∉ ω → reference i e = reference j e)
    (endMask : edgeBits full = chamberAnchoredPieceBits attach reference v w piece)
    (closed : even (graph L) (edgeBits full)) (room : ∀ i, (B i).width+1 < L)
    (localBond : ∀ e ∈ full, Inside (graph L) {p | ∀ i, (B i).contains (p i)} e)
    (R S : ℕ) (width : ∀ i, (B i).width ≤ R) (short : ∀ i, (attach i).length ≤ S)
    (actualWalk : ∀ i, ∃ a b, BondWalk (graph L) a b (attach i)) (t : ℕ) :
    let active := (chamberLocalNativeWord B full closed).take t
    let D := faceWordMask (previous++active) \ ω
    chamberNativeRecordCover (max (8*R+10) (S+1)) 6 D ∧ D.card ≤ 24*R+3*S := by
  intro active D
  let localD := faceWordMask active \ full
  let words : Fin 3 → List (Bond L) := ![attach u,attach v,attach w]
  let extra := (Finset.univ : Finset (Fin 3)).biUnion fun j => (words j).toFinset
  have pair (j : Fin 3) : ∃ a b, BondWalk (graph L) a b (words j) := by
    fin_cases j
    · exact actualWalk u
    · exact actualWalk v
    · exact actualWalk w
  choose a b walk using pair
  have short' (j : Fin 3) : (words j).length+1 ≤ S+1 := by
    apply Nat.succ_le_succ
    fin_cases j
    · exact short u
    · exact short v
    · exact short w
  have wordMem (e : Bond L) (he : e ∈ extra) : ∃ j, e ∈ words j := by
    obtain ⟨j,_,mem⟩ := Finset.mem_biUnion.mp he
    exact ⟨j,List.mem_toFinset.mp mem⟩
  have sub : D ⊆ localD ∪ extra := by
    intro e he
    have h : e ∈ edgeSupport (masks.sum+edgeBits (faceWordMask active)) \ ω := by
      rw [← previousMask,← chamberFaceWordMask_bits_append,edgeSupport_edgeBits]
      exact he
    rcases chamberAnchored_active_prefix_outside done piece ω (faceWordMask active) full
      completedOpen activeOpen rail endMask e h with localEdge | start | middle | finish
    · exact Finset.mem_union.mpr (.inl localEdge)
    · exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,List.mem_toFinset.mpr start⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨1,Finset.mem_univ _,List.mem_toFinset.mpr middle⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨2,Finset.mem_univ _,List.mem_toFinset.mpr finish⟩))
  have localCover := chamberLocalNativeWord_prefix_recordCover hL B full closed room localBond R width t
  have extraCover := chamberNativeRecordCover_of_walks (S+1) 3 extra a b words walk short' wordMem
  have localSize : localD.card ≤ 24*R := chamberLocalNativeWord_prefix_outside hL B full closed room localBond R width t
  have extraSize : extra.card ≤ 3*S := by
    simpa only [Nat.add_sub_cancel] using chamberNativeRecord_size_of_walks (S+1) 3 extra words short' wordMem
  exact ⟨chamberNativeRecordCover_mono (chamberNativeRecordCover_union localCover extraCover) sub,
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add localSize extraSize))⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberAnchoredNative

-- P1 SOURCE PaperA.RelayChamberAxialCut block
/-
module

public import PaperA.IsingStaticNativeRate
public import PaperA.IsingXiFiniteCriterion

/-! The finite Simon cut can be iterated in just the axial coordinate.
Its step size is the cube radius plus one, including on periodic tori. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding

variable {L : ℕ} [NeZero L]

private theorem coordDistance_castLE_le {n : ℕ} (size : n ≤ L) (a b : Fin n) :
    coordDistance (a.castLE size) (b.castLE size) ≤ (a.val-b.val)+(b.val-a.val) := by
  rcases le_total a b with h | h
  · have c : a.castLE size ≤ b.castLE size := h
    unfold coordDistance cycleNorm
    exact (min_le_left _ _).trans (by rw [Fin.sub_val_of_le c]; change b.val-a.val ≤ _; omega)
  · have c : b.castLE size ≤ a.castLE size := h
    rw [coordDistance_symm]
    unfold coordDistance cycleNorm
    exact (min_le_left _ _).trans (by rw [Fin.sub_val_of_le c]; change a.val-b.val ≤ _; omega)

private theorem coordDistance_translate (s u v : Vertex L) (i : Axis) :
    coordDistance ((translateVertex s u) i) ((translateVertex s v) i) = coordDistance (u i) (v i) := by
  change cycleNorm ((v i+s i)-(u i+s i)) = cycleNorm (v i-u i)
  congr 1
  abel

/-- The torus comparison has axial step size r+1. All correlations
continue to use the full torus graph, including its seam bonds. -/
theorem torus_axial_correlation_le_cube_power {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (r : ℕ) (contract : cubeCoefficient x r < 1)
    (hL : 5 ≤ L) (room : 4*(4*r+1)+4 ≤ L) (d : Axis) (u v : Vertex L) :
    sourceCorrelation (graph L) (fun _ => x) u v ≤
      (cubeCoefficient x r)^(coordDistance (u d) (v d)/(r+1)) := by
  let R := 4*r+1
  let size : 2*R+1 ≤ L := by omega
  let i := boxEmbedding hL size
  let c := i.vertex (center R)
  have hrR : r ≤ R := by dsimp [R]; omega
  let S := (centeredCube hrR).map i.vertex
  let move (u : Vertex L) := translateVertex (u-c)
  let N (u : Vertex L) := S.map (move u).toEmbedding
  have moveCenter (u : Vertex L) : move u c = u := by simp [move,add_comm c]
  have centerMem : center R ∈ centeredCube hrR :=
    Finset.mem_map.mpr ⟨center r,Finset.mem_univ _,centerVertices_center hrR⟩
  have cover (e : Bond L) : (graph L).src e ∈ S ∨ (graph L).dst e ∈ S → e ∈ Set.range i.edge :=
    boxEmbedding_covers_incident hL size _ (fun z hz => by
      obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hz
      rw [centerVertices_radialDistance]
      have h := radialDistance_le_four_mul r q
      dsimp [R]
      omega) e
  have coefficient :
      (∑ j, exitWeight (graph L) (fun _ => x) S c j) = cubeCoefficient x r :=
    (i.sum_exitWeight_map (fun _ => x) (centeredCube hrR) (center R) cover).trans
      (cube_exitWeight_in_larger_box x r R (by dsimp [R]; omega))
  have translatedCoeff (u : Vertex L) :
      (∑ j, exitWeight (graph L) (fun _ => x) (N u) u j) ≤ cubeCoefficient x r := by
    have h := (translationRelabel hL (u-c)).sum_exitWeight_map (fun _ => x) S c
    change (∑ j, exitWeight (graph L) (fun _ => x) (N u) (move u c) j) = _ at h
    rw [moveCenter] at h
    exact (h.trans coefficient).le
  have rootMem (u : Vertex L) : u ∈ N u :=
    Finset.mem_map.mpr ⟨c,Finset.mem_map_of_mem i.vertex centerMem,moveCenter u⟩
  have near (u v : Vertex L) (hv : v ∈ N u) : coordDistance (u d) (v d) < r+1 := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hb
    change coordDistance (u d) ((move u (i.vertex q)) d) < r+1
    have translated : coordDistance (u d) ((move u (i.vertex q)) d) =
        coordDistance (c d) ((i.vertex q) d) := by
      calc
        _ = coordDistance ((move u c) d) ((move u (i.vertex q)) d) := by rw [moveCenter]
        _ = _ := coordDistance_translate (u-c) c _ d
    rw [translated]
    have cap := (mem_centeredCube hrR q).mp hq d
    have h := coordDistance_castLE_le size (center R d) (q d)
    change coordDistance (c d) ((i.vertex q) d) ≤ (R-(q d).val)+((q d).val-R) at h
    omega
  have exit (u : Vertex L) (e : Bond L) (a b : Vertex L) (h : Crosses (graph L) (N u) e a b) :
      coordDistance (u d) (b d) ≤ r+1 := by
    have step : Step (graph L) Finset.univ a b := ⟨e,Finset.mem_univ _,h.2.2⟩
    have h₁ := near u a h.1
    have h₂ := (coordDistance_le_distance a b d).trans (step_distance_le_one hL step)
    have h₃ := coordDistance_triangle (u d) (a d) (b d)
    omega
  exact (finite_set_correlation_bound (graph L) (fun _ => hx.le) (fun _ => hx₁) (fun _ => le_rfl)
    (fun u v => coordDistance (u d) (v d))
    (fun u b v => coordDistance_triangle (u d) (b d) (v d)) N (by omega)
    rootMem near exit (cube_coefficient_pos hx hx₁ r) contract translatedCoeff u v).1

end
end PaperA.Ising.Xi


-/
-- P1 END PaperA.RelayChamberAxialCut

-- P1 SOURCE PaperA.RelayChamberBalancedStations block
/-
module

public import PaperA.RelayChamberReferenceStrips

/-! The paper's station ring uses floor-sized spacing with the
remainder distributed one unit at a time. -/

@[expose] public section
namespace PaperA.Relay.Tube
open scoped BigOperators

def chamberBalancedStationGap (L R j : ℕ) : ℕ :=
  let M := L/(4*R+1)
  L/M + if j < L%M then 1 else 0

theorem chamberBalancedStation_count (L R : ℕ) (room : 10*R+2<L) :
    2≤L/(4*R+1) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

theorem chamberBalancedStationGap_fit (L R : ℕ) (room : 10*R+2<L) (j : ℕ) :
    4*R+1≤chamberBalancedStationGap L R j ∧ chamberBalancedStationGap L R j≤6*R+1 := by
  let D := 4*R+1
  let M := L/D
  have two : 2≤M := chamberBalancedStation_count L R room
  have pos : 0<M := by omega
  have partition := Nat.mod_add_div L D
  change L%D+D*M=L at partition
  have lower : D≤L/M := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have remainder : L%D≤4*R := Nat.le_of_lt_succ (Nat.mod_lt L (show 0<D by dsimp [D]; omega))
  have growth : 2*(2*R) ≤ M*(2*R) := Nat.mul_le_mul_right _ two
  have total : L≤(D+2*R)*M := by
    rw [Nat.add_mul,Nat.mul_comm (2*R) M]
    omega
  have upper : L/M≤D+2*R := by
    by_contra violation
    have exceeds := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge violation) pos
    have below := Nat.div_mul_le_self L M
    omega
  change D≤L/M+(if j<L%M then 1 else 0) ∧ L/M+(if j<L%M then 1 else 0)≤6*R+1
  by_cases extra : j<L%M
  · have strict : L/M<D+2*R := by
      by_contra violation
      have atCap := Nat.le_antisymm upper (le_of_not_gt violation)
      have split := Nat.mod_add_div L M
      rw [atCap,Nat.mul_comm M] at split
      omega
    dsimp only [D] at lower strict ⊢
    simp only [ite_eq_left extra]
    omega
  · dsimp only [D] at lower upper ⊢
    simp only [ite_eq_right extra,Nat.add_zero]
    omega

theorem chamberBalancedStationGap_diff_le (L R j k : ℕ) :
    chamberBalancedStationGap L R j≤chamberBalancedStationGap L R k+1 := by
  let M := L/(4*R+1)
  change L/M+(if j<L%M then 1 else 0)≤L/M+(if k<L%M then 1 else 0)+1
  split <;> split <;> omega

private theorem chamberStationRange_ones (M p : ℕ) :
    (∑ k ∈ Finset.range M, if k<p then (1 : ℕ) else 0)=min M p := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ,ih]
    split <;> omega

theorem chamberBalancedStationGap_once (L R : ℕ) (room : 10*R+2<L) :
    chamberStationOffset (chamberBalancedStationGap L R) (L/(4*R+1))=L := by
  let M := L/(4*R+1)
  have two : 2≤M := chamberBalancedStation_count L R room
  have remainder := Nat.mod_lt L (show 0<M by omega)
  change (∑ k ∈ Finset.range M, ((L/M)+(if k<L%M then 1 else 0)))=L
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,chamberStationRange_ones,
    min_eq_right remainder.le,Nat.add_comm]
  exact Nat.mod_add_div L M

end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberBalancedStations

-- P1 SOURCE PaperA.RelayChamberBridgeRecordCount block
/-
module

public import PaperA.RootedStarAnimals
public import PaperA.FKLaw
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Count bridge records from a bounded number of small connected
containers. A vertex traversal encodes each container, then a subset of
its internal bonds encodes the recorded part. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.FiniteBadEvents

variable {V E : Type*} [Fintype V] [Fintype E]

def chamberContainerBonds (G : Graph V E) (U : Finset V) : Finset E :=
  Finset.univ.filter fun e => G.src e ∈ U ∧ G.dst e ∈ U

def chamberOneRecordFamily (G : Graph V E) (step : V → Fin 8 → V) (K : ℕ) : Finset (Finset E) :=
  (Finset.univ : Finset V).biUnion fun root =>
    (Finset.range (K+1)).biUnion fun t =>
      (animalCodes step root t).biUnion fun U => (chamberContainerBonds G U).powerset

omit [Fintype V] in
private theorem chamberWalkSupport_card_le (step : V → Fin 8 → V) (root : V) (w : List (Fin 8)) :
    (listWalkSupport step root w).card ≤ w.length+1 := by
  induction w generalizing root with
  | nil => simp [listWalkSupport]
  | cons a w ih =>
    change (insert root (listWalkSupport step (step root a) w)).card ≤ _
    have h := Finset.card_insert_le root (listWalkSupport step (step root a) w)
    have tail := ih (step root a)
    simp only [List.length_cons]
    omega

private theorem chamberAnimalCode_card_le (step : V → Fin 8 → V) (root : V) (t : ℕ)
    {U : Finset V} (mem : U ∈ animalCodes step root t) :
    U.card ≤ 2*(t-1)+1 := by
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp mem
  simpa only [List.length_ofFn] using chamberWalkSupport_card_le step root (List.ofFn f)

theorem chamberOneRecordFamily_card_le (G : Graph V E) (step : V → Fin 8 → V) (K degree : ℕ)
    (capacity : ∀ U, (chamberContainerBonds G U).card ≤ degree*U.card) :
    (chamberOneRecordFamily G step K).card ≤
      Fintype.card V*((K+1)*(8^(2*K)*2^(degree*(2*K+1)))) := by
  unfold chamberOneRecordFamily
  rw [← Finset.card_univ (α := V)]
  apply Finset.card_biUnion_le_card_mul
  intro root _
  refine (Finset.card_biUnion_le_card_mul (Finset.range (K+1)) _
    (8^(2*K)*2^(degree*(2*K+1))) ?_).trans (by rw [Finset.card_range])
  intro t ht
  have tK : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have first := Finset.card_biUnion_le_card_mul (animalCodes step root t)
      (fun U => (chamberContainerBonds G U).powerset) (2^(degree*(2*K+1))) (by
        intro U hU
        rw [Finset.card_powerset]
        apply Nat.pow_le_pow_right (by decide)
        exact (capacity U).trans (Nat.mul_le_mul_left degree
          ((chamberAnimalCode_card_le step root t hU).trans (by omega))))
  exact first.trans (Nat.mul_le_mul_right _ ((animalCodes_card step root t).trans
      (Nat.pow_le_pow_right (by decide) (by omega))))

theorem chamberOneRecordFamily_mem_of_connected (G : Graph V E) (step : V → Fin 8 → V) (K : ℕ)
    (star : V → V → Prop) (symmetric : ∀ u v, star u v → star v u)
    (realized : ∀ u v, star u v → ∃ d, step u d = v)
    (U : Finset V) (root : V) (rootMem : root ∈ U) (small : U.card ≤ K)
    (connected : ∀ v ∈ U, Relation.ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ star a b) root v)
    (D : Finset E) (covered : D ⊆ chamberContainerBonds G U) :
    D ∈ chamberOneRecordFamily G step K := by
  unfold chamberOneRecordFamily
  refine Finset.mem_biUnion.mpr ⟨root,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨U.card,?_,?_⟩⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr small)
  · exact Finset.mem_biUnion.mpr ⟨U,mem_animalCodes_of_connected star symmetric step realized U root rootMem connected,
      Finset.mem_powerset.mpr covered⟩

def chamberBridgeRecordFamily (G : Graph V E) (step : V → Fin 8 → V) (K n : ℕ) : Finset (Finset E) :=
  (Finset.univ : Finset (Fin n → ↥(chamberOneRecordFamily G step K))).image
    (fun f => (Finset.univ : Finset (Fin n)).biUnion fun j => (f j).val)

theorem chamberBridgeRecordFamily_card_le (G : Graph V E) (step : V → Fin 8 → V) (K n degree : ℕ)
    (capacity : ∀ U, (chamberContainerBonds G U).card ≤ degree*U.card) :
    (chamberBridgeRecordFamily G step K n).card ≤
      (Fintype.card V*((K+1)*(8^(2*K)*2^(degree*(2*K+1)))))^n := by
  unfold chamberBridgeRecordFamily
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  exact Nat.pow_le_pow_left (chamberOneRecordFamily_card_le G step K degree capacity) _

/-- Every record covered by n connected containers of at most K
vertices lies in the same finite record family. -/
theorem chamberBridgeRecordFamily_mem_of_cover (G : Graph V E) (step : V → Fin 8 → V) (K n : ℕ)
    (star : V → V → Prop) (symmetric : ∀ u v, star u v → star v u)
    (realized : ∀ u v, star u v → ∃ d, step u d = v)
    (boxes : Fin n → Finset V) (roots : Fin n → V)
    (rootMem : ∀ j, roots j ∈ boxes j) (small : ∀ j, (boxes j).card ≤ K)
    (connected : ∀ j v, v ∈ boxes j → Relation.ReflTransGen
      (fun a b => a ∈ boxes j ∧ b ∈ boxes j ∧ star a b) (roots j) v)
    (D : Finset E) (covered : ∀ e ∈ D, ∃ j, e ∈ chamberContainerBonds G (boxes j)) :
    D ∈ chamberBridgeRecordFamily G step K n := by
  let F (j : Fin n) : Finset E := D ∩ chamberContainerBonds G (boxes j)
  let code (j : Fin n) : ↥(chamberOneRecordFamily G step K) :=
    ⟨F j, by
      exact chamberOneRecordFamily_mem_of_connected G step K star symmetric realized
        (boxes j) (roots j) (rootMem j) (small j) (connected j) (F j) Finset.inter_subset_right⟩
  refine Finset.mem_image.mpr ⟨code,Finset.mem_univ _,?_⟩
  ext e
  change (e ∈ (Finset.univ : Finset (Fin n)).biUnion F) ↔ _
  constructor
  · intro hm
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hm
    exact (Finset.mem_inter.mp hj).1
  · intro hm
    obtain ⟨j,hj⟩ := covered e hm
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hm,hj⟩⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberBridgeRecordCount

-- P1 SOURCE PaperA.RelayChamberCorrelationResponse block
/-
module

public import PaperA.RelayChamberOpenVariance
public import PaperA.RelayChamberActivityWindow
public import PaperA.IsingBoltzmann
public import PaperA.IsingStaticDoubleCover

/-! Finite-volume temperature response for the zero-field two-point
matrix, in the same natural FK parameter as the chamber variance. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising.StaticWinding PaperA.Relay.Exchange

variable {V E : Type*} [Fintype V] [Fintype E]

private def spinSourceMoment (G : Graph V E) (q : Bits V) (K : ℝ) : ℝ :=
  ∑ s : Bits V, spinSign (dotProduct q s) * Real.exp (K * chamberSpinEnergy G s)

private theorem spinSourceMoment_zero_pos (G : Graph V E) (K : ℝ) :
    0 < spinSourceMoment G 0 K := by
  simp only [spinSourceMoment,zero_dotProduct,spinSign_zero,one_mul]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem spinSourceMoment_readout (G : Graph V E) (q : Bits V) (K : ℝ) :
    spinSourceMoment G q K / spinSourceMoment G 0 K =
      sourceSum G (fun _ => Real.tanh K) q / sourceSum G (fun _ => Real.tanh K) 0 := by
  have weight (s : Bits V) :
      Real.exp (K*chamberSpinEnergy G s) =
        (∏ _ : E, Real.cosh K)*highTempSpinWeight G (fun _ => Real.tanh K) s := by
    rw [chamberSpinEnergy,Finset.mul_sum,Real.exp_sum,highTempSpinWeight,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    unfold chamberSpinBond
    rw [Real.tanh_eq_sinh_div_cosh]
    have cancel : Real.cosh K*(Real.sinh K/Real.cosh K) = Real.sinh K := by
      field_simp [(Real.cosh_pos K).ne']
    rcases bit_eq_zero_or_one (s (G.src e)+s (G.dst e)) with h | h
    · simp only [h,spinSign_zero,mul_one,mul_add,cancel,Real.cosh_add_sinh]
    · rw [h,spinSign_one,mul_neg_one,mul_neg_one,← sub_eq_add_neg,mul_sub,mul_one,
        cancel,Real.cosh_sub_sinh]
  have moment (p : Bits V) :
      spinSourceMoment G p K = ((∏ _ : E, Real.cosh K)*(2 : ℝ)^Fintype.card V) *
        sourceSum G (fun _ => Real.tanh K) p := by
    simp only [spinSourceMoment,weight,← mul_left_comm (∏ _ : E, Real.cosh K),← Finset.mul_sum,
      highTemp_spin_expansion,mul_assoc]
  rw [moment,moment,mul_div_mul_left _ _ (by positivity)]

private theorem hasDerivAt_spinSourceMoment (G : Graph V E) (q : Bits V) (K : ℝ) :
    HasDerivAt (spinSourceMoment G q)
      (∑ e, spinSourceMoment G (q+twoSource (G.src e) (G.dst e)) K) K := by
  have entry (s : Bits V) :
      HasDerivAt (fun t => spinSign (dotProduct q s)*Real.exp (t*chamberSpinEnergy G s))
        (spinSign (dotProduct q s)*(Real.exp (K*chamberSpinEnergy G s)*chamberSpinEnergy G s)) K := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id K).mul_const (chamberSpinEnergy G s)).exp).const_mul
      (spinSign (dotProduct q s))
  have terms := HasDerivAt.fun_sum (u := Finset.univ) (fun s _ => entry s)
  convert terms using 1
  · rfl
  · unfold spinSourceMoment chamberSpinEnergy chamberSpinBond
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [add_dotProduct,twoSource,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul,spinSign_add]
    ring

private def naturalIsingCoupling (h : ℝ) : ℝ := Real.log (1+Real.exp h)/2

private theorem naturalIsingCoupling_pos (h : ℝ) : 0 < naturalIsingCoupling h :=
  div_pos (Real.log_pos (by linarith [Real.exp_pos h])) (by norm_num)

private theorem naturalIsingCoupling_activity (h : ℝ) :
    Real.tanh (naturalIsingCoupling h) = naturalActivity h := by
  have inv : isingNaturalParameter (naturalIsingCoupling h) = h := by
    unfold isingNaturalParameter naturalIsingCoupling
    rw [show 2*(Real.log (1+Real.exp h)/2) = Real.log (1+Real.exp h) by ring,
      Real.exp_log (by positivity),show 1+Real.exp h-1 = Real.exp h by ring,Real.log_exp]
  simpa only [inv] using (naturalActivity_isingNaturalParameter (naturalIsingCoupling_pos h)).symm

private theorem hasDerivAt_naturalIsingCoupling (h : ℝ) :
    HasDerivAt naturalIsingCoupling (naturalBondParameter h/2) h :=
  (((Real.hasDerivAt_exp h).const_add 1).log (by positivity : 1+Real.exp h ≠ 0)).div_const 2

def graphNaturalCorrelation (G : Graph V E) (h : ℝ) (s z : V) : ℝ :=
  sourceCorrelation G (fun _ => naturalActivity h) s z

theorem graphNaturalCorrelation_nonneg (G : Graph V E) (h : ℝ) (s z : V) :
    0 ≤ graphNaturalCorrelation G h s z :=
  sourceCorrelation_nonneg G _ (fun _ => (naturalActivity_pos h).le) s z

theorem graphNaturalCorrelation_mono (G : Graph V E) (s z : V) :
    Monotone (fun h => graphNaturalCorrelation G h s z) := by
  intro a b hab
  change sourceCorrelation G (fun _ => naturalActivity a) s z ≤
    sourceCorrelation G (fun _ => naturalActivity b) s z
  simp only [← sourceCorrelationOn_univ]
  apply sourceCorrelationOn_mono G Finset.univ (fun _ => (naturalActivity_pos a).le)
    (fun _ => (naturalActivity_lt_one b).le)
  intro e
  unfold naturalActivity
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [Real.exp_le_exp.mpr hab]

/-- Lebowitz's four-point estimate as an upper bound on the derivative
of the finite-box correlation matrix. Here each bond is counted once. -/
theorem graphNaturalCorrelation_response (G : Graph V E) (h : ℝ) (s z : V) :
    ∃ d : ℝ, HasDerivAt (fun t => graphNaturalCorrelation G t s z) d h ∧
      d ≤ ∑ e, (graphNaturalCorrelation G h s (G.src e)*graphNaturalCorrelation G h (G.dst e) z +
        graphNaturalCorrelation G h s (G.dst e)*graphNaturalCorrelation G h (G.src e) z) := by
  let q := twoSource s z
  let qE (e : E) := twoSource (G.src e) (G.dst e)
  let a := fun _ : E => naturalActivity h
  let K := naturalIsingCoupling h
  let m := fun p => spinSourceMoment G p K
  let cov (e : E) := sourceSum G a (q+qE e)/sourceSum G a 0 -
    sourceCorrelation G a s z * sourceCorrelation G a (G.src e) (G.dst e)
  have read (p : Bits V) : m p/m 0 = sourceSum G a p / sourceSum G a 0 := by
    dsimp only [m,K,a]
    rw [spinSourceMoment_readout,naturalIsingCoupling_activity]
  have pos : 0 < m 0 := spinSourceMoment_zero_pos G K
  have response := (hasDerivAt_spinSourceMoment G q K).div
    (hasDerivAt_spinSourceMoment G 0 K) pos.ne'
  have slope :
      ((∑ e, m (q+qE e))*m 0 - m q*(∑ e, m (0+qE e)))/(m 0)^2 = ∑ e, cov e := by
    simp only [cov,sourceCorrelation,← read,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,
      zero_add]
    field_simp [pos.ne']
    rfl
  change HasDerivAt (fun t => spinSourceMoment G q t / spinSourceMoment G 0 t)
    (((∑ e, m (q+qE e))*m 0 - m q*(∑ e, m (0+qE e)))/(m 0)^2) K at response
  rw [slope] at response
  have full := response.comp h (hasDerivAt_naturalIsingCoupling h)
  have identity : (fun t => spinSourceMoment G q (naturalIsingCoupling t) /
    spinSourceMoment G 0 (naturalIsingCoupling t)) = fun t => graphNaturalCorrelation G t s z := by
    funext t
    rw [spinSourceMoment_readout,naturalIsingCoupling_activity]
    rfl
  change HasDerivAt (fun t => spinSourceMoment G q (naturalIsingCoupling t) /
    spinSourceMoment G 0 (naturalIsingCoupling t)) _ h at full
  rw [identity] at full
  refine ⟨_,full,?_⟩
  let bound (e : E) :=
    graphNaturalCorrelation G h s (G.src e)*graphNaturalCorrelation G h (G.dst e) z +
      graphNaturalCorrelation G h s (G.dst e)*graphNaturalCorrelation G h (G.src e) z
  have cap (e : E) : cov e ≤ bound e := by
    unfold bound graphNaturalCorrelation
    rw [sourceCorrelation_symm G _ (G.dst e) z,sourceCorrelation_symm G _ (G.src e) z]
    exact source_four_point_covariance_le G a (fun _ => (naturalActivity_pos h).le) s z _ _
  have nonneg : 0 ≤ ∑ e, bound e := by
    exact Finset.sum_nonneg fun e _ => add_nonneg
      (mul_nonneg (graphNaturalCorrelation_nonneg G _ _ _) (graphNaturalCorrelation_nonneg G _ _ _))
      (mul_nonneg (graphNaturalCorrelation_nonneg G _ _ _) (graphNaturalCorrelation_nonneg G _ _ _))
  have p : 0 ≤ naturalBondParameter h/2 ∧ naturalBondParameter h/2 ≤ 1 := by
    unfold naturalBondParameter
    constructor
    · positivity
    · have hp : Real.exp h/(1+Real.exp h) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith only [hp]
  exact (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun e _ => cap e) p.1).trans
    ((mul_le_mul_of_nonneg_left p.2 nonneg).trans_eq (mul_one _))

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.RelayChamberCorrelationResponse

-- P1 SOURCE PaperA.RelayChamberCriticalFiberGap block
/-
module

public import PaperA.RelayChamberCriticalRowWindow
public import PaperA.RelayChamberPauliFourierReadout
public import PaperA.NativeProtectionIntegerGauge

/-! Spectral readout for Appendix O.1 in the complete four-dimensional
reference bath. The reflected-window row estimate is explicit on the cold side. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open Filter PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.Ising.StaticWinding PaperA.Relay PaperA.PauliSlabScan
open PaperA.CompletePauliLift

variable {L : ℕ} [NeZero L]

theorem nativeLogicalFiberGap_ge_through_plusCriticalPenalty_at_radius
    (hL : 5 ≤ L) (logLarge : 1 ≤ Real.log (L : ℝ)) (room : 10*criticalChamberRadius L+2<L)
    {w γ : ℝ} (hw : 0 < w) (hot : w ≤ plusCriticalPenalty) (hγ : 0 < γ) :
    referenceRateFloor w γ *
      Real.exp (-(6*(20790+639*plusCriticalPenalty)*Real.sqrt ((L : ℝ)*Real.log L))) ≤
      nativeLogicalFiberGap hL w γ := by
  let base := nativeIntegerFilling hL
  have gPos : 0 < referenceRateFloor w γ := mul_pos hγ (PaperA.PairChainSurvival.gw_bounds w).1
  apply nativeLogicalFiberGap_ge_of_signedCharacters hL base w _ hγ
  intro χ nonzero f
  exact nativePinched_signed_gap_through_plusCriticalPenalty_at_radius hL logLarge room hw hot gPos
    base χ nonzero (referenceRelayRates γ hγ) (native_reference_rate_floor hL base χ hw.le hγ) f

theorem nativeLogicalFiberGap_ge_cold_plusCriticalWindow_at_radius
    (hL : 5 ≤ L) (logLarge : 1 ≤ Real.log (L : ℝ)) (room : 10*criticalChamberRadius L+2<L)
    {K₀ K A c W γ : ℝ} (h₀ : 0 < K₀) (low : K₀ ≤ K) (high : K ≤ plusCriticalCoupling) (hA : 0 ≤ A)
    (window : (nativeXiPaperPenalty K-plusCriticalPenalty)*((L : ℝ)*Real.log L) ≤ c)
    (rows : let R := criticalChamberRadius L
      ∀ t ∈ Set.Icc (isingNaturalParameter K) (2*isingNaturalParameter plusCriticalCoupling-isingNaturalParameter K),
        ∀ s : BoxVertex R, ∑ z : BoxVertex R, cubeCorrelation (naturalActivity t) R s z ^ 2 ≤ A*Real.log ((R : ℝ)+1))
    (hW : nativeXiPaperPenalty K ≤ W) (hγ : 0 < γ) :
    let w := nativeXiPaperPenalty K
    let C₀ := 20850+639*W+6*(162+648*A)*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh plusCriticalCoupling)))^2
    referenceRateFloor w γ * Real.exp (-(6*C₀*Real.sqrt ((L : ℝ)*Real.log L))) ≤
      nativeLogicalFiberGap hL w γ := by
  let base := nativeIntegerFilling hL
  let w := nativeXiPaperPenalty K
  have hw : 0 ≤ w := (nativeXiPaperPenalty_pos (h₀.trans_le low)).le
  have gPos : 0 < referenceRateFloor w γ := mul_pos hγ (PaperA.PairChainSurvival.gw_bounds w).1
  apply nativeLogicalFiberGap_ge_of_signedCharacters hL base w _ hγ
  intro χ nonzero f
  exact nativePinched_signed_gap_cold_plusCriticalWindow_at_radius hL logLarge room h₀ low high hA
    window rows hW gPos base χ nonzero (referenceRelayRates γ hγ)
    (native_reference_rate_floor hL base χ hw hγ) f

theorem nativeLogicalFiberGap_ge_cold_plusCriticalWindow_of_centerRows_at_radius
    (hL : 5 ≤ L) (logLarge : 1 ≤ Real.log (L : ℝ)) (room : 10*criticalChamberRadius L+2<L)
    {K₀ K A B c W γ : ℝ} (h₀ : 0 < K₀) (low : K₀ ≤ K) (high : K ≤ plusCriticalCoupling)
    (hA : 0 < A) (hB : 0 ≤ B)
    (width : 64*A*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh plusCriticalCoupling))) ≤ 1)
    (window : (nativeXiPaperPenalty K-plusCriticalPenalty)*((L : ℝ)*Real.log L) ≤ c)
    (centerRows : let R := criticalChamberRadius L
      ∀ s : BoxVertex R, ∑ z : BoxVertex R, cubeCorrelation (Real.tanh plusCriticalCoupling) R s z ≤ A*(R : ℝ)^2)
    (centerSquares : let R := criticalChamberRadius L
      ∀ s : BoxVertex R, ∑ z : BoxVertex R, cubeCorrelation (Real.tanh plusCriticalCoupling) R s z ^ 2 ≤ B*Real.log ((R : ℝ)+1))
    (hW : nativeXiPaperPenalty K ≤ W) (hγ : 0 < γ) :
    let w := nativeXiPaperPenalty K
    let C₀ := 20850+639*W+6*(162+648*(2*B))*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh plusCriticalCoupling)))^2
    referenceRateFloor w γ * Real.exp (-(6*C₀*Real.sqrt ((L : ℝ)*Real.log L))) ≤
      nativeLogicalFiberGap hL w γ :=
  nativeLogicalFiberGap_ge_cold_plusCriticalWindow_at_radius hL logLarge room h₀ low high
    (mul_nonneg (by norm_num) hB) window
    (plusCriticalCube_rows_in_penaltyWindow (by omega : 4 ≤ L) logLarge h₀ low high hA hB
      width window centerRows centerSquares) hW hγ

omit [NeZero L] in
theorem nativeLogicalFiberGap_ge_through_plusCriticalPenalty_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ hN : 5 ≤ n, ∀ [NeZero n], ∀ {w γ : ℝ}, 0 < w →
      w ≤ plusCriticalPenalty → 0 < γ →
      referenceRateFloor w γ *
        Real.exp (-(6*(20790+639*plusCriticalPenalty)*Real.sqrt ((n : ℝ)*Real.log n))) ≤
        nativeLogicalFiberGap hN w γ := by
  have large : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [criticalChamberRadius_room_eventually,large] with n geometry big hN neZero w γ hw hot hγ
  have logLarge : 1 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) big
  exact nativeLogicalFiberGap_ge_through_plusCriticalPenalty_at_radius hN logLarge geometry.2.2 hw hot hγ

omit [NeZero L] in
/-- The paper's cold penalty interval at all sufficiently large sizes.
The critical row constants are uniform over free cubes. -/
theorem nativeLogicalFiberGap_ge_coldWindow_of_uniform_centerRows_eventually
    {K₀ A B c γ : ℝ} (h₀ : 0 < K₀) (h₀c : K₀ < plusCriticalCoupling)
    (hA : 0 < A) (hB : 0 ≤ B) (hγ : 0 < γ)
    (width : 64*A*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh plusCriticalCoupling))) ≤ 1)
    (centerRows : ∀ R : ℕ, 0 < R → ∀ s : BoxVertex R, ∑ z : BoxVertex R,
      cubeCorrelation (Real.tanh plusCriticalCoupling) R s z ≤ A*(R : ℝ)^2)
    (centerSquares : ∀ R : ℕ, 0 < R → ∀ s : BoxVertex R, ∑ z : BoxVertex R,
      cubeCorrelation (Real.tanh plusCriticalCoupling) R s z ^ 2 ≤ B*Real.log ((R : ℝ)+1)) :
    let W := nativeXiPaperPenalty K₀
    let C₀ := 20850+639*W+6*(162+648*(2*B))*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh plusCriticalCoupling)))^2
    ∀ᶠ n : ℕ in atTop, ∀ hN : 5 ≤ n, ∀ [NeZero n],
      ∀ w ∈ Set.Icc plusCriticalPenalty (plusCriticalPenalty+c/((n : ℝ)*Real.log n)),
        referenceRateFloor w γ * Real.exp (-(6*C₀*Real.sqrt ((n : ℝ)*Real.log n))) ≤
          nativeLogicalFiberGap hN w γ := by
  intro W C₀
  let d := W-plusCriticalPenalty
  have actOrder : Real.tanh K₀ < Real.tanh plusCriticalCoupling := by
    refine lt_of_le_of_ne ?_ (fun eq => h₀c.ne (Real.tanh_injective eq))
    simpa only [nativeXiPaperPenalty_activity plusCriticalCoupling_pos] using native_xi_paper_activity_lower h₀ h₀c.le
  have dPos : 0 < d := by
    have order := Real.log_lt_log (native_xi_positive_tanh h₀) actOrder
    dsimp only [d,W,nativeXiPaperPenalty,plusCriticalPenalty]
    linarith only [order]
  have logReady : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have gapReady : ∀ᶠ n : ℕ in atTop, c/d ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [criticalChamberRadius_room_eventually,logReady,gapReady] with n geometry large scale hN nz w hw
  let ℓ := (n : ℝ)*Real.log n
  have logLarge : 1 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) large
  have nPos : 0 < (n : ℝ) := (Real.exp_pos 1).trans_le large
  have ℓPos : 0 < ℓ := mul_pos nPos (by linarith only [logLarge])
  have n_le : (n : ℝ) ≤ ℓ := le_mul_of_one_le_right nPos.le logLarge
  have ell : c ≤ d*ℓ := by
    have h := (div_le_iff₀ dPos).mp (scale.trans n_le)
    simpa only [mul_comm d ℓ] using h
  have wW : w ≤ W := by
    have h := (div_le_iff₀ ℓPos).mpr ell
    have cap := hw.2
    change w ≤ plusCriticalPenalty+c/ℓ at cap
    linarith only [cap,h]
  have wPos : 0 < w := (nativeXiPaperPenalty_pos plusCriticalCoupling_pos).trans_le hw.1
  let x := Real.exp (-w)
  let K := Real.artanh x
  have xPos : 0 < x := Real.exp_pos _
  have xLt : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr wPos)
  have xMem : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith only [xPos],xLt⟩
  have lowerX : Real.tanh K₀ ≤ x := by
    rw [← nativeXiPaperPenalty_activity h₀]
    exact Real.exp_le_exp.mpr (neg_le_neg wW)
  have upperX : x ≤ Real.tanh plusCriticalCoupling := by
    rw [← nativeXiPaperPenalty_activity plusCriticalCoupling_pos]
    exact Real.exp_le_exp.mpr (neg_le_neg hw.1)
  have low : K₀ ≤ K := by
    simpa only [Real.artanh_tanh] using
      Real.artanh_le_artanh (Real.neg_one_lt_tanh K₀) xLt lowerX
  have high : K ≤ plusCriticalCoupling := by
    simpa only [Real.artanh_tanh] using
      Real.artanh_le_artanh xMem.1 (Real.tanh_lt_one plusCriticalCoupling) upperX
  have wEq : nativeXiPaperPenalty K = w := by
    unfold nativeXiPaperPenalty K
    rw [Real.tanh_artanh xMem]
    rw [show Real.log x = -w from Real.log_exp (-w),neg_neg]
  have window : (nativeXiPaperPenalty K-plusCriticalPenalty)*((n : ℝ)*Real.log n) ≤ c := by
    rw [wEq]
    apply (le_div_iff₀ ℓPos).mp
    have cap := hw.2
    change w ≤ plusCriticalPenalty+c/ℓ at cap
    linarith only [cap]
  have base := nativeLogicalFiberGap_ge_cold_plusCriticalWindow_of_centerRows_at_radius
    hN logLarge geometry.2.2 h₀ low high hA hB width window
    (centerRows _ geometry.2.1) (centerSquares _ geometry.2.1) (wEq.trans_le wW) hγ
  change referenceRateFloor (nativeXiPaperPenalty K) γ *
    Real.exp (-(6*C₀*Real.sqrt ((n : ℝ)*Real.log n))) ≤
    nativeLogicalFiberGap hN (nativeXiPaperPenalty K) γ at base
  rw [wEq] at base
  exact base

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberCriticalFiberGap

-- P1 SOURCE PaperA.RelayChamberCriticalPorts block
/-
module

public import PaperA.RelayChamberLayoutWind
public import PaperA.RelayChamberTemperatureVariance

/-! The same critical ports can be used throughout the near-critical
window. Critical zero mass and the finite-box variance bound appear
explicitly in the hypotheses. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding

def naturalActivity (h : ℝ) : ℝ := Real.exp h / (2+Real.exp h)

theorem naturalActivity_pos (h : ℝ) : 0 < naturalActivity h := by unfold naturalActivity; positivity

theorem naturalActivity_lt_one (h : ℝ) : naturalActivity h < 1 := by
  unfold naturalActivity
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem bondFromActivity_natural {E : Type*} (h : ℝ) :
    bondFromActivity (fun _ : E => naturalActivity h) = fun _ => naturalBondParameter h := by
  funext e
  unfold bondFromActivity naturalActivity naturalBondParameter
  have d : 0 < 2+Real.exp h := by positivity
  have b : 0 < 1+Real.exp h := by positivity
  have d' : 0 < 1+Real.exp h/(2+Real.exp h) := by positivity
  field_simp [d.ne', b.ne', d'.ne']
  ring

def criticalPortFloor4 (R : ℕ) : ℝ := (8*(2*(R : ℝ)+1)^3)⁻¹

def criticalWindowPortFloor4 (R : ℕ) (C c : ℝ) : ℝ :=
  (criticalPortFloor4 R)^2 * Real.exp (-(C*c^2*Real.log ((R : ℝ)+1)))

theorem criticalWindowPortFloor4_pos (R : ℕ) (C c : ℝ) : 0 < criticalWindowPortFloor4 R C c := by
  unfold criticalWindowPortFloor4 criticalPortFloor4
  positivity

/-- Quantitative activity-window statement for the fixed critical port
pair. For (aR^2 le c), the variance bound (C R^4log(R+1))
costs the factor (exp[-C c^2log(R+1)]). -/
theorem exists_critical_window_port_pair (R : ℕ) (d : Axis) (h a C c : ℝ)
    (ha : 0 ≤ a) (hC : 0 ≤ C)
    (window : a*(R : ℝ)^2 ≤ c)
    (massZero : nativeAxialMass (naturalActivity_pos h) (naturalActivity_lt_one h).le = 0)
    (variance : ∀ t ∈ Set.Icc (h-a) (h+a),
      naturalOpenEdgeVariance (boxGraph R) t ≤ C*(R : ℝ)^4*Real.log ((R : ℝ)+1)) :
    ∃ u v : BoxVertex R, (u d).val = 0 ∧ (v d).val = 2*R ∧
      (∀ j, j ≠ d → u j = v j) ∧
      criticalWindowPortFloor4 R C c ≤ cubeCorrelation (naturalActivity (h-a)) R (center R) u ∧
      criticalWindowPortFloor4 R C c ≤ cubeCorrelation (naturalActivity (h-a)) R (center R) v := by
  let x := naturalActivity h
  let y := naturalActivity (h-a)
  let q := criticalPortFloor4 R
  let D := C*(R : ℝ)^4*Real.log ((R : ℝ)+1)
  have qpos : 0 < q := by unfold q criticalPortFloor4; positivity
  have floor : chamberPortFloor (naturalActivity_pos h) (naturalActivity_lt_one h).le R = q := by
    change Real.exp (-(nativeAxialMass (naturalActivity_pos h) (naturalActivity_lt_one h).le *
      (R+1 : ℕ))) / (8*(2*(R : ℝ)+1)^3) = _
    rw [massZero, zero_mul, neg_zero, Real.exp_zero, one_div]
    rfl
  have cost : D*a^2 ≤ C*c^2*Real.log ((R : ℝ)+1) := by
    have rnonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have ℓn : 0 ≤ Real.log ((R : ℝ)+1) := Real.log_nonneg (by linarith)
    have sq := pow_le_pow_left₀ (mul_nonneg ha (sq_nonneg (R : ℝ))) window 2
    have scaled := mul_le_mul_of_nonneg_right sq (mul_nonneg hC ℓn)
    change C*(R : ℝ)^4*Real.log ((R : ℝ)+1)*a^2 ≤ _
    nlinarith only [scaled]
  obtain ⟨u,v,hu,hv,offset,first,second⟩ :=
    exists_free_chamber_port_pair (naturalActivity_pos h) (naturalActivity_lt_one h).le R d
  rw [floor] at first second
  have transfer (z : BoxVertex R) (atCritical : q ≤ cubeCorrelation x R (center R) z) :
      criticalWindowPortFloor4 R C c ≤ cubeCorrelation y R (center R) z := by
    let event (ω : Finset (BoxBond R)) := Reach (boxGraph R) ω (center R) z
    have readout (t : ℝ) : cubeCorrelation (naturalActivity t) R (center R) z =
        graphEvent (boxGraph R) (fun _ => naturalBondParameter t) event := by
      change sourceCorrelation (boxGraph R) (fun _ => naturalActivity t) (center R) z = _
      rw [sourceCorrelation_eq_fk_connected _ _
        (fun _ => ⟨(naturalActivity_pos t).le, (naturalActivity_lt_one t).le⟩), bondFromActivity_natural]
    have atH : q ≤ graphEvent (boxGraph R) (fun _ => naturalBondParameter h) event :=
      atCritical.trans_eq (readout h)
    have below := graphEvent_natural_transfer_of_variance (boxGraph R) h a D q ha event qpos.le atH variance
    calc
      _ ≤ q^2 * Real.exp (-(D*a^2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg cost)) (sq_nonneg _)
      _ ≤ _ := below.trans_eq (readout (h-a)).symm
  exact ⟨u,v,hu,hv,offset,transfer u first,transfer v second⟩

end
end PaperA.Ising.Xi

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding

/-- In the four-dimensional pinched tube, the critical-window port
floor gives both tag bounds with the original edge factors. -/
theorem exists_pinched_critical_window_tag_bounds (L R : ℕ) (d : Axis)
    (hn : 0 < pinchedChamberCount L R) (h a C c : ℝ)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (window : a*(R : ℝ)^2 ≤ c)
    (massZero : nativeAxialMass (naturalActivity_pos h) (naturalActivity_lt_one h).le = 0)
    (variance : ∀ t ∈ Set.Icc (h-a) (h+a),
      naturalOpenEdgeVariance (boxGraph R) t ≤ C*(R : ℝ)^4*Real.log ((R : ℝ)+1)) :
    let x := naturalActivity (h-a)
    let w := -Real.log x
    let pStar := (criticalWindowPortFloor4 R C c)^(2*pinchedChamberCount L R) *
      x^(pinchedChamberCount L R + pinchedRemainder L R)
    ∃ (u v : BoxVertex R), (u d).val = 0 ∧ (v d).val = 2*R ∧
      (∀ j, j ≠ d → u j = v j) ∧
      ∀ (b : Bits (PinchedBond (L := L) (R := R) d)) (t : Bit),
        let tag := chamberSourceEventMass (pinchedGraph d u v) b w
          (fun s _ => pinchedWind d u v hn s = t)
        let joint := chamberSourceEventMass (pinchedGraph d u v) b w
          (fun s ω => pinchedWitness d u v hn ω ∧ pinchedWind d u v hn s = t)
        pStar/2 ≤ tag ∧ pStar/2 ≤ joint/tag := by
  intro x w pStar
  have hx : 0 < x := naturalActivity_pos _
  have hx₁ : x < 1 := naturalActivity_lt_one _
  have hw : 0 < w := neg_pos.mpr (Real.log_neg hx hx₁)
  have eq : Real.exp (-w) = x := by change Real.exp (-(-Real.log x)) = x; rw [neg_neg, Real.exp_log hx]
  obtain ⟨u,v,hu,hv,offset,left,right⟩ := exists_critical_window_port_pair R d h a C c ha hC window massZero variance
  refine ⟨u,v,hu,hv,offset,fun b t => ?_⟩
  have result := chamberWitnessEvent_tag_bound (pinchedGraph d u v) hw
    (criticalWindowPortFloor4_pos R C c) (pinchedLeft d u v) (pinchedRight d u v) u v
    (by rwa [eq]) (by rwa [eq]) (pinchedRequired d hn) b (pinchedWind d u v hn)
    (fun _ W => pinchedWitness_supplies_odd_cycle W) t
  dsimp only at result
  simpa only [eq, pStar, pinchedWitness] using result

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberCriticalPorts

-- P1 SOURCE PaperA.RelayChamberCriticalRowWindow block
/-
module

public import PaperA.RelayChamberCanonicalCriticalGap
public import PaperA.RelayChamberCorrelationRows

/-! Four-dimensional Appendix O.1 with the infrared input applied
only at the true critical free-box activity. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.Ising.StaticWinding PaperA.Relay PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber

theorem plusCriticalCube_rows_in_physicalWindow {R : ℕ} (hR : 0 < R)
    {K₀ K A B c₁ : ℝ} (h₀ : 0 < K₀) (low : K₀ ≤ K) (high : K ≤ plusCriticalCoupling)
    (hA : 0 < A) (hB : 0 ≤ B)
    (width : 64*A*(chamberPhysicalWindowFactor K₀*c₁) ≤ 1)
    (window : (plusCriticalCoupling-K)*(R : ℝ)^2 ≤ c₁)
    (centerRows : ∀ s : BoxVertex R, ∑ z : BoxVertex R,
      cubeCorrelation (Real.tanh plusCriticalCoupling) R s z ≤ A*(R : ℝ)^2)
    (centerSquares : ∀ s : BoxVertex R, ∑ z : BoxVertex R,
      cubeCorrelation (Real.tanh plusCriticalCoupling) R s z ^ 2 ≤ B*Real.log ((R : ℝ)+1)) :
    ∀ t ∈ Set.Icc (isingNaturalParameter K) (2*isingNaturalParameter plusCriticalCoupling-isingNaturalParameter K),
      ∀ s : BoxVertex R, ∑ z : BoxVertex R, cubeCorrelation (naturalActivity t) R s z ^ 2 ≤ (2*B)*Real.log ((R : ℝ)+1) := by
  let h := isingNaturalParameter plusCriticalCoupling
  let δ := h-isingNaturalParameter K
  let M := chamberPhysicalWindowFactor K₀
  have Mn : 0 ≤ M := by
    have e : 0 < Real.exp (2*K₀)-1 := sub_pos.mpr
      (by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show 0 < 2*K₀ by linarith))
    unfold M chamberPhysicalWindowFactor
    positivity
  obtain ⟨_,δcap⟩ : 0 ≤ δ ∧ δ ≤ M*(plusCriticalCoupling-K) :=
    isingNaturalParameter_delta h₀ low high
  have δR : δ*(R : ℝ)^2 ≤ M*c₁ :=
    (mul_le_mul_of_nonneg_right δcap (sq_nonneg _)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left window Mn))
  have small : 8*δ*8*(A*(R : ℝ)^2) ≤ 1 := by
    have order := mul_le_mul_of_nonneg_left δR (show 0 ≤ 64*A by positivity)
    linarith only [order,width]
  have lowEq : h-δ = isingNaturalParameter K := by unfold δ; ring
  have highEq : h+δ = 2*isingNaturalParameter plusCriticalCoupling-isingNaturalParameter K := by unfold δ h; ring
  have rReal : 0 < (R : ℝ) := by exact_mod_cast hR
  have logn : 0 ≤ Real.log ((R : ℝ)+1) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) R])
  have center : naturalActivity h = Real.tanh plusCriticalCoupling :=
    naturalActivity_isingNaturalParameter plusCriticalCoupling_pos
  rw [← highEq,← lowEq]
  intro t ht s
  change (∑ z, graphNaturalCorrelation (boxGraph R) t s z ^ 2) ≤ (2*B)*Real.log ((R : ℝ)+1)
  rw [mul_assoc]
  apply graphNaturalCorrelation_squaredRows_of_center (boxGraph R) (by norm_num : (0 : ℝ) ≤ 8)
    (mul_pos hA (pow_pos rReal 2)) (mul_nonneg hB logn) _ small _ _ t ht s
  · intro v
    exact_mod_cast chamberBoxIncidentDegree_le R v
  · intro v
    change (∑ z, cubeCorrelation (naturalActivity h) R v z) ≤ _
    rw [center]
    exact centerRows v
  · intro v
    change (∑ z, cubeCorrelation (naturalActivity h) R v z ^ 2) ≤ _
    rw [center]
    exact centerSquares v


theorem plusCriticalCube_rows_in_penaltyWindow {L : ℕ} (size : 4 ≤ L)
    (logLarge : 1 ≤ Real.log (L : ℝ))
    {K₀ K A B c : ℝ} (h₀ : 0 < K₀) (low : K₀ ≤ K) (high : K ≤ plusCriticalCoupling)
    (hA : 0 < A) (hB : 0 ≤ B)
    (width : 64*A*(chamberPhysicalWindowFactor K₀*(c/(1-Real.tanh plusCriticalCoupling))) ≤ 1)
    (window : (nativeXiPaperPenalty K-plusCriticalPenalty)*((L : ℝ)*Real.log L) ≤ c)
    (centerRows : let R := criticalChamberRadius L
      ∀ s : BoxVertex R, ∑ z : BoxVertex R, cubeCorrelation (Real.tanh plusCriticalCoupling) R s z ≤ A*(R : ℝ)^2)
    (centerSquares : let R := criticalChamberRadius L
      ∀ s : BoxVertex R, ∑ z : BoxVertex R, cubeCorrelation (Real.tanh plusCriticalCoupling) R s z ^ 2 ≤ B*Real.log ((R : ℝ)+1)) :
    let R := criticalChamberRadius L
    ∀ t ∈ Set.Icc (isingNaturalParameter K) (2*isingNaturalParameter plusCriticalCoupling-isingNaturalParameter K),
      ∀ s : BoxVertex R, ∑ z : BoxVertex R, cubeCorrelation (naturalActivity t) R s z ^ 2 ≤ (2*B)*Real.log ((R : ℝ)+1) := by
  let R := criticalChamberRadius L
  let ℓ := (L : ℝ)*Real.log L
  let D := 1-Real.tanh plusCriticalCoupling
  obtain ⟨rPos,rCap,_⟩ := criticalChamberRadius_cost size logLarge
  have ℓn : 0 ≤ ℓ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have dn : 0 ≤ D := (sub_pos.mpr (Real.tanh_lt_one _)).le
  have rk : (R : ℝ)^2 ≤ ℓ :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) rCap 2).trans_eq (Real.sq_sqrt ℓn)
  have band : (plusCriticalCoupling-K)*(R : ℝ)^2 ≤ c/D := by
    calc
      _ ≤ (plusCriticalCoupling-K)*ℓ := mul_le_mul_of_nonneg_left rk (sub_nonneg.mpr high)
      _ ≤ ((nativeXiPaperPenalty K-plusCriticalPenalty)/D)*ℓ :=
        mul_le_mul_of_nonneg_right (couplingDifference_le_penaltyDifference (h₀.trans_le low) high) ℓn
      _ = ((nativeXiPaperPenalty K-plusCriticalPenalty)*ℓ)/D := by ring
      _ ≤ _ := div_le_div_of_nonneg_right window dn
  exact plusCriticalCube_rows_in_physicalWindow rPos h₀ low high hA hB width band centerRows centerSquares

variable {L R : ℕ} [NeZero L]

theorem nativePinched_signed_gap_cold_plusCriticalPhysicalWindow_of_centerRows
    (hL : 5 ≤ L) (hR : 0 < R) (room : 10*R+2<L)
    {K₀ K A B c₁ W g : ℝ} (h₀ : 0 < K₀) (low : K₀ ≤ K) (high : K ≤ plusCriticalCoupling)
    (hA : 0 < A) (hB : 0 ≤ B)
    (width : 64*A*(chamberPhysicalWindowFactor K₀*c₁) ≤ 1)
    (window : (plusCriticalCoupling-K)*(R : ℝ)^2 ≤ c₁)
    (centerRows : ∀ s : BoxVertex R, ∑ z : BoxVertex R,
      cubeCorrelation (Real.tanh plusCriticalCoupling) R s z ≤ A*(R : ℝ)^2)
    (centerSquares : ∀ s : BoxVertex R, ∑ z : BoxVertex R,
      cubeCorrelation (Real.tanh plusCriticalCoupling) R s z ^ 2 ≤ B*Real.log ((R : ℝ)+1))
    (hW : nativeXiPaperPenalty K ≤ W) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => nativeXiPaperPenalty K)
      (fun _ => nativeXiPaperPenalty K) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let w := nativeXiPaperPenalty K
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    let C₀ := 20850+639*W+6*(162+648*(2*B))*(chamberPhysicalWindowFactor K₀*c₁)^2
    (g*Real.exp (-(C₀*criticalChamberCost L R))) *
      (∑ s, sys.π s * (f s)^2) ≤ sys.energy f :=
  nativePinched_signed_gap_critical_physical_of_rows hL hR room h₀ low high
    (mul_nonneg (by norm_num) hB) window nativeAxialMass_at_plusCriticalNatural_eq_zero
    (plusCriticalCube_rows_in_physicalWindow hR h₀ low high hA hB width window centerRows centerSquares)
    hW hg base χ nonzero rates floor f

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberCriticalRowWindow

-- P1 SOURCE PaperA.RelayChamberExpandedArc block
/-
module

public import PaperA.RelayChamberPinchedReferenceBits
public import PaperA.RelayChamberLiftedChunks

/-! Enlarge a short cyclic arc to contain a lifted job piece near its
reference anchor, including when either interval straddles the seam. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.IntCast Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus

variable {L : ℕ} [NeZero L]

def chamberExpandedArc (A : Arc L) (S : ℕ) (room : A.width+2*S < L) : Arc L :=
  ⟨A.start-(S : Fin L),A.width+2*S,room⟩

theorem chamberExpandedArc_contains_move (A : Arc L) (S : ℕ) (room : A.width+2*S < L)
    {x y : Fin L} (inside : A.contains x) (t : ℕ) (short : t ≤ S)
    (step : y=x+(t : Fin L) ∨ x=y+(t : Fin L)) : (chamberExpandedArc A S room).contains y := by
  let k := (x-A.start).val
  have limit : k ≤ A.width := inside
  have castK : (k : Fin L) = x-A.start := Fin.cast_val_eq_self _
  change (y-(A.start-(S : Fin L))).val ≤ A.width+2*S
  rcases step with move | move
  · rw [show y-(A.start-(S : Fin L)) = ((k+S+t : ℕ) : Fin L) from by
      rw [move,Nat.cast_add,Nat.cast_add,castK]
      abel,Fin.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · have eq : y=x-(t : Fin L) := by rw [move,add_sub_cancel_right]
    rw [show y-(A.start-(S : Fin L)) = ((k+(S-t) : ℕ) : Fin L) from by
      rw [eq,Nat.cast_add,castK,Arc.cast_diff short]
      abel,Fin.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

theorem chamberExpandedArc_contains_integer (A : Arc L) (S : ℕ) (room : A.width+2*S < L)
    {a b : ℤ} (inside : A.contains (chamberIntegerResidue L a))
    (near : a-(S : ℤ) ≤ b ∧ b ≤ a+(S : ℤ)) : (chamberExpandedArc A S room).contains (chamberIntegerResidue L b) := by
  have shift (z : ℤ) (t : ℕ) : chamberIntegerResidue L (z+(t : ℤ)) =
      chamberIntegerResidue L z + (t : Fin L) := by
    change ((z+(t : ℤ) : ℤ) : Fin L) = _
    rw [chamberFin_intCast_addNat,Nat.cast_add,Fin.cast_val_eq_self]
    rfl
  by_cases le : a≤b
  · let t := (b-a).toNat
    have tCast : (t : ℤ)=b-a := Int.toNat_of_nonneg (sub_nonneg.mpr le)
    have short : t≤S := by omega
    have eq : b=a+(t : ℤ) := by omega
    exact chamberExpandedArc_contains_move A S room inside t short (.inl (eq ▸ shift a t))
  · let t := (a-b).toNat
    have tCast : (t : ℤ)=a-b := Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_not_ge le))
    have short : t≤S := by omega
    have eq : a=b+(t : ℤ) := by omega
    exact chamberExpandedArc_contains_move A S room inside t short (.inr (eq ▸ shift b t))

theorem ChamberIntegerWalk.bonds_inside_expanded_axis {a b : ChamberIntegerVertex} {word : List (Bond L)}
    (walk : ChamberIntegerWalk L a b word) (A : Arc L) (S : ℕ) (room : A.width+2*S<L) (d : Axis)
    (atStart : A.contains (chamberIntegerResidue L (a d))) (short : word.length ≤ S) :
    ∀ e ∈ word, (chamberExpandedArc A S room).contains ((graph L).src e d) ∧
      (chamberExpandedArc A S room).contains ((graph L).dst e d) := by
  intro e mem
  obtain ⟨x,y,ends,near⟩ := walk.bond_endpoints_near_start e mem
  have le : (word.length : ℤ) ≤ (S : ℤ) := by exact_mod_cast short
  have xI : (chamberExpandedArc A S room).contains (chamberProjectInteger L x d) :=
    chamberExpandedArc_contains_integer A S room atStart (by have p := (near d).1; omega)
  have yI : (chamberExpandedArc A S room).contains (chamberProjectInteger L y d) :=
    chamberExpandedArc_contains_integer A S room atStart (by have p := (near d).2; omega)
  rcases ends with ⟨src,dst⟩ | ⟨src,dst⟩
  · simpa only [src,dst] using And.intro xI yI
  · simpa only [src,dst] using And.intro yI xI

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberExpandedArc

-- P1 SOURCE PaperA.RelayChamberFixedCutAveraging block
/-
module

public import PaperA.RelayChamberFixedCutDirichlet

/-! Average the chamber variance over exactly the realized exterior and
tag fibers, with the other physical sector fixed in each fiber. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay PaperA.Relay.Scan PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.FiniteCayleyGap

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

namespace ChamberGaugeTubes

variable (T : ChamberGaugeTubes L M axis)

abbrev ConditionKey :=
  Set.range (fun s : PhysicalSector L => (T.exterior s,T.tag s))

instance conditionKeyFintype : Fintype T.ConditionKey := Fintype.ofFinite _

def conditionKey (s : PhysicalSector L) : T.ConditionKey :=
  ⟨(T.exterior s,T.tag s),⟨s,rfl⟩⟩

def conditionRepresentative (b : T.ConditionKey) : PhysicalSector L :=
  b.property.choose

theorem conditionRepresentative_key (b : T.ConditionKey) : T.conditionKey (T.conditionRepresentative b) = b :=
  Subtype.ext b.property.choose_spec

abbrev ConditionFiber (b : T.ConditionKey) :=
  T.TagFiber (T.conditionRepresentative b) (T.tag (T.conditionRepresentative b))

def conditionRepresentative_in (b : T.ConditionKey) : T.ConditionFiber b :=
  ⟨⟨T.conditionRepresentative b,rfl⟩,rfl⟩

def conditionFiberEquiv (b : T.ConditionKey) :
    T.ConditionFiber b ≃ {s : PhysicalSector L // T.conditionKey s = b} where
  toFun s := ⟨s.val.val,(Subtype.ext (Prod.ext s.val.property s.property)).trans (T.conditionRepresentative_key b)⟩
  invFun s :=
    let keyEq := congrArg Subtype.val (s.property.trans (T.conditionRepresentative_key b).symm)
    ⟨⟨s.val,congrArg Prod.fst keyEq⟩,congrArg Prod.snd keyEq⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

def conditionEquiv : (Σ b : T.ConditionKey, T.ConditionFiber b) ≃ PhysicalSector L :=
  (Equiv.sigmaCongrRight T.conditionFiberEquiv).trans (Equiv.sigmaFiberEquiv T.conditionKey)

theorem sum_conditionFibers (F : PhysicalSector L → ℝ) :
    (∑ b : T.ConditionKey, ∑ s : T.ConditionFiber b, F s.val.val) = ∑ s, F s := by
  calc
    _ = ∑ p : Σ b : T.ConditionKey, T.ConditionFiber b, F p.2.val.val :=
      (Fintype.sum_sigma (fun p : Σ b : T.ConditionKey, T.ConditionFiber b => F p.2.val.val)).symm
    _ = _ := Equiv.sum_comp T.conditionEquiv F

end ChamberGaugeTubes

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)
variable (hL : 5 ≤ L)

def averagedChamberVariance (w : ℝ) (kind : PauliKind) (f : Syndrome (L := L) → ℝ) : ℝ :=
  let T := P.tubes hL
  ∑ other : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) other *
    ∑ b : T.ConditionKey,
      let a := T.conditionRepresentative b
      T.tagMass (fun _ => w) a (T.tag a) *
        finiteVariance (P.conditionedChamberFiberLaw hL a (T.tag a) w)
          (fun s => f (syndromeWithActiveMask kind s.val.val other))

theorem chamberConditionMass_pos (w : ℝ) (b : (P.tubes hL).ConditionKey) :
    let T := P.tubes hL
    let a := T.conditionRepresentative b
    0 < T.tagMass (fun _ => w) a (T.tag a) := by
  intro T a
  have pos (s : PhysicalSector L) : 0 < Ising.Torus.sectorLaw (fun _ => w) s :=
    div_pos (chamberGibbsWeight_pos w s.val) (physical_partition_pos (fun _ => w))
  exact Finset.sum_pos' (fun s _ => (pos s.val.val).le)
    ⟨T.conditionRepresentative_in b,Finset.mem_univ _,pos a⟩

theorem chamberSyndrome_expectation (w : ℝ) (kind : PauliKind) (F : Syndrome (L := L) → ℝ) :
    (∑ other : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) other *
      ∑ s : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) s * F (syndromeWithActiveMask kind s other)) =
      ∑ s, syndromeGibbsWeight (fun _ => w) (fun _ => w) s * F s := by
  let e : (PhysicalSector L × PhysicalSector L) ≃ Syndrome (L := L) :=
    match kind with
    | .x => physicalSectorsEquiv
    | .z => (Equiv.prodComm _ _).trans physicalSectorsEquiv
  have pair (p : PhysicalSector L × PhysicalSector L) : e p = syndromeWithActiveMask kind p.2 p.1 := by
    cases kind <;> rfl
  have weight (other s : PhysicalSector L) :
     syndromeGibbsWeight (fun _ => w) (fun _ => w) (e (other,s)) =
       Ising.Torus.sectorLaw (fun _ => w) other * Ising.Torus.sectorLaw (fun _ => w) s := by
    cases kind
    · exact syndromeLaw_eq_twoSector (fun _ => w) (fun _ => w) other s
    · exact (syndromeLaw_eq_twoSector (fun _ => w) (fun _ => w) s other).trans (mul_comm _ _)
  rw [← Equiv.sum_comp e (fun s => syndromeGibbsWeight (fun _ => w) (fun _ => w) s * F s),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro other _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [weight,pair,mul_assoc]

variable [NeZero M]

theorem averagedChamberVariance_le_nativeDiff {w : ℝ} (hw : 0 ≤ w)
    (kind : PauliKind) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (rates : SingleFaceKMSRates (L := L)) (f : Syndrome (L := L) → ℝ) :
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w)
      ((P.reference hL).gaugeSection hL kind) χ rates
    P.averagedChamberVariance hL w kind f ≤ chamberVarianceCoefficient L R w *
      ∑ s, sys.π s * ∑ a : SingleFaceLabel L, sys.diff f s a ^ 2 := by
  intro sys
  let T := P.tubes hL
  let C := chamberVarianceCoefficient L R w
  let π := Ising.Torus.sectorLaw (L := L) (fun _ => w)
  let cost (s : Syndrome (L := L)) := ∑ a : SingleFaceLabel L, sys.diff f s a ^ 2
  let state (other s : PhysicalSector L) := syndromeWithActiveMask kind s other
  let score (other : PhysicalSector L) (b : T.ConditionKey) :=
    let a := T.conditionRepresentative b
    T.tagMass (fun _ => w) a (T.tag a) *
      finiteVariance (P.conditionedChamberFiberLaw hL a (T.tag a) w)
        (fun s => f (state other s.val.val))
  have compare (other : PhysicalSector L) (b : T.ConditionKey) :
      score other b ≤ C * ∑ s : T.ConditionFiber b, π s.val.val * cost (state other s.val.val) := by
    let a := T.conditionRepresentative b
    let m := T.tagMass (fun _ => w) a (T.tag a)
    have h := P.conditionedChamberVariance_le_nativeDiff hL a (T.tag a) (T.sum_tags hL a)
      (T.conditionRepresentative_in b) hw kind χ rates other f
    have mpos : 0 < m := P.chamberConditionMass_pos hL w b
    refine (mul_le_mul_of_nonneg_left h mpos.le).trans_eq ?_
    change m * (C * ∑ s : T.ConditionFiber b,
      (π s.val.val/m) * cost (state other s.val.val)) = _
    rw [mul_left_comm m C,Finset.mul_sum]
    apply congrArg (C * ·)
    apply Finset.sum_congr rfl
    intro s _
    rw [← mul_assoc,mul_comm m,div_mul_cancel₀ _ mpos.ne']
  have byOther (other : PhysicalSector L) :
      (∑ b, score other b) ≤ C * ∑ s, π s * cost (state other s) := by
    calc
      _ ≤ ∑ b : T.ConditionKey, C * ∑ s : T.ConditionFiber b, π s.val.val * cost (state other s.val.val) :=
        Finset.sum_le_sum fun b _ => compare other b
      _ = _ := by
        rw [← Finset.mul_sum,T.sum_conditionFibers (fun s => π s * cost (state other s))]
  change (∑ other, π other * ∑ b, score other b) ≤ C * ∑ s, sys.π s * cost s
  calc
    _ ≤ ∑ other, π other * (C * ∑ s, π s * cost (state other s)) :=
      Finset.sum_le_sum fun other _ => mul_le_mul_of_nonneg_left (byOther other) (Ising.Torus.sectorLaw_nonneg _ _)
    _ = _ := by
      simp_rw [mul_left_comm (π _) C]
      rw [← Finset.mul_sum]
      exact congrArg (C * ·) (chamberSyndrome_expectation w kind cost)

theorem averagedChamberVariance_le_energy {w g : ℝ} (hw : 0 ≤ w) (hg : 0 < g)
    (kind : PauliKind) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s a, g ≤ (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w)
      ((P.reference hL).gaugeSection hL kind) χ rates).rate s a)
    (f : Syndrome (L := L) → ℝ) :
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w)
      ((P.reference hL).gaugeSection hL kind) χ rates
    P.averagedChamberVariance hL w kind f ≤
      ((((64*L^4*R : ℕ) : ℝ)^2*Real.exp (192*w*(R : ℝ)))/g)*sys.energy f := by
  intro sys
  let H := ∑ s, sys.π s * ∑ a, sys.diff f s a ^ 2
  have rate : g * H ≤ 2*sys.energy f := by
    unfold H SignedSystem.energy
    rw [← mul_assoc,show (2 : ℝ)*(1/2)=1 by norm_num,one_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [← mul_assoc,mul_comm g]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (floor s a) (sys.mass_pos s).le) (sq_nonneg _)
  have Hcap : H ≤ (2*sys.energy f)/g := (le_div_iff₀ hg).mpr (by rwa [mul_comm])
  calc
    _ ≤ chamberVarianceCoefficient L R w * H :=
      P.averagedChamberVariance_le_nativeDiff hL hw kind χ rates f
    _ ≤ chamberVarianceCoefficient L R w * ((2*sys.energy f)/g) :=
      mul_le_mul_of_nonneg_left Hcap (by unfold chamberVarianceCoefficient; positivity)
    _ = _ := by unfold chamberVarianceCoefficient; ring

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutAveraging

-- P1 SOURCE PaperA.RelayChamberFixedCutChart block
/-
module

public import PaperA.RelayChamberFixedCutVariance
public import PaperA.RelayChamberFixedCutTensorization

/-! Match the local graph Gibbs law of a fixed-cut fiber with the
physical fixed-source states on the native rectangular chamber. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.FiniteCayleyGap

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

namespace ChamberSourceChart

variable {V E : Type*} [Fintype E] {G : Graph V E} {A : Finset (Bond L)}
variable (C : ChamberSourceChart A G)

def affineBoundary (ref : Bits E) : Bits (Vertex L) :=
  (incident (graph L)).mulVecLin (C.extend ref)

def affineStateEquiv (ref : Bits E) :
    ↥(cycles G Finset.univ) ≃ ChamberLocalState A (C.affineBoundary ref) where
  toFun q := ⟨edgeSupport (C.extend (ref+q.val)), by
    constructor
    · intro e he
      by_contra absent
      exact (mem_edgeSupport.mp he) (C.extend_supported _ e absent)
    · rw [edgeBits_edgeSupport]
      change (incident (graph L)).mulVecLin (C.extendLinear (ref+q.val)) = C.affineBoundary ref
      rw [map_add,map_add]
      change C.affineBoundary ref + (incident (graph L)).mulVecLin (C.extend q.val) = _
      rw [show (incident (graph L)).mulVecLin (C.extend q.val) = 0 from
        (C.extend_even_iff _).mpr q.property.1,add_zero]⟩
  invFun x := ⟨C.restrict (edgeBits x.val)-ref, by
    refine ⟨?_,fun e off => (off (Finset.mem_univ e)).elim⟩
    apply (C.extend_even_iff _).mp
    have support : edgeBits x.val ∈ openSpace A := fun e off => by
      simp [edgeBits,show e ∉ x.val from fun he => off (x.property.1 he)]
    change (incident (graph L)).mulVecLin (C.extendLinear (C.restrict (edgeBits x.val)-ref)) = 0
    rw [map_sub,map_sub]
    change (incident (graph L)).mulVecLin (C.extend (C.restrict (edgeBits x.val))) - C.affineBoundary ref = 0
    rw [C.extend_restrict support,x.property.2,sub_self]⟩
  left_inv q := by
    apply Subtype.ext
    change C.restrict (edgeBits (edgeSupport (C.extend (ref+q.val)))) - ref = q.val
    rw [edgeBits_edgeSupport,C.restrict_extend]
    abel
  right_inv x := by
    apply Subtype.ext
    change edgeSupport (C.extend (ref+(C.restrict (edgeBits x.val)-ref))) = x.val
    have support : edgeBits x.val ∈ openSpace A := fun e off => by
      simp [edgeBits,show e ∉ x.val from fun he => off (x.property.1 he)]
    rw [show ref+(C.restrict (edgeBits x.val)-ref) = C.restrict (edgeBits x.val) by abel,
      C.extend_restrict support,edgeSupport_edgeBits]

theorem affineStateEquiv_weight (ref : Bits E) (w : ℝ) (q : cycles G Finset.univ) :
    chamberLocalBoltzmann w (C.affineStateEquiv ref q) = gibbsWeight (fun _ => w) (ref+q.val) := by
  unfold chamberLocalBoltzmann
  change Real.exp (-w * ((edgeSupport (C.extend (ref+q.val))).card : ℝ)) = _
  rw [C.extend_edgeSupport,Finset.card_map,gibbsWeight_const_pow,← Real.exp_nat_mul,mul_comm]
  rfl

theorem affineStateEquiv_law [Fintype ↥(cycles G Finset.univ)] (ref : Bits E) (w : ℝ)
    (q : cycles G Finset.univ) :
    chamberLocalSyndromeLaw w (C.affineStateEquiv ref q) =
      gibbsWeight (fun _ => w) (ref+q.val) /
        ∑ t : cycles G Finset.univ, gibbsWeight (fun _ => w) (ref+t.val) := by
  unfold chamberLocalSyndromeLaw chamberLocalPartition
  rw [C.affineStateEquiv_weight ref w q,
    ← Equiv.sum_comp (C.affineStateEquiv ref) (chamberLocalBoltzmann w)]
  simp_rw [C.affineStateEquiv_weight ref w]

end ChamberSourceChart

namespace ChamberPinchedPair

variable (P : ChamberPinchedPair L R axis station)

def chamberChart (hL : 5 ≤ L) (j : PinchedIndex L R) :
    ChamberSourceChart (P.chamberEdges hL j) (rectGraph (pinchedChamberTop axis j)) where
  vertex := (pinchedLocal axis P.left P.right j).vertex.trans
    (pinchedNativeVertex hL axis P.shortRoom)
  edge := chamberChartRangeEquiv ((pinchedLocal axis P.left P.right j).edge.trans
    (pinchedNativeBond hL axis P.shortRoom P.left P.right P.right_axial))
  endpoints e := pinchedNativeBond_ends hL axis P.shortRoom P.left P.right P.left_axial
    P.right_axial P.ports_agree (.inr ⟨j,e⟩)

end ChamberPinchedPair

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

def chamberAnchorOnChart (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
    (parity : ∑ i, tags i = 0) (ref : (P.tubes hL).TagFiber base tags) (j : ChamberIndex L R M) :
    Bits (RectBond (pinchedChamberTop axis j.2)) :=
  fun e => (P.referenceOnChart hL base j.1 + (P.tagRepresentative hL base tags parity ref j.1).val.val)
    (.inr ⟨j.2,e⟩)

set_option maxHeartbeats 600000 in
theorem chamberCoordinateLaw_eq_native (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
    (parity : ∑ i, tags i = 0) (ref : (P.tubes hL).TagFiber base tags)
    (w : ℝ) (j : ChamberIndex L R M) (q : PinchedLocalCycle axis j.2) :
    P.localChamberLaw hL base tags parity ref w j q =
      chamberLocalSyndromeLaw w ((P.template.chamberChart hL j.2).affineStateEquiv
        (P.chamberAnchorOnChart hL base tags parity ref j) q) := by
  let a := P.chamberAnchorOnChart hL base tags parity ref j
  let C := P.template.chamberChart hL j.2
  change gibbsWeight (fun _ => w) (a+q.val) /
      (∑ t : PinchedLocalCycle axis j.2, gibbsWeight (fun _ => w) (a+t.val)) =
    chamberLocalSyndromeLaw w (C.affineStateEquiv a q)
  exact (C.affineStateEquiv_law a w q).symm

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutChart

-- P1 SOURCE PaperA.RelayChamberFixedCutDirichlet block
/-
module

public import PaperA.RelayChamberFixedCutNativeStep

/-! On each fixed exterior and tag fiber, the sum of chamber differences
is bounded by the native signed single-face differences. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay PaperA.Relay.Scan PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.FiniteCayleyGap PaperA.FiniteProductVariance

variable {L R M : ℕ} [NeZero L] [NeZero M] {axis station : Axis}

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)
variable (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
variable (parity : ∑ i, tags i = 0) (ref : (P.tubes hL).TagFiber base tags)

theorem chamberCycleJump_diff [DecidableEq (ChamberIndex L R M)]
    (kind : PauliKind) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (rates : SingleFaceKMSRates (L := L)) (w : ℝ) (other : PhysicalSector L)
    (f : Syndrome (L := L) → ℝ)
    (x : ChamberCoordinates L R M axis) (j : ChamberIndex L R M)
    (a : ChamberLocalFace (P.template.chamberBox j.2)) :
    let e := P.chamberCoordinatesEquiv hL base tags parity ref
    let s := syndromeWithActiveMask kind (e.symm x).val.val other
    let y := Function.update x j (P.chamberCycleJump hL base tags parity ref j (x j) a)
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w)
      ((P.reference hL).gaugeSection hL kind) χ rates
    (f (syndromeWithActiveMask kind (e.symm y).val.val other) - f s)^2 =
      sys.diff f s (P.chamberLabel hL kind j a)^2 := by
  intro e s y sys
  have update := P.chamberLabel_update hL base tags parity ref kind other x j a
  have positive := P.chamberLabel_sign hL base tags parity ref kind χ other x j a
  change updateSyndrome hL (P.chamberLabel hL kind j a) s =
    syndromeWithActiveMask kind (e.symm y).val.val other at update
  change nativeSectionSign hL ((P.reference hL).gaugeSection hL kind) χ s (P.chamberLabel hL kind j a) = 1 at positive
  change (f _ - f s)^2 = (f s - nativeSectionSign hL ((P.reference hL).gaugeSection hL kind) χ s
    (P.chamberLabel hL kind j a) * f (updateSyndrome hL (P.chamberLabel hL kind j a) s))^2
  rw [update,positive,one_mul]
  ring

theorem chamberDiff_sum_le [DecidableEq (ChamberIndex L R M)]
    (kind : PauliKind) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (rates : SingleFaceKMSRates (L := L)) (w : ℝ) (other : PhysicalSector L)
    (f : Syndrome (L := L) → ℝ) (x : ChamberCoordinates L R M axis) :
    let e := P.chamberCoordinatesEquiv hL base tags parity ref
    let atState := fun a => f (syndromeWithActiveMask kind (e.symm a).val.val other)
    let s := syndromeWithActiveMask kind (e.symm x).val.val other
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w)
      ((P.reference hL).gaugeSection hL kind) χ rates
    (∑ j : ChamberIndex L R M, ∑ a : ChamberLocalFace (P.template.chamberBox j.2),
      (atState (Function.update x j (P.chamberCycleJump hL base tags parity ref j (x j) a))-atState x)^2) ≤
      ∑ a : SingleFaceLabel L, sys.diff f s a ^ 2 := by
  intro e F s sys
  let action (a : Σ j : ChamberIndex L R M, ChamberLocalFace (P.template.chamberBox j.2)) :=
    P.chamberLabel hL kind a.1 a.2
  have injective : Function.Injective action := P.chamberLabel_injective hL kind
  have sub : (Finset.univ.image action) ⊆ (Finset.univ : Finset (SingleFaceLabel L)) := Finset.subset_univ _
  calc
    _ = ∑ j : ChamberIndex L R M, ∑ a : ChamberLocalFace (P.template.chamberBox j.2),
        sys.diff f s (P.chamberLabel hL kind j a)^2 := by
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
        P.chamberCycleJump_diff hL base tags parity ref kind χ rates w other f x j a
    _ = ∑ a, sys.diff f s (action a)^2 :=
      (Fintype.sum_sigma (fun a => sys.diff f s (action a)^2)).symm
    _ = ∑ a ∈ Finset.univ.image action, sys.diff f s a^2 :=
      (Finset.sum_image (s := Finset.univ) (f := fun a => sys.diff f s a^2) injective.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun a _ _ => sq_nonneg _

private theorem chamberWeightedMean_le {S X : Type*} [Fintype S] [Fintype X] (e : S ≃ X)
    (μ : S → ℝ) (ν : X → ℝ) (E : X → ℝ) (C : S → ℝ)
    (hμ : ∀ s, μ s = ν (e s)) (nonneg : ∀ x, 0 ≤ ν x) (point : ∀ x, E x ≤ C (e.symm x)) :
    finiteMean ν E ≤ ∑ s, μ s * C s := by
  unfold finiteMean
  calc
    _ ≤ ∑ x, ν x * C (e.symm x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point x) (nonneg x)
    _ = _ := by
      rw [← Equiv.sum_comp e (fun x => ν x * C (e.symm x))]
      exact Finset.sum_congr rfl fun s _ => by rw [hμ,Equiv.symm_apply_apply]

include parity ref in
theorem conditionedChamberVariance_le_nativeDiff {w : ℝ} (hw : 0 ≤ w)
    (kind : PauliKind) (χ : logicalKernel hL →ₗ[Bit] Bit) (rates : SingleFaceKMSRates (L := L))
    (other : PhysicalSector L) (f : Syndrome (L := L) → ℝ) :
    let μ := P.conditionedChamberFiberLaw hL base tags w
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w)
      ((P.reference hL).gaugeSection hL kind) χ rates
    finiteVariance μ (fun s => f (syndromeWithActiveMask kind s.val.val other)) ≤
      chamberVarianceCoefficient L R w * ∑ s, μ s *
        ∑ a : SingleFaceLabel L, sys.diff f (syndromeWithActiveMask kind s.val.val other) a ^ 2 := by
  intro μ sys
  let _ : DecidableEq (ChamberIndex L R M) := Classical.decEq _
  let e := P.chamberCoordinatesEquiv hL base tags parity ref
  let ν := P.localChamberLaw hL base tags parity ref w
  let F (s : (P.tubes hL).TagFiber base tags) := f (syndromeWithActiveMask kind s.val.val other)
  let cost (s : (P.tubes hL).TagFiber base tags) :=
    ∑ a : SingleFaceLabel L, sys.diff f (syndromeWithActiveMask kind s.val.val other) a ^ 2
  let energy (x : ChamberCoordinates L R M axis) :=
    ∑ j : ChamberIndex L R M, ∑ a : ChamberLocalFace (P.template.chamberBox j.2),
      (F (e.symm (Function.update x j (P.chamberCycleJump hL base tags parity ref j (x j) a)))-F (e.symm x))^2
  have localNonneg (x : ChamberCoordinates L R M axis) (j : ChamberIndex L R M) : 0 ≤ ν j (x j) :=
    pinchedLocalLaw_nonneg (P.tagRepresentative hL base tags parity ref j.1)
      (P.referenceOnChart hL base j.1) w j.2 (x j)
  have meanBound := chamberWeightedMean_le e μ (productWeight ν) energy cost
    (P.conditionedChamberFiberLaw_eq_product hL base tags parity ref w)
    (fun x => Finset.prod_nonneg (fun j _ => localNonneg x j))
    (P.chamberDiff_sum_le hL base tags parity ref kind χ rates w other f)
  refine (P.conditionedChamberVariance_le_localEnergy hL base tags parity ref hw F).trans ?_
  exact mul_le_mul_of_nonneg_left meanBound (by unfold chamberVarianceCoefficient; positivity)

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutDirichlet

-- P1 SOURCE PaperA.RelayChamberFixedCutFiberEnergy block
/-
module

public import PaperA.RelayChamberFixedCutChart

/-! Conditional variance in the physical tag fiber is bounded by the
sum of unweighted single-face differences of the individual chambers. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.FiniteCayleyGap PaperA.FiniteProductVariance

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

def chamberVarianceCoefficient (L R : ℕ) (w : ℝ) : ℝ :=
  (((64*L^4*R : ℕ) : ℝ)^2*Real.exp (192*w*(R : ℝ))/2)

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)
variable (hL : 5 ≤ L) (base : PhysicalSector L) (tags : Bits (Fin M))
variable (parity : ∑ i, tags i = 0) (ref : (P.tubes hL).TagFiber base tags)

def chamberLocalStateEquiv (j : ChamberIndex L R M) :
    PinchedLocalCycle axis j.2 ≃ ChamberLocalState (P.template.chamberEdges hL j.2)
      ((P.template.chamberChart hL j.2).affineBoundary (P.chamberAnchorOnChart hL base tags parity ref j)) :=
  (P.template.chamberChart hL j.2).affineStateEquiv (P.chamberAnchorOnChart hL base tags parity ref j)

def chamberCycleJump (j : ChamberIndex L R M) (q : PinchedLocalCycle axis j.2)
    (a : ChamberLocalFace (P.template.chamberBox j.2)) : PinchedLocalCycle axis j.2 :=
  let e := P.chamberLocalStateEquiv hL base tags parity ref j
  e.symm (P.template.chamberJump hL j.2 (e q) a)

theorem chamberCycleVariance_le {w : ℝ} (hw : 0 ≤ w) (j : ChamberIndex L R M)
    (f : PinchedLocalCycle axis j.2 → ℝ) :
    let μ := P.localChamberLaw hL base tags parity ref w j
    finiteVariance μ f ≤ chamberVarianceCoefficient L R w *
      ∑ q, μ q * ∑ a : ChamberLocalFace (P.template.chamberBox j.2),
        (f (P.chamberCycleJump hL base tags parity ref j q a)-f q)^2 := by
  intro μ
  let S := ChamberLocalState (P.template.chamberEdges hL j.2)
    ((P.template.chamberChart hL j.2).affineBoundary (P.chamberAnchorOnChart hL base tags parity ref j))
  let e : PinchedLocalCycle axis j.2 ≃ S := P.chamberLocalStateEquiv hL base tags parity ref j
  let F := fun s => f (e.symm s)
  let ν (s : S) := chamberLocalSyndromeLaw w s
  have eq (q : PinchedLocalCycle axis j.2) : μ q = ν (e q) :=
    P.chamberCoordinateLaw_eq_native hL base tags parity ref w j q
  rw [chamberVariance_transport e μ ν f eq]
  refine (P.template.chamberLocalVariance_le hL j.2 hw (e 0) F).trans_eq ?_
  change chamberVarianceCoefficient L R w * (∑ s, ν s *
    ∑ a : ChamberLocalFace (P.template.chamberBox j.2), (F (P.template.chamberJump hL j.2 s a)-F s)^2) = _
  apply congrArg (chamberVarianceCoefficient L R w * ·)
  rw [← Equiv.sum_comp e (fun s => ν s *
    ∑ a : ChamberLocalFace (P.template.chamberBox j.2), (F (P.template.chamberJump hL j.2 s a)-F s)^2)]
  exact Finset.sum_congr rfl fun q _ => by
    rw [eq]
    simp only [F,Equiv.symm_apply_apply]
    rfl

private theorem productVariance_le_coordinate_energy {I : Type*} {X A : I → Type*}
    [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    (μ : ∀ i, X i → ℝ) (mass : ∀ i, ∑ z, μ i z = 1) (nonneg : ∀ i x, 0 ≤ μ i x)
    (jump : ∀ i, X i → A i → X i) (C : ℝ)
    (each : ∀ i (f : X i → ℝ), finiteVariance (μ i) f ≤
      C * ∑ q, μ i q * ∑ a, (f (jump i q a)-f q)^2)
    (f : (∀ i, X i) → ℝ) :
    finiteVariance (productWeight μ) f ≤ C * finiteMean (productWeight μ)
      (fun x => ∑ i, ∑ a, (f (Function.update x i (jump i (x i) a))-f x)^2) := by
  let energy (i : I) (x : ∀ i, X i) := ∑ a, (f (Function.update x i (jump i (x i) a))-f x)^2
  have one (i : I) (x : ∀ j, X j) :
      finiteVariance (μ i) (fun z => f (Function.update x i z)) ≤ C * coordinateAverage μ i (energy i) x := by
    have h := each i (fun z => f (Function.update x i z))
    simpa only [coordinateAverage,energy,Function.update_self,Function.update_idem] using h
  have expectation (i : I) :
      finiteMean (productWeight μ) (fun x => finiteVariance (μ i) (fun z => f (Function.update x i z))) ≤
        C * finiteMean (productWeight μ) (energy i) := by
    calc
      _ ≤ finiteMean (productWeight μ) (fun x => C * coordinateAverage μ i (energy i) x) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (one i x)
          (Finset.prod_nonneg fun j _ => nonneg j (x j))
      _ = _ := by
        conv_lhs =>
          unfold finiteMean
          simp only [mul_left_comm _ C,← Finset.mul_sum]
        change C * finiteMean (productWeight μ) (coordinateAverage μ i (energy i)) = _
        rw [finiteMean_coordinateAverage μ mass]
  calc
    _ ≤ _ := finiteVariance_le_sum_coordinateVariance μ mass nonneg f
    _ ≤ ∑ i, C * finiteMean (productWeight μ) (energy i) := Finset.sum_le_sum fun i _ => expectation i
    _ = _ := by
      rw [← Finset.mul_sum]
      apply congrArg (C * ·)
      change (∑ i, ∑ x, productWeight μ x * energy i x) =
        ∑ x, productWeight μ x * ∑ i, energy i x
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm

private theorem fiberVariance_le_coordinate_energy {S I : Type*} {X A : I → Type*}
    [Fintype S] [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    (e : S ≃ ∀ i, X i) (ν : S → ℝ)
    (μ : ∀ i, X i → ℝ) (mass : ∀ i, ∑ z, μ i z = 1) (nonneg : ∀ i x, 0 ≤ μ i x)
    (same : ∀ s, ν s = productWeight μ (e s)) (jump : ∀ i, X i → A i → X i) (C : ℝ)
    (each : ∀ i (f : X i → ℝ), finiteVariance (μ i) f ≤
      C * ∑ q, μ i q * ∑ a, (f (jump i q a)-f q)^2) (f : S → ℝ) :
    finiteVariance ν f ≤ C * finiteMean (productWeight μ)
      (fun x => ∑ i, ∑ a, (f (e.symm (Function.update x i (jump i (x i) a)))-f (e.symm x))^2) := by
  rw [chamberVariance_transport e ν (productWeight μ) f same]
  exact productVariance_le_coordinate_energy μ mass nonneg jump C each (fun x => f (e.symm x))

theorem conditionedChamberVariance_le_localEnergy {w : ℝ} (hw : 0 ≤ w)
    (f : (P.tubes hL).TagFiber base tags → ℝ) :
    letI : DecidableEq (ChamberIndex L R M) := Classical.decEq _
    let e := P.chamberCoordinatesEquiv hL base tags parity ref
    let μ := P.localChamberLaw hL base tags parity ref w
    let energy (x : ChamberCoordinates L R M axis) :=
      ∑ j : ChamberIndex L R M, ∑ a : ChamberLocalFace (P.template.chamberBox j.2),
        (f (e.symm (Function.update x j (P.chamberCycleJump hL base tags parity ref j (x j) a)))-f (e.symm x))^2
    finiteVariance (P.conditionedChamberFiberLaw hL base tags w) f ≤ chamberVarianceCoefficient L R w *
      finiteMean (productWeight μ) energy := by
  intro e μ energy
  have hμ (j : ChamberIndex L R M) : ∑ z, μ j z = 1 :=
    pinchedLocalLaw_sum (P.tagRepresentative hL base tags parity ref j.1) (P.referenceOnChart hL base j.1) w j.2
  have positive (j : ChamberIndex L R M) (z : PinchedLocalCycle axis j.2) : 0 ≤ μ j z :=
    pinchedLocalLaw_nonneg (P.tagRepresentative hL base tags parity ref j.1) (P.referenceOnChart hL base j.1) w j.2 z
  exact fiberVariance_le_coordinate_energy (I := ChamberIndex L R M) (X := fun j => PinchedLocalCycle axis j.2)
    (A := fun j => ChamberLocalFace (P.template.chamberBox j.2)) e
    (P.conditionedChamberFiberLaw hL base tags w) μ hμ positive
    (P.conditionedChamberFiberLaw_eq_product hL base tags parity ref w)
    (P.chamberCycleJump hL base tags parity ref) (chamberVarianceCoefficient L R w)
    (P.chamberCycleVariance_le hL base tags parity ref hw) f

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutFiberEnergy

-- P1 SOURCE PaperA.RelayChamberFixedCutNativeStep block
/-
module

public import PaperA.RelayChamberFixedCutLabels

/-! Each chamber coordinate update is a positive native transition in
the single gauge already used for the signed ring. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay.Current PaperA.Relay.Scan PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)
variable (hL : 5 ≤ L)

theorem chamberEdges_shift_subset (j : ChamberIndex L R M) :
    translated hL (P.offset j.1) (P.template.chamberEdges hL j.2) ⊆ (P.region hL j.1).edges := by
  intro e he
  obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp he
  obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp ha
  refine Finset.mem_map.mpr ⟨.inr ⟨j.2,b⟩,Finset.mem_univ _,?_⟩
  exact eq

theorem chamberLabel_mask_in_tube (j : ChamberIndex L R M) (a : ChamberLocalFace (P.template.chamberBox j.2)) :
    faceWordMask (chamberTranslateFaceWord (P.offset j.1) [some a.val]) ⊆
      (P.tubes hL).tubeEdges {j.1} := by
  rw [chamberTranslateFaceWord_mask hL]
  intro e he
  have localPart := chamberTranslated_mask_subset hL (P.offset j.1) (P.template.chamberFaceMask_subset hL j.2 a) he
  exact Finset.mem_biUnion.mpr ⟨j.1,by simp,P.chamberEdges_shift_subset hL j localPart⟩

variable (base : PhysicalSector L) (tags : Bits (Fin M))
variable (parity : ∑ i, tags i = 0) (ref : (P.tubes hL).TagFiber base tags)

theorem chamberLabel_update [DecidableEq (ChamberIndex L R M)] (kind : PauliKind) (other : PhysicalSector L)
    (x : ChamberCoordinates L R M axis) (j : ChamberIndex L R M)
    (a : ChamberLocalFace (P.template.chamberBox j.2)) :
    let e := P.chamberCoordinatesEquiv hL base tags parity ref
    let y := Function.update x j (P.chamberCycleJump hL base tags parity ref j (x j) a)
    updateSyndrome hL (P.chamberLabel hL kind j a) (syndromeWithActiveMask kind (e.symm x).val.val other) =
      syndromeWithActiveMask kind (e.symm y).val.val other := by
  intro e y
  have move := chamberNative_endState_mask hL kind other (chamberTranslateFaceWord (P.offset j.1) [some a.val])
    (P.chamberCycleJump_physical hL base tags parity ref x j a)
  rw [P.chamberLabel_word hL kind j a] at move
  exact move

variable [NeZero M]

theorem chamberLabel_sign (kind : PauliKind) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (other : PhysicalSector L) (x : ChamberCoordinates L R M axis) (j : ChamberIndex L R M)
    (a : ChamberLocalFace (P.template.chamberBox j.2)) :
    let e := P.chamberCoordinatesEquiv hL base tags parity ref
    nativeSectionSign hL ((P.reference hL).gaugeSection hL kind) χ
      (syndromeWithActiveMask kind (e.symm x).val.val other) (P.chamberLabel hL kind j a) = 1 := by
  intro e
  have sign := (P.reference hL).chamberOneTube_sign hL kind χ j.1 other
    (chamberTranslateFaceWord (P.offset j.1) [some a.val])
    (P.chamberCycleJump_physical hL base tags parity ref x j a) (P.chamberLabel_mask_in_tube hL j a)
    (P.chamberLabel_tube_chain hL j a)
  rw [P.chamberLabel_word hL kind j a] at sign
  simpa only [signProduct,mul_one] using sign

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberFixedCutNativeStep

-- P1 SOURCE PaperA.RelayChamberGapReadout block
/-
module

public import Mathlib.Tactic

/-! Appendix O's final numerical comparison. The averaged signed ring
and the two native path estimates enter as displayed hypotheses. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators

theorem signed_bridge_mean_square_le (a b c d s : ℝ) (signSq : s^2 = 1) :
    (a-s*d)^2 ≤ 3*((a-b)^2 + (b-s*c)^2 + (c-d)^2) := by
  let x := a-b
  let y := b-s*c
  let z := s*(c-d)
  have sum : a-s*d = x+y+z := by unfold x y z; ring
  have square : z^2 = (c-d)^2 := by rw [show z = s*(c-d) from rfl, mul_pow, signSq, one_mul]
  have h : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]
  rw [square, show x = a-b from rfl, show y = b-s*c from rfl, ← sum] at h
  exact h

/-- The native chamber and bridge bounds, once supplied, incur at most
the sixth power of the tag density cost in the final norm comparison. -/
theorem pinched_norm_le_of_signed_ring_and_path_costs
    (M : ℕ) {B A energy variance meanSquare normSquare : ℝ}
    (one : 1 ≤ B) (hA : 0 ≤ A) (he : 0 ≤ energy)
    (decomposition : normSquare = variance + meanSquare)
    (tagStep bridgeStep : ℕ → ℝ)
    (ring : 4*meanSquare ≤ (M : ℝ)*B^2 * ∑ k ∈ Finset.range M, tagStep k)
    (chambers : variance ≤ A*energy)
    (bridges : ∀ k < M, bridgeStep k ≤ B^2*A*energy)
    (meanBridge : ∀ k < M, tagStep k ≤ 3*bridgeStep k + 3*B^2*(1+B^2)*variance) :
    normSquare ≤ ((1+3*(M : ℝ)^2)*B^6*A)*energy := by
  have Bnonneg : 0 ≤ B := zero_le_one.trans one
  have B2 : B^2 ≤ B^4 := pow_le_pow_right₀ one (by decide)
  have B6 : 1 ≤ B^6 := one_le_pow₀ one
  have Mnonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have energyCost : 0 ≤ A*energy := mul_nonneg hA he
  have each (k : ℕ) (hk : k ∈ Finset.range M) :
      tagStep k ≤ 9*B^4*(A*energy) := by
    have hm := Finset.mem_range.mp hk
    have h₁ := mul_le_mul_of_nonneg_left (bridges k hm) (by norm_num : (0 : ℝ) ≤ 3)
    have h₂ := mul_le_mul_of_nonneg_left chambers (show 0 ≤ 3*B^2*(1+B^2) by positivity)
    have h₃ := mul_le_mul_of_nonneg_right B2 energyCost
    nlinarith only [meanBridge k hm, h₁, h₂, h₃]
  have all : (∑ k ∈ Finset.range M, tagStep k) ≤ M*(9*B^4*(A*energy)) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum each
  have mBound : 4*meanSquare ≤ 9*(M : ℝ)^2*B^6*(A*energy) := by
    calc
      _ ≤ (M : ℝ)*B^2 * ∑ k ∈ Finset.range M, tagStep k := ring
      _ ≤ (M : ℝ)*B^2 * (M*(9*B^4*(A*energy))) :=
        mul_le_mul_of_nonneg_left all (by positivity)
      _ = _ := by ring
  have vBound := mul_le_mul_of_nonneg_right B6 energyCost
  have slack : 0 ≤ (M : ℝ)^2*B^6*(A*energy) := by positivity
  rw [decomposition]
  nlinarith only [mBound, chambers, vBound, slack]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGapReadout

-- P1 SOURCE PaperA.RelayChamberGapScaling block
/-
module

public import PaperA.RelayChamberGaugeCriticalGap

/-! Absorb the finite four-dimensional constants into Appendix O's
radius and volume costs, uniformly on bounded temperature intervals. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section

theorem pinchedLayoutGapDenominator_le_exp {L R M : ℕ} (size : 5 ≤ L) (radius : 1 ≤ R)
    (room : R ≤ L) (stations : M ≤ L) {w W pStar : ℝ} (hw : 0 ≤ w) (hW : w ≤ W) (hp : 0 < pStar) :
    pinchedLayoutGapDenominator L R M w pStar ≤
      Real.exp ((20736+627*W)*((R : ℝ)+Real.log L)+6*Real.log (2/pStar)) := by
  let B := 2/pStar
  let q := (L : ℝ)^76*(2 : ℝ)^(20636*R)*Real.exp (627*(R : ℝ)*w)
  have lpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have lone : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have rone : (1 : ℝ) ≤ R := by exact_mod_cast radius
  have rpos : (0 : ℝ) < R := by linarith
  have msize : (M : ℝ) ≤ L := by exact_mod_cast stations
  have mnonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have rsize : (R : ℝ) ≤ L := by exact_mod_cast room
  have wn : 0 ≤ W := hw.trans hW
  have Bpos : 0 < B := div_pos (by norm_num) hp
  have qpos : 0 < q := by unfold q; positivity
  have qlow : (L : ℝ)^8 * (R : ℝ)^2 * Real.exp (192*w*(R : ℝ)) ≤ q := by
    have vol : (L : ℝ)^8 * (R : ℝ)^2 ≤ (L : ℝ)^76 := by
      calc
        _ ≤ (L : ℝ)^8 * (L : ℝ)^2 := by gcongr
        _ = (L : ℝ)^10 := by ring
        _ ≤ _ := pow_le_pow_right₀ lone (by decide)
    have binary : 1 ≤ (2 : ℝ)^(20636*R) := one_le_pow₀ (by norm_num)
    have exponent : Real.exp (192*w*(R : ℝ)) ≤ Real.exp (627*(R : ℝ)*w) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hw rpos.le]
    calc
      _ ≤ (L : ℝ)^76*Real.exp (627*(R : ℝ)*w) :=
        mul_le_mul vol exponent (Real.exp_pos _).le (by positivity)
      _ ≤ q := by
        unfold q
        exact mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left binary (by positivity : 0 ≤ (L : ℝ)^76))
          (Real.exp_pos _).le
  have localBound : pinchedChamberLocalCost L R w ≤ 405504*q := by
    have chamber : (((64*L^4*R : ℕ) : ℝ)^2*Real.exp (192*w*(R : ℝ))) ≤ 4096*q := by
      calc
        _ = 4096*((L : ℝ)^8 * (R : ℝ)^2 * Real.exp (192*w*(R : ℝ))) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left qlow (by norm_num)
    unfold pinchedChamberLocalCost
    rw [show 401408*(L : ℝ)^76*(2 : ℝ)^(20636*R)*Real.exp (627*(R : ℝ)*w) = 401408*q by
      unfold q
      ring]
    linarith only [chamber]
  have stationBound : 1+3*(M : ℝ)^2 ≤ 4*(L : ℝ)^2 := by
    have mm := pow_le_pow_left₀ mnonneg msize 2
    have ll := one_le_pow₀ lone (n := 2)
    linarith only [mm,ll]
  have initial :
      pinchedLayoutGapDenominator L R M w pStar ≤
        (2 : ℝ)^22 * (L : ℝ)^78 * (2 : ℝ)^(20636*R) * Real.exp (627*(R : ℝ)*w) * B^6 := by
    calc
      _ ≤ (4*(L : ℝ)^2) * B^6 * (405504*q) := by
        unfold pinchedLayoutGapDenominator
        exact mul_le_mul (mul_le_mul_of_nonneg_right stationBound (by positivity)) localBound
          (by unfold pinchedChamberLocalCost; positivity) (by positivity)
      _ = 1622016*((L : ℝ)^78 * (2 : ℝ)^(20636*R) * Real.exp (627*(R : ℝ)*w) * B^6) := by
        unfold q
        ring
      _ ≤ _ := by
        rw [show (2 : ℝ)^22 * (L : ℝ)^78 * (2 : ℝ)^(20636*R) * Real.exp (627*(R : ℝ)*w) * B^6 =
          (2 : ℝ)^22 * ((L : ℝ)^78 * (2 : ℝ)^(20636*R) * Real.exp (627*(R : ℝ)*w) * B^6) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have asExp (a : ℝ) (ha : 0 < a) (n : ℕ) : a^n = Real.exp ((n : ℝ)*Real.log a) := by
    rw [Real.exp_nat_mul,Real.exp_log ha]
  have read :
      (2 : ℝ)^22 * (L : ℝ)^78 * (2 : ℝ)^(20636*R) * Real.exp (627*(R : ℝ)*w) * B^6 =
        Real.exp ((22+20636*(R : ℝ))*Real.log 2+78*Real.log L+627*(R : ℝ)*w+6*Real.log B) := by
    rw [asExp 2 (by norm_num) 22,asExp (L : ℝ) lpos 78,asExp 2 (by norm_num) (20636*R),asExp B Bpos 6]
    simp only [← Real.exp_add]
    congr 1
    push_cast
    ring
  have log2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have logL : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg lone
  have twoCost : (22+20636*(R : ℝ))*Real.log 2 ≤ 20658*(R : ℝ) := by
    have h := mul_le_mul_of_nonneg_left log2 (show 0 ≤ 22+20636*(R : ℝ) by positivity)
    linarith only [h,rone]
  have temp := mul_le_mul_of_nonneg_left hW (show 0 ≤ 627*(R : ℝ) by positivity)
  have atRadius := mul_le_mul_of_nonneg_right
    (show (20658 : ℝ) ≤ 20736 by norm_num) rpos.le
  have atVolume := mul_le_mul_of_nonneg_right
    (show (78 : ℝ) ≤ 20736+627*W by linarith) logL
  rw [read] at initial
  refine initial.trans (Real.exp_le_exp.mpr ?_)
  change (22+20636*(R : ℝ))*Real.log 2+78*Real.log L+627*(R : ℝ)*w+6*Real.log B ≤
    (20736+627*W)*((R : ℝ)+Real.log L)+6*Real.log B
  nlinarith only [twoCost,temp,atRadius,atVolume]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGapScaling

-- P1 SOURCE PaperA.RelayChamberGaugeBridgeLabels block
/-
module

public import PaperA.RelayChamberGaugeBridgeEnergy
public import PaperA.RelayChamberPinchedLabelLaw

/-! The two-tube draw preserves the law of the whole conditional label.
At its endpoint the common exterior stays fixed and just the two selected
tags are flipped. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Scan

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

namespace ChamberGaugeTubes

variable (T : ChamberGaugeTubes L M axis)

theorem label_eq_of_tubePhysical (hL : 5 ≤ L) {s t : PhysicalSector L} {q : Bits (Bond L)}
    (i : Fin M) (localQ : q ∈ openSpace (T.tube i).edges) (physicalQ : physical q)
    (update : t.val = s.val + q) :
    T.exterior t = T.exterior s ∧ T.tagState hL t = T.tagState hL s := by
  have exteriorEq : T.exterior t = T.exterior s := T.exterior_eq_iff.mpr fun e off => by
    rw [update,Pi.add_apply,localQ e (fun hit => off (T.mem_allEdges.mpr ⟨i,hit⟩)),add_zero]
  refine ⟨exteriorEq,Subtype.ext ?_⟩
  funext j
  by_cases same : j=i
  · subst j
    have mask : chamberSyndromeMask (T.tube i).edges q = q := by
      funext e
      by_cases hit : e ∈ (T.tube i).edges
      · rw [chamberSyndromeMask,ite_eq_left hit]
      · rw [chamberSyndromeMask,ite_eq_right hit,localQ e hit]
    have delta : t.val - (T.anchor t).val = (s.val - (T.anchor s).val) + q := by
      rw [T.anchor_eq exteriorEq,update]
      abel
    change h (T.part t i) axis = h (T.part s i) axis
    unfold part
    rw [delta,chamberSyndromeMask_add,mask,map_add,Pi.add_apply,
      congrFun ((physical_iff hL q).mp physicalQ).2 axis]
    simp
  · have apart := ChamberTubeRegion.disjoint_edges (T.apart j i same)
    have agree : ∀ e ∈ (T.tube j).edges, t.val e = s.val e := fun e hit => by
      rw [update,Pi.add_apply,localQ e (Finset.disjoint_left.mp apart hit),add_zero]
    change h (T.part t j) axis = h (T.part s j) axis
    rw [T.part_eq_of_agree exteriorEq agree]

end ChamberGaugeTubes

private theorem chamberTranslateSector_value (hL : 5 ≤ L) (z : Vertex L)
    (s : PhysicalSector L) (e : Bond L) :
    (chamberTranslateSector hL z s).val e = s.val ((translateBond hL z).symm e) := by
  change edgeBits (translated hL z (edgeSupport s.val)) e = _
  rw [chamberTranslated_edgeBits,edgeBits_edgeSupport]

private theorem chamberTranslateLocalPhysical (hL : 5 ≤ L) (z : Vertex L)
    {A : Finset (Bond L)} {q : Bits (Bond L)} (inside : q ∈ openSpace A) (allowed : physical q) :
    let q' := edgeBits (translated hL z (edgeSupport q))
    q' ∈ openSpace (translated hL z A) ∧ physical q' := by
  intro q'
  refine ⟨?_,(chamberTranslateSector hL z ⟨q,allowed⟩).property⟩
  intro e off
  change edgeBits (translated hL z (edgeSupport q)) e = 0
  rw [chamberTranslated_edgeBits,edgeBits_edgeSupport]
  apply inside
  exact fun hit => off (Finset.mem_map_equiv.mpr hit)

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)
variable [NeZero M]

theorem localPairLabel_determines_global (hL : 5 ≤ L) (i : Fin M) {s t : PhysicalSector L}
    (matchKey : chamberTubeFiberMatch axis ((P.pair i).region hL 0).edges
      ((P.pair i).region hL (P.pair i).offset).edges s t) :
    let T := P.tubes hL
    let a := chamberTranslateSector hL (P.offset i) s
    let b := chamberTranslateSector hL (P.offset i) t
    T.exterior b = T.exterior a ∧ T.tagState hL b = T.tagState hL a := by
  intro T a b
  let Q := P.pair i
  let z := P.offset i
  let left := (Q.region hL 0).edges
  let right := (Q.region hL Q.offset).edges
  let q₁ := chamberSyndromeMask left (t.val - s.val)
  let q₂ := chamberSyndromeMask right (t.val - s.val)
  let p₁ := edgeBits (translated hL z (edgeSupport q₁))
  let p₂ := edgeBits (translated hL z (edgeSupport q₂))
  obtain ⟨h₁,h₂,split⟩ : physical q₁ ∧ physical q₂ ∧ s.val+q₁+q₂=t.val :=
    chamberTubeFiber_split_bits hL (Q.disjoint hL) s ⟨t,matchKey⟩
  have support₁ : p₁ ∈ openSpace (T.tube i).edges := by
    change p₁ ∈ openSpace (P.region hL i).edges
    rw [← P.region_edges_translate_first hL i]
    exact (chamberTranslateLocalPhysical hL z (chamberSyndromeMask_supported left _) h₁).1
  have support₂ : p₂ ∈ openSpace (T.tube (chamberGaugeNext i)).edges := by
    change p₂ ∈ openSpace (P.region hL (chamberGaugeNext i)).edges
    rw [← P.region_edges_translate_last hL i]
    exact (chamberTranslateLocalPhysical hL z (chamberSyndromeMask_supported right _) h₂).1
  have hp₁ := (chamberTranslateSector hL z (⟨q₁,h₁⟩ : PhysicalSector L)).property
  have hp₂ := (chamberTranslateSector hL z (⟨q₂,h₂⟩ : PhysicalSector L)).property
  have shifted : b.val = a.val + p₁ + p₂ := by
    funext e
    change (chamberTranslateSector hL z t).val e = (chamberTranslateSector hL z s).val e + p₁ e + p₂ e
    unfold p₁ p₂
    simp only [chamberTranslateSector_value,chamberTranslated_edgeBits,edgeBits_edgeSupport]
    exact (congrFun split ((translateBond hL z).symm e)).symm
  let middle : PhysicalSector L := ⟨a.val+p₁,chamberPhysical_add hL a.property hp₁⟩
  have first := T.label_eq_of_tubePhysical hL (s := a) (t := middle) i support₁ hp₁ rfl
  have second := T.label_eq_of_tubePhysical hL (s := middle) (t := b)
    (chamberGaugeNext i) support₂ hp₂ shifted
  exact ⟨second.1.trans first.1,second.2.trans first.2⟩

theorem drawAt_label_expectation (hL : 5 ≤ L) {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness) (i : Fin M) (F : PhysicalSector L → ℝ)
    (respects : ∀ s t : PhysicalSector L, (P.tubes hL).exterior s = (P.tubes hL).exterior t →
      (P.tubes hL).tagState hL s = (P.tubes hL).tagState hL t → F s = F t) :
    (∑ p : PhysicalSector L × Finset (Bond L), P.drawAt hL (Real.exp (-w)) i p.1 p.2 * F p.1) =
      ∑ s : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) s * F s := by
  let Q := P.pair i
  let z := P.offset i
  let x := Real.exp (-w)
  let left := (Q.region hL 0).edges
  let right := (Q.region hL Q.offset).edges
  let e := chamberTranslateSectorEquiv hL z
  let φ := e.prodCongr (translatedEquiv hL z)
  let H (k : ChamberRealizedTubeKey axis left right) := F (e (chamberTubeKeyBase k))
  have decode (s : PhysicalSector L) : H (chamberRealizedTubeKey axis left right s) = F (e s) := by
    let k := chamberRealizedTubeKey axis left right s
    have matchKey := (chamberTubeKeyBase_match k s).mpr rfl
    have eq := P.localPairLabel_determines_global hL i matchKey
    exact (respects _ _ eq.1 eq.2).symm
  have law := Q.draw_label_expectation hL hw positive free H
  change (∑ p : PhysicalSector L × Finset (Bond L), Q.draw hL x p.1 p.2 *
      H (chamberRealizedTubeKey axis left right p.1)) =
    ∑ p : PhysicalSector L × Finset (Bond L), chamberPhysicalJoint x p.1 p.2 *
      H (chamberRealizedTubeKey axis left right p.1) at law
  simp_rw [decode] at law
  calc
    _ = ∑ p : PhysicalSector L × Finset (Bond L), Q.draw hL x p.1 p.2 * F (e p.1) := by
      rw [← Equiv.sum_comp φ (fun p => P.drawAt hL x i p.1 p.2 * F p.1)]
      exact Finset.sum_congr rfl fun p _ => congrArg (· * F (e p.1)) (P.drawAt_of_local hL x i p.1 p.2)
    _ = ∑ p : PhysicalSector L × Finset (Bond L), chamberPhysicalJoint x p.1 p.2 * F (e p.1) := law
    _ = ∑ s : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) s * F (e s) :=
      chamberPhysicalJoint_expectation w (fun s => F (e s))
    _ = _ := by
      rw [← Equiv.sum_comp e (fun s => Ising.Torus.sectorLaw (fun _ => w) s * F s)]
      exact Finset.sum_congr rfl fun s _ => congrArg (· * F (e s)) (chamberTranslateSector_law hL z w s).symm

theorem endAt_label (hL : 5 ≤ L) (hR : 0 < R) {k : ℕ} (inRing : k < M)
    (p : PhysicalSector L × Finset (Bond L))
    (active : P.activeAt hL (chamberGaugeStation M k) p.2) :
    let T := P.tubes hL
    let t := (P.endAt hL hR (chamberGaugeStation M k) p).1
    T.exterior t = T.exterior p.1 ∧
      T.tagState hL t = chamberTagRingMove 0 (chamberGaugeStation M) k (T.tagState hL p.1) := by
  intro T t
  let i := chamberGaugeStation M k
  let word := P.bridgeWord hL hR i (translated hL (-P.offset i) p.2) active
  have endEq : t = chamberBridgePhysicalMove hL (faceWordMask word) p.1 := by
    change chamberBridgePhysicalMove hL (faceWordMask (P.wordAt hL hR i p.2)) p.1 = _
    rw [P.wordAt_eq hL hR i p.2 active]
  have update : t.val = p.1.val + edgeBits (faceWordMask word) := by
    rw [endEq,chamberBridgePhysicalMove,dite_eq_left (faceWordMask_physical word)]
  obtain ⟨X,Y,left,right,xWind,yWind,split⟩ := P.bridgeWord_two_cycles hL hR i _ active
  have different := (chamberGaugeNext_ne P.multiple i).symm
  have support := (chamberGaugeTags_of_two_cycles T different update left right xWind yWind split).1
  refine ⟨(T.unchanged_of_tubeMask update support).1.symm,?_⟩
  rw [endEq]
  exact P.bridgeWord_tagMove hL hR inRing p.1 _ active

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeBridgeLabels

-- P1 SOURCE PaperA.RelayChamberGaugeCriticalGap block
/-
module

public import PaperA.RelayChamberGaugeBridgeMeans

/-! The finite four-dimensional gap in the common chamber gauge.
The free winding witness probability enters as an explicit input. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.StaticWinding
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay PaperA.Relay.Current PaperA.Relay.Scan

variable {L R M : ℕ} [NeZero L] [NeZero M] {axis station : Axis}

def pinchedChamberLocalCost (L R : ℕ) (w : ℝ) : ℝ :=
  (((64*L^4*R : ℕ) : ℝ)^2*Real.exp (192*w*(R : ℝ))) +
    401408*(L : ℝ)^76*(2 : ℝ)^(20636*R)*Real.exp (627*(R : ℝ)*w)

def pinchedLayoutGapDenominator (L R M : ℕ) (w pStar : ℝ) : ℝ :=
  (1+3*(M : ℝ)^2)*(2/pStar)^6*pinchedChamberLocalCost L R w

theorem ChamberPinchedGaugeLayout.conditional_gap (P : ChamberPinchedGaugeLayout L R M axis station)
    (hL : 5 ≤ L) (hR : 0 < R)
    {w g pStar : ℝ} (hw : 0 < w) (hg : 0 < g) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) axis P.template.left P.template.right)
      (parameter (fun _ => w)) P.template.witness)
    (kind : PauliKind) (χ : logicalKernel hL →ₗ[Bit] Bit)
    (detected : χ (chamberRingLogicalSheet hL kind P.frame P.refShift) = 1)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s a, g ≤ (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w)
      ((P.reference hL).gaugeSection hL kind) χ rates).rate s a)
    (f : Syndrome (L := L) → ℝ) :
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w)
      ((P.reference hL).gaugeSection hL kind) χ rates
    (g / pinchedLayoutGapDenominator L R M w pStar) * (∑ s, sys.π s * (f s)^2) ≤ sys.energy f := by
  intro sys
  let B := 2/pStar
  let A := pinchedChamberLocalCost L R w/g
  let V := P.averagedChamberVariance hL w kind f
  let e := sys.energy f
  let cv := (((64*L^4*R : ℕ) : ℝ)^2*Real.exp (192*w*(R : ℝ)))
  let cd := 401408*(L : ℝ)^76*(2 : ℝ)^(20636*R)*Real.exp (627*(R : ℝ)*w)
  let bridge (k : ℕ) := P.bridgeDifferenceAt hL hR kind w (chamberGaugeStation M k) f
  have BOne : 1 ≤ B := by
    let zero : PhysicalSector L := ⟨0,(physical_iff hL 0).mpr ⟨by simp [even],by simp⟩⟩
    have cap := P.tagProbability_bounds hL hw positive free zero 0 0
    apply (le_div_iff₀ positive).mpr
    linarith only [cap.1.trans cap.2]
  have hA : 0 ≤ A := by unfold A pinchedChamberLocalCost; positivity
  have energyNonneg : 0 ≤ e := sys.energy_nonneg f
  have VNonneg : 0 ≤ V := by
    unfold V
    rw [P.averagedChamberVariance_eq_residual hL w kind f]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Ising.Torus.sectorLaw_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Ising.Torus.sectorLaw_nonneg _ _) (sq_nonneg _))
  have chamberBound : V ≤ A*e := by
    have bound : V ≤ (cv/g)*e := P.averagedChamberVariance_le_energy hL hw.le hg kind χ rates floor f
    refine bound.trans (mul_le_mul_of_nonneg_right ?_ energyNonneg)
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (show 0 ≤ cd by positivity)) hg.le
  have bridgeBound (k : ℕ) (_ : k < M) : bridge k ≤ B^2*A*e := by
    have bound : bridge k ≤ (cd*(B^2/g))*e :=
      P.bridgeDifferenceAt_le_energy hL hR hw hg positive free kind χ detected rates floor _ f
    refine bound.trans (mul_le_mul_of_nonneg_right ?_ energyNonneg)
    rw [show cd*(B^2/g) = B^2*(cd/g) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (show 0 ≤ cv by positivity)) hg.le) (sq_nonneg _)
  have link (k : ℕ) (inRing : k < M) :
      P.averagedTagDifference hL w kind f k ≤ 3*bridge k + 3*B^2*(1+B^2)*V := by
    have bound : _ ≤ 3*bridge k + (6*B^2)*V :=
      P.averagedTagDifference_le_bridge hL hR hw positive free inRing kind f
    have coef : 6*B^2 ≤ 3*B^2*(1+B^2) := by
      rw [show 6*B^2 = (3*B^2)*2 by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [one_le_pow₀ BOne (n := 2)]
    exact bound.trans (add_le_add (le_refl (3*bridge k)) (mul_le_mul_of_nonneg_right coef VNonneg))
  have normBound :
      (∑ s, sys.π s * (f s)^2) ≤ ((1+3*(M : ℝ)^2)*B^6*A)*e :=
    pinched_norm_le_of_signed_ring_and_path_costs M BOne hA energyNonneg
      (P.chamberNorm_decomposition hL w kind f) (P.averagedTagDifference hL w kind f) bridge
      (P.averaged_tagRing hL hw positive free kind f) chamberBound bridgeBound link
  let den := pinchedLayoutGapDenominator L R M w pStar
  have denPos : 0 < den := by
    have Lpos : 0 < L := by omega
    unfold den pinchedLayoutGapDenominator pinchedChamberLocalCost
    positivity
  have factor : (1+3*(M : ℝ)^2)*B^6*A = den/g := by
    unfold A den B pinchedLayoutGapDenominator
    ring
  rw [factor] at normBound
  calc
    _ ≤ (g/den)*((den/g)*e) := mul_le_mul_of_nonneg_left normBound (div_nonneg hg.le denPos.le)
    _ = _ := by
      rw [← mul_assoc,div_mul_div_comm,mul_comm den,div_self (mul_ne_zero hg.ne' denPos.ne'),one_mul]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeCriticalGap

-- P1 SOURCE PaperA.RelayChamberGaugeNativeReference block
/-
module

public import PaperA.RelayChamberGaugeReference
public import PaperA.RelayLiftedComponentChain
public import PaperA.RelayPhysicalLayerSections
public import PaperA.NativeLowTemperatureStraightCycles

/-! The reference circles are actual straight torus bonds. The straight
strip is contained in any axial product containing its transverse path. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.PauliQuotient PaperA.Relay.Scan PaperA.PauliSlabFilling
open PaperA.LowTemperature

variable {L : ℕ} [NeZero L]

def chamberReferenceAnchor (frame : Equiv.Perm Axis) (s : Vertex L) (a x : Fin L) : Vertex L :=
  fun i =>
    let j := frame.symm i
    (if j=0 then x else if j=3 then a else 0) - s j

def chamberReferenceBond (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (s : Vertex L) (a x : Fin L) : Bond L :=
  bondOfAnchor hL (frame 0) (chamberReferenceAnchor frame s a x)

theorem chamberReferenceBond_injective (hL : 5 ≤ L) (frame : Equiv.Perm Axis)
    (s : Vertex L) (a : Fin L) : Function.Injective (chamberReferenceBond hL frame s a) := by
  intro x y eq
  have read := congrArg (fun e : Bond L => (bondAnchor e).2 (frame 0)) eq
  simpa [chamberReferenceBond,bondAnchor_bondOfAnchor,chamberReferenceAnchor] using read

def chamberReferenceBonds (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (s : Vertex L) (a : Fin L) :
    Finset (Bond L) :=
  Finset.univ.image (chamberReferenceBond hL frame s a)

private theorem chamberInverseShift_tiles (s : Vertex L) (w : Grid.Word L 4) (i : Axis) :
    tiles ((shiftWordEquiv s).symm w) i = shiftTile (-(s i)) (tiles w i) :=
  congrFun (tiles_four _) i

private theorem chamberReferenceBond_word (hL : 5 ≤ L) (frame : Equiv.Perm Axis)
    (s : Vertex L) (a x : Fin L) :
    edgeKey (chamberReferenceBond hL frame s a x).val =
      axisWordEquiv frame ((shiftWordEquiv s).symm (edge x,(vertex 0,(vertex 0,(vertex a,()))))) := by
  rw [edgeKey_bond_anchor hL,chamberReferenceBond,bondAnchor_bondOfAnchor]
  rw [← four_tiles (native _ _),← four_tiles (axisWordEquiv frame _)]
  apply congrArg four
  funext k
  obtain ⟨i,rfl⟩ := frame.surjective k
  rw [axisWordEquiv_tiles,chamberInverseShift_tiles,native,tiles_four]
  fin_cases i <;> simp [chamberReferenceAnchor,shiftTile,sub_eq_add_neg,tiles,frame.injective.eq_iff]

theorem chamberPhysicalCircle_bondChain (hL : 5 ≤ L) (frame : Equiv.Perm Axis)
    (s : Vertex L) (a : Fin L) :
    chamberPhysicalCircle frame s a = chamberBondChain (edgeBits (chamberReferenceBonds hL frame s a)) := by
  change _ = bondMaskChain (chamberReferenceBonds hL frame s a)
  rw [bondMaskChain_sum,chamberReferenceBonds,Finset.sum_image (chamberReferenceBond_injective hL frame s a).injOn]
  simp only [chamberReferenceBond_word]
  simp only [chamberPhysicalCircle,chamberAxisCircle,sweep,LinearMap.sum_apply,← Fin.sum_univ_eq_sum_range]
  simp only [Fin.cast_val_eq_self,zero_add,map_sum,recode_atom,cons_atom (n := 0),cons_atom (n := 1),
    cons_atom (n := 2),cons_atom (n := 3)]

theorem chamberPhysicalCircle_closed (frame : Equiv.Perm Axis) (s : Vertex L) (a : Fin L) :
    d 4 (chamberPhysicalCircle frame s a) = 0 := by
  rw [chamberPhysicalCircle,← axisWordEquiv_d,← shiftWordEquiv_inverse_d]
  have cycle : d 4 (chamberAxisCircle a) = 0 := by
    rw [chamberAxisCircle,d_sweep]
    simp only [Fin.natCast_self,add_zero,add_assoc,ZModModule.add_self]
    rw [d_vertex (n := 2),d_vertex (n := 1),d_vertex (n := 0)]
    simp only [show d 0 (atom () : Chain (Grid.Word L 0)) = 0 from rfl,map_zero]
  rw [cycle,map_zero,map_zero]

theorem chamberReferenceBonds_even (hL : 5 ≤ L) (frame : Equiv.Perm Axis)
    (s : Vertex L) (a : Fin L) :
    even (graph L) (edgeBits (chamberReferenceBonds hL frame s a)) := by
  let q := edgeBits (chamberReferenceBonds hL frame s a)
  have closed := chamberPhysicalCircle_closed frame s a
  rw [chamberPhysicalCircle_bondChain hL] at closed
  change Grid.d 4 (recode edgeKey (edgeEncoding q)) = 0 at closed
  rw [d_edges _ (encoding_legal q),boundary_encoding] at closed
  change recode vertexKey (∑ v, ((incident (graph L)).mulVecLin q) v • atom (diagonal v)) = 0 at closed
  have inj : Function.Injective (fun v : Vertex L => vertexKey (diagonal v)) := by
    intro u v eq
    funext j
    have tile := congrArg (fun w : Grid.Word L 4 => tiles w j) eq
    simpa [vertexKey,word,fact,tiles_four,diagonal] using tile
  simp only [map_sum,map_smul,recode_atom] at closed
  funext v
  have read := congrArg (fun c : Chain (Grid.Word L 4) => c (vertexKey (diagonal v))) closed
  simpa [Finset.sum_apply',Finsupp.smul_apply,atom,Finsupp.single_apply,inj.eq_iff] using read

theorem chamberReferenceBonds_tag (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (s : Vertex L) (a : Fin L) :
    h (edgeBits (chamberReferenceBonds hL frame s a)) (frame 0) = 1 := by
  rw [winding_eq_layerFlux hL,layerFlux,chamberReferenceBonds,
    Finset.sum_image (chamberReferenceBond_injective hL frame s a).injOn]
  have crossing (x : Fin L) :
      crossesLayer (frame 0) (-1) (chamberReferenceBond hL frame s a x) ↔ x = -1 + s 0 := by
    simp [crossesLayer,chamberReferenceBond,bondAnchor_bondOfAnchor,chamberReferenceAnchor,sub_eq_iff_eq_add]
  simp [crossing]

theorem chamberReferenceBonds_local (hL : 5 ≤ L) (frame : Equiv.Perm Axis) (s : Vertex L) (a : Fin L)
    (B : Axis → Arc L)
    (transverse : ∀ i ≠ frame 0, (B i).contains (chamberReferenceAnchor frame s a 0 i)) :
    edgeBits (chamberReferenceBonds hL frame s a) ∈ openSpace (chamberPairCylinderBonds (frame 0) B) := by
  intro e off
  apply ite_eq_right
  intro onCircle
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp onCircle
  apply off
  apply (chamberPairCylinderBonds_iff _ _ _).mpr
  constructor <;> intro i hi
  · have ends := transverse_endpoints_of_bond hL (chamberReferenceBond hL frame s a x)
      (by simpa [chamberReferenceBond,bondAnchor_bondOfAnchor] using hi)
    rw [ends.1]
    have notAxial : frame.symm i ≠ 0 := by simpa [Equiv.symm_apply_eq] using hi
    simpa [chamberReferenceBond,bondAnchor_bondOfAnchor,chamberReferenceAnchor,notAxial] using transverse i hi
  · have ends := transverse_endpoints_of_bond hL (chamberReferenceBond hL frame s a x)
      (by simpa [chamberReferenceBond,bondAnchor_bondOfAnchor] using hi)
    rw [ends.2]
    have notAxial : frame.symm i ≠ 0 := by simpa [Equiv.symm_apply_eq] using hi
    simpa [chamberReferenceBond,bondAnchor_bondOfAnchor,chamberReferenceAnchor,notAxial] using transverse i hi

theorem chamberPhysicalStrip_local (frame : Equiv.Perm Axis) (s : Vertex L) (a : Fin L) (len : ℕ)
    (B : Axis → Arc L) (crossPaths : ∀ k < len, insideTile (B (frame 3)) (edge (a+(k : Fin L)-s 3)))
    (firstFixed : (B (frame 1)).contains (-s 1)) (secondFixed : (B (frame 2)).contains (-s 2)) :
    (chamberPhysicalStrip frame s a len).val ∈ productChains (chamberPairCylinderRegion (frame 0) B) 2 := by
  change recode (axisWordEquiv frame) (recode (shiftWordEquiv s).symm (chamberReferenceStrip a len)) ∈ _
  simp only [chamberReferenceStrip_face_sum,map_sum,recode_atom]
  apply Submodule.sum_mem
  intro x _
  apply Submodule.sum_mem
  intro k hk
  let w := axisWordEquiv frame ((shiftWordEquiv s).symm (longitudinalTravelFace x (a+(k : Fin L))))
  intro z hz
  have hit : z = w := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
  subst z
  refine ⟨?_,?_⟩
  · rw [← four_tiles w,insideProduct_four_iff]
    intro i
    obtain ⟨j,rfl⟩ := frame.surjective i
    rw [show tiles w (frame j) = shiftTile (-(s j)) (tiles (longitudinalTravelFace x (a+(k : Fin L))) j) by
      exact (axisWordEquiv_tiles frame _ j).trans (chamberInverseShift_tiles s _ j)]
    fin_cases j
    · simp [chamberPairCylinderRegion,insideAxis]
    · simpa [chamberPairCylinderRegion,insideAxis,shiftTile,longitudinalTravelFace,tiles,
        frame.injective.eq_iff,insideTile] using firstFixed
    · simpa [chamberPairCylinderRegion,insideAxis,shiftTile,longitudinalTravelFace,tiles,
        frame.injective.eq_iff,insideTile] using secondFixed
    · simpa [chamberPairCylinderRegion,insideAxis,shiftTile,longitudinalTravelFace,tiles,
        frame.injective.eq_iff,sub_eq_add_neg] using crossPaths k (Finset.mem_range.mp hk)
  · have inverse : (shiftWordEquiv s).symm = shiftWordEquiv (-s) := by
      apply Equiv.ext
      intro y
      rfl
    change degree w = 2
    unfold w
    rw [axisWordEquiv_degree,inverse,shiftWordEquiv_degree]
    rfl

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeNativeReference

-- P1 SOURCE PaperA.RelayChamberGaugePairSupport block
/-
module

public import PaperA.RelayChamberGaugePinchedLayout

/-! Each pair cylinder contains both translated station cylinders, also
when the right station is the first station after wrapping. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.PauliSlabFilling

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

theorem chamberArc_coord_of_start {A B : Arc L} (k : ℕ) {x : Fin L}
    (start : A.start = B.start + (k : Fin L)) (room : k + (x-A.start).val < L) :
    (x-B.start).val = k + (x-A.start).val := by
  have eq : x-B.start = ((k+(x-A.start).val : ℕ) : Fin L) := by
    rw [Nat.cast_add,Fin.cast_val_eq_self]
    rw [start]
    abel
  rw [eq,Fin.val_natCast,Nat.mod_eq_of_lt room]

theorem chamberInsideTile_of_subarc {A B : Arc L} {k : ℕ}
    (start : A.start = B.start + (k : Fin L)) (width : k + A.width ≤ B.width)
    {t : Tile L} (inside : insideTile A t) : insideTile B t := by
  have fit := B.width_lt
  cases t with
  | vertex x =>
    change (x-A.start).val ≤ A.width at inside
    change (x-B.start).val ≤ B.width
    rw [chamberArc_coord_of_start k start (by omega)]
    omega
  | edge x =>
    change (x-A.start).val + 1 ≤ A.width at inside
    change (x-B.start).val + 1 ≤ B.width
    rw [chamberArc_coord_of_start k start (by omega)]
    omega

theorem chamberProductChains_of_subarcs {A B : Axis → Arc L} (axis : Axis) {widthShift : Axis → ℕ}
    (start : ∀ j ≠ axis, (A j).start = (B j).start + (widthShift j : Fin L))
    (width : ∀ j ≠ axis, widthShift j + (A j).width ≤ (B j).width)
    (q : ℕ) :
    productChains (chamberPairCylinderRegion axis A) q ≤ productChains (chamberPairCylinderRegion axis B) q := by
  intro C localC w hw
  obtain ⟨inside,degreeW⟩ := localC hw
  refine ⟨?_,degreeW⟩
  rw [← four_tiles w,insideProduct_four_iff] at inside ⊢
  intro j
  by_cases same : j=axis
  · simp [chamberPairCylinderRegion,same,insideAxis]
  · have old := inside j
    simp only [chamberPairCylinderRegion,ite_eq_right same,insideAxis] at old ⊢
    exact chamberInsideTile_of_subarc (start j same) (width j same) old

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

theorem offset_next [NeZero M] (i : Fin M) :
    P.offset (chamberGaugeNext i) = P.offset i + (P.pair i).offset := by
  have next : (chamberStationOffset P.span (chamberGaugeNext i).val : Fin L) =
      (chamberStationOffset P.span (i.val+1) : Fin L) := by
    unfold chamberGaugeNext
    split
    · rfl
    · rename_i last
      have atEnd : i.val+1=M := by omega
      rw [atEnd,P.period,Fin.val_zero]
      simp [chamberStationOffset]
  unfold offset ChamberPinchedPair.offset
  rw [next,chamberStationOffset_succ,Nat.cast_add]
  funext j
  by_cases atStation : j=station
  · subst j
    simp [pair]
  · simp [atStation]

theorem region_start (hL : 5 ≤ L) (i : Fin M) (j : Axis) :
    ((P.region hL i).box j).start = (tubeChannelOffset L R axis j : Fin L) + P.offset i j :=
  rfl

theorem region_width (hL : 5 ≤ L) (i : Fin M) (j : Axis) :
    ((P.region hL i).box j).width = 2*R :=
  rfl

theorem tube_left_local (hL : 5 ≤ L) (i : Fin M) (q : ℕ) :
    productChains (chamberPairCylinderRegion axis (P.region hL i).box) q ≤
      productChains (chamberPairCylinderRegion axis (P.pairBox i)) q := by
  apply chamberProductChains_of_subarcs axis (widthShift := fun _ => 0)
  · intro j _
    rw [P.region_start,P.pairBox_start]
    simp
  · intro j _
    rw [P.region_width,P.pairBox_width,zero_add]
    split <;> omega

theorem tube_right_local [NeZero M] (hL : 5 ≤ L) (i : Fin M) (q : ℕ) :
    productChains (chamberPairCylinderRegion axis (P.region hL (chamberGaugeNext i)).box) q ≤
      productChains (chamberPairCylinderRegion axis (P.pairBox i)) q := by
  apply chamberProductChains_of_subarcs axis (widthShift := fun j => if j=station then P.span i.val else 0)
  · intro j _
    rw [P.region_start,P.pairBox_start,P.offset_next]
    simp only [Pi.add_apply,add_assoc]
    congr 1
    unfold ChamberPinchedPair.offset
    by_cases atStation : j=station <;> simp [Pi.single_apply,atStation,pair]
  · intro j _
    rw [P.region_width,P.pairBox_width]
    split <;> omega

theorem pairBox_product (i : Fin M) :
    shiftProduct (P.offset i) (chamberPairCylinderRegion axis (P.pair i).pairBox) =
      chamberPairCylinderRegion axis (P.pairBox i) := by
  funext j
  by_cases axial : j=axis <;> simp [chamberPairCylinderRegion,shiftProduct,pairBox,axial]

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugePairSupport

-- P1 SOURCE PaperA.RelayChamberGaugePinchedLayout block
/-
module

public import PaperA.RelayChamberGaugeNativeReference
public import PaperA.RelayChamberGaugeSigns
public import PaperA.RelayChamberPinchedDraw
public import PaperA.RelayChamberBalancedStations

/-! Place the common gauge on a ring of the pinched station charts,
with straight reference axes through the shared port coordinates. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.FreeLatticeBox PaperA.PauliQuotient
open PaperA.Relay.Scan PaperA.PauliSlabFilling

variable {L R M : ℕ} [NeZero L] {axis station : Axis}

theorem chamberArc_coord_offset (a : Fin L) {k : ℕ} (small : k < L) :
    (a + (k : Fin L) - a).val = k := by
  rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt small]

theorem chamberStationOffset_succ (span : ℕ → ℕ) (j : ℕ) :
    chamberStationOffset span (j+1) = chamberStationOffset span j + span j :=
  Finset.sum_range_succ _ _

theorem chamberStationOffset_mono (span : ℕ → ℕ) : Monotone (chamberStationOffset span) := by
  intro i j le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le) (fun _ _ _ => Nat.zero_le _)

structure ChamberPinchedGaugeLayout (L R M : ℕ) [NeZero L] (axis station : Axis) where
  template : ChamberPinchedPair L R axis station
  multiple : 2 ≤ M
  frame : Equiv.Perm Axis
  axial : frame 0 = axis
  cross : frame 3 = station
  span : ℕ → ℕ
  separated : ∀ i : Fin M, 2*R < span i.val
  neighboring : ∀ i : Fin M, span i.val ≤ 8*R+1
  period : chamberStationOffset span M = L

namespace ChamberPinchedGaugeLayout

variable (P : ChamberPinchedGaugeLayout L R M axis station)

def balanced (template : ChamberPinchedPair L R axis station) (frame : Equiv.Perm Axis)
    (axial : frame 0 = axis) (cross : frame 3 = station) :
    ChamberPinchedGaugeLayout L R (L/(4*R+1)) axis station where
  template := template
  multiple := chamberBalancedStation_count L R template.room
  frame := frame
  axial := axial
  cross := cross
  span := chamberBalancedStationGap L R
  separated i := by have fit := (chamberBalancedStationGap_fit L R template.room i.val).1; omega
  neighboring i := by have fit := (chamberBalancedStationGap_fit L R template.room i.val).2; omega
  period := chamberBalancedStationGap_once L R template.room

def pair (i : Fin M) : ChamberPinchedPair L R axis station :=
  { P.template with gap := P.span i.val, separated := P.separated i, neighboring := P.neighboring i }

def offset (i : Fin M) : Vertex L := Pi.single station (chamberStationOffset P.span i.val : Fin L)

def region (hL : 5 ≤ L) (i : Fin M) : ChamberTubeRegion L axis :=
  P.template.region hL (P.offset i)

def port (j : Axis) : ℕ := (P.template.left j).val

theorem port_le (j : Axis) : P.port j ≤ 2*R := by
  exact Nat.le_of_lt_succ (P.template.left j).isLt

def refShift : Vertex L := fun j => -(tubeChannelOffset L R axis (P.frame j) + P.port (P.frame j) : ℕ)

theorem reference_coord (i : Fin M) (x : Fin L) (j : Axis) (hj : j ≠ axis) :
    chamberReferenceAnchor P.frame P.refShift (chamberStationOffset P.span i.val : Fin L) x j =
      (chamberPinchedStationBox axis P.template.shortRoom (P.offset i) j).start + (P.port j : Fin L) := by
  have invAxial : P.frame.symm j ≠ 0 := by
    rw [Ne,Equiv.symm_apply_eq,P.axial]
    exact hj
  have invCross : P.frame.symm j = 3 ↔ j=station := by rw [Equiv.symm_apply_eq,P.cross]
  simp only [chamberReferenceAnchor,invAxial,ite_false,invCross,refShift,Equiv.apply_symm_apply,
    sub_neg_eq_add,chamberPinchedStationBox,offset,Pi.single_apply,Nat.cast_add]
  split <;> abel

theorem room_at (i : Fin M) : chamberStationOffset P.span i.val + 2*R < L := by
  have gap := P.separated i
  have fits := chamberStationOffset_mono P.span (show i.val+1 ≤ M from i.isLt)
  rw [P.period,chamberStationOffset_succ] at fits
  omega

theorem apart (hL : 5 ≤ L) (i j : Fin M) (distinct : i ≠ j) :
    Disjoint (chamberPairCylinder axis (P.region hL i).box)
      (chamberPairCylinder axis (P.region hL j).box) := by
  have ordered (i j : Fin M) (before : i.val < j.val) :
      Disjoint (chamberPairCylinder axis (P.region hL i).box)
        (chamberPairCylinder axis (P.region hL j).box) := by
    apply Set.disjoint_left.mpr
    intro v hi hj
    let c : Fin L := tubeChannelOffset L R axis station
    let a := chamberStationOffset P.span i.val
    let b := chamberStationOffset P.span j.val
    let u := (v station - (c+(a : Fin L))).val
    let w := (v station - (c+(b : Fin L))).val
    have ui : u ≤ 2*R := by
      simpa [region,ChamberPinchedPair.region,chamberPinchedStationRegion,chamberPinchedStationBox,
        Arc.contains,offset,c,a,u] using hi station P.template.transverse
    have wj : w ≤ 2*R := by
      simpa [region,ChamberPinchedPair.region,chamberPinchedStationRegion,chamberPinchedStationBox,
        Arc.contains,offset,c,b,w] using hj station P.template.transverse
    have readU : v station - c = ((a+u : ℕ) : Fin L) := by
      rw [Nat.cast_add,show (u : Fin L) = v station - (c+(a : Fin L)) from Fin.cast_val_eq_self _]
      abel
    have readW : v station - c = ((b+w : ℕ) : Fin L) := by
      rw [Nat.cast_add,show (w : Fin L) = v station - (c+(b : Fin L)) from Fin.cast_val_eq_self _]
      abel
    have equal := congrArg Fin.val (readU.symm.trans readW)
    have ai : a+u<L := by have bound := P.room_at i; change a+2*R<L at bound; omega
    have bj : b+w<L := by have bound := P.room_at j; change b+2*R<L at bound; omega
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt ai,Nat.mod_eq_of_lt bj] at equal
    have separation := chamberStationOffset_mono P.span (show i.val+1 ≤ j.val by omega)
    rw [chamberStationOffset_succ] at separation
    have gap := P.separated i
    change a + P.span i.val ≤ b at separation
    omega
  have diff : i.val ≠ j.val := fun eq => distinct (Fin.ext eq)
  rcases Nat.lt_or_gt_of_ne diff with ij | ji
  · exact ordered i j ij
  · exact (ordered j i ji).symm

def tubes (hL : 5 ≤ L) : ChamberGaugeTubes L M axis where
  tube := P.region hL
  apart := P.apart hL
  circle i := edgeBits (chamberReferenceBonds hL P.frame P.refShift (chamberStationOffset P.span i.val : Fin L))
  circle_supported i := by
    change edgeBits _ ∈ openSpace (chamberPairCylinderBonds axis (P.region hL i).box)
    suffices inside : edgeBits (chamberReferenceBonds hL P.frame P.refShift
        (chamberStationOffset P.span i.val : Fin L)) ∈
        openSpace (chamberPairCylinderBonds (P.frame 0) (P.region hL i).box) by
      simpa only [P.axial] using inside
    apply chamberReferenceBonds_local
    intro j hj
    have transverse : j ≠ axis := fun eq => hj (eq.trans P.axial.symm)
    rw [P.reference_coord i 0 j transverse]
    show (chamberPinchedStationBox axis P.template.shortRoom (P.offset i) j).contains
      ((chamberPinchedStationBox axis P.template.shortRoom (P.offset i) j).start + (P.port j : Fin L))
    have small : P.port j < L := lt_of_le_of_lt (P.port_le j) (by have fit := P.template.shortRoom; omega)
    change _ ≤ 2*R
    rw [chamberArc_coord_offset _ small]
    exact P.port_le j
  circle_closed i := chamberReferenceBonds_even hL P.frame P.refShift _
  circle_tag i := by
    simpa only [P.axial] using (chamberReferenceBonds_tag hL P.frame P.refShift (chamberStationOffset P.span i.val))

def reference (hL : 5 ≤ L) : ChamberGaugeReference (P.tubes hL) where
  frame := P.frame
  shift := P.refShift
  origin := 0
  span := P.span
  period := P.period
  circle_eq i := by rw [zero_add]; exact chamberPhysicalCircle_bondChain hL P.frame P.refShift _

def pairBox (i : Fin M) : Axis → Arc L :=
  fun j => shiftArc (P.offset i j) ((P.pair i).pairBox j)

theorem pairBox_start (i : Fin M) (j : Axis) :
    (P.pairBox i j).start = (tubeChannelOffset L R axis j : Fin L) + P.offset i j :=
  rfl

theorem pairBox_width (i : Fin M) (j : Axis) :
    (P.pairBox i j).width = if j=station then 2*R+P.span i.val else 2*R :=
  rfl

theorem strip_local (hL : 5 ≤ L) (i : Fin M) :
    ((P.reference hL).strip i).val ∈ productChains (chamberPairCylinderRegion axis (P.pairBox i)) 2 := by
  unfold ChamberGaugeReference.strip chamberRingStrip
  change (chamberPhysicalStrip P.frame P.refShift (0 + (chamberStationOffset P.span i.val : Fin L))
    (P.span i.val)).val ∈ _
  rw [zero_add]
  suffices inside : (chamberPhysicalStrip P.frame P.refShift (chamberStationOffset P.span i.val : Fin L)
      (P.span i.val)).val ∈ productChains (chamberPairCylinderRegion (P.frame 0) (P.pairBox i)) 2 by
    simpa only [P.axial] using inside
  have fixed (j : Axis) (off : j ≠ 3) : (P.pairBox i (P.frame j)).contains (-P.refShift j) := by
    have ne : P.frame j ≠ station := fun eq => off (P.frame.injective (eq.trans P.cross.symm))
    have zero : P.offset i (P.frame j) = 0 := by simp [offset,ne]
    have atFixed : -P.refShift j = ((tubeChannelOffset L R axis (P.frame j) : ℕ) : Fin L) +
        (P.port (P.frame j) : Fin L) := by simp [refShift]
    have small : P.port (P.frame j) < L := by have b := P.port_le (P.frame j); have r := P.template.room; omega
    change (-P.refShift j - (P.pairBox i (P.frame j)).start).val ≤ (P.pairBox i (P.frame j)).width
    rw [atFixed,P.pairBox_start,P.pairBox_width,ite_eq_right ne,zero,add_zero,chamberArc_coord_offset _ small]
    exact P.port_le (P.frame j)
  refine chamberPhysicalStrip_local _ _ _ _ _ (fun k hk => ?_) (fixed 1 (by decide)) (fixed 2 (by decide))
  · rw [P.cross]
    let a := chamberStationOffset P.span i.val
    let c : Fin L := tubeChannelOffset L R axis station
    let p := P.port station
    have pBound := P.port_le station
    have fits : p+k<L := by
      have gap := P.neighboring i
      have room := P.template.room
      change p ≤ 2*R at pBound
      omega
    change ((a : Fin L) + (k : Fin L) - P.refShift 3 - (P.pairBox i station).start).val + 1 ≤
      (P.pairBox i station).width
    rw [P.pairBox_start,P.pairBox_width,ite_eq_left rfl]
    have atStation : P.offset i station = (a : Fin L) := by simp [offset,a]
    rw [atStation]
    change ((a : Fin L)+(k : Fin L)-P.refShift 3-(c+(a : Fin L))).val+1 ≤ 2*R+P.span i.val
    have atCross : P.refShift 3 = -(c + (p : Fin L)) := by
      simp [refShift,P.cross,c,p]
    rw [atCross,sub_neg_eq_add,show (a : Fin L)+(k : Fin L)+(c+(p : Fin L))-(c+(a : Fin L)) =
      ((p+k : ℕ) : Fin L) by rw [Nat.cast_add]; abel,Fin.val_natCast,Nat.mod_eq_of_lt fits]
    omega

end ChamberPinchedGaugeLayout
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugePinchedLayout

-- P1 SOURCE PaperA.RelayChamberGaugeSigns block
/-
module

public import PaperA.RelayChamberGaugeSection

/-! In the common syndrome section, one-tube words are positive and
consecutive two-tube tag flips carry the reference membrane at the seam. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.Torus PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay.Current PaperA.Relay.Scan PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L M : ℕ} [NeZero L] {axis : Axis}

namespace ChamberGaugeTubes

variable (T : ChamberGaugeTubes L M axis)

theorem exterior_eq_of_mask {s t : PhysicalSector L} {word : FaceWord L}
    (update : t.val = s.val + edgeBits (faceWordMask word))
    (support : faceWordMask word ⊆ T.allEdges) :
    T.exterior s = T.exterior t := by
  apply T.exterior_eq_iff.mpr
  intro e off
  have absent : e ∉ faceWordMask word := fun hit => off (support hit)
  rw [update,Pi.add_apply]
  simp [edgeBits,absent]

theorem part_eq_of_mask {s t : PhysicalSector L} {word : FaceWord L}
    (update : t.val = s.val + edgeBits (faceWordMask word))
    (same : T.exterior s = T.exterior t) {i : Fin M}
    (apart : Disjoint (faceWordMask word) (T.tube i).edges) :
    T.part s i = T.part t i := by
  apply T.part_eq_of_agree same
  intro e hit
  have absent : e ∉ faceWordMask word := fun yes => Finset.disjoint_left.mp apart yes hit
  rw [update,Pi.add_apply]
  simp [edgeBits,absent]

def tubeEdges (sites : Finset (Fin M)) : Finset (Bond L) :=
  sites.biUnion fun i => (T.tube i).edges

theorem tubeEdges_subset (sites : Finset (Fin M)) : T.tubeEdges sites ⊆ T.allEdges := by
  intro e hit
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hit
  exact T.mem_allEdges.mpr ⟨i,hi⟩

theorem tubeEdges_disjoint {sites : Finset (Fin M)} {i : Fin M} (outside : i ∉ sites) :
    Disjoint (T.tubeEdges sites) (T.tube i).edges := by
  apply Finset.disjoint_left.mpr
  intro e inSites inTube
  obtain ⟨j,hj,inside⟩ := Finset.mem_biUnion.mp inSites
  have diff : j ≠ i := fun same => outside (same ▸ hj)
  exact Finset.disjoint_left.mp (ChamberTubeRegion.disjoint_edges (T.apart j i diff)) inside inTube

theorem unchanged_of_tubeMask {s t : PhysicalSector L} {word : FaceWord L}
    (update : t.val = s.val + edgeBits (faceWordMask word)) {sites : Finset (Fin M)}
    (support : faceWordMask word ⊆ T.tubeEdges sites) :
    T.exterior s = T.exterior t ∧ ∀ i ∉ sites, T.part s i = T.part t i := by
  have same := T.exterior_eq_of_mask update (support.trans (T.tubeEdges_subset sites))
  refine ⟨same,fun i off => T.part_eq_of_mask update same ?_⟩
  exact Finset.disjoint_left.mpr fun _ hit inTube =>
    Finset.disjoint_left.mp (T.tubeEdges_disjoint off) (support hit) inTube

end ChamberGaugeTubes

namespace ChamberGaugeReference

variable {T : ChamberGaugeTubes L M axis} (R : ChamberGaugeReference T)

def localIncrement (hL : 5 ≤ L) (sites : Finset (Fin M)) (s t : PhysicalSector L)
    (word : FaceWord L) : TwoChain L :=
  (∑ i ∈ sites, (T.correction hL s i + T.correction hL t i)) + faceWordTwoChain hL word

theorem localIncrement_local (hL : 5 ≤ L) (sites : Finset (Fin M)) (s t : PhysicalSector L)
    (word : FaceWord L) (B : Axis → Option (Arc L))
    (site : ∀ i ∈ sites, productChains (chamberPairCylinderRegion axis (T.tube i).box) 2 ≤ productChains B 2)
    (wordLocal : (faceWordTwoChain hL word).val ∈ productChains B 2) :
    (localIncrement hL sites s t word (T := T)).val ∈ productChains B 2 := by
  unfold localIncrement
  change ((grade 2).subtype (∑ i ∈ sites, (T.correction hL s i + T.correction hL t i)) +
    (faceWordTwoChain hL word).val) ∈ _
  rw [map_sum]
  refine Submodule.add_mem _ (Submodule.sum_mem _ (fun i hi => ?_)) wordLocal
  rw [map_add]
  exact Submodule.add_mem _ (site i hi (T.correction_spec hL s i).1) (site i hi (T.correction_spec hL t i).1)

theorem gaugeChain_split (hL : 5 ≤ L) (sites : Finset (Fin M)) {s t : PhysicalSector L}
    (word : FaceWord L) (same : ∀ i ∉ sites, T.part s i = T.part t i) :
    R.gaugeChain hL s + faceWordTwoChain hL word + R.gaugeChain hL t =
      localIncrement hL sites s t word (T := T) + (R.tagChain (T.tag s) + R.tagChain (T.tag t)) := by
  have sum : (∑ i ∈ sites, (T.correction hL s i + T.correction hL t i)) =
      ∑ i, (T.correction hL s i + T.correction hL t i) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ off
    rw [T.correction_eq_of_part hL (same i off),ZModModule.add_self]
  unfold gaugeChain localIncrement
  rw [sum,Finset.sum_add_distrib]
  abel

variable [NeZero M]

theorem chamberOneTube_sign (hL : 5 ≤ L) (kind : PauliKind)
    (χ : logicalKernel hL →ₗ[Bit] Bit) (i : Fin M) {s t : PhysicalSector L}
    (other : PhysicalSector L) (word : FaceWord L)
    (update : t.val = s.val + edgeBits (faceWordMask word))
    (support : faceWordMask word ⊆ T.tubeEdges {i})
    (wordLocal : (faceWordTwoChain hL word).val ∈
      productChains (chamberPairCylinderRegion axis (T.tube i).box) 2) :
    signProduct hL (R.gaugeSection hL kind) χ (syndromeWithActiveMask kind s other)
      (nativeFaceWord hL kind word) = 1 := by
  obtain ⟨exterior,unchanged⟩ := T.unchanged_of_tubeMask update support
  have tagsOff : ∀ j ≠ i, T.tag s j = T.tag t j :=
    fun j diff => congrArg (fun q => h q axis) (unchanged j (by simpa using diff))
  have tagDiff : (∑ j, (T.tag s j + T.tag t j)) = 0 := by
    rw [Finset.sum_add_distrib,T.sum_tags hL s,T.sum_tags hL t,add_zero]
  have tagI : T.tag s i = T.tag t i := by
    rw [Finset.sum_eq_single i (fun j _ diff => by rw [tagsOff j diff,ZModModule.add_self]) (by simp)] at tagDiff
    rwa [add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self] at tagDiff
  have tags : T.tag s = T.tag t := by
    funext j
    by_cases same : j=i
    · subst j
      exact tagI
    · exact tagsOff j same
  have split := R.gaugeChain_split hL {i} word unchanged
  rw [tags,ZModModule.add_self,add_zero] at split
  have closed := R.gaugeChain_increment_closed hL word update exterior
  rw [split] at closed
  let B := chamberPairCylinderRegion axis (T.tube i).box
  have inside := localIncrement_local hL {i} s t word B (T := T) (by
    intro j inSet
    rw [Finset.mem_singleton.mp inSet]) wordLocal
  have trivial := chamberProduct_sectorClass_eq_zero B axis
    (chamberPairCylinderRegion_periodic axis _) (localIncrement hL {i} s t word (T := T)) inside closed
  have inc : totalIncrement hL (R.gaugeSection hL kind) (syndromeWithActiveMask kind s other)
      (nativeFaceWord hL kind word) = 0 := by
    apply Subtype.ext
    rw [R.gaugeSection_increment hL kind other word update exterior,split,trivial,map_zero]
    rfl
  rw [signProduct_eq_character,inc,map_zero]
  rfl

theorem chamberAdjacent_increment (hL : 5 ≤ L) (kind : PauliKind) (multiple : 2 ≤ M)
    (i : Fin M) {s t : PhysicalSector L} (other : PhysicalSector L) (word : FaceWord L)
    (update : t.val = s.val + edgeBits (faceWordMask word))
    (support : faceWordMask word ⊆ T.tubeEdges {i,chamberGaugeNext i})
    (first : T.tag t i = T.tag s i + 1)
    (last : T.tag t (chamberGaugeNext i) = T.tag s (chamberGaugeNext i) + 1)
    (B : Axis → Option (Arc L)) (periodic : ∀ j, B j = none → j = axis)
    (site : ∀ j ∈ ({i,chamberGaugeNext i} : Finset (Fin M)),
      productChains (chamberPairCylinderRegion axis (T.tube j).box) 2 ≤ productChains B 2)
    (wordLocal : (faceWordTwoChain hL word).val ∈ productChains B 2)
    (stripLocal : (R.strip i).val ∈ productChains B 2) :
    totalIncrement hL (R.gaugeSection hL kind) (syndromeWithActiveMask kind s other)
      (nativeFaceWord hL kind word) =
        if i.val+1=M then chamberRingLogicalSheet hL kind R.frame R.shift else 0 := by
  let sites : Finset (Fin M) := {i,chamberGaugeNext i}
  let C := localIncrement hL sites s t word (T := T)
  obtain ⟨exterior,unchanged⟩ := T.unchanged_of_tubeMask update support
  have tags := R.tagChain_pair i (chamberGaugeNext_ne multiple i) first last (by
    intro j notFirst notLast
    exact congrArg (fun q => h q axis) (unchanged j (by simp [notFirst,notLast])).symm)
  let prefixes := R.prefixStrip i + R.prefixStrip (chamberGaugeNext i)
  have whole : R.gaugeChain hL s + faceWordTwoChain hL word + R.gaugeChain hL t = C + prefixes := by
    rw [R.gaugeChain_split hL sites word unchanged,tags]
  have closed := R.gaugeChain_increment_closed hL word update exterior
  rw [whole,map_add] at closed
  have ref : prefixes + R.strip i = if i.val+1=M then R.membrane else 0 := R.prefix_pair_strip i
  have closedRef : chamberTwoBoundary prefixes + chamberTwoBoundary (R.strip i) = 0 := by
    rw [← map_add,ref]
    split
    · exact physicalTravelMembrane_closed R.frame R.shift
    · exact map_zero _
  have boundary : chamberTwoBoundary C = chamberTwoBoundary (R.strip i) := by
    rw [add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self] at closed closedRef
    exact closed.trans closedRef
  have inside := localIncrement_local hL sites s t word B (T := T) site wordLocal
  have replace := chamberProduct_gauged_class_eq_reference B axis periodic C (R.strip i) boundary
    (Submodule.add_mem _ inside stripLocal)
  have substituted : sectorClass (C + prefixes) = sectorClass (prefixes + R.strip i) := by
    change (cubeBoundaries L).mkQ (_ + _) = (cubeBoundaries L).mkQ (_ + _)
    rw [map_add,map_add]
    change sectorClass C + sectorClass prefixes = sectorClass prefixes + sectorClass (R.strip i)
    rw [replace,add_comm]
  apply Subtype.ext
  rw [R.gaugeSection_increment hL kind other word update exterior,whole,substituted,ref]
  split
  · rfl
  · change relaySector kind ((cubeBoundaries L).mkQ 0) = 0
    rw [map_zero,map_zero]

end ChamberGaugeReference
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeSigns

-- P1 SOURCE PaperA.RelayChamberGaugeTagMass block
/-
module

public import PaperA.RelayChamberGaugeGlobalLaw
public import PaperA.RelayChamberSourceChartLaw

/-! Identify the local factors of the physical tag law with the same
fixed-source FK chart that supplies the winding witness. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Relay PaperA.Relay.Current

variable {L M : ℕ} [NeZero L] {axis : Axis}

namespace ChamberGaugeTubes

variable (T : ChamberGaugeTubes L M axis)

def localPartition (w : Bond L → ℝ) (base : PhysicalSector L) (i : Fin M) : ℝ :=
  ∑ p : T.Cycle i, T.localWeight w base i p

theorem localPartition_pos (w : Bond L → ℝ) (base : PhysicalSector L) (i : Fin M) :
    0 < T.localPartition w base i := by
  have localPos (p : T.Cycle i) : 0 < T.localWeight w base i p := by
    apply Finset.prod_pos
    intro e _
    unfold gaugeBondWeight
    split <;> positivity
  let zero : T.Cycle i := ⟨0,(openSpace _).zero_mem,by simp [even]⟩
  exact Finset.sum_pos' (fun p _ => (localPos p).le) ⟨zero,Finset.mem_univ _,localPos zero⟩

def tagProbability (w : Bond L → ℝ) (base : PhysicalSector L) (i : Fin M) (b : Bit) : ℝ :=
  T.tagWeight w base i b / T.localPartition w base i

theorem tagLaw_normalized (w : Bond L → ℝ) (base : PhysicalSector L) (t : ChamberTags (I := Fin M) 0) :
    chamberTagLaw 0 (T.tagProbability w base) t = chamberTagLaw 0 (T.tagWeight w base) t := by
  unfold chamberTagLaw chamberTagProduct tagProbability
  simp only [Finset.prod_div_distrib,← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Finset.prod_pos fun i _ => T.localPartition_pos w base i).ne' _ _

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E}

omit [Fintype V] in
def chartCycles (i : Fin M) (C : ChamberSourceChart (T.tube i).edges G) :
    T.Cycle i ≃ cycles G Finset.univ where
  toFun p := ⟨C.restrict p.val,by
    refine ⟨?_,fun e he => (he (Finset.mem_univ e)).elim⟩
    apply (C.extend_even_iff _).1
    rw [C.extend_restrict p.property.1]
    exact p.property.2⟩
  invFun q := ⟨C.extend q.val,C.extend_supported _,(C.extend_even_iff _).2 q.property.1⟩
  left_inv p := Subtype.ext (C.extend_restrict p.property.1)
  right_inv q := Subtype.ext (C.restrict_extend q.val)

omit [Fintype V] in
def chartTaggedCycles (i : Fin M) (C : ChamberSourceChart (T.tube i).edges G) (b : Bit) :
    T.TaggedCycle i b ≃ {q : cycles G Finset.univ // C.wind axis q = b} :=
  (T.chartCycles i C).subtypeEquiv (by
    intro p
    change (h p.val axis = b) ↔ h (C.extend (C.restrict p.val)) axis = b
    rw [C.extend_restrict p.property.1])

omit [Fintype V] in
theorem localWeight_on_chart (i : Fin M) (C : ChamberSourceChart (T.tube i).edges G) (w : ℝ)
    (base : PhysicalSector L) (q : cycles G Finset.univ) :
    T.localWeight (fun _ => w) base i ((T.chartCycles i C).symm q) =
      (Real.exp (-w))^(affineSyndromeSupport (C.restrict (T.anchor base).val + q.val)).card := by
  let b := C.restrict (T.anchor base).val
  have covers : Finset.univ.map C.edgeEmbedding = (T.tube i).edges := by
    ext e
    constructor
    · intro he
      obtain ⟨f,_,rfl⟩ := Finset.mem_map.mp he
      exact (C.edge f).property
    · intro he
      let f := C.edge.symm ⟨e,he⟩
      exact Finset.mem_map.mpr ⟨f,Finset.mem_univ _,congrArg Subtype.val (C.edge.apply_symm_apply ⟨e,he⟩)⟩
  change (∏ e ∈ (T.tube i).edges, gaugeBondWeight (fun _ => w) ((T.anchor base).val + C.extend q.val) e) = _
  have reindex := congrArg (fun S : Finset (Bond L) =>
    ∏ e ∈ S, gaugeBondWeight (fun _ => w) ((T.anchor base).val + C.extend q.val) e) covers.symm
  rw [reindex,Finset.prod_map]
  calc
    _ = ∏ e : E, if e ∈ affineSyndromeSupport (b+q.val) then Real.exp (-w) else 1 := by
      apply Finset.prod_congr rfl
      intro e _
      change (if ((T.anchor base).val + C.extend q.val) (C.edgeEmbedding e) = 0 then 1 else Real.exp (-w)) = _
      rw [Pi.add_apply,C.extend_apply_edge]
      change (if (b+q.val) e = 0 then 1 else Real.exp (-w)) = _
      simp [affineSyndromeSupport]
    _ = _ := by simp [b]

omit [Fintype V] in
theorem tagProbability_chart (i : Fin M) (C : ChamberSourceChart (T.tube i).edges G) (w : ℝ)
    (base : PhysicalSector L) (t : Bit) :
    T.tagProbability (fun _ => w) base i t =
      chamberSourceEventMass G (C.restrict (T.anchor base).val) w (fun q _ => C.wind axis q = t) := by
  let b := C.restrict (T.anchor base).val
  let z := Real.exp (-w)
  have denom :
      T.localPartition (fun _ => w) base i =
        affinePartition z (fun q : cycles G Finset.univ => affineSyndromeSupport (b+q.val)) := by
    unfold localPartition affinePartition
    rw [← Equiv.sum_comp (T.chartCycles i C).symm]
    exact Finset.sum_congr rfl fun q _ => T.localWeight_on_chart i C w base q
  have numer :
      T.tagWeight (fun _ => w) base i t =
        ∑ q : {q : cycles G Finset.univ // C.wind axis q = t}, z^(affineSyndromeSupport (b+q.val.val)).card := by
    unfold tagWeight
    rw [← Equiv.sum_comp (T.chartTaggedCycles i C t).symm]
    exact Finset.sum_congr rfl fun q _ => T.localWeight_on_chart i C w base q.val
  rw [tagProbability,numer,denom]
  unfold chamberSourceEventMass
  change _ = ∑ ω : Finset E, ∑ q : cycles G Finset.univ,
    @ite ℝ (C.wind axis q = t) (Classical.propDecidable _) (chamberSourceJoint G b w q ω) 0
  conv_rhs => rw [Finset.sum_comm]
  let F := (Finset.univ : Finset (cycles G Finset.univ)).filter (fun q => C.wind axis q = t)
  have conditional (q : cycles G Finset.univ) :
      (∑ ω : Finset E, @ite ℝ (C.wind axis q = t) (Classical.propDecidable _)
        (chamberSourceJoint G b w q ω) 0) =
        if C.wind axis q = t then ∑ ω : Finset E, chamberSourceJoint G b w q ω else 0 := by
    by_cases tagged : C.wind axis q = t <;> simp [tagged]
  simp_rw [conditional]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun q : cycles G Finset.univ => C.wind axis q = t) F (by simp [F])
    (fun q => ∑ ω : Finset E, chamberSourceJoint G b w q ω)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  unfold chamberSourceJoint affineJoint
  rw [← Finset.sum_div,sum_coveringWeight]

theorem tagProbability_bounds (i : Fin M) (C : ChamberSourceChart (T.tube i).edges G) {w : ℝ} (hw : 0 < w)
    (base : PhysicalSector L) (W : Finset E → Prop)
    (increasing : ∀ ω η, ω ⊆ η → W ω → W η)
    (witness : ∀ ω, W ω → ∃ q : cycles G Finset.univ, q.val ∈ openSpace ω ∧ C.wind axis q = 1)
    {pStar : ℝ} (positive : 0 < pStar) (freeProbability : pStar ≤ graphEvent G (parameter (fun _ => w)) W)
    (t : Bit) :
    pStar/2 ≤ T.tagProbability (fun _ => w) base i t ∧ T.tagProbability (fun _ => w) base i t ≤ 1 := by
  rw [T.tagProbability_chart i C w base t]
  exact ⟨(chamberSource_tag_and_conditional_witness_ge G _ hw (C.wind axis) W increasing witness
    positive freeProbability t).1,
    (chamberSourceEventMass_mono G _ hw.le (fun _ _ _ => trivial)).trans_eq (chamberSourceEventMass_true G _ w)⟩

end ChamberGaugeTubes
end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGaugeTagMass

-- P1 SOURCE PaperA.RelayChamberGlobalDraw block
/-
module

public import PaperA.RelayChamberFiberWitness

/-! Average the conditional two-tube draw over the actual exterior
and tag marginal of the global physical FK joint law. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus

variable {L : ℕ} [NeZero L]

def chamberTubeKey (d : Axis) (A C : Finset (Bond L)) (s : PhysicalSector L) : Bits (Bond L) × Bit × Bit :=
  (chamberSyndromeMask (chamberExteriorEdges A C) s.val,chamberTubeTag d A s,chamberTubeTag d C s)

theorem chamberTubeKey_eq_iff (d : Axis) (A C : Finset (Bond L)) (base s : PhysicalSector L) :
    chamberTubeKey d A C s=chamberTubeKey d A C base ↔ chamberTubeFiberMatch d A C base s := by
  have mask : chamberSyndromeMask (chamberExteriorEdges A C) s.val =
      chamberSyndromeMask (chamberExteriorEdges A C) base.val ↔ ∀ e ∉ A ∪ C, s.val e=base.val e := by
    constructor
    · intro eq e absent
      have mem : e ∈ chamberExteriorEdges A C := (chamberExteriorEdges_mem A C e).mpr
        ⟨fun on => absent (Finset.mem_union_left C on),fun on => absent (Finset.mem_union_right A on)⟩
      simpa only [chamberSyndromeMask,ite_eq_left mem] using congrFun eq e
    · intro diff
      funext e
      by_cases mem : e ∈ chamberExteriorEdges A C
      · have outside := (chamberExteriorEdges_mem A C e).mp mem
        have off : e ∉ A ∪ C := fun h => (Finset.mem_union.mp h).elim outside.1 outside.2
        simpa only [chamberSyndromeMask,ite_eq_left mem] using diff e off
      · simp [chamberSyndromeMask,mem]
  unfold chamberTubeKey chamberTubeFiberMatch
  rw [Prod.mk.injEq,Prod.mk.injEq,mask]

abbrev ChamberRealizedTubeKey (d : Axis) (A C : Finset (Bond L)) :=
  Set.range (chamberTubeKey d A C)

def chamberRealizedTubeKey (d : Axis) (A C : Finset (Bond L)) (s : PhysicalSector L) :
    ChamberRealizedTubeKey d A C :=
  ⟨chamberTubeKey d A C s,⟨s,rfl⟩⟩

def chamberTubeKeyBase {d : Axis} {A C : Finset (Bond L)} (k : ChamberRealizedTubeKey d A C) : PhysicalSector L :=
  k.property.choose

theorem chamberTubeKeyBase_spec {d : Axis} {A C : Finset (Bond L)} (k : ChamberRealizedTubeKey d A C) :
    chamberTubeKey d A C (chamberTubeKeyBase k)=k.val :=
  k.property.choose_spec

theorem chamberTubeKeyBase_match {d : Axis} {A C : Finset (Bond L)} (k : ChamberRealizedTubeKey d A C)
    (s : PhysicalSector L) :
    chamberTubeFiberMatch d A C (chamberTubeKeyBase k) s ↔ chamberRealizedTubeKey d A C s=k := by
  rw [← chamberTubeKey_eq_iff, chamberTubeKeyBase_spec]
  exact ⟨fun eq => Subtype.ext eq,fun eq => congrArg Subtype.val eq⟩

def chamberTubeDisintegrate (d : Axis) (A C : Finset (Bond L)) :
    (PhysicalSector L × Finset (Bond L)) ≃
      Σ k : ChamberRealizedTubeKey d A C, ChamberTubeFiber d A C (chamberTubeKeyBase k) × Finset (Bond L) where
  toFun p :=
    let k := chamberRealizedTubeKey d A C p.1
    ⟨k,⟨p.1,(chamberTubeKeyBase_match k p.1).mpr rfl⟩,p.2⟩
  invFun p := (p.2.1.val,p.2.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨k,⟨⟨s,matchKey⟩,ω⟩⟩
    have key : k=chamberRealizedTubeKey d A C s := ((chamberTubeKeyBase_match k s).mp matchKey).symm
    subst k
    rfl

def chamberGlobalTwoTubeDraw (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box)) (x : ℝ)
    (left : Finset ↥T.edges → Prop) (right : Finset ↥U.edges → Prop)
    (s : PhysicalSector L) (ω : Finset (Bond L)) : ℝ :=
  let k := chamberRealizedTubeKey d T.edges U.edges s
  let base := chamberTubeKeyBase k
  let p : ChamberTubeFiber d T.edges U.edges base := ⟨s,(chamberTubeKeyBase_match k s).mpr rfl⟩
  chamberTwoTubeDraw x d base left right (chamberPairJointEquiv hL apart base (p,ω))

theorem chamberGlobalTwoTubeDraw_onFiber (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box)) (x : ℝ)
    (left : Finset ↥T.edges → Prop) (right : Finset ↥U.edges → Prop)
    (k : ChamberRealizedTubeKey d T.edges U.edges)
    (p : ChamberTubeFiber d T.edges U.edges (chamberTubeKeyBase k) × Finset (Bond L)) :
    chamberGlobalTwoTubeDraw hL apart x left right p.1.val p.2 =
      chamberTwoTubeDraw x d (chamberTubeKeyBase k) left right
        (chamberPairJointEquiv hL apart (chamberTubeKeyBase k) p) := by
  rcases p with ⟨⟨s,hm⟩,ω⟩
  have key : k=chamberRealizedTubeKey d T.edges U.edges s := ((chamberTubeKeyBase_match k s).mp hm).symm
  subst k
  rfl

theorem chamberGlobalTwoTubeDraw_reweight (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box))
    {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (left : Finset ↥T.edges → Prop) (right : Finset ↥U.edges → Prop)
    (s : PhysicalSector L) (ω : Finset (Bond L)) :
    let b := chamberTubeKeyBase (chamberRealizedTubeKey d T.edges U.edges s)
    let a := chamberWitnessProbability (chamberTubeRow x b (A := T.edges)) (fun z => left z.2)
    let c := chamberWitnessProbability (chamberTubeRow x b (A := U.edges)) (fun z => right z.2)
    0 < a → 0 < c →
      chamberGlobalTwoTubeDraw hL apart x left right s ω = chamberPhysicalJoint_twoWitness x s ω
        (left (chamberBlockRestrict T.edges ω)) (right (chamberBlockRestrict U.edges ω)) a c := by
  intro b a c positiveLeft positiveRight
  let k := chamberRealizedTubeKey d T.edges U.edges s
  let p : ChamberTubeFiber d T.edges U.edges b × Finset (Bond L) :=
    (⟨s,(chamberTubeKeyBase_match k s).mpr rfl⟩,ω)
  have eq := chamberTwoTubeDraw_reweight hL apart hx hx₁ b left right
    (chamberPairJointEquiv hL apart b p) positiveLeft positiveRight
  rw [Equiv.symm_apply_apply] at eq
  exact eq

theorem chamberGlobalTwoTubeDraw_density (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box))
    {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (left : Finset ↥T.edges → Prop) (right : Finset ↥U.edges → Prop)
    {B : ℝ} (hB : 0 < B)
    (leftBound : ∀ k : ChamberRealizedTubeKey d T.edges U.edges, B⁻¹ ≤
      chamberWitnessProbability (chamberTubeRow x (chamberTubeKeyBase k) (A := T.edges)) (fun z => left z.2))
    (rightBound : ∀ k : ChamberRealizedTubeKey d T.edges U.edges, B⁻¹ ≤
      chamberWitnessProbability (chamberTubeRow x (chamberTubeKeyBase k) (A := U.edges)) (fun z => right z.2))
    (s : PhysicalSector L) (ω : Finset (Bond L)) :
    chamberGlobalTwoTubeDraw hL apart x left right s ω ≤ B^2 * chamberPhysicalJoint x s ω := by
  let k := chamberRealizedTubeKey d T.edges U.edges s
  let b := chamberTubeKeyBase k
  let p : ChamberTubeFiber d T.edges U.edges b × Finset (Bond L) :=
    (⟨s,(chamberTubeKeyBase_match k s).mpr rfl⟩,ω)
  have estimate := chamberTwoTubeDraw_density hL apart hx hx₁ b left right hB (leftBound k) (rightBound k)
    (chamberPairJointEquiv hL apart b p)
  dsimp only at estimate
  rw [Equiv.symm_apply_apply] at estimate
  exact estimate

theorem chamberGlobalTwoTubeDraw_sum (hL : 5 ≤ L) {d : Axis} {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box))
    {x : ℝ} (hx : 0 < x) (left : Finset ↥T.edges → Prop) (right : Finset ↥U.edges → Prop)
    (leftPos : ∀ k : ChamberRealizedTubeKey d T.edges U.edges, 0 <
      chamberWitnessProbability (chamberTubeRow x (chamberTubeKeyBase k) (A := T.edges)) (fun z => left z.2))
    (rightPos : ∀ k : ChamberRealizedTubeKey d T.edges U.edges, 0 <
      chamberWitnessProbability (chamberTubeRow x (chamberTubeKeyBase k) (A := U.edges)) (fun z => right z.2)) :
    (∑ p : PhysicalSector L × Finset (Bond L), chamberGlobalTwoTubeDraw hL apart x left right p.1 p.2)=1 := by
  let e := chamberTubeDisintegrate d T.edges U.edges
  have totals : (∑ p : PhysicalSector L × Finset (Bond L), chamberGlobalTwoTubeDraw hL apart x left right p.1 p.2) =
      ∑ k : ChamberRealizedTubeKey d T.edges U.edges, chamberTubeFiberMass x d T.edges U.edges (chamberTubeKeyBase k) := by
    rw [← Equiv.sum_comp e.symm,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro k _
    change (∑ p : ChamberTubeFiber d T.edges U.edges (chamberTubeKeyBase k) × Finset (Bond L),
      chamberGlobalTwoTubeDraw hL apart x left right p.1.val p.2)=_
    simp_rw [chamberGlobalTwoTubeDraw_onFiber hL apart x left right k]
    rw [Equiv.sum_comp (chamberPairJointEquiv hL apart (chamberTubeKeyBase k))]
    exact chamberTwoTubeDraw_sum d hx (chamberTubeKeyBase k) left right (leftPos k) (rightPos k)
  rw [totals]
  unfold chamberTubeFiberMass
  let F : (Σ k : ChamberRealizedTubeKey d T.edges U.edges,
      ChamberTubeFiber d T.edges U.edges (chamberTubeKeyBase k) × Finset (Bond L)) → ℝ :=
    fun p => chamberPhysicalJoint x p.2.1.val p.2.2
  have group := Fintype.sum_sigma F
  dsimp only [F] at group
  rw [← group]
  change (∑ p, (fun q : PhysicalSector L × Finset (Bond L) => chamberPhysicalJoint x q.1 q.2) (e.symm p))=1
  rw [Equiv.sum_comp e.symm (fun q : PhysicalSector L × Finset (Bond L) => chamberPhysicalJoint x q.1 q.2),
    Fintype.sum_prod_type]
  have : Nonempty (PhysicalSector L) := ⟨⟨0,(physical_iff hL 0).mpr ⟨by simp [even],by simp⟩⟩⟩
  exact affineJoint_sum x hx chamberPhysicalSupport

theorem chamberPhysicalJoint_twoWitness_nonneg {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (s : PhysicalSector L) (ω : Finset (Bond L)) (left right : Prop) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ chamberPhysicalJoint_twoWitness x s ω left right a b := by
  have : Nonempty (PhysicalSector L) := ⟨s⟩
  have weight (P : Prop) {q : ℝ} (hq : 0≤q) : 0≤chamberWitnessReweight P q := by
    by_cases occurs : P <;> simp [chamberWitnessReweight,occurs,hq]
  exact mul_nonneg (mul_nonneg (affineJoint_nonneg x hx hx₁ chamberPhysicalSupport s ω) (weight left ha))
    (weight right hb)

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGlobalDraw

-- P1 SOURCE PaperA.RelayChamberGlobalWord block
/-
module

public import PaperA.RelayChamberLiftedJobSlots
public import PaperA.RelayChamberBridgeJobPlan
public import PaperA.RelayChamberWalkRecordCost

/-! A complete native bridge face word, with uniformly bounded added
edges and connected records at every face slot. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {hL : 5 ≤ L} {d : Axis} {B : Axis → Arc L}

private theorem chamberFourSlicePaths_record {A : Finset (Bond L)} {U : Set (Vertex L)}
    {root : Vertex L} {S : ℕ} (p : ChamberSliceRootPaths A U d root S)
    (f : Fin 4 → ChamberSlicePoint U d) (D : Finset (Bond L))
    (mem : ∀ e ∈ D, ∃ i, e ∈ p.word (f i)) :
    chamberNativeRecordCover (S+1) 4 D ∧ D.card ≤ 4*S := by
  have short (i : Fin 4) : (p.word (f i)).length+1 ≤ S+1 := Nat.succ_le_succ (p.short _)
  exact ⟨chamberNativeRecordCover_of_walks (S+1) 4 D (fun _ => root) (fun i => (f i).val)
    (fun i => p.word (f i)) (fun i => chamberSheetBondWalk_to_bondWalk (p.route _)) short mem,
    by simpa using chamberNativeRecord_size_of_walks (S+1) 4 D (fun i => p.word (f i)) short mem⟩

private theorem chamberNativeJob_record_in_occupied (C : ChamberPinchedBridge hL d B R)
    (hR : 0 < R) (job : ChamberClosedJob (chamberPairCylinderBonds d B))
    (occupied : Finset (Bond L))
    (refOpen : C.support.map (pinchedNativeBond hL d C.shortRoom C.left C.right C.right_axial) ⊆ occupied)
    (f : Fin 4 → ChamberSlicePoint (chamberPairCylinder d B) d)
    (trace : ∀ e ∈ job.word, e ∉ occupied → ∃ i, e ∈ (chamberPairCylinder_rootPaths hL d B).word (f i)) :
    let r := 10*R+1
    let S := chamberSliceLengthBound d B
    Nonempty (ChamberBridgeWord hL d B occupied (walkBits job.word)
      (job.word.length*((4*L^4)*(4*r))) (max (8*r+10) (S+1)) 10 (24*r+7*S)) := by
  intro r S
  let paths := chamberPairCylinder_rootPaths hL d B
  let routes := (Finset.univ : Finset (Fin 4)).biUnion fun i => (paths.word (f i)).toFinset
  let effective := occupied ∪ routes
  have underlying : occupied ⊆ effective := Finset.subset_union_left
  have routed : ∀ e ∈ routes, ∃ i, e ∈ paths.word (f i) := by
    intro e he
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    exact ⟨i,List.mem_toFinset.mp hi⟩
  have opened : ∀ e ∈ job.word, e ∈ effective := by
    intro e he
    by_cases old : e ∈ occupied
    · exact underlying old
    · obtain ⟨i,hi⟩ := trace e he old
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr hi⟩))
  obtain ⟨result⟩ := chamberPinched_nativeJob_exists C hR job effective opened (refOpen.trans underlying)
  refine ⟨⟨result.word,result.bits,result.length_le,result.confined,?_⟩⟩
  intro t
  obtain ⟨loc,locSize⟩ := result.records t
  obtain ⟨ext,extSize⟩ := chamberFourSlicePaths_record paths f routes routed
  let D := faceWordMask (result.word.take t)
  have sub : D \ occupied ⊆ (D \ effective) ∪ routes := by
    intro e he
    obtain ⟨on,off⟩ := Finset.mem_sdiff.mp he
    by_cases newRoute : e ∈ routes
    · exact Finset.mem_union.mpr (.inr newRoute)
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨on,fun h => (Finset.mem_union.mp h).elim off newRoute⟩))
  have merged := chamberNativeRecordCover_mono (chamberNativeRecordCover_union loc ext) sub
  have normal : max (max (8*r+10) (S+1)) (S+1) = max (8*r+10) (S+1) :=
    max_eq_left (le_max_right _ _)
  rw [normal] at merged
  have localBound : (D \ effective).card ≤ 24*r+3*S := locSize
  exact ⟨merged,(Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by omega))⟩

private theorem chamberFlatMap_slot {A F : Type*} (write : A → List F) (jobs : List A) (t : ℕ) :
    (jobs.flatMap write).take t = jobs.flatMap write ∨
    ∃ n p k, p ∈ jobs ∧ (jobs.flatMap write).take t = (jobs.take n).flatMap write ++ (write p).take k := by
  induction jobs generalizing t with
  | nil => exact .inl (by simp)
  | cons p jobs ih =>
    by_cases short : t ≤ (write p).length
    · exact .inr ⟨0,p,t,List.mem_cons_self,by simp [List.flatMap_cons,List.take_append_of_le_length short]⟩
    · have large := Nat.le_of_not_ge short
      have split : ((p::jobs).flatMap write).take t =
          write p ++ (jobs.flatMap write).take (t-(write p).length) := by
        rw [List.flatMap_cons,List.take_append,List.take_of_length_le large]
      rcases ih (t-(write p).length) with full | ⟨n,q,k,mem,equation⟩
      · exact .inl (by rw [split,full,List.flatMap_cons])
      · exact .inr ⟨n+1,q,k,List.mem_cons_of_mem _ mem,by
          rw [split,equation,List.take_succ_cons,List.flatMap_cons,List.append_assoc]⟩

private theorem chamberJobFaces_bits {A : Finset (Bond L)} (jobs : List (ChamberClosedJob A))
    (write : ChamberClosedJob A → FaceWord L)
    (final : ∀ p ∈ jobs, edgeBits (faceWordMask (write p))=walkBits p.word) :
    edgeBits (faceWordMask (jobs.flatMap write))=(jobs.map (fun p => walkBits p.word)).sum := by
  induction jobs with
  | nil => simp [faceWordMask,faceWordChain,edgeBits_edgeSupport]; rfl
  | cons p jobs ih =>
    rw [List.flatMap_cons,chamberFaceWordMask_bits_append,final p List.mem_cons_self,
      ih (fun q hq => final q (List.mem_cons_of_mem _ hq)),List.map_cons,List.sum_cons]

private theorem chamberJobFaces_length {A : Finset (Bond L)} (jobs : List (ChamberClosedJob A))
    (write : ChamberClosedJob A → FaceWord L) (bound : ℕ)
    (lengths : ∀ p ∈ jobs, (write p).length≤p.word.length*bound) :
    (jobs.flatMap write).length≤(jobs.map (fun p => p.word.length)).sum*bound := by
  induction jobs with
  | nil => simp
  | cons p jobs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (lengths p List.mem_cons_self) (ih (fun q hq => lengths q (List.mem_cons_of_mem _ hq)))

private theorem chamberJobFaces_local {A : Finset (Bond L)} (jobs : List (ChamberClosedJob A))
    (write : ChamberClosedJob A → FaceWord L)
    (inside : ∀ p ∈ jobs, chamberBridgeWordLocal hL d B (write p)) :
    chamberBridgeWordLocal hL d B (jobs.flatMap write) := by
  induction jobs with
  | nil => exact chamberBridgeWordLocal_nil hL d B
  | cons p jobs ih =>
    exact chamberBridgeWordLocal_append (inside p List.mem_cons_self)
      (ih (fun q hq => inside q (List.mem_cons_of_mem _ hq)))

private theorem chamberAppend_masks_sdiff (a b : FaceWord L) (occupied : Finset (Bond L)) :
    faceWordMask (a++b) \ occupied ⊆ (faceWordMask a \ occupied) ∪ (faceWordMask b \ occupied) := by
  intro e he
  obtain ⟨live,off⟩ := Finset.mem_sdiff.mp he
  by_contra absent
  have first : e ∉ faceWordMask a := fun h => absent (Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨h,off⟩)))
  have last : e ∉ faceWordMask b := fun h => absent (Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨h,off⟩)))
  have sum := congrFun (chamberFaceWordMask_bits_append a b) e
  simp [edgeBits,live,first,last] at sum

theorem chamberPinched_globalWord_exists (C : ChamberPinchedBridge hL d B R) (hR : 0 < R)
    (occupied E : Finset (Bond L))
    (refOpen : C.support.map (pinchedNativeBond hL d C.shortRoom C.left C.right C.right_axial) ⊆ occupied)
    (inside : E ⊆ chamberPairCylinderBonds d B) (opened : E ⊆ occupied)
    (evenE : even (graph L) (edgeBits E)) (axialZero : h (edgeBits E) d=0) :
    let r := 10*R+1
    let S := chamberSliceLengthBound d B
    Nonempty (ChamberBridgeWord hL d B occupied (edgeBits E)
      ((E.card*(2*S+1))*((4*L^4)*(4*r))) (max (8*r+10) (S+1)) 14 (24*r+11*S)) := by
  intro r S
  have hr := C.room
  have room (i : Axis) (hi : i≠d) : (B i).width+1 < L := by
    have ht := C.transverse i hi
    omega
  obtain ⟨plan⟩ := chamberBridgeJobPlan_exists hL d B room occupied E inside opened evenE axialZero
  have executable (j : ChamberClosedJob (chamberPairCylinderBonds d B)) (hj : j ∈ plan.jobs) :
      Nonempty (ChamberBridgeWord hL d B occupied (walkBits j.word)
        (j.word.length*((4*L^4)*(4*r))) (max (8*r+10) (S+1)) 10 (24*r+7*S)) := by
    obtain ⟨f,trace⟩ := plan.active j hj
    exact chamberNativeJob_record_in_occupied C hR j occupied refOpen f trace
  let write (j : ChamberClosedJob (chamberPairCylinderBonds d B)) : FaceWord L :=
    if mem : j ∈ plan.jobs then (executable j mem).some.word else []
  have bits (j : ChamberClosedJob (chamberPairCylinderBonds d B)) (hj : j ∈ plan.jobs) :
      edgeBits (faceWordMask (write j)) = walkBits j.word := by
    simpa only [write,dite_eq_left hj] using (executable j hj).some.bits
  have lengths (j : ChamberClosedJob (chamberPairCylinderBonds d B)) (hj : j ∈ plan.jobs) :
      (write j).length ≤ j.word.length*((4*L^4)*(4*r)) := by
    simpa only [write,dite_eq_left hj] using (executable j hj).some.length_le
  have localWords (j : ChamberClosedJob (chamberPairCylinderBonds d B)) (hj : j ∈ plan.jobs) :
      chamberBridgeWordLocal hL d B (write j) := by
    simpa only [write,dite_eq_left hj] using (executable j hj).some.confined
  have done := (chamberJobFaces_bits plan.jobs write bits).trans plan.bits
  have len := (chamberJobFaces_length plan.jobs write _ lengths).trans (Nat.mul_le_mul_right _ plan.size)
  refine ⟨⟨plan.jobs.flatMap write,done,len,chamberJobFaces_local plan.jobs write localWords,?_⟩⟩
  intro t
  rcases chamberFlatMap_slot write plan.jobs t with full | ⟨n,j,k,hj,split⟩
  · have finalMask : faceWordMask (plan.jobs.flatMap write)=E := by
      simpa only [edgeSupport_edgeBits] using congrArg edgeSupport done
    rw [full,finalMask,Finset.sdiff_eq_empty_iff_subset.mpr opened]
    exact ⟨chamberNativeRecordCover_empty _ _ ((Nat.succ_le_succ (Nat.zero_le S)).trans (le_max_right _ _)),
      by simp⟩
  · let previous := (plan.jobs.take n).flatMap write
    let active := (write j).take k
    have prevBits := chamberJobFaces_bits (plan.jobs.take n) write (fun q hq => bits q (List.mem_of_mem_take hq))
    obtain ⟨f,trace⟩ := plan.completed n
    have prevRecord : chamberNativeRecordCover (S+1) 4 (faceWordMask previous \ occupied) ∧
        (faceWordMask previous \ occupied).card ≤ 4*S := by
      apply chamberFourSlicePaths_record _ f
      intro e he
      obtain ⟨live,off⟩ := Finset.mem_sdiff.mp he
      apply trace e off
      rw [← prevBits]
      simp [previous,edgeBits,live]
    have now : chamberNativeRecordCover (max (8*r+10) (S+1)) 10 (faceWordMask active \ occupied) ∧
        (faceWordMask active \ occupied).card ≤ 24*r+7*S := by
      simpa only [active,write,dite_eq_left hj] using (executable j hj).some.records k
    rw [split]
    have sub := chamberAppend_masks_sdiff previous active occupied
    have merged := chamberNativeRecordCover_mono (chamberNativeRecordCover_union prevRecord.1 now.1) sub
    have normal : max (S+1) (max (8*r+10) (S+1)) = max (8*r+10) (S+1) :=
      max_eq_right (le_max_right _ _)
    rw [normal] at merged
    exact ⟨merged,(Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by
      have a := prevRecord.2
      have b := now.2
      omega))⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberGlobalWord

-- P1 SOURCE PaperA.RelayChamberLayout block
/-
module

public import PaperA.RelayChamberProduct
public import PaperA.RelayChamberWitnessMass
public import PaperA.IsingFreeRectangles

/-! The pinched tube has full rectangular chambers, with just one retained
axial bond across each cut. The last chamber includes the entire remainder. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.FreeLatticeBox

def pinchedChamberCount (L R : ℕ) : ℕ := L / (2*R+1)

def pinchedRemainder (L R : ℕ) : ℕ := L % (2*R+1)

abbrev PinchedIndex (L R : ℕ) := Fin (pinchedChamberCount L R)

variable {L R : ℕ}

theorem pinched_length (L R : ℕ) :
    pinchedChamberCount L R*(2*R+1) + pinchedRemainder L R = L := by
  simpa only [pinchedChamberCount, pinchedRemainder, Nat.mul_comm, Nat.add_comm] using
    (Nat.mod_add_div L (2*R+1))

def pinchedNext (j : PinchedIndex L R) : PinchedIndex L R :=
  if h : j.val+1 < pinchedChamberCount L R then ⟨j.val+1, h⟩ else ⟨0, by have := j.isLt; omega⟩

def pinchedExtension (j : PinchedIndex L R) : ℕ :=
  if j.val+1 = pinchedChamberCount L R then pinchedRemainder L R else 0

def pinchedChamberTop (d : Axis) (j : PinchedIndex L R) (i : Axis) : ℕ :=
  if i = d then 2*R + pinchedExtension j else 2*R

abbrev PinchedVertex (d : Axis) := Σ j : PinchedIndex L R, RectVertex (pinchedChamberTop d j)

abbrev PinchedBond (d : Axis) := PinchedIndex L R ⊕ Σ j : PinchedIndex L R, RectBond (pinchedChamberTop d j)

private theorem pinchedLeft_fits (d : Axis) (j : PinchedIndex L R) (i : Axis) :
    0 + 2*R ≤ pinchedChamberTop d j i := by
  unfold pinchedChamberTop
  split <;> omega

def pinchedRightOffset (d : Axis) (j : PinchedIndex L R) (i : Axis) : ℕ :=
  if i = d then pinchedExtension j else 0

private theorem pinchedRight_fits (d : Axis) (j : PinchedIndex L R) (i : Axis) :
    pinchedRightOffset d j i + 2*R ≤ pinchedChamberTop d j i := by
  by_cases h : i = d <;> simp [h, pinchedRightOffset, pinchedChamberTop, add_comm]

def pinchedLeftLocal (d : Axis) (j : PinchedIndex L R) :
    (boxGraph R).Embedding (rectGraph (pinchedChamberTop d j)) :=
  rectEmbedding (fun _ => 0) (by exact pinchedLeft_fits d j)

def pinchedRightLocal (d : Axis) (j : PinchedIndex L R) :
    (boxGraph R).Embedding (rectGraph (pinchedChamberTop d j)) :=
  rectEmbedding (pinchedRightOffset d j) (by exact pinchedRight_fits d j)

def pinchedCuts (d : Axis) (u v : BoxVertex R) (j : PinchedIndex L R) :
    PinchedVertex (L := L) (R := R) d × PinchedVertex (L := L) (R := R) d :=
  (⟨j, (pinchedRightLocal d j).vertex v⟩,
    ⟨pinchedNext j, (pinchedLeftLocal d (pinchedNext j)).vertex u⟩)

def pinchedGraph (d : Axis) (u v : BoxVertex R) :
    Graph (PinchedVertex (L := L) (R := R) d) (PinchedBond (L := L) (R := R) d) :=
  chamberAssembly (fun j => rectGraph (pinchedChamberTop d j)) (pinchedCuts d u v)

def pinchedLocal (d : Axis) (u v : BoxVertex R) (j : PinchedIndex L R) :
    (rectGraph (pinchedChamberTop d j)).Embedding (pinchedGraph (L := L) d u v) where
  vertex := ⟨fun a => ⟨j,a⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  edge := ⟨fun a => .inr ⟨j,a⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2⟩
  src_eq _ := rfl
  dst_eq _ := rfl

def liftPinchedPort (d : Axis) (u v : BoxVertex R) (j : PinchedIndex L R)
    (localCube : (boxGraph R).Embedding (rectGraph (pinchedChamberTop d j))) :
    (boxGraph R).Embedding (pinchedGraph (L := L) d u v) where
  vertex := localCube.vertex.trans (pinchedLocal d u v j).vertex
  edge := localCube.edge.trans (pinchedLocal d u v j).edge
  src_eq e := congrArg (pinchedLocal d u v j).vertex (localCube.src_eq e)
  dst_eq e := congrArg (pinchedLocal d u v j).vertex (localCube.dst_eq e)

def pinchedLeft (d : Axis) (u v : BoxVertex R) (j : PinchedIndex L R) :
    (boxGraph R).Embedding (pinchedGraph (L := L) d u v) :=
  liftPinchedPort d u v j (pinchedLeftLocal d j)

def pinchedRight (d : Axis) (u v : BoxVertex R) (j : PinchedIndex L R) :
    (boxGraph R).Embedding (pinchedGraph (L := L) d u v) :=
  liftPinchedPort d u v j (pinchedRightLocal d j)

def pinchedLast (hn : 0 < pinchedChamberCount L R) : PinchedIndex L R :=
  ⟨pinchedChamberCount L R-1, by omega⟩

def pinchedFirst (hn : 0 < pinchedChamberCount L R) : PinchedIndex L R := ⟨0, hn⟩

@[simp] theorem pinchedExtension_last (hn : 0 < pinchedChamberCount L R) :
    pinchedExtension (pinchedLast hn) = pinchedRemainder L R := by
  unfold pinchedExtension pinchedLast
  rw [ite_eq_left (by dsimp only; omega)]

@[simp] theorem pinchedNext_last (hn : 0 < pinchedChamberCount L R) :
    pinchedNext (pinchedLast hn) = pinchedFirst hn := by
  unfold pinchedNext
  rw [dite_eq_right (by change ¬(pinchedChamberCount L R-1 + 1 < pinchedChamberCount L R); omega)]
  rfl

def pinchedSpineVertex (d : Axis) (j : PinchedIndex L R) (s : ℕ)
    (hs : s ≤ pinchedExtension j) : RectVertex (pinchedChamberTop d j) :=
  fun i => ⟨if i = d then R+s else R, by
    by_cases h : i = d <;> simp [h, pinchedChamberTop] <;> omega⟩

def pinchedSpineEdge (d : Axis) (j : PinchedIndex L R) (s : ℕ) (hs : s < pinchedExtension j) :
    RectBond (pinchedChamberTop d j) :=
  ⟨(d, pinchedSpineVertex d j s hs.le), by simp [pinchedSpineVertex, pinchedChamberTop]; omega⟩

@[simp] theorem pinchedSpineEdge_src (d : Axis) (j : PinchedIndex L R) (s : ℕ)
    (hs : s < pinchedExtension j) :
    (rectGraph (pinchedChamberTop d j)).src (pinchedSpineEdge d j s hs) =
      pinchedSpineVertex d j s hs.le := rfl

@[simp] theorem pinchedSpineEdge_dst (d : Axis) (j : PinchedIndex L R) (s : ℕ)
    (hs : s < pinchedExtension j) :
    (rectGraph (pinchedChamberTop d j)).dst (pinchedSpineEdge d j s hs) =
      pinchedSpineVertex d j (s+1) hs := by
  funext i
  apply Fin.ext
  rw [rectGraph_dst_val]
  by_cases h : i = d <;> simp [pinchedSpineEdge, pinchedSpineVertex, h, Nat.add_assoc]

theorem pinchedLeft_center (d : Axis) (j : PinchedIndex L R) :
    (pinchedLeftLocal d j).vertex (center R) = pinchedSpineVertex d j 0 (Nat.zero_le _) := by
  funext i
  apply Fin.ext
  change R+0 = _
  by_cases h : i = d <;> simp [pinchedSpineVertex, h]

theorem pinchedRight_center (d : Axis) (j : PinchedIndex L R) :
    (pinchedRightLocal d j).vertex (center R) = pinchedSpineVertex d j (pinchedExtension j) le_rfl := by
  funext i
  apply Fin.ext
  change R+pinchedRightOffset d j i = _
  by_cases h : i = d <;> simp [pinchedRightOffset, pinchedSpineVertex, h]

def pinchedRequired (d : Axis) (hn : 0 < pinchedChamberCount L R)
    (k : Fin (pinchedChamberCount L R + pinchedRemainder L R)) :
    PinchedBond (L := L) (R := R) d :=
  match finSumFinEquiv.symm k with
  | .inl j => .inl j
  | .inr s =>
    .inr ⟨pinchedLast hn, pinchedSpineEdge d (pinchedLast hn) s.val
      (by rw [pinchedExtension_last]; exact s.isLt)⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberLayout

-- P1 SOURCE PaperA.RelayChamberLayoutWind block
/-
module

public import PaperA.RelayChamberLayout
public import PaperA.IsingStaticClosingBond

/-! On the assembled pinched tube, the prescribed port and edge event
constructs a cycle odd at the closing cut. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.Ising.StaticWinding

variable {L R : ℕ}

abbrev PinchedSupport (d : Axis) := Finset (PinchedBond (L := L) (R := R) d)

def pinchedWitness (d : Axis) (u v : BoxVertex R) (hn : 0 < pinchedChamberCount L R)
    (ω : PinchedSupport (L := L) (R := R) d) : Prop :=
  chamberWitnessEvent (pinchedGraph d u v) (pinchedLeft d u v) (pinchedRight d u v) u v
    (pinchedRequired d hn) ω

def pinchedWind (d : Axis) (u v : BoxVertex R) (hn : 0 < pinchedChamberCount L R) :
    cycles (pinchedGraph (L := L) d u v) Finset.univ →ₗ[Bit] Bit :=
  (LinearMap.proj (R := Bit) (φ := fun _ : PinchedBond (L := L) (R := R) d => Bit)
    (.inl (pinchedLast hn))).comp (cycles (pinchedGraph d u v) Finset.univ).subtype

theorem pinchedCut_open {d : Axis} {u v : BoxVertex R} {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω)
    (j : PinchedIndex L R) : Sum.inl j ∈ ω := by
  have h := W.2.2 (Fin.castAdd (pinchedRemainder L R) j)
  simpa [pinchedRequired, finSumFinEquiv_symm_apply_castAdd] using h

private theorem pinchedSpine_open {d : Axis} {u v : BoxVertex R}
    {hn : 0 < pinchedChamberCount L R} {ω : PinchedSupport (L := L) (R := R) d}
    (W : pinchedWitness d u v hn ω) (j : PinchedIndex L R) (s : ℕ)
    (hs : s < pinchedExtension j) :
    Sum.inr ⟨j, pinchedSpineEdge d j s hs⟩ ∈ ω := by
  have last : j = pinchedLast hn := by
    unfold pinchedExtension at hs
    split at hs
    · apply Fin.ext
      change j.val = pinchedChamberCount L R-1
      omega
    · omega
  subst j
  let t : Fin (pinchedRemainder L R) := ⟨s, by rwa [pinchedExtension_last] at hs⟩
  have h := W.2.2 (Fin.natAdd (pinchedChamberCount L R) t)
  simp only [pinchedRequired, finSumFinEquiv_symm_apply_natAdd] at h
  exact h

private theorem pinched_spine_reach {d : Axis} {u v : BoxVertex R}
    {hn : 0 < pinchedChamberCount L R} {ω : PinchedSupport (L := L) (R := R) d}
    (W : pinchedWitness d u v hn ω) (j : PinchedIndex L R) :
    Reach (pinchedGraph d u v) (ω.erase (.inl (pinchedLast hn)))
      ((pinchedLeft d u v j).vertex (center R)) ((pinchedRight d u v j).vertex (center R)) := by
  have route (s : ℕ) (hs : s ≤ pinchedExtension j) :
      Reach (pinchedGraph d u v) (ω.erase (.inl (pinchedLast hn)))
        ⟨j, pinchedSpineVertex d j 0 (Nat.zero_le _)⟩ ⟨j, pinchedSpineVertex d j s hs⟩ := by
    induction s with
    | zero => exact .refl
    | succ s ih =>
      have small : s < pinchedExtension j := Nat.lt_of_succ_le hs
      let e : PinchedBond (L := L) (R := R) d := .inr ⟨j, pinchedSpineEdge d j s small⟩
      have mem : e ∈ ω.erase (.inl (pinchedLast hn)) :=
        Finset.mem_erase.mpr ⟨by simp [e], pinchedSpine_open W j s small⟩
      refine (ih small.le).tail ⟨e, mem, Or.inl ⟨rfl, ?_⟩⟩
      change (⟨j, (rectGraph (pinchedChamberTop d j)).dst (pinchedSpineEdge d j s small)⟩ :
        PinchedVertex (L := L) (R := R) d) = _
      rw [pinchedSpineEdge_dst]
  change Reach (pinchedGraph d u v) (ω.erase (.inl (pinchedLast hn)))
    ⟨j, (pinchedLeftLocal d j).vertex (center R)⟩
    ⟨j, (pinchedRightLocal d j).vertex (center R)⟩
  rw [pinchedLeft_center, pinchedRight_center]
  exact route _ le_rfl

private theorem pinched_chamber_route {d : Axis} {u v : BoxVertex R}
    {hn : 0 < pinchedChamberCount L R} {ω : PinchedSupport (L := L) (R := R) d}
    (W : pinchedWitness d u v hn ω) (j : PinchedIndex L R) :
    Reach (pinchedGraph d u v) (ω.erase (.inl (pinchedLast hn)))
      ((pinchedLeft d u v j).vertex u) ((pinchedRight d u v j).vertex v) := by
  let S := ω.erase (.inl (pinchedLast hn))
  let a := pinchedLeft d u v j
  let b := pinchedRight d u v j
  have left : Reach (boxGraph R) (a.restrict S) (center R) u := by
    apply reach_mono _ _ (W.1 j)
    intro e he
    exact (a.mem_restrict _ _).mpr (Finset.mem_erase.mpr
      ⟨by change Sum.inr _ ≠ Sum.inl _; simp, (a.mem_restrict _ _).mp he⟩)
  have right : Reach (boxGraph R) (b.restrict S) (center R) v := by
    apply reach_mono _ _ (W.2.1 j)
    intro e he
    exact (b.mem_restrict _ _).mpr (Finset.mem_erase.mpr
      ⟨by change Sum.inr _ ≠ Sum.inl _; simp, (b.mem_restrict _ _).mp he⟩)
  have reverse : Reach (pinchedGraph d u v) S (a.vertex u) (a.vertex (center R)) :=
    (componentOf_eq_iff_reach _ _ _ _).mp
      ((componentOf_eq_iff_reach _ _ _ _).mpr (reach_restrict_image a S left)).symm
  exact reverse.trans ((pinched_spine_reach W j).trans (reach_restrict_image b S right))

theorem pinched_reach_before_close {d : Axis} {u v : BoxVertex R}
    {hn : 0 < pinchedChamberCount L R} {ω : PinchedSupport (L := L) (R := R) d}
    (W : pinchedWitness d u v hn ω) :
    Reach (pinchedGraph d u v) (ω.erase (.inl (pinchedLast hn)))
      ((pinchedLeft d u v (pinchedFirst hn)).vertex u)
      ((pinchedRight d u v (pinchedLast hn)).vertex v) := by
  have route (k : ℕ) (hk : k < pinchedChamberCount L R) :
      Reach (pinchedGraph d u v) (ω.erase (.inl (pinchedLast hn)))
        ((pinchedLeft d u v (pinchedFirst hn)).vertex u)
        ((pinchedLeft d u v ⟨k, hk⟩).vertex u) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      let j : PinchedIndex L R := ⟨k, by omega⟩
      let e : PinchedBond (L := L) (R := R) d := .inl j
      have next : pinchedNext j = ⟨k+1, hk⟩ := by simp [pinchedNext, j, hk]
      have ne : e ≠ .inl (pinchedLast hn) := by
        intro he
        have hv : j = pinchedLast hn := Sum.inl.inj he
        have num : k = pinchedChamberCount L R - 1 := congrArg Fin.val hv
        omega
      have opened : e ∈ ω.erase (.inl (pinchedLast hn)) :=
        Finset.mem_erase.mpr ⟨ne, pinchedCut_open W j⟩
      refine ((ih j.isLt).trans (pinched_chamber_route W j)).tail ⟨e, opened, Or.inl ⟨rfl, ?_⟩⟩
      change (pinchedLeft d u v (pinchedNext j)).vertex u = _
      rw [next]
  exact (route (pinchedLast hn).val (pinchedLast hn).isLt).trans (pinched_chamber_route W _)

theorem pinchedWitness_supplies_odd_cycle {d : Axis} {u v : BoxVertex R}
    {hn : 0 < pinchedChamberCount L R} {ω : PinchedSupport (L := L) (R := R) d}
    (W : pinchedWitness d u v hn ω) :
    ∃ s : cycles (pinchedGraph (L := L) d u v) Finset.univ,
      s.val ∈ openSpace ω ∧ pinchedWind d u v hn s = 1 := by
  let G := pinchedGraph (L := L) d u v
  let e : PinchedBond (L := L) (R := R) d := .inl (pinchedLast hn)
  have ends : G.dst e = (pinchedLeft d u v (pinchedFirst hn)).vertex u := by
    change (pinchedLeft d u v (pinchedNext (pinchedLast hn))).vertex u = _
    rw [pinchedNext_last]
  have route : Reach G (ω.erase e) (G.dst e) (G.src e) := by rw [ends]; exact pinched_reach_before_close W
  obtain ⟨P, S, hP, hp⟩ := route.exists_simplePath
  have fresh : e ∉ P := fun he => Finset.notMem_erase e ω (hP he)
  have union : edgeBits (insert e P) = edgeBits ({e} : Finset _) + edgeBits P := by
    funext a
    by_cases h : a = e
    · subst a
      simp [edgeBits, fresh]
    · simp [edgeBits, h]
  have cyclic : (incident G).mulVecLin (edgeBits (insert e P)) = 0 := by
    rw [union, map_add, boundary_singleton, hp.boundary]
    have same : twoSource (G.src e) (G.dst e) = twoSource (G.dst e) (G.src e) := by
      unfold twoSource
      exact add_comm _ _
    rw [same, ZModModule.add_self]
  let C : cycles G Finset.univ := ⟨edgeBits (insert e P), cyclic, fun a ha => (ha (Finset.mem_univ _)).elim⟩
  have incl : insert e P ⊆ ω := Finset.insert_subset (pinchedCut_open W (pinchedLast hn))
    (hP.trans (Finset.erase_subset _ _))
  refine ⟨C, fun a ha => ?_, ?_⟩
  · simp [C, edgeBits, show a ∉ insert e P from fun h => ha (incl h)]
  · change edgeBits (insert e P) e = 1
    simp [edgeBits]

/-- In the assembled dimension-four tube, the original (2n) port
requirements and (n+\rho) edge requirements give the two tag bounds. -/
theorem exists_pinched_port_witness_tag_bounds (L R : ℕ) (d : Axis)
    (hn : 0 < pinchedChamberCount L R) {w : ℝ} (hw : 0 < w) :
    let hx := Real.exp_pos (-w)
    let hx₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
    let q := chamberPortFloor hx hx₁ R
    let pStar := q^(2*pinchedChamberCount L R) * (Real.exp (-w))^(pinchedChamberCount L R + pinchedRemainder L R)
    ∃ u v : BoxVertex R, (u d).val = 0 ∧ (v d).val = 2*R ∧
      (∀ j, j ≠ d → u j = v j) ∧
      ∀ (b : Bits (PinchedBond (L := L) (R := R) d)) (t : Bit),
        let tag := chamberSourceEventMass (pinchedGraph d u v) b w
          (fun s _ => pinchedWind d u v hn s = t)
        let joint := chamberSourceEventMass (pinchedGraph d u v) b w
          (fun s ω => pinchedWitness d u v hn ω ∧ pinchedWind d u v hn s = t)
        pStar/2 ≤ tag ∧ pStar/2 ≤ joint/tag := by
  intro hx hx₁ q pStar
  obtain ⟨u, v, hu, hv, offset, left, right⟩ := exists_free_chamber_port_pair hx hx₁ R d
  refine ⟨u, v, hu, hv, offset, fun b t => ?_⟩
  exact chamberWitnessEvent_tag_bound (pinchedGraph d u v) hw (chamberPortFloor_pos hx hx₁ R)
    (pinchedLeft d u v) (pinchedRight d u v) u v left right
    (pinchedRequired d hn) b (pinchedWind d u v hn)
    (fun _ W => pinchedWitness_supplies_odd_cycle W) t

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberLayoutWind

-- P1 SOURCE PaperA.RelayChamberNativeBonds block
/-
module

public import PaperA.RelayChamberNativeVertices

/-! The retained edges of the assembled pinched tube are distinct native
torus bonds. The last cut is its unique wrap edge. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.FreeLatticeBox
open PaperA.FK.Torus.IsingGeometry PaperA.Ising.StaticWinding

variable {L R : ℕ} [NeZero L]

def pinchedBondDirection (d : Axis) (e : PinchedBond (L := L) (R := R) d) : Axis :=
  match e with
  | .inl _ => d
  | .inr ⟨_, a⟩ => a.val.1

omit [NeZero L] in
private theorem pinchedRight_axial (d : Axis) (j : PinchedIndex L R) (v : BoxVertex R)
    (hv : (v d).val = 2*R) :
    ((pinchedRightLocal d j).vertex v d).val = 2*R + pinchedExtension j := by
  change (v d).val + pinchedRightOffset d j d = _
  simp [pinchedRightOffset, hv]

private theorem pinched_chamber_edge_coords (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    (j : PinchedIndex L R) (e : RectBond (pinchedChamberTop d j)) (i : Axis) :
    let c := rectGraph (pinchedChamberTop d j)
    (pinchedNativeVertex hL d width ⟨j, c.dst e⟩ i).val =
      (pinchedNativeVertex hL d width ⟨j, c.src e⟩ i).val + if i = e.val.1 then 1 else 0 := by
  dsimp only
  rw [pinchedNativeVertex_val, pinchedNativeVertex_val, rectGraph_dst_val]
  change (e.val.2 i).val + (if i = e.val.1 then 1 else 0) +
    pinchedOffset d j i + tubeChannelOffset L R d i =
    (e.val.2 i).val + pinchedOffset d j i + tubeChannelOffset L R d i +
      (if i = e.val.1 then 1 else 0)
  omega

omit [NeZero L] in
private theorem pinched_next_nonlast {j : PinchedIndex L R}
    (hn : 0 < pinchedChamberCount L R) (other : j ≠ pinchedLast hn) :
    j.val+1 < pinchedChamberCount L R := by
  by_contra! h
  apply other
  apply Fin.ext
  change j.val = pinchedChamberCount L R - 1
  have := j.isLt
  omega

private theorem pinched_cut_vals (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    (u v : BoxVertex R) (hu : (u d).val = 0) (hv : (v d).val = 2*R)
    (same : ∀ i, i ≠ d → u i = v i) (j : PinchedIndex L R) (i : Axis) :
    let a := pinchedNativeVertex hL d width (pinchedCuts d u v j).1
    let b := pinchedNativeVertex hL d width (pinchedCuts d u v j).2
    if i = d then ((a i).val+1) % L = (b i).val else a i = b i := by
  dsimp only
  by_cases hi : i = d
  · subst i
    rw [ite_eq_left rfl, pinchedNativeVertex_val, pinchedNativeVertex_val]
    change ( ((pinchedRightLocal d j).vertex v d).val + pinchedOffset d j d +
      tubeChannelOffset L R d d + 1) % L =
      ((pinchedLeftLocal d (pinchedNext j)).vertex u d).val + pinchedOffset d (pinchedNext j) d +
        tubeChannelOffset L R d d
    rw [pinchedRight_axial d j v hv]
    have left : ((pinchedLeftLocal d (pinchedNext j)).vertex u d).val = 0 := by
      change (u d).val + 0 = 0
      simpa using hu
    simp only [left, pinchedOffset, tubeChannelOffset, ite_true, Nat.add_zero, Nat.zero_add]
    have hn : 0 < pinchedChamberCount L R := Nat.zero_lt_of_lt j.isLt
    by_cases last : j = pinchedLast hn
    · subst j
      rw [pinchedExtension_last, pinchedNext_last]
      have full := pinched_length L R
      have jlast : (pinchedLast hn).val+1 = pinchedChamberCount L R := by
        change pinchedChamberCount L R-1+1 = _
        omega
      have total := congrArg (·*(2*R+1)) jlast
      rw [Nat.add_mul, one_mul] at total
      have closing : 2*R + pinchedRemainder L R + (pinchedLast hn).val*(2*R+1)+1 = L := by
        omega
      rw [closing]
      simp [pinchedFirst]
    · have bounded := pinched_next_nonlast hn last
      have short : pinchedExtension j = 0 := by simp [pinchedExtension, bounded.ne]
      have next : (pinchedNext j).val = j.val+1 := by simp [pinchedNext, bounded]
      have lt : (j.val+1)*(2*R+1) < L := by
        have full := pinched_length L R
        have strict := Nat.mul_lt_mul_of_pos_right bounded (show 0 < 2*R+1 by omega)
        omega
      rw [short, next, Nat.add_zero, ← Nat.mod_eq_of_lt lt]
      congr 1
      rw [Nat.add_mul, one_mul]
      omega
  · rw [ite_eq_right hi]
    apply Fin.ext
    rw [pinchedNativeVertex_val, pinchedNativeVertex_val]
    change (v i).val + pinchedRightOffset d j i + pinchedOffset d j i +
      tubeChannelOffset L R d i =
      (u i).val + 0 + pinchedOffset d (pinchedNext j) i + tubeChannelOffset L R d i
    simp [pinchedRightOffset, pinchedOffset, hi, same i hi]

private theorem pinched_bond_end (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    (u v : BoxVertex R) (hu : (u d).val = 0) (hv : (v d).val = 2*R)
    (same : ∀ i, i ≠ d → u i = v i) (e : PinchedBond (L := L) (R := R) d) :
    let f := pinchedNativeVertex hL d width
    let G := pinchedGraph (L := L) d u v
    let a := pinchedBondDirection d e
    f (G.dst e) = Function.update (f (G.src e)) a (f (G.src e) a + 1) := by
  dsimp only
  rcases e with j | ⟨j,e⟩
  · funext i
    change pinchedNativeVertex hL d width (pinchedCuts d u v j).2 i =
      Function.update (pinchedNativeVertex hL d width (pinchedCuts d u v j).1) d
        (pinchedNativeVertex hL d width (pinchedCuts d u v j).1 d + 1) i
    have inc := pinched_cut_vals hL d width u v hu hv same j i
    dsimp only at inc
    by_cases hi : i = d
    · subst i
      rw [Function.update_self]
      apply Fin.ext
      have one : (1 : Fin L).val = 1 := by
        rw [show (1 : Fin L) = ((1 : ℕ) : Fin L) from rfl, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_add, one]
      have eq := (by simpa only [eq_self, ite_true] using inc :
        ((pinchedNativeVertex hL d width (pinchedCuts d u v j).1 d).val+1) % L =
          (pinchedNativeVertex hL d width (pinchedCuts d u v j).2 d).val)
      exact eq.symm
    · rw [Function.update_of_ne hi]
      rw [ite_eq_right hi] at inc
      exact inc.symm
  · funext i
    change pinchedNativeVertex hL d width ⟨j, (rectGraph (pinchedChamberTop d j)).dst e⟩ i =
      Function.update (pinchedNativeVertex hL d width ⟨j, (rectGraph (pinchedChamberTop d j)).src e⟩)
        e.val.1 (pinchedNativeVertex hL d width ⟨j, (rectGraph (pinchedChamberTop d j)).src e⟩ e.val.1 + 1) i
    have inc := pinched_chamber_edge_coords hL d width j e i
    dsimp only at inc
    by_cases hi : i = e.val.1
    · subst i
      rw [Function.update_self]
      apply Fin.ext
      simp only [eq_self, ite_true] at inc
      have small : (pinchedNativeVertex hL d width
          ⟨j,(rectGraph (pinchedChamberTop d j)).src e⟩ e.val.1).val+1 < L := by
        rw [← inc]
        exact Fin.isLt _
      rw [Fin.val_add_one_of_lt' small]
      exact inc
    · rw [Function.update_of_ne hi]
      apply Fin.ext
      simpa only [ite_eq_right hi, Nat.add_zero] using inc

omit [NeZero L] in
private theorem pinched_bond_anchor_injective (d : Axis) (u v : BoxVertex R)
    (hv : (v d).val = 2*R) :
    Function.Injective (fun e : PinchedBond (L := L) (R := R) d =>
      (pinchedBondDirection d e, (pinchedGraph (L := L) d u v).src e)) := by
  intro a b eq
  have dir := congrArg Prod.fst eq
  have src := congrArg Prod.snd eq
  rcases a with j | ⟨j,a⟩ <;> rcases b with k | ⟨k,b⟩
  · exact congrArg Sum.inl (congrArg Sigma.fst src)
  · have same : j = k := congrArg Sigma.fst src
    subst k
    have eaxis : d = b.val.1 := dir
    have eanchor : (pinchedRightLocal d j).vertex v = b.val.2 := eq_of_heq (Sigma.mk.inj_iff.mp src).2
    have outside := pinchedRight_axial d j v hv
    have inside := b.property
    rw [← eaxis, ← eanchor] at inside
    simp [pinchedChamberTop, outside] at inside
  · have same : j = k := congrArg Sigma.fst src
    subst k
    have eaxis : a.val.1 = d := dir
    have eanchor : a.val.2 = (pinchedRightLocal d j).vertex v := eq_of_heq (Sigma.mk.inj_iff.mp src).2
    have outside := pinchedRight_axial d j v hv
    have inside := a.property
    rw [eaxis, eanchor] at inside
    simp [pinchedChamberTop, outside] at inside
  · have same : j = k := congrArg Sigma.fst src
    subst k
    have both : a.val = b.val := Prod.ext dir (eq_of_heq (Sigma.mk.inj_iff.mp src).2)
    exact congrArg (fun e : RectBond (pinchedChamberTop d j) =>
      (Sum.inr ⟨j,e⟩ : PinchedBond (L := L) (R := R) d)) (Subtype.ext both)

def pinchedNativeBond (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    (u v : BoxVertex R) (hv : (v d).val = 2*R) :
    PinchedBond (L := L) (R := R) d ↪ Bond L where
  toFun e := bondOfAnchor hL (pinchedBondDirection d e)
    (pinchedNativeVertex hL d width ((pinchedGraph (L := L) d u v).src e))
  inj' := by
    intro a b eq
    have anchors := congrArg bondAnchor eq
    rw [bondAnchor_bondOfAnchor, bondAnchor_bondOfAnchor] at anchors
    have sameAxis : pinchedBondDirection d a = pinchedBondDirection d b :=
      congrArg Prod.fst anchors
    have sameVertex : pinchedNativeVertex hL d width ((pinchedGraph (L := L) d u v).src a) =
        pinchedNativeVertex hL d width ((pinchedGraph (L := L) d u v).src b) :=
      congrArg Prod.snd anchors
    exact pinched_bond_anchor_injective d u v hv
      (Prod.ext sameAxis ((pinchedNativeVertex hL d width).injective sameVertex))

/-- Every retained edge is the native positive axial or transverse
nearest-neighbour edge, with the torus sorting convention at the seam. -/
theorem pinchedNativeBond_ends (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    (u v : BoxVertex R) (hu : (u d).val = 0) (hv : (v d).val = 2*R)
    (same : ∀ i, i ≠ d → u i = v i) (e : PinchedBond (L := L) (R := R) d) :
    let f := pinchedNativeVertex hL d width
    let G := pinchedGraph (L := L) d u v
    let b := pinchedNativeBond hL d width u v hv e
    ((graph L).src b = f (G.src e) ∧ (graph L).dst b = f (G.dst e)) ∨
      ((graph L).src b = f (G.dst e) ∧ (graph L).dst b = f (G.src e)) := by
  dsimp only
  let a := pinchedBondDirection d e
  let y := pinchedNativeVertex hL d width ((pinchedGraph (L := L) d u v).src e)
  let z := pinchedNativeVertex hL d width ((pinchedGraph (L := L) d u v).dst e)
  have inc : z = Function.update y a (y a+1) := pinched_bond_end hL d width u v hu hv same e
  change ((graph L).src (bondOfAnchor hL a y) = y ∧ (graph L).dst (bondOfAnchor hL a y) = z) ∨
    ((graph L).src (bondOfAnchor hL a y) = z ∧ (graph L).dst (bondOfAnchor hL a y) = y)
  rw [graph_src_bondOfAnchor, graph_dst_bondOfAnchor, inc]
  rcases le_total (y a) (y a+1) with forward | backward
  · left
    rw [min_eq_left forward, max_eq_right forward, Function.update_eq_self]
    exact ⟨rfl,rfl⟩
  · right
    rw [min_eq_right backward, max_eq_left backward, Function.update_eq_self]
    exact ⟨rfl,rfl⟩

theorem pinchedNativeBond_anchor (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    (u v : BoxVertex R) (hv : (v d).val = 2*R) (e : PinchedBond (L := L) (R := R) d) :
    bondAnchor (pinchedNativeBond hL d width u v hv e) =
      (pinchedBondDirection d e, pinchedNativeVertex hL d width ((pinchedGraph (L := L) d u v).src e)) :=
  bondAnchor_bondOfAnchor hL _ _

theorem pinchedNativeBond_wrap_iff (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    {u v : BoxVertex R} (hv : (v d).val = 2*R) (hn : 0 < pinchedChamberCount L R)
    (e : PinchedBond (L := L) (R := R) d) :
    let a := bondAnchor (pinchedNativeBond hL d width u v hv e)
    (a.2 a.1).val+1 = L ↔ e = .inl (pinchedLast hn) := by
  dsimp only
  rw [pinchedNativeBond_anchor]
  rcases e with j | ⟨j,e⟩
  · change (pinchedNativeVertex hL d width (pinchedCuts d u v j).1 d).val+1 = L ↔
      Sum.inl j = Sum.inl (pinchedLast hn)
    rw [pinchedNativeVertex_val]
    change ((pinchedRightLocal d j).vertex v d).val + pinchedOffset d j d +
      tubeChannelOffset L R d d + 1 = L ↔ _
    rw [pinchedRight_axial d j v hv]
    simp only [pinchedOffset, tubeChannelOffset, ite_true, Nat.add_zero, Sum.inl.injEq]
    constructor
    · intro he
      by_contra other
      have lower := pinched_next_nonlast hn other
      have short : pinchedExtension j = 0 := by simp [pinchedExtension, lower.ne]
      have strict := Nat.mul_lt_mul_of_pos_right lower (show 0 < 2*R+1 by omega)
      rw [Nat.add_mul, one_mul] at strict
      have full := pinched_length L R
      rw [short] at he
      omega
    · intro last
      subst j
      rw [pinchedExtension_last]
      have endIndex : (pinchedLast hn).val+1 = pinchedChamberCount L R := by
        change pinchedChamberCount L R-1+1 = _
        omega
      have total := congrArg (·*(2*R+1)) endIndex
      rw [Nat.add_mul, one_mul] at total
      have full := pinched_length L R
      omega
  · have inc := pinched_chamber_edge_coords hL d width j e e.val.1
    dsimp only at inc
    simp only [eq_self, ite_true] at inc
    have small : (pinchedNativeVertex hL d width
        ⟨j, (rectGraph (pinchedChamberTop d j)).src e⟩ e.val.1).val+1 < L := by
      rw [← inc]
      exact Fin.isLt _
    change (pinchedNativeVertex hL d width
      ⟨j, (rectGraph (pinchedChamberTop d j)).src e⟩ e.val.1).val+1 = L ↔
      Sum.inr _ = Sum.inl _
    simp [small.ne]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberNativeBonds

-- P1 SOURCE PaperA.RelayChamberNativeJob block
/-
module

public import PaperA.RelayChamberNativeChunk
public import PaperA.RelayChamberAnchoredNative

/-! A native word for one lifted job is a list of aligned local fills.
At each slot it consists of completed fills and at most one active fill. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Scan

variable {L : ℕ} [NeZero L] {I : Type*} {r : ℕ} {d : Axis} {B : Axis → Arc L}

structure ChamberBridgeChunk (r : ℕ) (d : Axis) (B : Axis → Arc L)
    (attach : I → List (Bond L)) (reference : I → Bits (Bond L)) where
  start : I
  finish : I
  raw : List (Bond L)
  fill : ChamberNativeChunk L r d B (chamberAnchoredPieceBits attach reference start finish raw)

variable {attach : I → List (Bond L)} {reference : I → Bits (Bond L)}

inductive ChamberNativeJob (r : ℕ) (d : Axis) (B : Axis → Arc L)
    (attach : I → List (Bond L)) (reference : I → Bits (Bond L)) :
    I → I → List (Bond L) → List (ChamberBridgeChunk r d B attach reference) → Prop
  | nil (x) : ChamberNativeJob r d B attach reference x x [] []
  | cons {y : I} (head : ChamberBridgeChunk r d B attach reference) {raw chunks} :
      head.raw ≠ [] → ChamberNativeJob r d B attach reference head.finish y raw chunks →
      ChamberNativeJob r d B attach reference head.start y (head.raw++raw) (head::chunks)

def chamberNativeJobWord (chunks : List (ChamberBridgeChunk r d B attach reference)) : FaceWord L :=
  chunks.flatMap (fun p => p.fill.word)

theorem chamberNativeJobWord_bits (hL : 5 ≤ L) (chunks : List (ChamberBridgeChunk r d B attach reference)) :
    edgeBits (faceWordMask (chamberNativeJobWord chunks)) =
      (chunks.map (fun p => chamberAnchoredPieceBits attach reference p.start p.finish p.raw)).sum := by
  induction chunks with
  | nil => simp [chamberNativeJobWord,faceWordMask,faceWordChain,edgeBits_edgeSupport]
           rfl
  | cons p chunks ih =>
    change edgeBits (faceWordMask (p.fill.word++chamberNativeJobWord chunks)) = _
    rw [chamberFaceWordMask_bits_append,p.fill.word_bits hL,ih,List.map_cons,List.sum_cons]

theorem chamberNativeJobWord_local (hL : 5 ≤ L) (chunks : List (ChamberBridgeChunk r d B attach reference)) :
    chamberBridgeWordLocal hL d B (chamberNativeJobWord chunks) := by
  induction chunks with
  | nil => exact chamberBridgeWordLocal_nil hL d B
  | cons p chunks ih => exact chamberBridgeWordLocal_append (p.fill.word_local hL) ih

variable {x y : I} {raw : List (Bond L)} {chunks : List (ChamberBridgeChunk r d B attach reference)}

theorem ChamberNativeJob.anchored (spec : ChamberNativeJob r d B attach reference x y raw chunks) :
    ChamberAnchoredPieces attach reference x y (chunks.map ChamberBridgeChunk.raw)
      (chunks.map (fun p => chamberAnchoredPieceBits attach reference p.start p.finish p.raw)) := by
  induction spec with
  | nil => exact .nil _
  | cons p _ _ ih => exact .cons ih

theorem ChamberNativeJob.raw_eq (spec : ChamberNativeJob r d B attach reference x y raw chunks) :
    (chunks.map ChamberBridgeChunk.raw).flatten = raw := by
  induction spec with
  | nil => rfl
  | cons p _ _ ih => simp only [List.map_cons,List.flatten_cons,ih]

theorem ChamberNativeJob.closed_word_bits (hL : 5 ≤ L) (spec : ChamberNativeJob r d B attach reference x x raw chunks) :
    edgeBits (faceWordMask (chamberNativeJobWord chunks)) = walkBits raw := by
  rw [chamberNativeJobWord_bits hL,spec.anchored.closed_sum_eq,spec.raw_eq]

theorem ChamberNativeJob.word_length (hL : 5 ≤ L) (spec : ChamberNativeJob r d B attach reference x y raw chunks) :
    (chamberNativeJobWord chunks).length ≤ raw.length*((4*L^4)*(4*r)) := by
  induction spec with
  | nil => simp [chamberNativeJobWord]
  | @cons y p src cs nonempty tail ih =>
    have a := p.fill.word_length hL
    have b := Nat.mul_le_mul_right ((4*L^4)*(4*r)) (List.length_pos_iff.mpr nonempty)
    change 1*((4*L^4)*(4*r)) ≤ p.raw.length*((4*L^4)*(4*r)) at b
    rw [one_mul] at b
    change (p.fill.word++chamberNativeJobWord cs).length ≤ _
    simp only [List.length_append,Nat.add_mul]
    exact Nat.add_le_add (a.trans b) ih

theorem ChamberNativeJob.slot (spec : ChamberNativeJob r d B attach reference x y raw chunks) (t : ℕ) :
    (chamberNativeJobWord chunks).take t = chamberNativeJobWord chunks ∨
    ∃ (a : ChamberBridgeChunk r d B attach reference) (part : List (Bond L))
      (before : List (ChamberBridgeChunk r d B attach reference)) (s : ℕ),
      ChamberNativeJob r d B attach reference x a.start part before ∧
      (∀ e ∈ part, e ∈ raw) ∧ (∀ e ∈ a.raw, e ∈ raw) ∧
      (chamberNativeJobWord chunks).take t = chamberNativeJobWord before ++ a.fill.word.take s := by
  induction spec generalizing t with
  | nil =>
    exact .inl (by simp [chamberNativeJobWord])
  | @cons y p src cs ne tail ih =>
    by_cases small : t ≤ p.fill.word.length
    · refine .inr ⟨p,[],[],t,.nil _,by simp,fun e he => List.mem_append.mpr (.inl he),?_⟩
      change (p.fill.word++chamberNativeJobWord cs).take t = [] ++ p.fill.word.take t
      rw [List.take_append_of_le_length small,List.nil_append]
    · have large := Nat.le_of_not_ge small
      have split : (chamberNativeJobWord (p::cs)).take t =
          p.fill.word ++ (chamberNativeJobWord cs).take (t-p.fill.word.length) := by
        change (p.fill.word++chamberNativeJobWord cs).take t = _
        rw [List.take_append,List.take_of_length_le large]
      rcases ih (t-p.fill.word.length) with done | ⟨a,part,before,s,earlier,sub,active,eq⟩
      · exact .inl (by rw [split,done]; rfl)
      · refine .inr ⟨a,p.raw++part,p::before,s,.cons p ne earlier,?_,?_,?_⟩
        · intro e he
          exact List.mem_append.mpr ((List.mem_append.mp he).imp id (sub e))
        · exact fun e he => List.mem_append.mpr (.inr (active e he))
        · rw [split,eq]
          change _ = (p.fill.word++chamberNativeJobWord before)++a.fill.word.take s
          rw [List.append_assoc]

theorem ChamberNativeJob.prefix_record (hL : 5 ≤ L) (spec : ChamberNativeJob r d B attach reference x x raw chunks)
    (occupied : Finset (Bond L)) (opened : ∀ e ∈ raw, e ∈ occupied)
    (rail : ∀ i j e, e ∉ occupied → reference i e = reference j e)
    (S : ℕ) (short : ∀ i, (attach i).length≤S)
    (actual : ∀ i, ∃ a b, BondWalk (graph L) a b (attach i)) (t : ℕ) :
    let D := faceWordMask ((chamberNativeJobWord chunks).take t) \ occupied
    chamberNativeRecordCover (max (8*r+10) (S+1)) 6 D ∧ D.card ≤ 24*r+3*S := by
  intro D
  rcases spec.slot t with complete | ⟨a,part,before,s,cert,sub,active,eq⟩
  · have empty : D = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨live,absent⟩ := Finset.mem_sdiff.mp he
      have zero := walkBits_eq_zero_of_notMem (fun hm => absent (opened e hm))
      have nz : edgeBits (faceWordMask (chamberNativeJobWord chunks)) e ≠ 0 := by
        rw [complete] at live
        simp [edgeBits,live]
      rw [spec.closed_word_bits hL] at nz
      exact nz zero
    rw [empty]
    refine ⟨?_,by simp⟩
    apply chamberNativeRecordCover_of_walks _ 6 ∅ (fun _ => 0) (fun _ => 0) (fun _ => [])
    · intro _
      exact .nil _
    · intro _
      simp
    · simp
  · change chamberNativeRecordCover _ _ (faceWordMask ((chamberNativeJobWord chunks).take t) \ occupied) ∧ _
    dsimp only [D]
    rw [eq]
    exact chamberAnchoredNative_prefix_cover hL a.fill.box cert.anchored a.raw (chamberNativeJobWord before)
      (chamberNativeJobWord_bits hL before) occupied a.fill.mask
      (fun e he => opened e (sub e (by simpa only [cert.raw_eq] using he))) (fun e he => opened e (active e he))
      rail a.fill.bits a.fill.evenMask a.fill.room a.fill.fits r S a.fill.small short actual s

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberNativeJob

-- P1 SOURCE PaperA.RelayChamberOpenVarianceBox block
/-
module

public import PaperA.RelayChamberOpenVariance
public import PaperA.RelayChamberNativeGapPhysical

/-! The finite-box edge count and degree turn the uniform squared-row
bound into the open-edge variance input of Appendix O's critical window. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising.Xi

theorem chamberBoxBond_card_le (R : ℕ) :
    Fintype.card (BoxBond R) ≤ 4*(2*R+1)^4 := by
  have bound := Fintype.card_le_of_injective (fun b : BoxBond R => b.val) Subtype.val_injective
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using bound

theorem chamberBoxIncidentDegree_le (R : ℕ) (s : BoxVertex R) :
    chamberIncidentDegree (boxGraph R) s ≤ 8 := by
  let G := boxGraph R
  let tail (e : {e : BoxBond R // G.src e = s}) := e.val.val.1
  let head (e : {e : BoxBond R // G.dst e = s}) := e.val.val.1
  have tailInj : Function.Injective tail := by
    intro e f eq
    apply Subtype.ext
    apply Subtype.ext
    change e.val.val = f.val.val
    exact Prod.ext eq (e.property.trans f.property.symm)
  have headInj : Function.Injective head := by
    intro e f eq
    apply Subtype.ext
    apply Subtype.ext
    change e.val.val = f.val.val
    refine Prod.ext eq ?_
    have dst := e.property.trans f.property.symm
    funext j
    have read := congrFun dst j
    have axisEq : e.val.val.1 = f.val.val.1 := eq
    by_cases active : j = e.val.val.1
    · have active' : j = f.val.val.1 := active.trans axisEq
      change (Function.update e.val.val.2 e.val.val.1 _) j =
        (Function.update f.val.val.2 f.val.val.1 _) j at read
      have readE (x : Fin (2*R+1)) : Function.update e.val.val.2 e.val.val.1 x j = x := by
        rw [active,Function.update_self]
      have readF (x : Fin (2*R+1)) : Function.update f.val.val.2 f.val.val.1 x j = x := by
        rw [active',Function.update_self]
      rw [readE,readF] at read
      have values := congrArg Fin.val read
      have anchors : e.val.val.2 e.val.val.1 = f.val.val.2 f.val.val.1 :=
        Fin.ext (Nat.add_right_cancel values)
      exact (congrArg e.val.val.2 active).trans (anchors.trans (congrArg f.val.val.2 active').symm)
    · have off : j ≠ f.val.val.1 := fun hit => active (hit.trans axisEq.symm)
      change (Function.update e.val.val.2 e.val.val.1 _) j =
        (Function.update f.val.val.2 f.val.val.1 _) j at read
      rwa [Function.update_of_ne active,Function.update_of_ne off] at read
  have inCount := Nat.card_le_card_of_injective tail tailInj
  have outCount := Nat.card_le_card_of_injective head headInj
  rw [Nat.card_eq_fintype_card (α := Axis)] at inCount outCount
  change _ ≤ 4 at inCount outCount
  let _ : DecidableEq (BoxVertex R) := fun _ _ => Classical.propDecidable _
  unfold chamberIncidentDegree
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  change Nat.card {e : BoxBond R // G.src e = s} + Nat.card {e : BoxBond R // G.dst e = s} ≤ 8
  omega

theorem naturalOpenEdgeVariance_box_le_of_log_rows (R : ℕ) (hR : 0 < R) (h A : ℝ) (hA : 0 ≤ A)
    (rows : ∀ s : BoxVertex R,
      ∑ t : BoxVertex R, cubeCorrelation (naturalActivity h) R s t ^ 2 ≤ A*Real.log ((R : ℝ)+1)) :
    naturalOpenEdgeVariance (boxGraph R) h ≤ (162+648*A)*(R : ℝ)^4*Real.log ((R : ℝ)+1) := by
  have rone : (1 : ℝ) ≤ R := by exact_mod_cast hR
  let a := Real.log ((R : ℝ)+1)
  have half : (1/2 : ℝ) ≤ a := by
    have low := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at low
    have compare : Real.log 2 ≤ a := Real.log_le_log (by norm_num) (by linarith)
    norm_num at low
    linarith only [low,compare]
  have an : 0 ≤ a := by linarith
  have size : (Fintype.card (BoxBond R) : ℝ) ≤ 324*(R : ℝ)^4 := by
    have first : (Fintype.card (BoxBond R) : ℝ) ≤ 4*(2*(R : ℝ)+1)^4 := by
      exact_mod_cast chamberBoxBond_card_le R
    calc
      _ ≤ _ := first
      _ ≤ 4*(3*(R : ℝ))^4 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have estimate := naturalOpenEdgeVariance_le_of_squared_rows (boxGraph R) h 8 (A*a) (by norm_num)
    (fun s => by exact_mod_cast chamberBoxIncidentDegree_le R s) rows
  calc
    _ ≤ (Fintype.card (BoxBond R) : ℝ)*(1+8*(A*a))/4 := estimate
    _ ≤ (324*(R : ℝ)^4)*(1+8*(A*a))/4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right size (by positivity)) (by norm_num)
    _ ≤ _ := by
      have c := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2*a by linarith) (pow_nonneg (Nat.cast_nonneg R) 4)
      change _ ≤ (162+648*A)*(R : ℝ)^4*a
      nlinarith only [c]

end
end PaperA.Ising.FreeLatticeBox


@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox
open PaperA.Ising.StaticWinding PaperA.Relay PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.LogicalFiber

variable {L R : ℕ} [NeZero L]

theorem nativePinched_signed_gap_critical_physical_of_rows (hL : 5 ≤ L) (hR : 0 < R) (room : 10*R+2<L)
    {K₀ K Kc A c₁ W g : ℝ} (h₀ : 0 < K₀) (low : K₀ ≤ K) (high : K ≤ Kc)
    (hA : 0 ≤ A) (window : (Kc-K)*(R : ℝ)^2 ≤ c₁)
    (massZero : nativeAxialMass (naturalActivity_pos (isingNaturalParameter Kc))
      (naturalActivity_lt_one (isingNaturalParameter Kc)).le = 0)
    (rows : ∀ t ∈ Set.Icc (isingNaturalParameter K) (2*isingNaturalParameter Kc-isingNaturalParameter K),
      ∀ s : BoxVertex R, ∑ z : BoxVertex R, cubeCorrelation (naturalActivity t) R s z ^ 2 ≤ A*Real.log ((R : ℝ)+1))
    (hW : -Real.log (Real.tanh K) ≤ W) (hg : 0 < g)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[Bit] Bit) (nonzero : χ ≠ 0)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s e, g ≤ (nativeKMSSignedSystem hL (fun _ => -Real.log (Real.tanh K))
      (fun _ => -Real.log (Real.tanh K)) base χ rates).rate s e)
    (f : Syndrome (L := L) → ℝ) :
    let w := -Real.log (Real.tanh K)
    let sys := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    let C₀ := 20850+639*W+6*(162+648*A)*(chamberPhysicalWindowFactor K₀*c₁)^2
    (g*Real.exp (-(C₀*criticalChamberCost L R))) * (∑ s, sys.π s * (f s)^2) ≤ sys.energy f :=
  nativePinched_signed_gap_critical_physical hL hR room h₀ low high
    (by positivity : 0 ≤ 162+648*A) window massZero
    (fun t ht => naturalOpenEdgeVariance_box_le_of_log_rows R hR t A hA (rows t ht)) hW hg
    base χ nonzero rates floor f

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberOpenVarianceBox

-- P1 SOURCE PaperA.RelayChamberPinchedAnchors block
/-
module

public import PaperA.RelayChamberReferenceBlocks

/-! Every axial residue has an occupied reference anchor in its own
pinched chamber. The last chamber covers all residues in the remainder. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding

variable {L R : ℕ} [NeZero L]

omit [NeZero L] in
def pinchedAxialIndex (hn : 0 < pinchedChamberCount L R) (k : Fin L) : PinchedIndex L R :=
  ⟨min (k.val/(2*R+1)) (pinchedChamberCount L R-1),by
    have h := min_le_right (k.val/(2*R+1)) (pinchedChamberCount L R-1)
    omega⟩

omit [NeZero L] in
theorem pinchedAxialIndex_contains (hn : 0 < pinchedChamberCount L R) (k : Fin L) :
    let j := pinchedAxialIndex (R := R) hn k
    j.val*(2*R+1) ≤ k.val ∧ k.val ≤ j.val*(2*R+1)+(2*R+pinchedExtension j) := by
  intro j
  let stride := 2*R+1
  have val : j.val = min (k.val/stride) (pinchedChamberCount L R-1) := rfl
  have lower : j.val*stride ≤ k.val := by
    rw [val]
    exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  refine ⟨lower,?_⟩
  by_cases last : j.val+1 = pinchedChamberCount L R
  · have size := pinched_length L R
    have idx := congrArg (·*stride) last
    rw [Nat.add_mul,one_mul] at idx
    have top := k.isLt
    change k.val ≤ j.val*stride+(2*R+pinchedExtension j)
    rw [pinchedExtension,ite_eq_left last]
    change pinchedChamberCount L R*stride+pinchedRemainder L R = L at size
    dsimp only [stride] at idx size lower ⊢
    omega
  · have s : j.val < pinchedChamberCount L R-1 := by have := j.isLt; omega
    have index : j.val = k.val/stride := by
      rw [val]
      by_cases hj : k.val/stride ≤ pinchedChamberCount L R-1
      · exact min_eq_left hj
      · have h := min_eq_right (Nat.le_of_not_ge hj)
        omega
    have residue := Nat.mod_lt k.val (show 0 < stride by dsimp [stride]; omega)
    have divide := Nat.mod_add_div k.val stride
    rw [Nat.mul_comm stride,← index] at divide
    change k.val ≤ j.val*stride+(2*R+pinchedExtension j)
    rw [pinchedExtension,ite_eq_right last,add_zero]
    dsimp only [stride] at residue divide ⊢
    omega

private theorem pinchedReference_native_walk_map (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    (u v : BoxVertex R) (hu : (u d).val=0) (hv : (v d).val=2*R)
    (same : ∀ i, i ≠ d → u i = v i) (j : PinchedIndex L R) {p q : RectVertex (pinchedChamberTop d j)}
    {word : List (RectBond (pinchedChamberTop d j))} (walk : BondWalk (rectGraph (pinchedChamberTop d j)) p q word) :
    BondWalk (graph L) (pinchedNativeVertex hL d width ⟨j,p⟩) (pinchedNativeVertex hL d width ⟨j,q⟩)
      (word.map fun e => pinchedNativeBond hL d width u v hv (.inr ⟨j,e⟩)) := by
  let f (z : RectVertex (pinchedChamberTop d j)) := pinchedNativeVertex hL d width ⟨j,z⟩
  let b (e : RectBond (pinchedChamberTop d j)) := pinchedNativeBond hL d width u v hv (.inr ⟨j,e⟩)
  apply walk.map f b
  intro e x y ends
  have native : OrientedEnds (graph L) (b e) (f ((rectGraph (pinchedChamberTop d j)).src e))
      (f ((rectGraph (pinchedChamberTop d j)).dst e)) := pinchedNativeBond_ends hL d width u v hu hv same (.inr ⟨j,e⟩)
  rcases native with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases ends with ⟨x,y⟩ | ⟨x,y⟩
  · exact Or.inl ⟨a.trans (congrArg f x),b.trans (congrArg f y)⟩
  · exact Or.inr ⟨a.trans (congrArg f x),b.trans (congrArg f y)⟩
  · exact Or.inr ⟨a.trans (congrArg f y),b.trans (congrArg f x)⟩
  · exact Or.inl ⟨a.trans (congrArg f y),b.trans (congrArg f x)⟩

def pinchedNativeReferenceBlock (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    {u v : BoxVertex R} (hv : (v d).val=2*R) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (j : PinchedIndex L R) : List (Bond L) :=
  (pinchedReferenceLocalWord W j).map fun e => pinchedNativeBond hL d width u v hv (.inr ⟨j,e⟩)

theorem pinchedNativeReferenceBlock_open (hL : 5 ≤ L) (d : Axis) (room : 4*R+1 < L)
    {u v : BoxVertex R} (hv : (v d).val=2*R) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (j : PinchedIndex L R)
    (e : Bond L) (mem : e ∈ pinchedNativeReferenceBlock hL d (by omega) hv W j) :
    e ∈ ω.map (pinchedNativeBond hL d (by omega) u v hv) ∧ e ∈ pinchedNativeChamberEdges hL d room u v hv j := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  have opened := ((pinchedLocal d u v j).mem_restrict _ _).mp ((pinchedReferenceLocalWord_spec W j).2.1 f hf)
  exact ⟨Finset.mem_map_of_mem _ opened,Finset.mem_map_of_mem _ (Finset.mem_univ f)⟩

theorem pinchedNativeReferenceBlock_anchors (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R)
    (same : ∀ i, i ≠ d → u i = v i) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (k : Fin L) :
    let j := pinchedAxialIndex (R := R) hn k
    let a := pinchedNativeVertex hL d width ⟨j,(pinchedLeftLocal d j).vertex u⟩
    let b := pinchedNativeVertex hL d width ⟨j,(pinchedRightLocal d j).vertex v⟩
    ∃ (z : Vertex L) (front back : List (Bond L)), z d = k ∧ pinchedNativeReferenceBlock hL d width hv W j = front++back ∧
      BondWalk (graph L) a z front ∧ BondWalk (graph L) z b back := by
  intro j a b
  let t := k.val - j.val*(2*R+1)
  have fits := pinchedAxialIndex_contains hn k
  change j.val*(2*R+1) ≤ k.val ∧ k.val ≤ j.val*(2*R+1)+(2*R+pinchedExtension j) at fits
  have top : t ≤ 2*R+pinchedExtension j := by dsimp only [t]; omega
  obtain ⟨q,front,back,eq,split,left,right⟩ := pinchedReferenceLocalWord_anchors W hu hv j t top
  let native (e : RectBond (pinchedChamberTop d j)) := pinchedNativeBond hL d width u v hv (.inr ⟨j,e⟩)
  refine ⟨pinchedNativeVertex hL d width ⟨j,q⟩,front.map native,back.map native,?_,?_,
    pinchedReference_native_walk_map hL d width u v hu hv same j left,
    pinchedReference_native_walk_map hL d width u v hu hv same j right⟩
  · apply Fin.ext
    rw [pinchedNativeVertex_val]
    change (q d).val+pinchedOffset d j d+tubeChannelOffset L R d d = k.val
    simp only [eq,pinchedOffset,tubeChannelOffset,ite_true,Nat.add_zero]
    dsimp only [t]
    omega
  · unfold pinchedNativeReferenceBlock
    rw [split,List.map_append]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedAnchors

-- P1 SOURCE PaperA.RelayChamberPinchedChart block
/-
module

public import PaperA.RelayChamberSourceChart
public import PaperA.RelayChamberAdjacentGeometry
public import PaperA.RelayChamberJointBlocks

/-! The two local charts are the actual pinched graphs at translated
stations, with disjoint transverse vertex regions. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.NatCast BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding
open PaperA.Relay.Current PaperA.Relay.Scan PaperA.Relay.Marked

variable {L R : ℕ} [NeZero L]

def chamberChartRangeEquiv {E F : Type*} [Fintype E] (emb : E ↪ F) :
    E ≃ ↥(Finset.univ.map emb) :=
  Equiv.ofBijective (fun e => ⟨emb e,Finset.mem_map_of_mem emb (Finset.mem_univ e)⟩) ⟨
    fun _ _ he => emb.injective (congrArg Subtype.val he),fun f => by
      obtain ⟨e,_,eq⟩ := Finset.mem_map.mp f.property
      exact ⟨e,Subtype.ext eq⟩⟩

def chamberPinchedChartEdge (hL : 5 ≤ L) (d : Axis) (short : 2*R+1<L)
    (u v : BoxVertex R) (hv : (v d).val=2*R) (offset : Vertex L) :
    PinchedBond (L := L) (R := R) d ↪ Bond L :=
  (pinchedNativeBond hL d short u v hv).trans (translateBond hL offset).toEmbedding

def chamberPinchedChart (hL : 5 ≤ L) (d : Axis) (short : 2*R+1<L)
    (u v : BoxVertex R) (hu : (u d).val=0) (hv : (v d).val=2*R) (ports : ∀ i, i≠d → u i=v i)
    (offset : Vertex L) :
    ChamberSourceChart (Finset.univ.map (chamberPinchedChartEdge hL d short u v hv offset))
      (pinchedGraph (L := L) d u v) where
  vertex := (pinchedNativeVertex hL d short).trans (translateVertex offset).toEmbedding
  edge := chamberChartRangeEquiv (chamberPinchedChartEdge hL d short u v hv offset)
  endpoints e := by
    let b := pinchedNativeBond hL d short u v hv e
    let f := pinchedNativeVertex hL d short
    let G := pinchedGraph (L := L) d u v
    change ((graph L).src (translateBond hL offset b) = translateVertex offset (f (G.src e)) ∧
      (graph L).dst (translateBond hL offset b) = translateVertex offset (f (G.dst e))) ∨
      ((graph L).src (translateBond hL offset b) = translateVertex offset (f (G.dst e)) ∧
      (graph L).dst (translateBond hL offset b) = translateVertex offset (f (G.src e)))
    have relocated := (translationRelabel hL offset).ends b
    rcases relocated with ⟨x,y⟩ | ⟨x,y⟩ <;>
      rcases pinchedNativeBond_ends hL d short u v hu hv ports e with ⟨s,t⟩ | ⟨s,t⟩
    · exact .inl ⟨x.trans (congrArg (translateVertex offset) s),y.trans (congrArg (translateVertex offset) t)⟩
    · exact .inr ⟨x.trans (congrArg (translateVertex offset) s),y.trans (congrArg (translateVertex offset) t)⟩
    · exact .inr ⟨x.trans (congrArg (translateVertex offset) t),y.trans (congrArg (translateVertex offset) s)⟩
    · exact .inl ⟨x.trans (congrArg (translateVertex offset) t),y.trans (congrArg (translateVertex offset) s)⟩

def chamberPinchedStationBox (d : Axis) (short : 2*R+1<L) (offset : Vertex L) : Axis → Arc L :=
  fun i => ⟨(tubeChannelOffset L R d i : Fin L)+offset i,2*R,by omega⟩

theorem chamberPinchedStationBox_vertex (hL : 5 ≤ L) (d : Axis) (short : 2*R+1<L)
    (offset : Vertex L) (v : PinchedVertex (L := L) (R := R) d) :
    translateVertex offset (pinchedNativeVertex hL d short v) ∈
      chamberPairCylinder d (chamberPinchedStationBox d short offset) := by
  intro i hi
  have localMem := chamberPinchedPairBox_vertex hL d d short 0 0 (by omega) le_rfl v
  simp only [Nat.cast_zero,Pi.single_zero,translateVertex_apply,add_zero] at localMem
  have fit := localMem i hi
  change ((pinchedNativeVertex hL d short v i+offset i) -
    ((tubeChannelOffset L R d i : Fin L)+offset i)).val≤2*R
  rw [add_sub_add_right_eq_sub]
  change (pinchedNativeVertex hL d short v i-(tubeChannelOffset L R d i : Fin L)).val≤
    (if i=d then 2*R+0 else 2*R) at fit
  simpa only [ite_eq_right hi] using fit

def chamberPinchedStationRegion (hL : 5 ≤ L) (d : Axis) (short : 2*R+1<L)
    (u v : BoxVertex R) (hu : (u d).val=0) (hv : (v d).val=2*R) (ports : ∀ i, i≠d → u i=v i)
    (offset : Vertex L) : ChamberTubeRegion L d where
  box := chamberPinchedStationBox d short offset
  room := fun _ _ => short
  edges := Finset.univ.map (chamberPinchedChartEdge hL d short u v hv offset)
  inside := by
    let C := chamberPinchedChart hL d short u v hu hv ports offset
    intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp he
    apply (chamberPairCylinderBonds_iff _ _ _).mpr
    have start := chamberPinchedStationBox_vertex hL d short offset ((pinchedGraph (L := L) d u v).src a)
    have finish := chamberPinchedStationBox_vertex hL d short offset ((pinchedGraph (L := L) d u v).dst a)
    rcases C.endpoints a with ⟨x,y⟩ | ⟨x,y⟩
    · exact ⟨x.symm ▸ start,y.symm ▸ finish⟩
    · exact ⟨x.symm ▸ finish,y.symm ▸ start⟩

theorem chamberPinchedStationBox_disjoint (d station : Axis) (transverse : station≠d)
    (short : 2*R+1<L) (gap : ℕ) (lower : 2*R<gap) (upper : gap+2*R<L) :
    Disjoint (chamberPairCylinder d (chamberPinchedStationBox d short (0 : Vertex L)))
      (chamberPairCylinder d (chamberPinchedStationBox d short (Pi.single station (gap : Fin L)))) := by
  apply Set.disjoint_left.mpr
  intro v left right
  let a : Fin L := tubeChannelOffset L R d station
  let k := (v station-(a+(gap : Fin L))).val
  have l : (v station-a).val≤2*R := by
    simpa [chamberPinchedStationBox,Arc.contains,a] using left station transverse
  have r : k≤2*R := by
    simpa [chamberPinchedStationBox,Arc.contains,k,a] using right station transverse
  have disp : v station-a= ((k+gap : ℕ) : Fin L) := by
    rw [Nat.cast_add,show (k : Fin L)=v station-(a+(gap : Fin L)) from Fin.cast_val_eq_self _]
    abel
  rw [disp,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : k+gap<L)] at l
  omega

theorem ChamberSourceChart.occupied_pullback_sub {A : Finset (Bond L)} {V E : Type*} {G : Graph V E}
    (C : ChamberSourceChart A G) (ω : Finset (Bond L)) :
    ((chamberBlockRestrict A ω).map C.edge.symm.toEmbedding).map C.edgeEmbedding ⊆ ω := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp hf
  have coord : C.edgeEmbedding f=a.val := by
    change (C.edge f).val=a.val
    change C.edge.symm a=f at eq
    rw [← eq,Equiv.apply_symm_apply]
  rw [coord]
  exact (chamberBlockRestrict_mem A ω a).mp ha

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedChart

-- P1 SOURCE PaperA.RelayChamberPinchedDrawEnergy block
/-
module

public import PaperA.RelayChamberPinchedDraw
public import PaperA.RelayChamberNativeBridgeEnergy
public import PaperA.RelayChamberBridgeScaling

/-! Feed the verified global two-tube draw into the native signed
bridge comparison. The free witness probability and rate floor are
the quantitative inputs. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding PaperA.Ising.Xi
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay PaperA.Relay.Current PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {d station : Axis}
variable (P : ChamberPinchedPair L R d station)

theorem ChamberPinchedPair.witness_mass_of_ports {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q)
    (left : q ≤ cubeCorrelation (Real.exp (-w)) R (center R) P.left)
    (right : q ≤ cubeCorrelation (Real.exp (-w)) R (center R) P.right) :
    q^(2*pinchedChamberCount L R) * (Real.exp (-w))^(pinchedChamberCount L R+pinchedRemainder L R) ≤
      graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness := by
  exact chamberWitnessEvent_fk_ge (pinchedGraph (L := L) d P.left P.right)
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)) hq
    (pinchedLeft d P.left P.right) (pinchedRight d P.left P.right) P.left P.right left right
    (pinchedRequired d P.count)

def ChamberPinchedPair.nativeBridgeDifference (hL : 5 ≤ L) (hR : 0 < R)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (kind : PauliKind)
    (w : ℝ) (f : Syndrome (L := L) → ℝ) : ℝ :=
  let start := fun p : ChamberBridgeSample L => syndromeWithActiveMask kind p.2.1 p.1
  let word := fun p : ChamberBridgeSample L => nativeFaceWord hL kind
    (chamberGlobalBridgeWord hR (P.activeSupports hL) (P.bridge hL) p.2.2)
  ∑ p, Ising.Torus.sectorLaw (fun _ => w) p.1 * P.draw hL (Real.exp (-w)) p.2.1 p.2.2 *
    (f (start p)-signProduct hL base χ (start p) (word p)*f (endState hL (start p) (word p)))^2

theorem ChamberPinchedPair.nativeBridgeDifference_le_energy (hL : 5 ≤ L) (hR : 0 < R)
    {w g pStar : ℝ} (hw : 0 < w) (hg : 0 < g) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2)
    (rates : SingleFaceKMSRates (L := L))
    (floor : ∀ s a, g ≤ (nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates).rate s a)
    (kind : PauliKind) (f : Syndrome (L := L) → ℝ) :
    let M := nativeKMSSignedSystem hL (fun _ => w) (fun _ => w) base χ rates
    P.nativeBridgeDifference hL hR base χ kind w f ≤
      ((401408*(L : ℝ)^76*(2 : ℝ)^(20636*R)*Real.exp (627*(R : ℝ)*w))*((2/pStar)^2/g))*M.energy f := by
  intro M
  let H := (2/pStar)^2
  let supports := P.activeSupports hL
  let inputs (_ : PhysicalSector L) : Finset (PhysicalSector L × Finset (Bond L)) :=
    Finset.univ.filter (fun p => p.2 ∈ supports)
  let mass (_ : PhysicalSector L) (p : PhysicalSector L × Finset (Bond L)) : ℝ :=
    P.draw hL (Real.exp (-w)) p.1 p.2
  have valid (other : PhysicalSector L) (p : PhysicalSector L × Finset (Bond L)) (mem : p ∈ inputs other) :
      p.2 ∈ supports := (Finset.mem_filter.mp mem).2
  have bound := chamberPinched_nativeBridge_energy hL hR hw.le g hg base χ rates floor kind supports
    (P.bridge hL) inputs valid mass (fun _ p => P.draw_nonneg hL hw positive free p.1 p.2)
    H (sq_nonneg _) (fun _ p _ => P.draw_density hL hw positive free p.1 p.2) f
  dsimp only at bound
  have activeWeight (p : ChamberBridgeSample L) :
      (if p.2 ∈ inputs p.1 then Ising.Torus.sectorLaw (fun _ => w) p.1 * mass p.1 p.2 else 0) =
        Ising.Torus.sectorLaw (fun _ => w) p.1 * P.draw hL (Real.exp (-w)) p.2.1 p.2.2 := by
    by_cases active : p.2.2 ∈ P.activeSupports hL
    · simp [inputs,supports,mass,active]
    · simp [inputs,supports,active,P.draw_zero_of_inactive hL hw positive free p.2.1 active]
  simp_rw [activeWeight] at bound
  have width : ∀ i ≠ d, (P.pairBox i).width≤10*R+1 :=
    fun i _ => chamberPinchedPairBox_width d station P.gap _ P.neighboring i
  have scaling := chamberBridge_energy_coefficient_scaling hR d P.pairBox width
    (H := H) (sq_nonneg _) hw.le hg
  exact bound.trans (mul_le_mul_of_nonneg_right scaling (M.energy_nonneg f))

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedDrawEnergy

-- P1 SOURCE PaperA.RelayChamberPinchedEndpointErrors block
/-
module

public import PaperA.RelayChamberPinchedEndpointLaw
public import PaperA.RelayChamberPinchedDrawEnergy
public import PaperA.RelayChamberGapReadout

/-! The two endpoints of the native bridge both have bounded density
against the physical syndrome law. This controls the cost of replacing
endpoint values by a function on the conditional labels. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {d station : Axis}
variable (P : ChamberPinchedPair L R d station)

theorem ChamberPinchedPair.input_expectation_le (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (F : PhysicalSector L → ℝ) (nonneg : ∀ s, 0≤F s) :
    (∑ p : PhysicalSector L × Finset (Bond L), P.draw hL (Real.exp (-w)) p.1 p.2 * F p.1) ≤
      (2/pStar)^2 * ∑ s, Ising.Torus.sectorLaw (fun _ => w) s * F s := by
  calc
    _ ≤ ∑ p : PhysicalSector L × Finset (Bond L), ((2/pStar)^2 * chamberPhysicalJoint (Real.exp (-w)) p.1 p.2)*F p.1 :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (P.draw_density hL hw positive free p.1 p.2) (nonneg _)
    _ = _ := by
      simp only [mul_assoc,← Finset.mul_sum]
      rw [chamberPhysicalJoint_expectation]

private theorem chamberActivePair_expectation (w : ℝ) (kind : PauliKind) (F : Syndrome (L := L) → ℝ) :
    (∑ other : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) other *
      ∑ s : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) s * F (syndromeWithActiveMask kind s other)) =
      ∑ s, syndromeGibbsWeight (fun _ => w) (fun _ => w) s * F s := by
  let e : (PhysicalSector L × PhysicalSector L) ≃ Syndrome (L := L) :=
    match kind with
    | .x => physicalSectorsEquiv
    | .z => (Equiv.prodComm _ _).trans physicalSectorsEquiv
  have pair (p : PhysicalSector L × PhysicalSector L) : e p=syndromeWithActiveMask kind p.2 p.1 := by
    cases kind <;> rfl
  have Gibbs (p : PhysicalSector L × PhysicalSector L) :
      syndromeGibbsWeight (fun _ => w) (fun _ => w) (e p) =
        Ising.Torus.sectorLaw (fun _ => w) p.1 * Ising.Torus.sectorLaw (fun _ => w) p.2 := by
    cases kind
    · exact syndromeLaw_eq_twoSector (fun _ => w) (fun _ => w) p.1 p.2
    · exact (syndromeLaw_eq_twoSector (fun _ => w) (fun _ => w) p.2 p.1).trans (mul_comm _ _)
  rw [← Equiv.sum_comp e (fun s => syndromeGibbsWeight (fun _ => w) (fun _ => w) s*F s),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro other _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Gibbs,pair,mul_assoc]

private theorem chamberPinchedPair_test_with_spectator (hL : 5 ≤ L) (w H : ℝ) (kind : PauliKind)
    (whereAt : PhysicalSector L × Finset (Bond L) → PhysicalSector L)
    (cap : ∀ F : PhysicalSector L → ℝ, (∀ a, 0≤F a) →
      (∑ p : PhysicalSector L × Finset (Bond L), P.draw hL (Real.exp (-w)) p.1 p.2 * F (whereAt p)) ≤
        H * ∑ s, Ising.Torus.sectorLaw (fun _ => w) s * F s)
    (F : Syndrome (L := L) → ℝ) (nonneg : ∀ s, 0≤F s) :
    (∑ p : ChamberBridgeSample L, Ising.Torus.sectorLaw (fun _ => w) p.1 *
      P.draw hL (Real.exp (-w)) p.2.1 p.2.2 * F (syndromeWithActiveMask kind (whereAt p.2) p.1)) ≤
      H * ∑ s, syndromeGibbsWeight (fun _ => w) (fun _ => w) s * F s := by
  rw [← chamberActivePair_expectation w kind F,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro other _
  change (∑ p : PhysicalSector L × Finset (Bond L),
    Ising.Torus.sectorLaw (fun _ => w) other * P.draw hL (Real.exp (-w)) p.1 p.2 *
      F (syndromeWithActiveMask kind (whereAt p) other)) ≤ _
  simp only [mul_assoc,← Finset.mul_sum]
  rw [mul_left_comm H]
  exact mul_le_mul_of_nonneg_left (cap (fun a => F (syndromeWithActiveMask kind a other)) (fun _ => nonneg _))
    (Ising.Torus.sectorLaw_nonneg _ _)

theorem ChamberPinchedPair.nativeBridgeDifference_replace_endpoints (hL : 5 ≤ L) (hR : 0 < R)
    {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (kind : PauliKind)
    (F f : Syndrome (L := L) → ℝ) :
    P.nativeBridgeDifference hL hR base χ kind w F ≤
      3*P.nativeBridgeDifference hL hR base χ kind w f +
        6*(2/pStar)^2 * ∑ s, syndromeGibbsWeight (fun _ => w) (fun _ => w) s * (F s-f s)^2 := by
  let H := (2/pStar)^2
  let error := fun s => (F s-f s)^2
  let start := fun p : ChamberBridgeSample L => syndromeWithActiveMask kind p.2.1 p.1
  let word := fun p : ChamberBridgeSample L => nativeFaceWord hL kind
    (chamberGlobalBridgeWord hR (P.activeSupports hL) (P.bridge hL) p.2.2)
  let finish := fun p : ChamberBridgeSample L => endState hL (start p) (word p)
  let sign := fun p : ChamberBridgeSample L => signProduct hL base χ (start p) (word p)
  let weight := fun p : ChamberBridgeSample L =>
    Ising.Torus.sectorLaw (fun _ => w) p.1 * P.draw hL (Real.exp (-w)) p.2.1 p.2.2
  let V := ∑ s, syndromeGibbsWeight (fun _ => w) (fun _ => w) s * error s
  have first : (∑ p, weight p * error (start p)) ≤ H*V :=
    chamberPinchedPair_test_with_spectator P hL w H kind Prod.fst
      (fun A hA => P.input_expectation_le hL hw positive free A hA) error (fun _ => sq_nonneg _)
  have last : (∑ p, weight p * error (finish p)) ≤ H*V := by
    have eq (p : ChamberBridgeSample L) :
        finish p = syndromeWithActiveMask kind (P.endTransport hL hR p.2).1 p.1 :=
      P.endTransport_native hL hR kind p.2 p.1
    simp_rw [eq]
    exact chamberPinchedPair_test_with_spectator P hL w H kind (fun p => (P.endTransport hL hR p).1)
      (fun A hA => P.output_expectation_le hL hR hw positive free A hA) error (fun _ => sq_nonneg _)
  have endpoint (p : ChamberBridgeSample L) :
      (F (start p)-sign p*F (finish p))^2 ≤
        3*(error (start p)+(f (start p)-sign p*f (finish p))^2+error (finish p)) := by
    have unit : (sign p)^2=1 := by
      change (signProduct hL base χ (start p) (word p))^2=1
      rw [signProduct_eq_character,spinSign]
      split <;> norm_num
    have h := signed_bridge_mean_square_le (F (start p)) (f (start p)) (f (finish p)) (F (finish p)) (sign p) unit
    have reverse : (f (finish p)-F (finish p))^2=error (finish p) := by dsimp [error]; ring
    rw [reverse] at h
    exact h
  have positiveWeight (p : ChamberBridgeSample L) : 0≤weight p :=
    mul_nonneg (Ising.Torus.sectorLaw_nonneg _ _) (P.draw_nonneg hL hw positive free p.2.1 p.2.2)
  calc
    _ ≤ ∑ p, weight p * (3*(error (start p)+(f (start p)-sign p*f (finish p))^2+error (finish p))) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (endpoint p) (positiveWeight p)
    _ = 3*(∑ p, weight p*error (start p)) + 3*P.nativeBridgeDifference hL hR base χ kind w f +
        3*(∑ p, weight p*error (finish p)) := by
      simp only [Finset.mul_sum,ChamberPinchedPair.nativeBridgeDifference]
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      change _ = 3 * (weight p*error (start p)) +
        3 * (weight p*(f (start p)-sign p*f (finish p))^2) + 3*(weight p*error (finish p))
      ring
    _ ≤ _ := by
      change _ ≤ 3*P.nativeBridgeDifference hL hR base χ kind w f + 6*H*V
      linarith only [first,last]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedEndpointErrors

-- P1 SOURCE PaperA.RelayChamberPinchedLabelComparison block
/-
module

public import PaperA.RelayChamberPinchedLabelLaw
public import PaperA.RelayChamberPinchedEndpointErrors

/-! Once the gauge identifies each native bridge sign with a function
of the input label, its label comparison uses the original syndrome law. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.PauliQuotient PaperA.LogicalFiber
open PaperA.Relay PaperA.Relay.Scan

variable {L R : ℕ} [NeZero L] {d station : Axis}
variable (P : ChamberPinchedPair L R d station)

abbrev ChamberTubeLabel (L : ℕ) [NeZero L] := Bits (Bond L) × Bit × Bit

def ChamberPinchedPair.label (hL : 5 ≤ L) (s : PhysicalSector L) : ChamberTubeLabel L :=
  chamberTubeKey d (P.region hL 0).edges (P.region hL P.offset).edges s

def ChamberPinchedPair.labelDifference (hL : 5 ≤ L) (w : ℝ)
    (F ε : PhysicalSector L → ChamberTubeLabel L → ℝ) : ℝ :=
  ∑ other : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) other *
    ∑ s : PhysicalSector L, Ising.Torus.sectorLaw (fun _ => w) s *
      (F other (P.label hL s)-ε other (P.label hL s)*F other (chamberFlipTubeKey (P.label hL s)))^2

theorem ChamberPinchedPair.nativeBridgeDifference_eq_label (hL : 5 ≤ L) (hR : 0 < R)
    {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (kind : PauliKind)
    (F ε : PhysicalSector L → ChamberTubeLabel L → ℝ) (mean : Syndrome (L := L) → ℝ)
    (readout : ∀ s other, mean (syndromeWithActiveMask kind s other)=F other (P.label hL s))
    (phase : ∀ s other ω, ω ∈ P.activeSupports hL →
      signProduct hL base χ (syndromeWithActiveMask kind s other)
        (nativeFaceWord hL kind (chamberGlobalBridgeWord hR (P.activeSupports hL) (P.bridge hL) ω)) =
          ε other (P.label hL s)) :
    P.nativeBridgeDifference hL hR base χ kind w mean = P.labelDifference hL w F ε := by
  let law := Ising.Torus.sectorLaw (L := L) (fun _ => w)
  let test (other : PhysicalSector L) (key : ChamberTubeLabel L) :=
    (F other key-ε other key*F other (chamberFlipTubeKey key))^2
  calc
    _ = ∑ other : PhysicalSector L, law other *
        ∑ p : PhysicalSector L × Finset (Bond L), P.draw hL (Real.exp (-w)) p.1 p.2 * test other (P.label hL p.1) := by
      unfold ChamberPinchedPair.nativeBridgeDifference
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro other _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rcases p with ⟨s,ω⟩
      by_cases active : ω ∈ P.activeSupports hL
      · have sign := phase s other ω active
        have endAt := P.endTransport_native hL hR kind (s,ω) other
        have tags := P.endTransport_key hL hR s ω active
        dsimp only at endAt tags
        dsimp only
        rw [sign,endAt,readout,readout]
        change (law other * P.draw hL (Real.exp (-w)) s ω) *
          (F other (P.label hL s)-ε other (P.label hL s)*F other (P.label hL (P.endTransport hL hR (s,ω)).1))^2 = _
        have out : P.label hL (P.endTransport hL hR (s,ω)).1=chamberFlipTubeKey (P.label hL s) := tags
        rw [out]
        exact mul_assoc _ _ _
      · simp [P.draw_zero_of_inactive hL hw positive free s active]
    _ = ∑ other : PhysicalSector L, law other *
        ∑ p : PhysicalSector L × Finset (Bond L), chamberPhysicalJoint (Real.exp (-w)) p.1 p.2 * test other (P.label hL p.1) := by
      apply Finset.sum_congr rfl
      intro other _
      exact congrArg (law other * ·) (P.draw_label_expectation hL hw positive free (fun k => test other k.val))
    _ = _ := by
      unfold ChamberPinchedPair.labelDifference
      apply Finset.sum_congr rfl
      intro other _
      exact congrArg (law other * ·) (chamberPhysicalJoint_expectation w (fun s => test other (P.label hL s)))

theorem ChamberPinchedPair.labelDifference_le_native (hL : 5 ≤ L) (hR : 0 < R)
    {w pStar : ℝ} (hw : 0 < w) (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (base : SyndromeSection hL) (χ : logicalKernel hL →ₗ[ZMod 2] ZMod 2) (kind : PauliKind)
    (F ε : PhysicalSector L → ChamberTubeLabel L → ℝ) (mean f : Syndrome (L := L) → ℝ)
    (readout : ∀ s other, mean (syndromeWithActiveMask kind s other)=F other (P.label hL s))
    (phase : ∀ s other ω, ω ∈ P.activeSupports hL →
      signProduct hL base χ (syndromeWithActiveMask kind s other)
        (nativeFaceWord hL kind (chamberGlobalBridgeWord hR (P.activeSupports hL) (P.bridge hL) ω)) =
          ε other (P.label hL s)) :
    P.labelDifference hL w F ε ≤ 3*P.nativeBridgeDifference hL hR base χ kind w f +
      6*(2/pStar)^2 * ∑ s, syndromeGibbsWeight (fun _ => w) (fun _ => w) s * (mean s-f s)^2 := by
  rw [← P.nativeBridgeDifference_eq_label hL hR hw positive free base χ kind F ε mean readout phase]
  exact P.nativeBridgeDifference_replace_endpoints hL hR hw positive free base χ kind mean f

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedLabelComparison

-- P1 SOURCE PaperA.RelayChamberPinchedLabelLaw block
/-
module

public import PaperA.RelayChamberPinchedEndpointTags

/-! Reweighting the witnesses in each conditional fiber preserves the
input-label marginal exactly. The output label is its two-tag flip. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus

variable {L R : ℕ} [NeZero L] {d station : Axis}

theorem chamberGlobalTwoTubeDraw_label_expectation (hL : 5 ≤ L) {T U : ChamberTubeRegion L d}
    (apart : Disjoint (chamberPairCylinder d T.box) (chamberPairCylinder d U.box))
    {x : ℝ} (hx : 0 < x) (left : Finset ↥T.edges → Prop) (right : Finset ↥U.edges → Prop)
    (leftPos : ∀ k : ChamberRealizedTubeKey d T.edges U.edges, 0 <
      chamberWitnessProbability (chamberTubeRow x (chamberTubeKeyBase k) (A := T.edges)) (fun z => left z.2))
    (rightPos : ∀ k : ChamberRealizedTubeKey d T.edges U.edges, 0 <
      chamberWitnessProbability (chamberTubeRow x (chamberTubeKeyBase k) (A := U.edges)) (fun z => right z.2))
    (F : ChamberRealizedTubeKey d T.edges U.edges → ℝ) :
    (∑ p : PhysicalSector L × Finset (Bond L),
       chamberGlobalTwoTubeDraw hL apart x left right p.1 p.2 * F (chamberRealizedTubeKey d T.edges U.edges p.1)) =
    ∑ p : PhysicalSector L × Finset (Bond L),
      chamberPhysicalJoint x p.1 p.2 * F (chamberRealizedTubeKey d T.edges U.edges p.1) := by
  let e := chamberTubeDisintegrate d T.edges U.edges
  let f (p : PhysicalSector L × Finset (Bond L)) :=
    chamberGlobalTwoTubeDraw hL apart x left right p.1 p.2 * F (chamberRealizedTubeKey d T.edges U.edges p.1)
  let g (p : PhysicalSector L × Finset (Bond L)) :=
    chamberPhysicalJoint x p.1 p.2 * F (chamberRealizedTubeKey d T.edges U.edges p.1)
  change (∑ p, f p)=∑ p, g p
  rw [← Equiv.sum_comp e.symm f,← Equiv.sum_comp e.symm g]
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  let b := chamberTubeKeyBase k
  have key (p : ChamberTubeFiber d T.edges U.edges b × Finset (Bond L)) :
      chamberRealizedTubeKey d T.edges U.edges p.1.val=k :=
    (chamberTubeKeyBase_match k p.1.val).mp p.1.property
  change (∑ p : ChamberTubeFiber d T.edges U.edges b × Finset (Bond L),
        chamberGlobalTwoTubeDraw hL apart x left right p.1.val p.2 * F (chamberRealizedTubeKey d T.edges U.edges p.1.val)) =
      ∑ p : ChamberTubeFiber d T.edges U.edges b × Finset (Bond L),
        chamberPhysicalJoint x p.1.val p.2 * F (chamberRealizedTubeKey d T.edges U.edges p.1.val)
  simp_rw [key]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  apply congrArg (· * F k)
  simp_rw [chamberGlobalTwoTubeDraw_onFiber hL apart x left right k]
  rw [Equiv.sum_comp (chamberPairJointEquiv hL apart b)]
  exact chamberTwoTubeDraw_sum d hx b left right (leftPos k) (rightPos k)

variable (P : ChamberPinchedPair L R d station)

theorem ChamberPinchedPair.draw_label_expectation (hL : 5 ≤ L) {w : ℝ} (hw : 0 < w)
    {pStar : ℝ} (positive : 0 < pStar)
    (free : pStar ≤ graphEvent (pinchedGraph (L := L) d P.left P.right) (parameter (fun _ => w)) P.witness)
    (F : ChamberRealizedTubeKey d (P.region hL 0).edges (P.region hL P.offset).edges → ℝ) :
    (∑ p : PhysicalSector L × Finset (Bond L), P.draw hL (Real.exp (-w)) p.1 p.2 *
      F (chamberRealizedTubeKey d (P.region hL 0).edges (P.region hL P.offset).edges p.1)) =
    ∑ p : PhysicalSector L × Finset (Bond L), chamberPhysicalJoint (Real.exp (-w)) p.1 p.2 *
      F (chamberRealizedTubeKey d (P.region hL 0).edges (P.region hL P.offset).edges p.1) := by
  apply chamberGlobalTwoTubeDraw_label_expectation hL (P.disjoint hL) (Real.exp_pos _)
  · intro k
    exact (by positivity : 0 < pStar/2).trans_le (P.localWitness_ge hL hw positive free 0 (chamberTubeKeyBase k))
  · intro k
    exact (by positivity : 0 < pStar/2).trans_le (P.localWitness_ge hL hw positive free P.offset (chamberTubeKeyBase k))

def chamberFlipTubeKey (k : Bits (Bond L) × Bit × Bit) : Bits (Bond L) × Bit × Bit :=
  (k.1,k.2.1+1,k.2.2+1)

theorem ChamberPinchedPair.endTransport_key (hL : 5 ≤ L) (hR : 0 < R)
    (s : PhysicalSector L) (ω : Finset (Bond L)) (active : ω ∈ P.activeSupports hL) :
    let T := (P.region hL 0).edges
    let U := (P.region hL P.offset).edges
    chamberTubeKey d T U (P.endTransport hL hR (s,ω)).1=chamberFlipTubeKey (chamberTubeKey d T U s) := by
  intro T U
  obtain ⟨outside,left,right⟩ := P.endTransport_tags hL hR s ω active
  apply Prod.ext _ (Prod.ext left right)
  funext e
  by_cases on : e ∈ chamberExteriorEdges T U
  · have off := (chamberExteriorEdges_mem T U e).mp on
    have keep : e ∉ T ∪ U := fun h => (Finset.mem_union.mp h).elim off.1 off.2
    change chamberSyndromeMask (chamberExteriorEdges T U) (P.endTransport hL hR (s,ω)).1.val e =
      chamberSyndromeMask (chamberExteriorEdges T U) s.val e
    simp [chamberSyndromeMask,on,outside e keep]
  · change chamberSyndromeMask (chamberExteriorEdges T U) (P.endTransport hL hR (s,ω)).1.val e =
      chamberSyndromeMask (chamberExteriorEdges T U) s.val e
    simp [chamberSyndromeMask,on]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedLabelLaw

-- P1 SOURCE PaperA.RelayChamberPinchedReferenceBits block
/-
module

public import PaperA.RelayChamberReferencePaths
public import PaperA.RelayChamberPeriodicReference

/-! An integer-level reference potential whose difference across any
short interval is the occupied native reference connector, including
the interval passing through the axial seam. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical Fin.IntCast Fin.NatCast BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding

variable {L R : ℕ} [NeZero L]

def chamberIntegerResidue (L : ℕ) [NeZero L] (z : ℤ) : Fin L := (z : Fin L)

theorem chamberFin_intCast_addNat (z : ℤ) (s : ℕ) :
    ((z+(s : ℤ) : ℤ) : Fin L) = ((((z : Fin L).val+s : ℕ)) : Fin L) := by
  have nz : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have residue : (↑((z : Fin L).val) : ℤ) = z % (L : ℤ) := by
    rw [Fin.val_intCast,Int.toNat_of_nonneg (Int.emod_nonneg _ nz)]
  apply Fin.ext
  rw [Fin.val_intCast,Fin.val_natCast]
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nz),Int.natCast_emod,Int.natCast_add,residue,Int.emod_add_emod]

theorem chamberIntegerPeriod_addNat (z : ℤ) (s : ℕ) (short : s < L) :
    (z+(s : ℤ))/(L : ℤ) = z/(L : ℤ) + (if (z : Fin L).val+s < L then 0 else 1) := by
  let k := (z : Fin L).val
  have nz : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have kres : (k : ℤ) = z % (L : ℤ) := by
    change (↑((z : Fin L).val) : ℤ) = _
    rw [Fin.val_intCast,Int.toNat_of_nonneg (Int.emod_nonneg _ nz)]
  have lift : z+(s : ℤ) = ((k : ℤ)+s)+(L : ℤ)*(z/(L : ℤ)) := by
    rw [kres]
    calc
      _ = (z%(L : ℤ)+(L : ℤ)*(z/(L : ℤ)))+(s : ℤ) := by rw [Int.emod_add_mul_ediv]
      _ = _ := by abel
  rw [lift,Int.add_mul_ediv_left _ _ nz]
  change ((k : ℤ)+s)/(L : ℤ)+z/(L : ℤ) = _+if k+s<L then 0 else 1
  have hk : k < L := (z : Fin L).isLt
  by_cases same : k+s<L
  · rw [ite_eq_left same,Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add,add_zero]
  · rw [ite_eq_right same,show (k : ℤ)+s = ((k : ℤ)+s-L)+(L : ℤ)*1 by ring,
      Int.add_mul_ediv_left _ _ nz,Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add,add_comm]

def pinchedNativeReferenceStepBits (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    {u v : BoxVertex R} (hv : (v d).val=2*R) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (j : PinchedIndex L R) : Bits (Bond L) :=
  walkBits (pinchedNativeReferenceBlock hL d width hv W j) +
    edgeBits {pinchedNativeBond hL d width u v hv (.inl j)}

def pinchedNativeReferenceFrontBits (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R)
    (same : ∀ i, i ≠ d → u i = v i) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (k : Fin L) : Bits (Bond L) :=
  walkBits (pinchedNativeAnchorData hL d width hu hv same W k).front

def pinchedNativeReferenceBits (hL : 5 ≤ L) (d : Axis) (width : 2*R+1 < L)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R)
    (same : ∀ i, i ≠ d → u i = v i) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (z : ℤ) : Bits (Bond L) :=
  let k := chamberIntegerResidue L z
  chamberPeriodicReference (pinchedNativeReferenceStepBits hL d width hv W) (z/(L : ℤ))
    (pinchedAxialIndex hn k) (pinchedNativeReferenceFrontBits hL d width hu hv same W k)

theorem pinchedNativeReferenceBits_zero_off (hL : 5 ≤ L) (d : Axis) (room : 8*R+2 < L)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R)
    (same : ∀ i, i ≠ d → u i = v i) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω) (z : ℤ)
    (e : Bond L) (absent : e ∉ ω.map (pinchedNativeBond hL d (by omega) u v hv)) :
    pinchedNativeReferenceBits hL d (by omega) hu hv same W z e = 0 := by
  apply chamberPeriodicReference_zero_off
  · intro j
    have block : e ∉ pinchedNativeReferenceBlock hL d (by omega) hv W j :=
      fun mem => absent (pinchedNativeReferenceBlock_open hL d (by omega) hv W j e mem).1
    have cut : e ∉ ({pinchedNativeBond hL d (by omega) u v hv (.inl j)} : Finset (Bond L)) := by
      intro mem
      rw [Finset.mem_singleton.mp mem] at absent
      exact absent (Finset.mem_map_of_mem _ (pinchedCut_open W j))
    simp [pinchedNativeReferenceStepBits,walkBits_eq_zero_of_notMem block,edgeBits,cut]
  · apply walkBits_eq_zero_of_notMem
    intro mem
    let a := pinchedNativeAnchorData hL d (show 2*R+1<L by omega) hu hv same W (z : Fin L)
    apply absent
    apply (pinchedNativeReferenceBlock_open hL d (by omega) hv W (pinchedAxialIndex hn (z : Fin L)) e ?_).1
    rw [a.split]
    exact List.mem_append.mpr (.inl mem)

theorem pinchedNativeReferenceBits_near (hL : 5 ≤ L) (d : Axis) (room : 8*R+2 < L)
    {u v : BoxVertex R} (hu : (u d).val=0) (hv : (v d).val=2*R)
    (same : ∀ i, i ≠ d → u i = v i) {hn : 0 < pinchedChamberCount L R}
    {ω : PinchedSupport (L := L) (R := R) d} (W : pinchedWitness d u v hn ω)
    (z : ℤ) (s : ℕ) (short : s ≤ R) :
    pinchedNativeReferenceBits hL d (by omega) hu hv same W z +
      pinchedNativeReferenceBits hL d (by omega) hu hv same W (z+(s : ℤ)) =
    walkBits (pinchedNativeReferenceWindowWord hL d (by omega) hu hv same W
      (chamberIntegerResidue L z) (chamberIntegerResidue L (z+(s : ℤ)))) := by
  let k : Fin L := (z : Fin L)
  let k' : Fin L := ((k.val+s : ℕ) : Fin L)
  let j := pinchedAxialIndex (R := R) hn k
  let J := pinchedAxialIndex (R := R) hn k'
  let b := pinchedNativeReferenceStepBits hL d (show 2*R+1<L by omega) hv W
  let p := pinchedNativeAnchorData hL d (show 2*R+1<L by omega) hu hv same W k
  let q := pinchedNativeAnchorData hL d (show 2*R+1<L by omega) hu hv same W k'
  let rr := pinchedNativeReferenceWindowWord hL d (show 2*R+1<L by omega) hu hv same W k k'
  have bitsSame (eq : J=j) : walkBits rr = walkBits p.front + walkBits q.front := by
    change walkBits (if J=j then p.front.reverse++q.front else _) = _
    rw [ite_eq_left eq,walkBits_append,walkBits_reverse]
  have bitsNext (ne : J≠j) : walkBits rr = b j+walkBits p.front+walkBits q.front := by
    let cut := pinchedNativeBond hL d (show 2*R+1<L by omega) u v hv (.inl j)
    change walkBits (if J=j then p.front.reverse++q.front else p.back++cut::q.front) = _
    rw [ite_eq_right ne,walkBits_append,walkBits_cons]
    change _ = (walkBits (pinchedNativeReferenceBlock hL d (by omega) hv W j)+edgeBits {cut})+
      walkBits p.front+walkBits q.front
    have split : walkBits (pinchedNativeReferenceBlock hL d (by omega) hv W j) =
        walkBits p.front + walkBits p.back := (congrArg walkBits p.split).trans (walkBits_append _ _)
    rw [split]
    symm
    calc
      _ = (walkBits p.front+walkBits p.front)+(walkBits p.back+(edgeBits {cut}+walkBits q.front)) := by abel
      _ = _ := by rw [ZModModule.add_self,zero_add]
  have pinchedCases := pinchedAxialIndex_nearby_cases hn (show R<L by omega) k s short
  change (k.val+s<L ∧ (J=j ∨ J.val=j.val+1)) ∨
    (L≤k.val+s ∧ j=pinchedLast hn ∧ J=pinchedFirst hn) at pinchedCases
  have residue : chamberIntegerResidue L (z+(s : ℤ)) = k' := chamberFin_intCast_addNat z s
  simp only [pinchedNativeReferenceBits,residue,chamberIntegerPeriod_addNat z s (by omega : s < L)]
  change chamberPeriodicReference b (z/(L : ℤ)) j (walkBits p.front) +
    chamberPeriodicReference b (z/(L : ℤ)+(if k.val+s<L then 0 else 1)) J (walkBits q.front) = walkBits rr
  rcases pinchedCases with ⟨small,eq | next⟩ | ⟨wrap,last,first⟩
  · rw [ite_eq_left small,add_zero]
    have sameAnchor := congrArg (fun t => chamberPeriodicReference b (z/(L : ℤ)) t (walkBits q.front)) eq
    rw [sameAnchor]
    exact (chamberPeriodicReference_same_block b _ j _ _).trans (bitsSame eq).symm
  · have ne : J≠j := fun h => by have h' := congrArg Fin.val h; omega
    rw [ite_eq_left small,add_zero,chamberPeriodicReference_next_block b _ j J next]
    exact (bitsNext ne).symm
  · have count : 2 ≤ pinchedChamberCount L R := by
      change 2 ≤ L/(2*R+1)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have last' : j.val+1=pinchedChamberCount L R := by
      rw [last]
      change pinchedChamberCount L R-1+1=pinchedChamberCount L R
      omega
    have first' : J.val=0 := by rw [first]; rfl
    have ne : J≠j := fun h => by have h' := congrArg Fin.val h; omega
    rw [ite_eq_right (not_lt.mpr wrap),chamberPeriodicReference_wrap b _ j J last' first']
    exact (bitsNext ne).symm

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberPinchedReferenceBits

-- P1 SOURCE PaperA.RelayChamberPortMass block
/-
module

public import PaperA.RelayChamberAxialCut
public import PaperA.IsingXiFreeBoxSymmetries

/-! A free-chamber port delivers the axial-mass lower bound. Rotation
chooses the positive face and reflection keeps the transverse offset. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding

theorem freeLimit_axial_le_cube_power {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (r : ℕ)
    (contract : cubeCoefficient x r < 1) (n : ℕ) :
    freeLimitCorrelation x (latticeAxisPoint 0 (n : ℤ)) ≤ (cubeCoefficient x r)^(n/(r+1)) := by
  let z := latticeAxisPoint 0 (n : ℤ)
  unfold freeLimitCorrelation freeLimitPair
  apply ciSup_le
  intro q
  have origin : InFreeCube q (0 : LatticeVertex) := by intro j; simp
  by_cases inside : InFreeCube q z
  · have hc : vertexOfLatticePoint origin = center q := by
      apply cubeLatticePoint_injective q
      rw [cubeLatticePoint_vertexOfLatticePoint,cubeLatticePoint_center]
    rw [freeVolumePair_eq origin inside,hc]
    let L := max (4*q+5) (4*(4*r+1)+4)
    have hL : 5 ≤ L := (by omega : 5 ≤ 4*q+5).trans (le_max_left _ _)
    let _ : NeZero L := ⟨by omega⟩
    have room : 4*q+4 ≤ L := (by omega : 4*q+4 ≤ 4*q+5).trans (le_max_left _ _)
    have hbox : 2*q+1 ≤ L := by omega
    let i := boxEmbedding hL hbox
    let u := i.vertex (center q)
    let v := i.vertex (vertexOfLatticePoint inside)
    have sum : Torus.distance u v = n :=
      (distance_center_box_embedding room hbox _).trans (radialDistance_vertexOf_axis q n 0 inside)
    have other (d : Axis) (hd : d ≠ 0) : coordDistance (u d) (v d) = 0 := by
      have h := congrFun (cubeLatticePoint_vertexOfLatticePoint inside) d
      change ((vertexOfLatticePoint inside d).val : ℤ) - q = z d at h
      have zd : z d = 0 := by
        change Function.update (0 : LatticeVertex) (0 : Axis) (n : ℤ) d = 0
        simp [Function.update_of_ne hd]
      rw [zd] at h
      have eq : center q d = vertexOfLatticePoint inside d := by
        apply Fin.ext
        change q = (vertexOfLatticePoint inside d).val
        omega
      change coordDistance ((center q d).castLE hbox) ((vertexOfLatticePoint inside d).castLE hbox) = 0
      rw [eq,coordDistance_self]
    have axial : coordDistance (u 0) (v 0) = n := by
      rw [Torus.distance, Finset.sum_eq_single (0 : Axis)] at sum
      · exact sum
      · exact fun d _ hd => other d hd
      · simp
    have h := torus_axial_correlation_le_cube_power hx hx₁ r contract hL (le_max_right _ _) 0 u v
    exact (sourceCorrelation_le_embedding i (fun _ => x) (fun _ => ⟨hx.le,hx₁⟩) _ _).trans
      (by simpa only [axial] using h)
  · unfold freeVolumePair
    rw [dite_eq_right (fun h => inside h.2)]
    exact pow_nonneg (cube_coefficient_pos hx hx₁ r).le _

theorem nativeAxialMass_nonnegative {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    0 ≤ nativeAxialMass hx hx₁ := by
  let D := nativeFreeAxialData hx hx₁
  unfold nativeAxialMass axialMass
  apply le_csInf
  · exact ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩
  · rintro _ ⟨n,_,rfl⟩
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (D.g_pos n).le (D.g_le_one n))) (by positivity)

/-- The exact outgoing sum at radius r is at least e^{-m(r+1)},
where m is the canonical axial inverse length on the free lattice. -/
theorem cube_coefficient_ge_native_mass {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (r : ℕ) :
    Real.exp (-(nativeAxialMass hx hx₁ * (r+1 : ℕ))) ≤ cubeCoefficient x r := by
  let α := cubeCoefficient x r
  let D := nativeFreeAxialData hx hx₁
  let k := r+1
  have kn : 0 < k := by dsimp [k]; omega
  have kr : 0 < (k : ℝ) := by exact_mod_cast kn
  have hα : 0 < α := cube_coefficient_pos hx hx₁ r
  by_cases contract : α < 1
  · have lower (n b : ℕ) : (D.g n)^b ≤ D.g (b*n) := by
      induction b with
      | zero =>
        simp only [pow_zero,zero_mul]
        change 1 ≤ freeLimitCorrelation x (latticeAxisPoint 0 0)
        have eq : latticeAxisPoint 0 0 = 0 := by simp [latticeAxisPoint]
        rw [eq,freeLimitCorrelation_origin hx.le hx₁]
      | succ b ih =>
        rw [pow_succ,Nat.succ_mul]
        exact (mul_le_mul_of_nonneg_right ih (D.g_pos n).le).trans (D.association _ _)
    have slope : -Real.log α/(k : ℝ) ≤ nativeAxialMass hx hx₁ := by
      unfold nativeAxialMass axialMass
      apply le_csInf
      · exact ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩
      · rintro _ ⟨n,hn,rfl⟩
        have np : 0 < n := hn
        have nr : 0 < (n : ℝ) := by exact_mod_cast np
        have up : D.g (k*n) ≤ α^n := by
          have h := freeLimit_axial_le_cube_power hx hx₁ r contract (k*n)
          change D.g (k*n) ≤ α^((k*n)/k) at h
          have count : (k*n)/k = n := by
            rw [Nat.mul_comm k n, Nat.mul_div_left n kn]
          rwa [count] at h
        have compare := Real.log_le_log (pow_pos (D.g_pos n) k) ((lower n k).trans up)
        rw [Real.log_pow,Real.log_pow] at compare
        change -Real.log α/(k : ℝ) ≤ -Real.log (D.g n)/(n : ℝ)
        apply (div_le_div_iff₀ kr nr).mpr
        linarith only [compare]
    change Real.exp (-(nativeAxialMass hx hx₁ * (k : ℝ))) ≤ α
    rw [← Real.exp_log hα]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ kr).mp slope
    change -(nativeAxialMass hx hx₁ * (k : ℝ)) ≤ _
    linarith only [h]
  · have m := nativeAxialMass_nonnegative hx hx₁
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg m kr.le))).trans (le_of_not_gt contract)

end
end PaperA.Ising.Xi


-/
-- P1 END PaperA.RelayChamberPortMass

-- P1 SOURCE PaperA.RelayChamberPorts block
/-
module

public import PaperA.RelayChamberPortMass

/-! Appendix O's pair of opposite free-cube ports with a common transverse
offset, and their connection probabilities in the free FK law. -/

@[expose] public section
namespace PaperA.Ising.Xi
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Ising.StaticWinding

/-- A lower bound on each free-chamber port connection in dimension four. -/
def chamberPortFloor {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (r : ℕ) : ℝ :=
  Real.exp (-(nativeAxialMass hx hx₁ * (r+1 : ℕ))) / (8 * (2*(r : ℝ)+1)^3)

theorem chamberPortFloor_pos {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (r : ℕ) :
    0 < chamberPortFloor hx hx₁ r :=
  div_pos (Real.exp_pos _) (by positivity)

private theorem flip_chamber_center (r : ℕ) (b : Axis → Bool) :
    flipVertex b (center r) = center r := by
  funext j
  apply Fin.ext
  simp only [flipVertex_val, center]
  split <;> omega

private theorem exists_exit_correlation_ge_portFloor {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (r : ℕ) :
    ∃ a : CubeExit r, chamberPortFloor hx hx₁ r ≤ cubeCorrelation x r (center r) a.2.2.val := by
  by_contra! h
  let g (a : CubeExit r) := cubeCorrelation x r (center r) a.2.2.val
  let q := chamberPortFloor hx hx₁ r
  have nonempty : (Finset.univ : Finset (CubeExit r)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, cubeExit_card]
    positivity
  have sum : cubeCoefficient x r < ∑ _a : CubeExit r, q := by
    unfold cubeCoefficient
    apply Finset.sum_lt_sum_of_nonempty nonempty
    intro a _
    have hg : 0 ≤ g a := sourceCorrelation_nonneg _ _ (fun _ => hx.le) _ _
    exact (mul_le_of_le_one_left hg hx₁).trans_lt (h a)
  have eq : (∑ _a : CubeExit r, q) = Real.exp (-(nativeAxialMass hx hx₁ * (r+1 : ℕ))) := by
    simp only [Finset.sum_const, Finset.card_univ, cubeExit_card, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one, q, chamberPortFloor]
    have positive : (0 : ℝ) < 8 * (2*(r : ℝ)+1)^3 := by positivity
    field_simp
  exact (not_lt_of_ge (cube_coefficient_ge_native_mass hx hx₁ r)) (sum.trans_eq eq)

theorem exists_free_chamber_port_pair {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (r : ℕ) (d : Axis) :
    ∃ u v : BoxVertex r, (u d).val = 0 ∧ (v d).val = 2*r ∧
      (∀ j, j ≠ d → u j = v j) ∧
      chamberPortFloor hx hx₁ r ≤ cubeCorrelation x r (center r) u ∧
      chamberPortFloor hx hx₁ r ≤ cubeCorrelation x r (center r) v := by
  obtain ⟨a, lower⟩ := exists_exit_correlation_ge_portFloor hx hx₁ r
  let b (j : Axis) : Bool := decide (j = a.1) && !a.2.1
  let t := flipVertex b a.2.2.val
  have face : (t a.1).val = 2*r := by
    have h := a.2.2.property
    cases hp : a.2.1 <;> simp [t, b, hp] at h ⊢
    · simp [h]
    · exact h
  have at_t : chamberPortFloor hx hx₁ r ≤ cubeCorrelation x r (center r) t := by
    have h := cubeCorrelation_relabel x r (flipBox r b) (center r) a.2.2.val
    change cubeCorrelation x r (flipVertex b (center r)) t = _ at h
    rw [flip_chamber_center] at h
    rwa [h]
  let p := Equiv.swap a.1 d
  let v := permBoxVertex r p t
  have plus : (v d).val = 2*r := by simpa [v, p, Equiv.symm_swap, Equiv.swap_apply_right] using face
  have at_v : chamberPortFloor hx hx₁ r ≤ cubeCorrelation x r (center r) v := by
    have h := cubeCorrelation_relabel x r (permBox r p) (center r) t
    change cubeCorrelation x r (permBoxVertex r p (center r)) v = _ at h
    rw [show permBoxVertex r p (center r) = center r from rfl] at h
    rwa [h]
  let c (j : Axis) : Bool := decide (j = d)
  let u := flipVertex c v
  refine ⟨u, v, ?_, plus, ?_, ?_, at_v⟩
  · simp [u, c, plus]
  · intro j hj
    apply Fin.ext
    simp [u, c, hj]
  · have h := cubeCorrelation_relabel x r (flipBox r c) (center r) v
    change cubeCorrelation x r (flipVertex c (center r)) u = _ at h
    rw [flip_chamber_center] at h
    rwa [h]

theorem exists_fk_chamber_port_pair {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (r : ℕ) (d : Axis) :
    ∃ u v : BoxVertex r, (u d).val = 0 ∧ (v d).val = 2*r ∧
      (∀ j, j ≠ d → u j = v j) ∧
      chamberPortFloor hx hx₁ r ≤ graphEvent (boxGraph r) (bondFromActivity (fun _ => x))
        (fun ω => Reach (boxGraph r) ω (center r) u) ∧
      chamberPortFloor hx hx₁ r ≤ graphEvent (boxGraph r) (bondFromActivity (fun _ => x))
        (fun ω => Reach (boxGraph r) ω (center r) v) := by
  obtain ⟨u, v, hu, hv, offset, left, right⟩ := exists_free_chamber_port_pair hx hx₁ r d
  refine ⟨u, v, hu, hv, offset, ?_, ?_⟩
  · rw [← sourceCorrelation_eq_fk_connected _ _ (fun _ => ⟨hx.le, hx₁⟩)]
    exact left
  · rw [← sourceCorrelation_eq_fk_connected _ _ (fun _ => ⟨hx.le, hx₁⟩)]
    exact right

end
end PaperA.Ising.Xi
-/
-- P1 END PaperA.RelayChamberPorts

-- P1 SOURCE PaperA.RelayChamberProduct block
/-
module

public import PaperA.FKMarginal
public import Mathlib.Tactic

/-! Fixing the single-edge cuts leaves a product of chamber Gibbs laws
with the cut incidence subtracted from each chamber's sources. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators

variable {I C : Type*} {V E : I → Type*}
variable [Fintype I] [Fintype C] [∀ i, Fintype (E i)]

def chamberAssembly (G : ∀ i, Graph (V i) (E i)) (cuts : C → (Sigma V × Sigma V)) :
    Graph (Sigma V) (C ⊕ Sigma E) where
  src := Sum.elim (fun c => (cuts c).1) (fun e => ⟨e.1,(G e.1).src e.2⟩)
  dst := Sum.elim (fun c => (cuts c).2) (fun e => ⟨e.1,(G e.1).dst e.2⟩)

def chamberChain (cutBits : Bits C) (chunks : ∀ i, Bits (E i)) : Bits (C ⊕ Sigma E) :=
  Sum.elim cutBits (fun e => chunks e.1 e.2)

def chamberCutContribution (cuts : C → (Sigma V × Sigma V)) (cutBits : Bits C) (v : Sigma V) : Bit :=
  ∑ e, ((if v = (cuts e).1 then 1 else 0) + (if v = (cuts e).2 then 1 else 0)) * cutBits e

theorem chamber_assembly_boundary (G : ∀ i, Graph (V i) (E i))
    (cuts : C → (Sigma V × Sigma V)) (cutBits : Bits C)
    (chunks : ∀ i, Bits (E i)) (i : I) (v : V i) :
    (incident (chamberAssembly G cuts)).mulVecLin (chamberChain cutBits chunks) ⟨i,v⟩ =
      chamberCutContribution cuts cutBits ⟨i,v⟩ + (incident (G i)).mulVecLin (chunks i) v := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_sigma,
    incident,chamberAssembly,chamberChain,Sum.elim_inl,Sum.elim_inr,chamberCutContribution]
  congr 1
  · apply Finset.sum_congr (by ext e; simp)
    intro e _
    by_cases hSrc : (⟨i,v⟩ : Sigma V) = (cuts e).1 <;>
      by_cases hDst : (⟨i,v⟩ : Sigma V) = (cuts e).2 <;> simp [hSrc,hDst]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have neq (u : V j) : (⟨i,v⟩ : Sigma V) ≠ ⟨j,u⟩ :=
        fun h => hj (congrArg Sigma.fst h).symm
      simp [neq]
    · simp

def shiftedChamberSource (cuts : C → (Sigma V × Sigma V)) (cutBits : Bits C)
    (source : Bits (Sigma V)) (i : I) : Bits (V i) :=
  fun v => source ⟨i,v⟩ - chamberCutContribution cuts cutBits ⟨i,v⟩

theorem chamber_assembly_sources_iff (G : ∀ i, Graph (V i) (E i))
    (cuts : C → (Sigma V × Sigma V)) (cutBits : Bits C) (chunks : ∀ i, Bits (E i))
    (source : Bits (Sigma V)) :
    (incident (chamberAssembly G cuts)).mulVecLin (chamberChain cutBits chunks) = source ↔
      ∀ i, (incident (G i)).mulVecLin (chunks i) = shiftedChamberSource cuts cutBits source i := by
  constructor
  · intro h i
    funext v
    have atVertex := congrFun h (⟨i,v⟩ : Sigma V)
    rw [chamber_assembly_boundary] at atVertex
    change _ = _ - _
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans atVertex))
  · intro h
    funext z
    obtain ⟨i,v⟩ := z
    rw [chamber_assembly_boundary, h i]
    unfold shiftedChamberSource
    abel

theorem chamber_assembly_gibbsWeight (w : ℝ) (cutBits : Bits C) (chunks : ∀ i, Bits (E i)) :
    gibbsWeight (fun _ => w) (chamberChain cutBits chunks) =
      gibbsWeight (fun _ => w) cutBits * ∏ i, gibbsWeight (fun _ => w) (chunks i) := by
  simp only [gibbsWeight,chamberChain,Fintype.prod_sum_type,Fintype.prod_sigma,Sum.elim_inl,Sum.elim_inr]
  congr 1

def fixedSourceChamberWeight (G : Graph (V i) (E i)) (source : Bits (V i)) (w : ℝ)
    (s : Bits (E i)) : ℝ :=
  if (incident G).mulVecLin s = source then gibbsWeight (fun _ => w) s else 0

def chamberAssemblyWeight (G : ∀ i, Graph (V i) (E i)) (cuts : C → (Sigma V × Sigma V))
    (cutBits : Bits C) (source : Bits (Sigma V)) (w : ℝ) (chunks : ∀ i, Bits (E i)) : ℝ :=
  if (incident (chamberAssembly G cuts)).mulVecLin (chamberChain cutBits chunks) = source then
    gibbsWeight (fun _ => w) (chamberChain cutBits chunks) else 0

theorem chamberAssemblyWeight_eq_product (G : ∀ i, Graph (V i) (E i))
    (cuts : C → (Sigma V × Sigma V)) (cutBits : Bits C) (source : Bits (Sigma V))
    (w : ℝ) (chunks : ∀ i, Bits (E i)) :
    chamberAssemblyWeight G cuts cutBits source w chunks =
      gibbsWeight (fun _ => w) cutBits *
        ∏ i, fixedSourceChamberWeight (G i) (shiftedChamberSource cuts cutBits source i) w (chunks i) := by
  unfold chamberAssemblyWeight
  by_cases h : (incident (chamberAssembly G cuts)).mulVecLin (chamberChain cutBits chunks) = source
  · rw [ite_eq_left h,chamber_assembly_gibbsWeight]
    simp only [fixedSourceChamberWeight,
      (chamber_assembly_sources_iff G cuts cutBits chunks source).mp h,ite_true]
  · rw [ite_eq_right h]
    have someBad := not_forall.mp (fun hAll => h ((chamber_assembly_sources_iff G cuts cutBits chunks source).mpr hAll))
    obtain ⟨i,hi⟩ := someBad
    have zero : (∏ j, fixedSourceChamberWeight (G j) (shiftedChamberSource cuts cutBits source j) w (chunks j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by unfold fixedSourceChamberWeight; rw [ite_eq_right hi])
    rw [zero,mul_zero]

/-- At fixed cut values, the normalized chamber law is exactly the
product of the local laws with the shifted sources. -/
theorem chamber_source_gibbs_factors (G : ∀ i, Graph (V i) (E i))
    (cuts : C → (Sigma V × Sigma V)) (cutBits : Bits C) (source : Bits (Sigma V))
    (w : ℝ) (chunks : ∀ i, Bits (E i)) :
    let localWeight (i : I) (s : Bits (E i)) :=
      fixedSourceChamberWeight (G i) (shiftedChamberSource cuts cutBits source i) w s
    chamberAssemblyWeight G cuts cutBits source w chunks /
        (∑ parts : ∀ i, Bits (E i), chamberAssemblyWeight G cuts cutBits source w parts) =
      ∏ i, localWeight i (chunks i) / (∑ s : Bits (E i), localWeight i s) := by
  intro weight
  have mass (parts : ∀ i, Bits (E i)) :
      chamberAssemblyWeight G cuts cutBits source w parts =
        gibbsWeight (fun _ => w) cutBits * ∏ i, weight i (parts i) :=
    chamberAssemblyWeight_eq_product G cuts cutBits source w parts
  simp_rw [mass]
  rw [← Finset.mul_sum,← Fintype.prod_sum,Finset.prod_div_distrib]
  have pos : 0 < gibbsWeight (fun _ => w) cutBits := by
    unfold gibbsWeight
    apply Finset.prod_pos
    intro e _
    split <;> positivity
  exact mul_div_mul_left _ _ pos.ne'

end
end PaperA.FK



-/
-- P1 END PaperA.RelayChamberProduct

-- P1 SOURCE PaperA.RelayChamberRootedPieces block
/-
module

public import PaperA.RelayChamberSliceCut
public import PaperA.IsingStaticCoverSection

/-! Attach the cut endpoints to a common slice root. The binary
attachment chains telescope, while the axial integer winding is
unchanged. The attachments and a uniform length bound are explicit. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay

variable {L : ℕ} [NeZero L]

structure ChamberSliceRootPaths (A : Finset (Bond L)) (U : Set (Vertex L)) (d : Axis) (root : Vertex L) (S : ℕ) where
  word : {u : Vertex L // u d = 0 ∧ u ∈ U} → List (Bond L)
  wind : {u : Vertex L // u d = 0 ∧ u ∈ U} → Axis → ℤ
  route : ∀ u, SheetBondWalk A root u.val (word u) (wind u)
  axial : ∀ u, wind u d = 0
  short : ∀ u, (word u).length ≤ S

structure ChamberRootedPiece (A : Finset (Bond L)) (d : Axis) (root : Vertex L) where
  word : List (Bond L)
  wind : Axis → ℤ
  walk : SheetBondWalk A root root word wind
  axial : wind d = -1 ∨ wind d = 0 ∨ wind d = 1

private theorem chamberSliceWalk_start_inside {A : Finset (Bond L)} {U : Set (Vertex L)}
    (inside : ∀ e ∈ A, (graph L).src e ∈ U ∧ (graph L).dst e ∈ U)
    {u v : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ}
    (p : SheetBondWalk A u v word δ) (nonempty : word ≠ []) : u ∈ U := by
  cases p with
  | nil => exact (nonempty rfl).elim
  | cons mem ends _ =>
    rcases ends with ⟨eq,_⟩ | ⟨_,eq⟩
    · exact eq ▸ (inside _ mem).1
    · exact eq ▸ (inside _ mem).2

theorem chamberSliceCut_rooted (hL : 5 ≤ L) {A : Finset (Bond L)} {U : Set (Vertex L)}
    {d : Axis} {root : Vertex L} {S : ℕ} (paths : ChamberSliceRootPaths A U d root S)
    (inside : ∀ e ∈ A, (graph L).src e ∈ U ∧ (graph L).dst e ∈ U)
    {u v : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ} (cut : ChamberSliceCut A d u v word δ)
    (atStart : u d = 0 ∧ u ∈ U) (atEnd : v d = 0 ∧ v ∈ U) :
    ∃ jobs : List (ChamberRootedPiece A d root),
      (jobs.map (fun p => walkBits p.word)).sum =
        walkBits (paths.word ⟨u,atStart⟩) + walkBits word + walkBits (paths.word ⟨v,atEnd⟩) ∧
      (jobs.map (fun p => p.wind d)).sum = δ d ∧
      (jobs.map (fun p => p.word.length)).sum ≤ word.length + jobs.length*(2*S) := by
  induction cut with
  | nil u_zero =>
    refine ⟨[],?_,rfl,by simp⟩
    simp [walkBits,ZModModule.add_self]
  | @cons u z v a b α β uz zz ha seg tail ih =>
    have mid : z d = 0 ∧ z ∈ U := ⟨zz,
      chamberSliceWalk_start_inside inside (seg.to_walk.reverse hL) (by simpa using ha)⟩
    obtain ⟨jobs,bits,wind,len⟩ := ih mid atEnd
    let g₀ := paths.word ⟨u,atStart⟩
    let g₁ := paths.word ⟨z,mid⟩
    let γ₀ := paths.wind ⟨u,atStart⟩
    let γ₁ := paths.wind ⟨z,mid⟩
    have δ₀ : (γ₀+α+-γ₁) d = α d := by
      simp [γ₀,γ₁,paths.axial]
    let job : ChamberRootedPiece A d root := ⟨g₀++a++g₁.reverse,γ₀+α+-γ₁,
      ((paths.route ⟨u,atStart⟩).append seg.to_walk).append ((paths.route ⟨z,mid⟩).reverse hL),
      δ₀ ▸ seg.wind_cases hL uz zz⟩
    refine ⟨job::jobs,?_,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,job,walkBits_append,walkBits_reverse,bits]
      change (walkBits g₀ + walkBits a + walkBits g₁) +
        (walkBits g₁ + walkBits b + walkBits (paths.word ⟨v,atEnd⟩)) = _
      calc
        _ = (walkBits g₀ + walkBits a + (walkBits g₁ + walkBits g₁)) +
            (walkBits b + walkBits (paths.word ⟨v,atEnd⟩)) := by abel
        _ = _ := by rw [ZModModule.add_self,add_zero]; abel
    · simp only [List.map_cons,List.sum_cons,job,δ₀,wind,Pi.add_apply]
    · have h₀ : g₀.length ≤ S := paths.short ⟨u,atStart⟩
      have h₁ : g₁.length ≤ S := paths.short ⟨z,mid⟩
      simp only [List.map_cons,List.sum_cons,job,List.length_append,List.length_reverse,
        List.length_cons]
      rw [show (jobs.length+1)*(2*S) = jobs.length*(2*S)+2*S by rw [Nat.add_mul,one_mul]]
      omega

private theorem chamberRootedPiece_countP_bit {A : Finset (Bond L)} {d : Axis} {root : Vertex L}
    (jobs : List (ChamberRootedPiece A d root)) :
    ((jobs.countP (fun p => p.wind d ≠ 0) : ℕ) : Bit) = ((jobs.map (fun p => p.wind d)).sum : ℤ) := by
  induction jobs with
  | nil => simp
  | cons p jobs ih =>
    by_cases zero : p.wind d = 0
    · have dec : decide (p.wind d ≠ 0) = false := by simp [zero]
      rw [List.countP_cons,dec]
      simpa only [zero,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,
        Int.cast_add,Int.cast_zero,zero_add,Nat.add_zero] using ih
    · have one : (p.wind d : Bit) = 1 := by
        rcases p.axial with negative | eq | positive
        · rw [negative,Int.cast_neg,Int.cast_one,ZModModule.neg_eq_self]
        · exact (zero eq).elim
        · rw [positive,Int.cast_one]
      have dec : decide (p.wind d ≠ 0) = true := decide_eq_true zero
      rw [List.countP_cons,dec]
      simp only [ite_true,List.map_cons,List.sum_cons,Int.cast_add,one,Nat.cast_add,Nat.cast_one,ih]
      ac_rfl

theorem chamberSliceCut_rooted_even (hL : 5 ≤ L) {A : Finset (Bond L)} {U : Set (Vertex L)}
    {d : Axis} {root : Vertex L} {S : ℕ} (paths : ChamberSliceRootPaths A U d root S)
    (inside : ∀ e ∈ A, (graph L).src e ∈ U ∧ (graph L).dst e ∈ U)
    {u : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ}
    (cut : ChamberSliceCut A d u u word δ) (atSlice : u d = 0 ∧ u ∈ U) (evenWind : (δ d : Bit) = 0) :
    ∃ jobs : List (ChamberRootedPiece A d root),
      (jobs.map (fun p => walkBits p.word)).sum = walkBits word ∧
      Even (jobs.countP (fun p => p.wind d ≠ 0)) ∧
      (jobs.map (fun p => p.word.length)).sum ≤ word.length + jobs.length*(2*S) := by
  obtain ⟨jobs,bits,wind,len⟩ := chamberSliceCut_rooted hL paths inside cut atSlice atSlice
  refine ⟨jobs,?_,?_,len⟩
  · rw [bits,add_comm (walkBits (paths.word ⟨u,atSlice⟩)),add_assoc,ZModModule.add_self,add_zero]
  · rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff, chamberRootedPiece_countP_bit jobs,wind]
    exact evenWind

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberRootedPieces

-- P1 SOURCE PaperA.RelayChamberShortWalks block
/-
module

public import PaperA.RelayIntegerClosedWalk
public import PaperA.IsingSourcePaths

/-! Ordered physical walks chosen in finite supports. Short coordinate
connectors can use a simple walk through their already constructed edge set. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Relay

private theorem chamberSimplePath_short_bondWalk {V E : Type*} {G : Graph V E}
    {u v : V} {A : Finset E} {W : Finset V} (path : SimplePath G u v A W) :
    ∃ word, BondWalk G u v word ∧ (∀ e ∈ word, e ∈ A) ∧ word.length = A.card := by
  induction path with
  | nil u => exact ⟨[], .nil u, by simp, by simp⟩
  | @cons u z v e A W ends _ fresh tail ih =>
    obtain ⟨word,walk,mem,len⟩ := ih
    refine ⟨e::word,.cons ends walk,?_,?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem f hf)
    · rw [List.length_cons,len,Finset.card_insert_of_notMem fresh]

theorem chamberReach_short_bondWalk {V E : Type*} [Fintype V] {G : Graph V E}
    {u v : V} {A : Finset E} (reach : Reach G A u v) :
    ∃ word, BondWalk G u v word ∧ (∀ e ∈ word, e ∈ A) ∧ word.length ≤ A.card := by
  obtain ⟨S,_,sub,path⟩ := reach.exists_simplePath
  obtain ⟨word,walk,mem,len⟩ := chamberSimplePath_short_bondWalk path
  exact ⟨word,walk,fun e he => sub (mem e he),len ▸ Finset.card_le_card sub⟩

variable {L : ℕ} [NeZero L]

theorem chamberSheetBondWalk_mono {A B : Finset (Bond L)} (sub : A ⊆ B)
    {u v : Vertex L} {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v word δ) :
    SheetBondWalk B u v word δ := by
  induction walk with
  | nil u => exact .nil u
  | cons mem ends _ ih => exact .cons (sub mem) ends ih

theorem chamberSheetBondWalk_to_bondWalk {A : Finset (Bond L)} {u v : Vertex L}
    {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v word δ) :
    BondWalk (graph L) u v word := by
  induction walk with
  | nil u => exact .nil u
  | cons _ ends _ ih => exact .cons ends ih

theorem chamberSheetBondWalk_bonds_mem {A : Finset (Bond L)} {u v : Vertex L}
    {word : List (Bond L)} {δ : Axis → ℤ} (walk : SheetBondWalk A u v word δ) :
    ∀ e ∈ word, e ∈ A := by
  induction walk with
  | nil u => simp
  | cons mem _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact mem
    · exact ih e he

theorem chamberOrientedStep_bounds (e : Bond L) (u : Vertex L) (i : Axis) :
    -1 ≤ orientedIntegerBondStep e u i ∧ orientedIntegerBondStep e u i ≤ 1 := by
  unfold orientedIntegerBondStep
  split <;> (try split) <;> norm_num

theorem chamberSheetJump_three_values (e : Bond L) (u : Vertex L) (i : Axis) :
    bondSheetJump e u i = -1 ∨ bondSheetJump e u i = 0 ∨ bondSheetJump e u i = 1 := by
  unfold bondSheetJump positiveSheetJump
  split <;> simp only [Pi.neg_apply] <;> split <;> norm_num

theorem chamberSheetJump_zero_same_coordinate (hL : 5 ≤ L) {e : Bond L} {u v : Vertex L}
    (ends : OrientedEnds (graph L) e u v) (i : Axis) (same : u i = v i) : bondSheetJump e u i = 0 := by
  have step := bondSheetJump_signed_step hL ends i
  simp only [same,sub_self,zero_add] at step
  have cap := chamberOrientedStep_bounds e u i
  rcases chamberSheetJump_three_values e u i with neg | zero | pos
  · rw [neg,mul_neg_one] at step
    omega
  · exact zero
  · rw [pos,mul_one] at step
    omega

theorem chamberSheetBondWalk_constant_axis (hL : 5 ≤ L) {A : Finset (Bond L)} {u v : Vertex L}
    {word : List (Bond L)} {δ : Axis → ℤ} (p : SheetBondWalk A u v word δ) (i : Axis)
    (same : ∀ e ∈ A, (graph L).src e i = (graph L).dst e i) : δ i = 0 := by
  induction p with
  | nil u => rfl
  | @cons u z v e word δ mem ends tail ih =>
    have eq : u i = z i := by
      have h := same e mem
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩
      · simpa only [a,b] using h
      · simpa only [a,b] using h.symm
    rw [Pi.add_apply, chamberSheetJump_zero_same_coordinate hL ends i eq,ih,add_zero]

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberShortWalks

-- P1 SOURCE PaperA.RelayChamberSourceLaw block
/-
module

public import PaperA.FKAffineMarginal
public import PaperA.RelayTubeProbability
public import PaperA.IsingSourcePaths

/-! The chamber support marginal at fixed sources is the ordinary free
FK law conditioned on the increasing compatibility event. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
open PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

def chamberSourceCompatible (G : Graph V E) (b : Bits E) (ω : Finset E) : Prop :=
  affineAdmissible (cycles G Finset.univ).subtype b ω

def chamberSourceJoint (G : Graph V E) (b : Bits E) (w : ℝ)
    (s : cycles G Finset.univ) (ω : Finset E) : ℝ :=
  affineJoint (Real.exp (-w)) (fun s : cycles G Finset.univ =>
    affineSyndromeSupport (b+s.val)) s ω

def chamberSourceEventMass (G : Graph V E) (b : Bits E) (w : ℝ)
    (P : cycles G Finset.univ → Finset E → Prop) : ℝ :=
  ∑ ω : Finset E, ∑ s : cycles G Finset.univ, if P s ω then chamberSourceJoint G b w s ω else 0

omit [Fintype V] in
theorem chamberSourceCompatible_iff_boundary (G : Graph V E) (b : Bits E) (ω : Finset E) :
    chamberSourceCompatible G b ω ↔
      ∃ s ∈ openSpace ω, (incident G).mulVecLin s = (incident G).mulVecLin b := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨b+s.val,hs,?_⟩
    rw [map_add,show (incident G).mulVecLin s.val = 0 from s.property.1,add_zero]
  · rintro ⟨s,hs,h⟩
    have cyclic : s-b ∈ cycles G Finset.univ := by
      refine ⟨?_,fun e he => (he (Finset.mem_univ e)).elim⟩
      change (incident G).mulVecLin (s-b) = 0
      rw [map_sub,h,sub_self]
    exact ⟨⟨s-b,cyclic⟩,by
      change b+(s-b) ∈ openSpace ω
      simpa only [add_comm b,sub_add_cancel] using hs⟩

omit [Fintype V] in
theorem chamberSourceCompatible_mono (G : Graph V E) (b : Bits E) {ω η : Finset E}
    (h : ω ⊆ η) : chamberSourceCompatible G b ω → chamberSourceCompatible G b η :=
  affineAdmissible_mono (cycles G Finset.univ).subtype b h

omit [Fintype V] in
theorem chamberSourceJoint_nonneg (G : Graph V E) (b : Bits E) {w : ℝ} (hw : 0 ≤ w)
    (s : cycles G Finset.univ) (ω : Finset E) : 0 ≤ chamberSourceJoint G b w s ω := by
  have hx : 0 < Real.exp (-w) := Real.exp_pos _
  have hx1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  unfold chamberSourceJoint affineJoint coveringWeight
  apply div_nonneg
  · split
    · unfold bernoulliMass selected
      apply Finset.prod_nonneg
      intro e _
      split
      · exact hx.le
      · exact sub_nonneg.mpr hx1
    · exact le_rfl
  · exact (affinePartition_pos _ hx _).le

omit [Fintype V] in
theorem chamberSourceEventMass_mono (G : Graph V E) (b : Bits E) {w : ℝ} (hw : 0 ≤ w)
    {P Q : cycles G Finset.univ → Finset E → Prop} (h : ∀ s ω, P s ω → Q s ω) :
    chamberSourceEventMass G b w P ≤ chamberSourceEventMass G b w Q := by
  apply Finset.sum_le_sum
  intro ω _
  apply Finset.sum_le_sum
  intro s _
  by_cases hp : P s ω
  · simp only [hp,h s ω hp,ite_true,le_refl]
  · rw [ite_eq_right hp]
    split
    · exact chamberSourceJoint_nonneg G b hw s ω
    · exact le_rfl

omit [Fintype V] in
theorem chamberSourceEventMass_true (G : Graph V E) (b : Bits E) (w : ℝ) :
    chamberSourceEventMass G b w (fun _ _ => True) = 1 := by
  unfold chamberSourceEventMass
  simp only [ite_true,chamberSourceJoint]
  rw [Finset.sum_comm]
  exact affineJoint_sum _ (Real.exp_pos _) _

theorem chamberSource_support_marginal (G : Graph V E) (b : Bits E) {w : ℝ}
    (hw : 0 ≤ w) (ω : Finset E) :
    (∑ s : cycles G Finset.univ, chamberSourceJoint G b w s ω) =
      (if chamberSourceCompatible G b ω then graphLaw G (parameter (fun _ => w)) ω else 0) /
        graphEvent G (parameter (fun _ => w)) (chamberSourceCompatible G b) := by
  let D := (cycles G Finset.univ).subtype
  let h : cycles G Finset.univ →ₗ[Bit] Bit := 0
  have full : LinearMap.range D ≤ cycles G Finset.univ := by
    rintro _ ⟨s,rfl⟩
    exact s.property
  have ker : ∀ s : cycles G Finset.univ, h s = 0 ↔ s.val ∈ LinearMap.range D :=
    fun s => ⟨fun _ => ⟨s,rfl⟩,fun _ => rfl⟩
  have tilt (η : Finset E) : affineTilt G h D b η = if chamberSourceCompatible G b η then 1 else 0 := by
    have rank : affineWindRank G h η = 0 := by
      unfold affineWindRank h
      rw [LinearMap.zero_comp,LinearMap.range_zero,finrank_bot]
    unfold affineTilt
    rw [rank]
    simp only [pow_zero,inv_one]
    rfl
  change affineEdgeMarginal (Real.exp (-w)) D b ω = _
  rw [affineEdgeMarginal_eq_normalized_fk_tilt G h D full ker b w hw]
  simp_rw [tilt,mul_ite,mul_one,mul_zero]
  rfl

theorem chamberSource_support_event_ge_free (G : Graph V E) (b : Bits E) {w : ℝ} (hw : 0 < w)
    (W : Finset E → Prop) (increasing : ∀ ω η, ω ⊆ η → W ω → W η) :
    graphEvent G (parameter (fun _ => w)) W ≤ chamberSourceEventMass G b w (fun _ ω => W ω) := by
  let p : E → ℝ := parameter (fun _ => w)
  let A := chamberSourceCompatible G b
  have hp := parameter_mem (w := fun _ : E => w) (fun _ => hw.le)
  have pos : 0 < graphEvent G p A := by
    apply graphEvent_pos_of_univ G hp
    · intro e
      unfold parameter
      positivity
    · refine ⟨0,?_⟩
      intro e h
      exact (h (Finset.mem_univ e)).elim
  have joint : chamberSourceEventMass G b w (fun _ ω => W ω) =
      graphEvent G p (fun ω => A ω ∧ W ω) / graphEvent G p A := by
    unfold chamberSourceEventMass graphEvent
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : W ω
    · simp only [h,ite_true,and_true]
      exact chamberSource_support_marginal G b hw.le ω
    · simp [h]
  rw [joint]
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm]
  exact graphEvent_inter_ge_mul G hp A W (fun _ _ h => chamberSourceCompatible_mono G b h) increasing

end
end PaperA.FK



-/
-- P1 END PaperA.RelayChamberSourceLaw

-- P1 SOURCE PaperA.RelayChamberTemperatureComparison block
/-
module

public import PaperA.FKLaw
public import Mathlib.Tactic

/-! The finite-box FK likelihood-ratio comparison used in Appendix O.
A bound on the centered log-partition difference supplies the loss. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators

variable {V E : Type*} [Fintype E]

def naturalBondParameter (h : ℝ) : ℝ := Real.exp h / (1+Real.exp h)

def naturalGraphWeight (G : Graph V E) (h : ℝ) (ω : Finset E) : ℝ :=
  2 ^ clusters G ω * Real.exp (h * ω.card)

def naturalGraphPartition (G : Graph V E) (h : ℝ) : ℝ :=
  ∑ ω : Finset E, naturalGraphWeight G h ω

def naturalGraphLogPartition (G : Graph V E) (h : ℝ) : ℝ :=
  Real.log (naturalGraphPartition G h)

def naturalGraphEventWeight (G : Graph V E) (h : ℝ) (D : Finset E → Prop) : ℝ :=
  ∑ ω ∈ Finset.univ.filter D, naturalGraphWeight G h ω

omit [Fintype E] in
theorem naturalGraphWeight_pos (G : Graph V E) (h : ℝ) (ω : Finset E) :
    0 < naturalGraphWeight G h ω := by unfold naturalGraphWeight; positivity

theorem naturalGraphPartition_pos (G : Graph V E) (h : ℝ) :
    0 < naturalGraphPartition G h := by
  exact Finset.sum_pos (fun ω _ => naturalGraphWeight_pos G h ω) (Finset.univ_nonempty)

private theorem graphWeight_eq_natural (G : Graph V E) (h : ℝ) (ω : Finset E) :
    weight G (fun _ => naturalBondParameter h) ω =
      naturalGraphWeight G h ω / (1+Real.exp h)^(Fintype.card E) := by
  have d : 0 < 1+Real.exp h := by positivity
  have factor (e : E) : bondFactor (fun _ => naturalBondParameter h) ω e =
      (if e ∈ ω then Real.exp h else 1)/(1+Real.exp h) := by
    by_cases he : e ∈ ω
    · simp [bondFactor, naturalBondParameter, he]
    · simp only [bondFactor, naturalBondParameter, he, ite_false]
      field_simp
      ring
  have selected : (Finset.univ.filter (fun e => e ∈ ω)) = ω := by ext; simp
  unfold weight naturalGraphWeight
  simp_rw [factor]
  rw [Finset.prod_div_distrib, ← Finset.prod_filter, selected, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, ← Real.exp_nat_mul]
  rw [mul_comm (ω.card : ℝ), mul_div_assoc]

theorem graphEvent_eq_natural (G : Graph V E) (h : ℝ) (D : Finset E → Prop) :
    graphEvent G (fun _ => naturalBondParameter h) D =
      naturalGraphEventWeight G h D / naturalGraphPartition G h := by
  let d := (1+Real.exp h)^(Fintype.card E)
  have dp : 0 < d := by dsimp [d]; positivity
  have part : partition G (fun _ => naturalBondParameter h) = naturalGraphPartition G h / d := by
    unfold partition naturalGraphPartition
    simp_rw [graphWeight_eq_natural, Finset.sum_div]
    rfl
  have law (ω : Finset E) :
      graphLaw G (fun _ => naturalBondParameter h) ω = naturalGraphWeight G h ω / naturalGraphPartition G h := by
    unfold graphLaw
    rw [part, graphWeight_eq_natural]
    change (naturalGraphWeight G h ω / d) / (naturalGraphPartition G h / d) = _
    exact div_div_div_cancel_right₀ dp.ne' _ _
  simp_rw [graphEvent, law, naturalGraphEventWeight, Finset.sum_div, Finset.sum_filter]

omit [Fintype E] in
private theorem naturalGraphWeight_midpoint_sq (G : Graph V E) (h a : ℝ) (ω : Finset E) :
    naturalGraphWeight G (h-a) ω * naturalGraphWeight G (h+a) ω = naturalGraphWeight G h ω ^ 2 := by
  unfold naturalGraphWeight
  have exponent : (h-a)*(ω.card : ℝ) + (h+a)*(ω.card : ℝ) = 2*(h*(ω.card : ℝ)) := by ring
  rw [mul_mul_mul_comm, ← Real.exp_add, exponent, mul_pow, ← pow_two ((2 : ℝ) ^ clusters G ω)]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.exp_nat_mul]

private theorem naturalGraphEventWeight_cauchy (G : Graph V E) (h a : ℝ)
    (D : Finset E → Prop) :
    naturalGraphEventWeight G h D ^ 2 ≤
      naturalGraphEventWeight G (h-a) D * naturalGraphPartition G (h+a) := by
  let S : Finset (Finset E) := Finset.univ.filter D
  let f (ω : Finset E) := Real.sqrt (naturalGraphWeight G (h-a) ω)
  let g (ω : Finset E) := Real.sqrt (naturalGraphWeight G (h+a) ω)
  have mul_eq (ω : Finset E) : f ω * g ω = naturalGraphWeight G h ω := by
    unfold f g
    rw [← Real.sqrt_mul (naturalGraphWeight_pos G _ _).le, naturalGraphWeight_midpoint_sq,
      Real.sqrt_sq (naturalGraphWeight_pos G _ _).le]
  have f_sq (ω : Finset E) : f ω ^ 2 = naturalGraphWeight G (h-a) ω :=
    Real.sq_sqrt (naturalGraphWeight_pos G _ _).le
  have g_sq (ω : Finset E) : g ω ^ 2 = naturalGraphWeight G (h+a) ω :=
    Real.sq_sqrt (naturalGraphWeight_pos G _ _).le
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S f g
  simp only [mul_eq, f_sq, g_sq] at cs
  have sub : ∑ ω ∈ S, naturalGraphWeight G (h+a) ω ≤ naturalGraphPartition G (h+a) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ =>
      (naturalGraphWeight_pos G _ ω).le)
  have sign : 0 ≤ ∑ ω ∈ S, naturalGraphWeight G (h-a) ω :=
    Finset.sum_nonneg fun ω _ => (naturalGraphWeight_pos G _ ω).le
  exact cs.trans (mul_le_mul_of_nonneg_left sub sign)

/-- The exact finite FK temperature-transfer inequality for every event. -/
theorem graphEvent_natural_second_difference (G : Graph V E) (h a : ℝ) (D : Finset E → Prop) :
    graphEvent G (fun _ => naturalBondParameter h) D ^ 2 ≤
      graphEvent G (fun _ => naturalBondParameter (h-a)) D *
        Real.exp (naturalGraphLogPartition G (h+a) - 2*naturalGraphLogPartition G h +
          naturalGraphLogPartition G (h-a)) := by
  let z (u : ℝ) := naturalGraphPartition G u
  let e (u : ℝ) := naturalGraphEventWeight G u D
  have pos (u : ℝ) : 0 < z u := naturalGraphPartition_pos G u
  have factor : Real.exp (Real.log (z (h+a)) - 2*Real.log (z h) + Real.log (z (h-a))) =
      z (h+a)*z (h-a)/(z h)^2 := by
    rw [show 2*Real.log (z h) = Real.log (z h) + Real.log (z h) by ring, Real.exp_add, Real.exp_sub,
      Real.exp_add, Real.exp_log (pos (h+a)), Real.exp_log (pos h), Real.exp_log (pos (h-a))]
    ring
  rw [graphEvent_eq_natural, graphEvent_eq_natural]
  change (e h/z h)^2 ≤ e (h-a)/z (h-a) *
    Real.exp (Real.log (z (h+a)) - 2*Real.log (z h) + Real.log (z (h-a)))
  rw [factor, div_pow]
  rw [show e (h-a)/z (h-a) * (z (h+a)*z (h-a)/(z h)^2) =
    (e (h-a)*z (h+a))/(z h)^2 by field_simp [(pos (h-a)).ne']]
  exact div_le_div_of_nonneg_right (naturalGraphEventWeight_cauchy G h a D) (sq_nonneg _)

/-- A finite critical event floor transfers with the explicit centered
log-partition bound as a hypothesis. -/
theorem graphEvent_natural_transfer_of_cost (G : Graph V E) (h a C q : ℝ)
    (D : Finset E → Prop) (qnonneg : 0 ≤ q)
    (before : q ≤ graphEvent G (fun _ => naturalBondParameter h) D)
    (cost : naturalGraphLogPartition G (h+a) - 2*naturalGraphLogPartition G h +
      naturalGraphLogPartition G (h-a) ≤ C) :
    q^2 * Real.exp (-C) ≤ graphEvent G (fun _ => naturalBondParameter (h-a)) D := by
  let near := graphEvent G (fun _ => naturalBondParameter (h-a)) D
  have nn : 0 ≤ near := by
    rw [show near = _ from graphEvent_eq_natural G (h-a) D]
    exact div_nonneg (Finset.sum_nonneg fun ω _ => (naturalGraphWeight_pos G _ ω).le)
      (naturalGraphPartition_pos G _).le
  have hbound := (pow_le_pow_left₀ qnonneg before 2).trans (graphEvent_natural_second_difference G h a D)
  have qbound : q^2 ≤ near * Real.exp C :=
    hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr cost) nn)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos C)).mpr qbound

end
end PaperA.FK
-/
-- P1 END PaperA.RelayChamberTemperatureComparison

-- P1 SOURCE PaperA.RelayChamberTemperatureVariance block
/-
module

public import PaperA.RelayChamberTemperatureComparison
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The second log-partition derivative is the open-edge variance.
A uniform variance estimate gives the finite-box temperature transfer. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators

variable {V E : Type*} [Fintype E]

def naturalGraphMoment (G : Graph V E) (k : ℕ) (h : ℝ) : ℝ :=
  ∑ ω : Finset E, (ω.card : ℝ)^k * naturalGraphWeight G h ω

def naturalOpenEdgeMean (G : Graph V E) (h : ℝ) : ℝ :=
  naturalGraphMoment G 1 h / naturalGraphPartition G h

def naturalOpenEdgeVariance (G : Graph V E) (h : ℝ) : ℝ :=
  naturalGraphMoment G 2 h / naturalGraphPartition G h - (naturalOpenEdgeMean G h)^2

theorem naturalOpenEdgeVariance_eq_centered (G : Graph V E) (h : ℝ) :
    naturalOpenEdgeVariance G h = ∑ ω : Finset E,
      (naturalGraphWeight G h ω / naturalGraphPartition G h) *
        ((ω.card : ℝ) - naturalOpenEdgeMean G h)^2 := by
  let Z := naturalGraphPartition G h
  let m := naturalOpenEdgeMean G h
  have zp : 0 < Z := naturalGraphPartition_pos G h
  have moment₁ : naturalGraphMoment G 1 h = m*Z := by
    change naturalGraphMoment G 1 h = naturalGraphMoment G 1 h / Z * Z
    rw [div_mul_cancel₀ _ zp.ne']
  have eq (ω : Finset E) :
      (naturalGraphWeight G h ω / Z) * ((ω.card : ℝ)-m)^2 =
        ((ω.card : ℝ)^2*naturalGraphWeight G h ω -
          2*m*((ω.card : ℝ)^1*naturalGraphWeight G h ω) +
          m^2*naturalGraphWeight G h ω) / Z := by ring
  change naturalGraphMoment G 2 h / Z - m^2 =
    ∑ ω : Finset E, (naturalGraphWeight G h ω / Z) * ((ω.card : ℝ)-m)^2
  simp_rw [eq]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  change naturalGraphMoment G 2 h / Z - m^2 =
    (naturalGraphMoment G 2 h - (2*m)*naturalGraphMoment G 1 h + m^2*Z) / Z
  rw [moment₁]
  field_simp [zp.ne']
  ring

theorem hasDerivAt_naturalGraphMoment (G : Graph V E) (k : ℕ) (h : ℝ) :
    HasDerivAt (naturalGraphMoment G k) (naturalGraphMoment G (k+1) h) h := by
  have summand (ω : Finset E) :
      HasDerivAt (fun u : ℝ => (ω.card : ℝ)^k * naturalGraphWeight G u ω)
        ((ω.card : ℝ)^(k+1) * naturalGraphWeight G h ω) h := by
    have a : HasDerivAt (fun u : ℝ => u*(ω.card : ℝ)) (ω.card : ℝ) h := by
      simpa using (hasDerivAt_id h).mul_const (ω.card : ℝ)
    have b := (Real.hasDerivAt_exp (h*(ω.card : ℝ))).comp h a
    have c := b.const_mul ((2 : ℝ)^clusters G ω)
    have d := c.const_mul ((ω.card : ℝ)^k)
    unfold naturalGraphWeight
    convert d using 1 <;> first | rfl | (simp only [pow_succ]; ring)
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun ω _ => summand ω)

theorem hasDerivAt_naturalGraphPartition (G : Graph V E) (h : ℝ) :
    HasDerivAt (naturalGraphPartition G) (naturalGraphMoment G 1 h) h := by
  have f : naturalGraphMoment G 0 = naturalGraphPartition G := by
    funext t
    simp [naturalGraphMoment, naturalGraphPartition]
  simpa only [f, Nat.zero_add] using hasDerivAt_naturalGraphMoment G 0 h

theorem hasDerivAt_naturalGraphLogPartition (G : Graph V E) (h : ℝ) :
    HasDerivAt (naturalGraphLogPartition G) (naturalOpenEdgeMean G h) h :=
  (hasDerivAt_naturalGraphPartition G h).log (naturalGraphPartition_pos G h).ne'

theorem hasDerivAt_naturalOpenEdgeMean (G : Graph V E) (h : ℝ) :
    HasDerivAt (naturalOpenEdgeMean G) (naturalOpenEdgeVariance G h) h := by
  have hdiv := (hasDerivAt_naturalGraphMoment G 1 h).div (hasDerivAt_naturalGraphPartition G h)
    (naturalGraphPartition_pos G h).ne'
  unfold naturalOpenEdgeVariance naturalOpenEdgeMean
  convert hdiv using 1
  field_simp [(naturalGraphPartition_pos G h).ne']

theorem naturalGraphLogPartition_second_derivative (G : Graph V E) (h : ℝ) :
    deriv (deriv (naturalGraphLogPartition G)) h = naturalOpenEdgeVariance G h := by
  have F : deriv (naturalGraphLogPartition G) = naturalOpenEdgeMean G :=
    funext fun x => (hasDerivAt_naturalGraphLogPartition G x).deriv
  rw [F]
  exact (hasDerivAt_naturalOpenEdgeMean G h).deriv

theorem naturalGraphLogPartition_second_difference_le (G : Graph V E) (h a C : ℝ)
    (ha : 0 ≤ a)
    (variance : ∀ t ∈ Set.Icc (h-a) (h+a), naturalOpenEdgeVariance G t ≤ C) :
    naturalGraphLogPartition G (h+a) - 2*naturalGraphLogPartition G h +
      naturalGraphLogPartition G (h-a) ≤ C*a^2 := by
  let S := Set.Icc (h-a) (h+a)
  let F := naturalGraphLogPartition G
  let f (t : ℝ) := F t - C/2*t^2
  let f₁ (t : ℝ) := naturalOpenEdgeMean G t - C*t
  let f₂ (t : ℝ) := naturalOpenEdgeVariance G t - C
  have d₁ (t : ℝ) : HasDerivAt f (f₁ t) t := by
    have q : HasDerivAt (fun s : ℝ => C/2*s^2) (C*t) t := by
      convert ((hasDerivAt_id t).pow 2).const_mul (C/2) using 1
      · funext s
        rfl
      · change C*t = C/2*(2*t^1*1)
        ring
    have d := (hasDerivAt_naturalGraphLogPartition G t).sub q
    change HasDerivAt f (f₁ t) t at d
    exact d
  have d₂ (t : ℝ) : HasDerivAt f₁ (f₂ t) t := by
    have d := (hasDerivAt_naturalOpenEdgeMean G t).sub ((hasDerivAt_id t).const_mul C)
    change HasDerivAt f₁ (naturalOpenEdgeVariance G t - C*1) t at d
    simpa only [mul_one, f₂] using d
  have differentiable : Differentiable ℝ f := fun t => (d₁ t).differentiableAt
  have concave : ConcaveOn ℝ S f :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      differentiable.continuous.continuousOn
      (fun t _ => (d₁ t).hasDerivWithinAt) (fun t _ => (d₂ t).hasDerivWithinAt)
      (fun t ht => sub_nonpos.mpr (variance t (interior_subset ht)))
  have a₀ : h-a ∈ S := ⟨le_rfl, by linarith⟩
  have a₁ : h+a ∈ S := ⟨by linarith, le_rfl⟩
  have mid := concave.2 a₀ a₁ (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show (1/2 : ℝ)+(1/2 : ℝ)=1 by norm_num)
  have midArg : (1/2 : ℝ) • (h-a)+(1/2 : ℝ) • (h+a) = h := by simp [smul_eq_mul]; ring
  rw [midArg] at mid
  simp only [f, smul_eq_mul] at mid
  change F (h+a) - 2*F h + F (h-a) ≤ C*a^2
  nlinarith only [mid]

/-- In the critical window, the remaining analytic input is the
displayed uniform open-edge variance bound on the reflected interval. -/
theorem graphEvent_natural_transfer_of_variance (G : Graph V E) (h a C q : ℝ)
    (ha : 0 ≤ a) (D : Finset E → Prop) (qnonneg : 0 ≤ q)
    (before : q ≤ graphEvent G (fun _ => naturalBondParameter h) D)
    (variance : ∀ t ∈ Set.Icc (h-a) (h+a), naturalOpenEdgeVariance G t ≤ C) :
    q^2 * Real.exp (-(C*a^2)) ≤ graphEvent G (fun _ => naturalBondParameter (h-a)) D :=
  graphEvent_natural_transfer_of_cost G h a (C*a^2) q D qnonneg before
    (naturalGraphLogPartition_second_difference_le G h a C ha variance)

end
end PaperA.FK
-/
-- P1 END PaperA.RelayChamberTemperatureVariance

-- P1 SOURCE PaperA.RelayChamberWalkRecords block
/-
module

public import PaperA.RelayChamberNativeRecords
public import PaperA.IsingStaticBondWalks

/-! A bounded-length native walk is itself an admissible connected
container for the bridge records carried by its bonds. -/

@[expose] public section
namespace PaperA.Relay.Tube
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising.StaticWinding

variable {L : ℕ} [NeZero L]

private theorem chamber_container_incident {V E : Type*} [Fintype E] (G : Graph V E)
    (U : Finset V) (e : E) (src : G.src e ∈ U) (dst : G.dst e ∈ U) : e ∈ chamberContainerBonds G U := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,src,dst⟩

private theorem chamber_container_mono {V E : Type*} [Fintype E] (G : Graph V E)
    {U V' : Finset V} (sub : U ⊆ V') : chamberContainerBonds G U ⊆ chamberContainerBonds G V' := by
  intro e he
  have ends := (Finset.mem_filter.mp he).2
  exact chamber_container_incident G V' e (sub ends.1) (sub ends.2)

theorem chamberNativeRecordContainer_of_walk {u v : Vertex L} {word : List (Bond L)}
    (walk : BondWalk (graph L) u v word) :
    ∃ U : Finset (Vertex L), u ∈ U ∧ v ∈ U ∧ U.card ≤ word.length+1 ∧
      (∀ z ∈ U, Relation.ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ chamberNativeRecordStar a b) u z) ∧
      ∀ e ∈ word, e ∈ chamberContainerBonds (graph L) U := by
  induction walk with
  | nil u =>
    refine ⟨{u},by simp,by simp,by simp,?_⟩
    constructor
    · intro z hz
      rw [Finset.mem_singleton.mp hz]
    · simp
  | @cons u z v e word ends tail ih =>
    obtain ⟨U,hz,hv,size,paths,bonds⟩ := ih
    let W := insert u U
    have fromU : U ⊆ W := Finset.subset_insert _ _
    have here : u ∈ W := Finset.mem_insert_self _ _
    refine ⟨W,here,fromU hv,?_,?_,?_⟩
    · exact (Finset.card_insert_le _ _).trans (by simp only [List.length_cons]; omega)
    · intro t ht
      rcases Finset.mem_insert.mp ht with eq | ht
      · exact eq.symm ▸ Relation.ReflTransGen.refl
      · have first : u ∈ W ∧ z ∈ W ∧ chamberNativeRecordStar u z := ⟨here,fromU hz,e,ends⟩
        have firstPath : Relation.ReflTransGen (fun a b => a ∈ W ∧ b ∈ W ∧ chamberNativeRecordStar a b) u z :=
          .single first
        have incl (a b : Vertex L) (h : a ∈ U ∧ b ∈ U ∧ chamberNativeRecordStar a b) :
            a ∈ W ∧ b ∈ W ∧ chamberNativeRecordStar a b := ⟨fromU h.1,fromU h.2.1,h.2.2⟩
        have rest : Relation.ReflTransGen (fun a b => a ∈ W ∧ b ∈ W ∧ chamberNativeRecordStar a b) z t :=
          Relation.ReflTransGen.mono incl _ _ (paths t ht)
        exact firstPath.trans rest
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · apply chamber_container_incident
        · rcases ends with ⟨source,_⟩ | ⟨source,_⟩
          · exact source ▸ here
          · exact source ▸ fromU hz
        · rcases ends with ⟨_,target⟩ | ⟨_,target⟩
          · exact target ▸ fromU hz
          · exact target ▸ here
      · exact chamber_container_mono (graph L) fromU (bonds f hf)

theorem chamberNativeRecordCover_of_walks (K n : ℕ) (D : Finset (Bond L))
    (u v : Fin n → Vertex L) (word : Fin n → List (Bond L))
    (walk : ∀ j, BondWalk (graph L) (u j) (v j) (word j)) (short : ∀ j, (word j).length+1 ≤ K)
    (contained : ∀ e ∈ D, ∃ j, e ∈ word j) : chamberNativeRecordCover K n D := by
  choose boxes root _ size paths bonds using fun j => chamberNativeRecordContainer_of_walk (walk j)
  exact ⟨boxes,u,root,fun j => (size j).trans (short j),paths,fun e he => by
    obtain ⟨j,hj⟩ := contained e he
    exact ⟨j,bonds j e hj⟩⟩

end
end PaperA.Relay.Tube
-/
-- P1 END PaperA.RelayChamberWalkRecords

-- P1 SOURCE PaperA.RelayChamberWindTags block
/-
module

public import PaperA.RelayChamberSourceLaw

/-! A supported axial cycle swaps the two winding tags at fixed source
and occupied bonds. This gives both of the chamber tag lower bounds. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
open PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
private theorem chamber_affineSupport_iff (s : Bits E) (ω : Finset E) :
    affineSyndromeSupport s ⊆ ω ↔ s ∈ openSpace ω := by
  constructor
  · intro h e he
    by_contra hn
    exact he (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  · intro h e he
    by_contra hn
    exact (Finset.mem_filter.mp he).2 (h e hn)

omit [Fintype V] in
private theorem chamberSourceJoint_add_open (G : Graph V E) (b : Bits E) (w : ℝ)
    (s q : cycles G Finset.univ) (ω : Finset E) (hq : q.val ∈ openSpace ω) :
    chamberSourceJoint G b w (s+q) ω = chamberSourceJoint G b w s ω := by
  have eq : affineSyndromeSupport (b+(s+q).val) ⊆ ω ↔ affineSyndromeSupport (b+s.val) ⊆ ω := by
    rw [chamber_affineSupport_iff,chamber_affineSupport_iff]
    change b+(s.val+q.val) ∈ openSpace ω ↔ b+s.val ∈ openSpace ω
    rw [← add_assoc]
    exact ⟨fun h => by simpa only [add_sub_cancel_right] using (openSpace ω).sub_mem h hq,
      fun h => (openSpace ω).add_mem h hq⟩
  unfold chamberSourceJoint affineJoint coveringWeight
  by_cases h : affineSyndromeSupport (b+s.val) ⊆ ω
  · simp only [h,eq.mpr h,ite_true]
  · have h' : ¬affineSyndromeSupport (b+(s+q).val) ⊆ ω := fun h' => h (eq.mp h')
    simp only [h,h',ite_false]

private theorem bit_flip_iff (a t : Bit) : a+1=t ↔ a≠t :=
  (show ∀ a t : Bit, a+1=t ↔ a≠t by decide) a t

theorem chamberSource_fixed_support_equal_tags (G : Graph V E) (b : Bits E) (w : ℝ)
    (wind : cycles G Finset.univ →ₗ[Bit] Bit) (t : Bit)
    (ω : Finset E) (q : cycles G Finset.univ)
    (hq : q.val ∈ openSpace ω) (flip : wind q = 1) :
    (∑ s : cycles G Finset.univ, if wind s = t then chamberSourceJoint G b w s ω else 0) =
      (∑ s : cycles G Finset.univ, chamberSourceJoint G b w s ω)/2 := by
  let J := fun s : cycles G Finset.univ => chamberSourceJoint G b w s ω
  let f (s : cycles G Finset.univ) : ℝ := if wind s=t then J s else 0
  let g (s : cycles G Finset.univ) : ℝ := if wind s≠t then J s else 0
  have swap : (∑ s, g s) = ∑ s, f s := by
    have h := Equiv.sum_comp (Equiv.addRight q) f
    change (∑ s, f (s+q)) = ∑ s, f s at h
    have mapTag (s : cycles G Finset.univ) : f (s+q) = g s := by
      unfold f g J
      rw [map_add,flip,chamberSourceJoint_add_open G b w s q ω hq]
      by_cases ht : wind s = t
      · have opp : ¬wind s+1=t := fun he => (bit_flip_iff _ _).mp he ht
        rw [ite_eq_right opp,ite_eq_right (not_not_intro ht)]
      · rw [ite_eq_left ((bit_flip_iff _ _).mpr ht),ite_eq_left ht]
    simpa only [mapTag] using h
  have total : (∑ s, f s) + (∑ s, g s) = ∑ s, J s := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : wind s=t <;> simp [f,g,h]
  change (∑ s, f s) = (∑ s, J s)/2
  linarith only [swap,total]

theorem chamberSource_witness_tag_mass (G : Graph V E) (b : Bits E) (w : ℝ)
    (wind : cycles G Finset.univ →ₗ[Bit] Bit) (t : Bit) (W : Finset E → Prop)
    (witness : ∀ ω, W ω → ∃ q : cycles G Finset.univ, q.val ∈ openSpace ω ∧ wind q = 1) :
    chamberSourceEventMass G b w (fun s ω => W ω ∧ wind s = t) =
      chamberSourceEventMass G b w (fun _ ω => W ω)/2 := by
  unfold chamberSourceEventMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : W ω
  · obtain ⟨q,openQ,flips⟩ := witness ω h
    simp only [h,true_and,ite_true]
    exact chamberSource_fixed_support_equal_tags G b w wind t ω q openQ flips
  · simp [h]

/-- At fixed chamber sources the two winding tags have probability
at least p*/2. The same lower bound holds for the winding witness
conditional on either tag. -/
theorem chamberSource_tag_and_conditional_witness_ge (G : Graph V E) (b : Bits E) {w : ℝ}
    (hw : 0 < w) (wind : cycles G Finset.univ →ₗ[Bit] Bit) (W : Finset E → Prop)
    (increasing : ∀ ω η, ω ⊆ η → W ω → W η)
    (witness : ∀ ω, W ω → ∃ q : cycles G Finset.univ, q.val ∈ openSpace ω ∧ wind q = 1)
    {pStar : ℝ} (pPos : 0 < pStar) (freeProbability : pStar ≤ graphEvent G (parameter (fun _ => w)) W)
    (t : Bit) :
    let tag := chamberSourceEventMass G b w (fun s _ => wind s = t)
    let joint := chamberSourceEventMass G b w (fun s ω => W ω ∧ wind s = t)
    pStar/2 ≤ tag ∧ pStar/2 ≤ joint/tag := by
  intro tag joint
  have lowerW := freeProbability.trans (chamberSource_support_event_ge_free G b hw W increasing)
  have lowerJoint : pStar/2 ≤ joint := by
    rw [show joint = chamberSourceEventMass G b w (fun _ ω => W ω)/2 from
      chamberSource_witness_tag_mass G b w wind t W witness]
    exact div_le_div_of_nonneg_right lowerW (by norm_num)
  have compare : joint ≤ tag :=
    chamberSourceEventMass_mono G b hw.le (fun _ _ h => h.2)
  have tagOne : tag ≤ 1 :=
    (chamberSourceEventMass_mono G b hw.le (fun _ _ _ => trivial)).trans_eq (chamberSourceEventMass_true G b w)
  have tagPos : 0 < tag := (div_pos pPos (by norm_num)).trans_le (lowerJoint.trans compare)
  exact ⟨lowerJoint.trans compare,(le_div_iff₀ tagPos).mpr
    ((mul_le_of_le_one_right (by positivity) tagOne).trans lowerJoint)⟩

end
end PaperA.FK



-/
-- P1 END PaperA.RelayChamberWindTags

-- P1 SOURCE PaperA.RelayChamberWitnessMass block
/-
module

public import PaperA.RelayChamberPorts
public import PaperA.RelayChamberWindTags
public import PaperA.RelayFKFiniteEnergy

/-! Appendix O's FK lower bound for the joint port and edge event.
The host graph may retain only the selected inter-chamber cut edges. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox

variable {V E : Type*} [Fintype V] [Fintype E]

def chamberPortEvent {G : Graph V E} {r : ℕ} (i : (boxGraph r).Embedding G)
    (u : BoxVertex r) (ω : Finset E) : Prop :=
  Reach (boxGraph r) (i.restrict ω) (center r) u

def chamberWitnessEvent (G : Graph V E) {r n k : ℕ}
    (left right : Fin n → (boxGraph r).Embedding G) (u v : BoxVertex r)
    (edges : Fin k → E) (ω : Finset E) : Prop :=
  (∀ j, chamberPortEvent (left j) u ω) ∧ (∀ j, chamberPortEvent (right j) v ω) ∧
    ∀ j, edges j ∈ ω

omit [Fintype V] [Fintype E] in
theorem chamberWitnessEvent_mono (G : Graph V E) {r n k : ℕ}
    (left right : Fin n → (boxGraph r).Embedding G) (u v : BoxVertex r)
    (edges : Fin k → E) {ω η : Finset E} (h : ω ⊆ η) :
    chamberWitnessEvent G left right u v edges ω →
      chamberWitnessEvent G left right u v edges η := by
  intro W
  have reach (i : (boxGraph r).Embedding G) (a : BoxVertex r) :
      chamberPortEvent i a ω → chamberPortEvent i a η :=
    reach_mono _ (fun e he => (i.mem_restrict _ _).mpr (h ((i.mem_restrict _ _).mp he)))
  exact ⟨fun j => reach _ _ (W.1 j), fun j => reach _ _ (W.2.1 j), fun j => h (W.2.2 j)⟩

/-- Two free port factors per chamber and one activity factor per required
edge, with repeated or overlapping requirements allowed by FK association. -/
theorem chamberWitnessEvent_fk_ge (G : Graph V E) {x q : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hq : 0 ≤ q) {r n k : ℕ}
    (left right : Fin n → (boxGraph r).Embedding G) (u v : BoxVertex r)
    (hu : q ≤ cubeCorrelation x r (center r) u) (hv : q ≤ cubeCorrelation x r (center r) v)
    (edges : Fin k → E) :
    q^(2*n)*x^k ≤ graphEvent G (bondFromActivity (fun _ => x))
      (chamberWitnessEvent G left right u v edges) := by
  let p : E → ℝ := bondFromActivity (fun _ => x)
  have hp := bondFromActivity_mem (fun _ : E => x) (fun _ => ⟨hx,hx₁⟩)
  have port (i : (boxGraph r).Embedding G) (a : BoxVertex r)
      (ha : q ≤ cubeCorrelation x r (center r) a) : q ≤ graphEvent G p (chamberPortEvent i a) := by
    have h := graphEvent_restrict_ge i hp (fun ω => Reach (boxGraph r) ω (center r) a)
      (fun ω η sub => reach_mono _ sub)
    have free := sourceCorrelation_eq_fk_connected (boxGraph r) (fun _ => x)
      (fun _ => ⟨hx,hx₁⟩) (center r) a
    exact (ha.trans_eq free).trans h
  have edge (e : E) : x ≤ graphEvent G p (fun ω => e ∈ ω) := by
    have h := graphEvent_occupied_ge_two_vertex G hp e
    have eq : p e/(2-p e) = x := by
      have hden : 0 < 1+x := by positivity
      have hnum : 0 < 2-p e := by linarith [(hp e).2]
      apply (div_eq_iff hnum.ne').mpr
      change 2*x/(1+x)=x*(2-2*x/(1+x))
      field_simp
      ring
    rwa [eq] at h
  let A (t : Fin n ⊕ Fin n ⊕ Fin k) (ω : Finset E) : Prop :=
    match t with
    | .inl j => chamberPortEvent (left j) u ω
    | .inr (.inl j) => chamberPortEvent (right j) v ω
    | .inr (.inr j) => edges j ∈ ω
  let lower (t : Fin n ⊕ Fin n ⊕ Fin k) : ℝ :=
    match t with
    | .inl _ => q
    | .inr (.inl _) => q
    | .inr (.inr _) => x
  have event_eq : (fun ω => ∀ t ∈ Finset.univ, A t ω) =
      chamberWitnessEvent G left right u v edges := by
    funext ω
    apply propext
    simp [A, chamberWitnessEvent, Sum.forall]
  have growing (t) (ω η : Finset E) (h : ω ⊆ η) : A t ω → A t η := by
    have port_mono (i : (boxGraph r).Embedding G) (a : BoxVertex r) :
        chamberPortEvent i a ω → chamberPortEvent i a η :=
      reach_mono _ (fun e he => (i.mem_restrict _ _).mpr (h ((i.mem_restrict _ _).mp he)))
    rcases t with j | (j | j)
    · exact port_mono _ _
    · exact port_mono _ _
    · exact fun he => h he
  have point (t) : lower t ≤ graphEvent G p (A t) := by
    rcases t with j | (j | j)
    · exact port _ _ hu
    · exact port _ _ hv
    · exact edge _
  have nonneg (t) : 0 ≤ lower t := by rcases t with j | (j | j) <;> assumption
  have product : (∏ t, lower t) = q^(2*n)*x^k := by
    simp [Fintype.prod_sum_type, lower, two_mul, pow_add, mul_assoc]
  rw [← product, ← event_eq]
  exact (Finset.prod_le_prod₀ (fun t _ => nonneg t) (fun t _ => point t)).trans
    (graphEvent_all_ge_prod G hp Finset.univ A growing)

/-- The FK bound delivers both fixed-source tag probabilities once the
displayed port-and-edge event supplies a supported odd winding cycle. -/
theorem chamberWitnessEvent_tag_bound (G : Graph V E) {w q : ℝ} (hw : 0 < w)
    (hq : 0 < q) {r n k : ℕ}
    (left right : Fin n → (boxGraph r).Embedding G) (u v : BoxVertex r)
    (hu : q ≤ cubeCorrelation (Real.exp (-w)) r (center r) u)
    (hv : q ≤ cubeCorrelation (Real.exp (-w)) r (center r) v)
    (edges : Fin k → E) (b : Bits E) (wind : cycles G Finset.univ →ₗ[Bit] Bit)
    (takeCycle : ∀ ω, chamberWitnessEvent G left right u v edges ω →
      ∃ s : cycles G Finset.univ, s.val ∈ openSpace ω ∧ wind s = 1)
    (t : Bit) :
    let pStar := q^(2*n)*(Real.exp (-w))^k
    let tag := chamberSourceEventMass G b w (fun s _ => wind s = t)
    let joint := chamberSourceEventMass G b w
      (fun s ω => chamberWitnessEvent G left right u v edges ω ∧ wind s = t)
    pStar/2 ≤ tag ∧ pStar/2 ≤ joint/tag := by
  have hx := Real.exp_pos (-w)
  have hx₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  exact chamberSource_tag_and_conditional_witness_ge G b hw wind
    (chamberWitnessEvent G left right u v edges)
    (fun _ _ h => chamberWitnessEvent_mono G left right u v edges h) takeCycle
    (mul_pos (pow_pos hq _) (pow_pos hx _))
    (chamberWitnessEvent_fk_ge G hx.le hx₁ hq.le left right u v hu hv edges) t

end
end PaperA.FK
-/
-- P1 END PaperA.RelayChamberWitnessMass

-- P1 SOURCE PaperA.ModifiedCouplingConjugation block
/-
module

public import PaperA.NativeCheckAlgebra
public import PaperA.NativePauliProducts

/-! Dressing a physical coupling by a listed stabilizer check preserves its
conjugation action on states commuting with that check. -/

@[expose] public section
namespace PaperA.NativeCheckAlgebra

noncomputable section

open scoped Matrix
open PaperA.Cubical PaperA.ThermalFrame PaperA.NativeChecks
open PaperA.NativePauli PaperA.NativePauliProducts

variable {L : ℕ} [NeZero L]

theorem native_dressed_coupling_conjugation_eq (hL : 5 ≤ L) (c : Check (L := L))
    (P ρ : Matrix (PhysicalConfig (L := L)) (PhysicalConfig (L := L)) ℂ)
    (commutes : Commute (nativeStabilizerCheck hL c) ρ) :
    (P * nativeStabilizerCheck hL c) * ρ * (P * nativeStabilizerCheck hL c)ᴴ =
      P * ρ * Pᴴ := by
  let S := nativeStabilizerCheck hL c
  change (P * S) * ρ * (P * S)ᴴ = P * ρ * Pᴴ
  have selfAdjoint : Sᴴ = S := nativeStabilizerCheck_selfAdjoint hL c
  have involution : S * S = 1 := nativeStabilizerCheck_mul_self hL c
  have conjugation : S * ρ * S = ρ := by
    change S * ρ = ρ * S at commutes
    rw [commutes, Matrix.mul_assoc, involution, Matrix.mul_one]
  rw [Matrix.conjTranspose_mul, selfAdjoint]
  calc
    _ = P * (S * ρ * S) * Pᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [conjugation]

/-- For a listed X check with six faces, dressing an incident face with
that check gives the product on the other five faces. -/
theorem native_dressed_x_coupling_support (hL : 5 ≤ L) (e : Edge (Fin L))
    (legal : legalEdge e) (f : PhysicalFace (L := L))
    (incident : f ∈ primalEdgeXSupport e) (cardinality : (primalEdgeXSupport e).card = 6) :
    ((primalEdgeXSupport e).erase f).card = 5 ∧
      pauliX f * nativeStabilizerCheck hL (.inl e) = xProduct ((primalEdgeXSupport e).erase f) := by
  refine ⟨by rw [Finset.card_erase_of_mem incident, cardinality], ?_⟩
  have expand : xProduct (primalEdgeXSupport e) =
      pauliX f * xProduct ((primalEdgeXSupport e).erase f) :=
    (congrArg xProduct (Finset.insert_erase incident)).symm.trans
      (xProduct_insert f _ (Finset.notMem_erase f _))
  rw [nativeStabilizerCheck, ite_eq_left legal]
  change pauliX f * xProduct (primalEdgeXSupport e) = _
  rw [expand, ← Matrix.mul_assoc, pauliX_mul_self, Matrix.one_mul]

/-- The same cancellation on the primal cube boundary of a listed Z check. -/
theorem native_dressed_z_coupling_support (hL : 5 ≤ L) (e : Edge (Fin L))
    (legal : legalEdge e) (f : PhysicalFace (L := L))
    (incident : f ∈ dualEdgeZSupport e) (cardinality : (dualEdgeZSupport e).card = 6) :
    ((dualEdgeZSupport e).erase f).card = 5 ∧
      pauliZ f * nativeStabilizerCheck hL (.inr e) = zProduct ((dualEdgeZSupport e).erase f) := by
  refine ⟨by rw [Finset.card_erase_of_mem incident, cardinality], ?_⟩
  have expand : zProduct (dualEdgeZSupport e) =
      pauliZ f * zProduct ((dualEdgeZSupport e).erase f) :=
    (congrArg zProduct (Finset.insert_erase incident)).symm.trans
      (zProduct_insert f _ (Finset.notMem_erase f _))
  rw [nativeStabilizerCheck, ite_eq_left legal]
  change pauliZ f * zProduct (dualEdgeZSupport e) = _
  rw [expand, ← Matrix.mul_assoc, pauliZ_mul_self, Matrix.one_mul]

end
end PaperA.NativeCheckAlgebra
-/
-- P1 END PaperA.ModifiedCouplingConjugation

-- P1 SOURCE PaperA.NativeDressedCouplingGeometry block
/-
module

public import PaperA.ModifiedCouplingConjugation
public import PaperA.Incidence
public import PaperA.NativeWarmSource
public import PaperA.NativeProtectionDecoder
public import PaperA.NativeDavies
public import PaperA.NativeRestrictedBath

@[expose] public section
namespace PaperA.Incidence

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid

variable {L : ℕ} [NeZero L]

def onCoordinatePlane (I : FaceAxes) (b : Vertex L) (f : FaceIndex L) : Prop :=
  f.1.val = I.val ∧ ∀ i ∉ I.val, f.2 i = b i

private theorem starFace_onCoordinatePlane_iff (e : EdgeIndex L)
    (j : {j : Axis // j ≠ e.1}) (side : Bool) (I : FaceAxes) (b : Vertex L) :
    onCoordinatePlane I b (starFace e (j, side)) ↔
      ({e.1, j.val} : Finset Axis) = I.val ∧ ∀ i ∉ I.val, e.2 i = b i := by
  have anchor (h : ({e.1, j.val} : Finset Axis) = I.val) (i : Axis) (hi : i ∉ I.val) :
      (starFace e (j, side)).2 i = e.2 i := by
    have ne : i ≠ j.val := by
      intro eq
      apply hi
      rw [← h, eq]
      simp
    cases side <;> simp [starFace, shift, Function.update_of_ne ne]
  constructor
  · intro h
    exact ⟨h.1, fun i hi => (anchor h.1 i hi).symm.trans (h.2 i hi)⟩
  · intro h
    exact ⟨h.1, fun i hi => (anchor h.1 i hi).trans (h.2 i hi)⟩

/-- In a periodic coordinate plane each incident edge lies on two faces;
all other edges lie on none. -/
theorem edgeStar_onCoordinatePlane_even (hL : 5 ≤ L)
    (e : EdgeIndex L) (I : FaceAxes) (b : Vertex L) :
    Even ((edgeStar e).filter (onCoordinatePlane I b)).card := by
  let incident := (edgeStar e).filter (onCoordinatePlane I b)
  change Even incident.card
  by_cases hn : incident.Nonempty
  · obtain ⟨f, hf⟩ := hn
    obtain ⟨hstar, hp⟩ := Finset.mem_filter.mp hf
    obtain ⟨⟨j, side⟩, _, rfl⟩ := Finset.mem_image.mp hstar
    obtain ⟨orient, anchors⟩ := (starFace_onCoordinatePlane_iff e j side I b).mp hp
    have same : incident = {starFace e (j, false), starFace e (j, true)} := by
      ext g
      change g ∈ (edgeStar e).filter (onCoordinatePlane I b) ↔ _
      simp only [Finset.mem_filter, edgeStar, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨k, t⟩, rfl⟩, hk⟩
        have hK := (starFace_onCoordinatePlane_iff e k t I b).mp hk
        have kj : k = j := by
          apply Subtype.ext
          have mem : k.val ∈ ({e.1, j.val} : Finset Axis) := by
            rw [orient, ← hK.1]
            simp
          exact Finset.mem_singleton.mp ((Finset.mem_insert.mp mem).resolve_left k.property)
        subst k
        cases t <;> simp
      · rintro (rfl | rfl)
        · exact ⟨⟨(j, false), rfl⟩, (starFace_onCoordinatePlane_iff e j false I b).mpr
            ⟨orient, anchors⟩⟩
        · exact ⟨⟨(j, true), rfl⟩, (starFace_onCoordinatePlane_iff e j true I b).mpr
            ⟨orient, anchors⟩⟩
    have distinct : starFace e (j, false) ≠ starFace e (j, true) := by
      intro eq
      have h := congrArg (fun f : FaceIndex L => f.2 j.val) eq
      have step : e.2 j.val + 0 = e.2 j.val + (-1 : Fin L) := by
        simpa [starFace, shift] using h
      have neg : (-(1 : Fin L)) = 0 := (add_left_cancel step).symm
      have one : (1 : Fin L) = 0 := neg_eq_zero.mp neg
      have val := congrArg Fin.val one
      simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at val
    rw [same, Finset.card_pair distinct]
    exact ⟨1, by decide⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact ⟨0, rfl⟩

end
end PaperA.Incidence

namespace PaperA.NativeCheckAlgebra

noncomputable section
open scoped Classical Matrix
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativeChecks PaperA.NativePauli PaperA.NativePauliProducts PaperA.Incidence
open PaperA.CompletePauliLift PaperA.PauliDiamondNorm PaperA.PauliBlockChannel
open PaperA.NativeDavies PaperA.PauliQuotient PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

private theorem physicalFaceCoordinates_bijective (hL : 5 ≤ L) :
    Function.Bijective (fun p : PhysicalFace (L := L) => faceCoordinatesOf p.val) := by
  have h := nativeCouplingIndex_bijective (L := L) hL
  constructor
  · intro p q eq
    let a : SingleFaceLabel L := ⟨.z, p.val, p.property⟩
    let b : SingleFaceLabel L := ⟨.z, q.val, q.property⟩
    exact Subtype.ext (congrArg SingleFaceLabel.face (h.1
      (show nativeCouplingIndex hL a = nativeCouplingIndex hL b from Prod.ext rfl eq)))
  · intro f
    obtain ⟨⟨k, p, hp⟩, eq⟩ := h.2 (.z, f)
    cases k with
    | x =>
      have bad : PauliKind.x = .z := congrArg Prod.fst eq
      cases bad
    | z => exact ⟨⟨p, hp⟩, congrArg Prod.snd eq⟩

private theorem mem_primalEdgeXSupport_edgeAt (hL : 5 ≤ L)
    (e : EdgeIndex L) (p : PhysicalFace (L := L)) :
    p ∈ primalEdgeXSupport (edgeAt e) ↔ faceCoordinatesOf p.val ∈ edgeStar e := by
  simp only [primalEdgeXSupport, Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeStar_iff]
  rw [← faceBoundary_map_edgeEmbedding hL p.val p.property]
  exact Finset.mem_map' (edgeEmbedding hL)

theorem primalEdgeXSupport_card_six (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e) :
    (primalEdgeXSupport e).card = 6 := by
  obtain ⟨x, hx, _⟩ := (legal_iff_unique_anchor hL (· = e.axis) e.shape).mp he
  have geom : edgeAt (e.axis, x) = e := by
    cases e
    exact congrArg (Edge.mk _) hx
  let F := (Equiv.ofBijective _ (physicalFaceCoordinates_bijective (L := L) hL))
  rw [← geom]
  have maps : (edgeStar (e.axis, x)).map F.symm.toEmbedding =
      primalEdgeXSupport (edgeAt (e.axis, x)) := by
    ext p
    rw [mem_primalEdgeXSupport_edgeAt hL, Finset.mem_map]
    constructor
    · rintro ⟨f, hf, eq⟩
      have eq' : F.symm f = p := eq
      have eq'' : F p = f := F.eq_symm_apply.mp eq'.symm
      change F p ∈ edgeStar (e.axis, x)
      rwa [eq'']
    · intro hp
      exact ⟨F p, hp, F.symm_apply_apply p⟩
  rw [← maps, Finset.card_map, edgeStar_card (by omega : 3 ≤ L)]

theorem dualEdgeZSupport_card_six (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e) :
    (dualEdgeZSupport e).card = 6 := by
  let D := dualToPhysicalFace (L := L) hL
  have maps : (primalEdgeXSupport e).map D.toEmbedding = dualEdgeZSupport e := by
    ext p
    rw [mem_dualEdgeZSupport_iff hL e he, Finset.mem_map]
    constructor
    · rintro ⟨f, hf, eq⟩
      have eq' : D f = p := eq
      have f_eq : f = D.symm p := D.eq_symm_apply.mpr eq'
      have hq : D.symm p ∈ primalEdgeXSupport e := f_eq ▸ hf
      exact (Finset.mem_filter.mp hq).2
    · intro hp
      exact ⟨D.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, D.apply_symm_apply p⟩
  rw [← maps, Finset.card_map, primalEdgeXSupport_card_six hL e he]

private theorem exists_incident_primal_edge (hL : 5 ≤ L) (p : PhysicalFace (L := L)) :
    ∃ e : Edge (Fin L), legalEdge e ∧ p ∈ primalEdgeXSupport e := by
  have nonempty : (faceBoundary (faceCoordinatesOf p.val)).Nonempty :=
    Finset.card_pos.mp (by rw [faceBoundary_card (by omega : 3 ≤ L)]; decide)
  obtain ⟨e, he⟩ := nonempty
  exact ⟨edgeAt e, legal_realize hL _ e.2,
    (mem_primalEdgeXSupport_edgeAt hL e p).mpr ((mem_edgeStar_iff _ _).mpr he)⟩

/-- Every physical single-face X coupling has an incident check whose
stabilizer dressing is a product on exactly five other faces. -/
theorem native_x_coupling_has_five_face_representative (hL : 5 ≤ L)
    (p : PhysicalFace (L := L)) :
    ∃ e : Edge (Fin L), legalEdge e ∧ p ∈ primalEdgeXSupport e ∧
      ((primalEdgeXSupport e).erase p).card = 5 ∧
      pauliX p * nativeStabilizerCheck hL (.inl e) = xProduct ((primalEdgeXSupport e).erase p) := by
  obtain ⟨e, legal, incident⟩ := exists_incident_primal_edge hL p
  exact ⟨e, legal, incident, native_dressed_x_coupling_support hL e legal p incident
    (primalEdgeXSupport_card_six hL e legal)⟩

/-- The corresponding statement for every physical single-face Z coupling. -/
theorem native_z_coupling_has_five_face_representative (hL : 5 ≤ L)
    (p : PhysicalFace (L := L)) :
    ∃ e : Edge (Fin L), legalEdge e ∧ p ∈ dualEdgeZSupport e ∧
      ((dualEdgeZSupport e).erase p).card = 5 ∧
      pauliZ p * nativeStabilizerCheck hL (.inr e) = zProduct ((dualEdgeZSupport e).erase p) := by
  let q := (dualToPhysicalFace hL).symm p
  obtain ⟨e, legal, hq⟩ := exists_incident_primal_edge hL q
  have incident : p ∈ dualEdgeZSupport e :=
    (mem_dualEdgeZSupport_iff hL e legal p).mpr (Finset.mem_filter.mp hq).2
  exact ⟨e, legal, incident, native_dressed_z_coupling_support hL e legal p incident
    (dualEdgeZSupport_card_six hL e legal)⟩

/-- The native Gibbs encoder really produces inputs to which the
stabilizer-dressing identity applies. -/
theorem native_thermal_encoder_commutes_check (hL : 5 ≤ L)
    (R : R1BData (L := L)) (wX wZ : Edge (Fin L) → ℝ)
    (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hVcode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (c : Check (L := L)) (X : Matrix (Fin 64) (Fin 64) ℂ) :
    Commute (nativeStabilizerCheck hL c) (thermalEncoder hL R wX wZ V X) := by
  let C := nativeStabilizerCheck hL c
  unfold thermalEncoder
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  apply Commute.sum_right
  intro s _
  apply Commute.smul_right
  let q := correctionOrigin hL R s
  let U := blockEmbedding hL V q
  let bit := syndromeBit (syndrome hL q) c
  let P := nativeSyndromeProjector hL (syndrome hL q)
  have support : P * U = U := blockEmbedding_supported hL V hV hVcode q
  have scalar : C * P = pauliSign bit • P := check_mul_projector hL c _
  have left : C * U = pauliSign bit • U := by
    calc
      C * U = (C * P) * U := by rw [Matrix.mul_assoc, support]
      _ = _ := by rw [scalar, Matrix.smul_mul, support]
  have right : Uᴴ * C = pauliSign bit • Uᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      show Cᴴ = C from nativeStabilizerCheck_selfAdjoint hL c, pauliSign_conj] using
      congrArg Matrix.conjTranspose left
  change C * (U * X * Uᴴ) = (U * X * Uᴴ) * C
  rw [← Matrix.mul_assoc C (U * X) Uᴴ, ← Matrix.mul_assoc C U X, left,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (U * X) Uᴴ C, right, Matrix.mul_smul]

private def physicalPlane (I : FaceAxes) (b : Vertex L) :
    Finset (PhysicalFace (L := L)) :=
  Finset.univ.filter fun p => onCoordinatePlane I b (faceCoordinatesOf p.val)

private theorem mem_physicalPlane (I : FaceAxes) (b : Vertex L) (p : PhysicalFace (L := L)) :
    p ∈ physicalPlane I b ↔ onCoordinatePlane I b (faceCoordinatesOf p.val) := by
  simp [physicalPlane]

private theorem physicalPlane_primal_check_even (hL : 5 ≤ L) (I : FaceAxes)
    (b : Vertex L) (e : Edge (Fin L)) (he : legalEdge e) :
    Even (primalEdgeXSupport e ∩ physicalPlane I b).card := by
  obtain ⟨x, hx, _⟩ := (legal_iff_unique_anchor hL (· = e.axis) e.shape).mp he
  have geom : edgeAt (e.axis, x) = e := by
    cases e
    exact congrArg (Edge.mk _) hx
  let F := Equiv.ofBijective _ (physicalFaceCoordinates_bijective (L := L) hL)
  let set := (edgeStar (e.axis, x)).filter (onCoordinatePlane I b)
  have maps : set.map F.symm.toEmbedding = primalEdgeXSupport (edgeAt (e.axis, x)) ∩
      physicalPlane I b := by
    ext p
    have left : p ∈ set.map F.symm.toEmbedding ↔ F p ∈ set := by
      conv_lhs => rw [← F.symm_apply_apply p]
      exact Finset.mem_map' F.symm.toEmbedding
    rw [left, Finset.mem_inter, mem_primalEdgeXSupport_edgeAt hL, mem_physicalPlane]
    exact Finset.mem_filter
  rw [← geom, ← maps, Finset.card_map]
  exact edgeStar_onCoordinatePlane_even hL _ _ _

private theorem dual_check_map_primal (hL : 5 ≤ L) (e : Edge (Fin L)) (he : legalEdge e) :
    (primalEdgeXSupport e).map (dualToPhysicalFace hL).toEmbedding = dualEdgeZSupport e := by
  let D := dualToPhysicalFace (L := L) hL
  ext p
  have left : p ∈ (primalEdgeXSupport e).map D.toEmbedding ↔ D.symm p ∈ primalEdgeXSupport e := by
    conv_lhs => rw [← D.apply_symm_apply p]
    exact Finset.mem_map' D.toEmbedding
  rw [left, mem_dualEdgeZSupport_iff hL e he]
  simp [primalEdgeXSupport, D]

private def orientation01 : FaceAxes :=
  ⟨{0, 1}, by decide⟩

private def orientation23 : FaceAxes :=
  ⟨{2, 3}, by decide⟩

private theorem complement_orientation23 : orientation23.valᶜ = orientation01.val := by
  decide

private theorem faceKey_coordinates (p : Face (Fin L)) :
    faceKey p = native (faceCoordinatesOf p).1.val (faceCoordinatesOf p).2 := by
  unfold faceKey word native
  congr 1
  funext i
  by_cases hi : i = p.first ∨ i = p.second <;>
    simp [fact, faceCoordinatesOf, readAnchor, hi]

private theorem dual_face_coordinates (hL : 5 ≤ L) (p : PhysicalFace (L := L)) :
    let f := faceCoordinatesOf p.val
    let g := faceCoordinatesOf (dualToPhysicalFace hL p).val
    g.1.val = f.1.valᶜ ∧
      g.2 = fun i => if i ∈ f.1.val then f.2 i + 1 else f.2 i := by
  intro f g
  have h : faceKey (dualToPhysicalFace hL p).val = tileMap dualTile (faceKey p.val) :=
    (dualFace_spec hL p.property).2
  rw [faceKey_coordinates, faceKey_coordinates, dual_native] at h
  exact ⟨by simpa only [dirs_native] using congrArg dirs h,
    by simpa only [base_native] using congrArg baseOf h⟩

private def logicalZFaces : Finset (PhysicalFace (L := L)) :=
  physicalPlane orientation01 0

private def logicalXFaces (hL : 5 ≤ L) : Finset (PhysicalFace (L := L)) :=
  (physicalPlane orientation23 0).map (dualToPhysicalFace hL).toEmbedding

private theorem mem_logicalXFaces (hL : 5 ≤ L) (p : PhysicalFace (L := L)) :
    p ∈ logicalXFaces hL ↔
      (faceCoordinatesOf p.val).1.val = orientation01.val ∧
      ∀ i ∈ orientation01.val, (faceCoordinatesOf p.val).2 i = 0 := by
  let D := dualToPhysicalFace (L := L) hL
  let q := D.symm p
  let f := faceCoordinatesOf q.val
  let g := faceCoordinatesOf p.val
  have coords : g.1.val = f.1.valᶜ ∧
      g.2 = fun i => if i ∈ f.1.val then f.2 i + 1 else f.2 i := by
    simpa only [q, D, Equiv.apply_symm_apply] using dual_face_coordinates hL q
  have left : p ∈ logicalXFaces hL ↔ q ∈ physicalPlane orientation23 0 := by
    change p ∈ (physicalPlane orientation23 0).map D.toEmbedding ↔ _
    conv_lhs => rw [← D.apply_symm_apply p]
    exact Finset.mem_map' D.toEmbedding
  rw [left, mem_physicalPlane]
  change (f.1.val = orientation23.val ∧ ∀ i ∉ orientation23.val, f.2 i = 0) ↔ _
  change _ ↔ g.1.val = orientation01.val ∧ ∀ i ∈ orientation01.val, g.2 i = 0
  constructor
  · rintro ⟨dir, off⟩
    refine ⟨by rw [coords.1, dir, complement_orientation23], fun i hi => ?_⟩
    have h23 : i ∉ orientation23.val := Finset.mem_compl.mp (complement_orientation23.symm ▸ hi)
    simpa [coords.2, dir, h23] using off i h23
  · rintro ⟨dir, on⟩
    have dir' : f.1.val = orientation23.val := by
      have h := coords.1.symm.trans (dir.trans complement_orientation23.symm)
      simpa only [compl_compl] using congrArg (fun s : Finset Axis => sᶜ) h
    refine ⟨dir', fun i hi => ?_⟩
    have h01 : i ∈ orientation01.val := complement_orientation23 ▸ Finset.mem_compl.mpr hi
    simpa [coords.2, dir', hi] using on i h01

private theorem logical_faces_inter_card (hL : 5 ≤ L) :
    (logicalXFaces (L := L) hL ∩ logicalZFaces (L := L)).card = 1 := by
  let F := Equiv.ofBijective _ (physicalFaceCoordinates_bijective (L := L) hL)
  let q := F.symm (orientation01, 0)
  have qcoord : faceCoordinatesOf q.val = (orientation01, 0) := F.apply_symm_apply _
  have intersect : logicalXFaces hL ∩ logicalZFaces (L := L) = {q} := by
    ext p
    rw [Finset.mem_inter, mem_logicalXFaces hL, logicalZFaces, mem_physicalPlane,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨dir, on⟩, _, off⟩
      apply F.injective
      change faceCoordinatesOf p.val = faceCoordinatesOf q.val
      rw [qcoord]
      apply Prod.ext (Subtype.ext dir)
      funext i
      by_cases hi : i ∈ orientation01.val
      · exact on i hi
      · exact off i hi
    · rintro rfl
      simp [onCoordinatePlane, qcoord]
  simp [intersect]

private theorem physical_orientation01_of_coord (p : PhysicalFace (L := L))
    (h : (faceCoordinatesOf p.val).1.val = orientation01.val) :
    p.val.first = 0 ∧ p.val.second = 1 := by
  have coord : ({p.val.first, p.val.second} : Finset Axis) = {0, 1} := h
  have first : p.val.first = 0 ∨ p.val.first = 1 := by
    have a : p.val.first ∈ ({0, 1} : Finset Axis) := coord ▸ Finset.mem_insert_self _ _
    simpa using a
  have second : p.val.second = 0 ∨ p.val.second = 1 := by
    have a : p.val.second ∈ ({0, 1} : Finset Axis) :=
      coord ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simpa using a
  have ordered := p.val.ordered
  rcases first with first | first <;> rcases second with second | second <;>
    simp_all

private theorem logical_checks_commute (hL : 5 ≤ L) (c : Check (L := L)) :
    Commute (xProduct (logicalXFaces hL)) (nativeStabilizerCheck hL c) ∧
      Commute (zProduct (logicalZFaces (L := L))) (nativeStabilizerCheck hL c) := by
  cases c with
  | inl e =>
    by_cases he : legalEdge e
    · rw [nativeStabilizerCheck, ite_eq_left he]
      change Commute (xProduct (logicalXFaces hL)) (xProduct (primalEdgeXSupport e)) ∧
        Commute (zProduct (logicalZFaces (L := L))) (xProduct (primalEdgeXSupport e))
      exact ⟨xProduct_commute_xProduct _ _, (xProduct_commute_zProduct_of_even _ _
        (physicalPlane_primal_check_even hL orientation01 0 e he)).symm⟩
    · rw [nativeStabilizerCheck, ite_eq_right he]
      exact ⟨Commute.one_right _, Commute.one_right _⟩
  | inr e =>
    by_cases he : legalEdge e
    · rw [nativeStabilizerCheck, ite_eq_left he]
      change Commute (xProduct (logicalXFaces hL)) (zProduct (dualEdgeZSupport e)) ∧
        Commute (zProduct (logicalZFaces (L := L))) (zProduct (dualEdgeZSupport e))
      refine ⟨xProduct_commute_zProduct_of_even _ _ ?_, zProduct_commute_zProduct _ _⟩
      rw [logicalXFaces, ← dual_check_map_primal hL e he, ← Finset.map_inter, Finset.card_map,
        Finset.inter_comm]
      exact physicalPlane_primal_check_even hL orientation23 0 e he
    · rw [nativeStabilizerCheck, ite_eq_right he]
      exact ⟨Commute.one_right _, Commute.one_right _⟩

private theorem logical_couplings_commute (hL : 5 ≤ L) (a : SingleFaceLabel L)
    (retained : ¬ (a.face.first = 0 ∧ a.face.second = 1)) :
    Commute (xProduct (logicalXFaces hL)) (nativeCouplingPauli a) ∧
      Commute (zProduct (logicalZFaces (L := L))) (nativeCouplingPauli a) := by
  let p : PhysicalFace (L := L) := ⟨a.face, a.legal⟩
  have nx : p ∉ logicalXFaces hL :=
    fun h => retained (physical_orientation01_of_coord p ((mem_logicalXFaces hL p).mp h).1)
  have nz : p ∉ logicalZFaces (L := L) :=
    fun h => retained (physical_orientation01_of_coord p ((mem_physicalPlane _ _ p).mp h).1)
  have evenX : Even (logicalXFaces hL ∩ {p}).card := by
    simp [nx]
  have evenZ : Even (({p} : Finset (PhysicalFace (L := L))) ∩ logicalZFaces).card := by
    simp [Finset.inter_comm, nz]
  cases ha : a.kind with
  | x =>
    simp only [nativeCouplingPauli, ha]
    refine ⟨(pauliX_mul_xProduct_commute p _).symm, ?_⟩
    change zProduct logicalZFaces * pauliX p = pauliX p * zProduct logicalZFaces
    simpa using (xProduct_commute_zProduct_of_even _ _ evenZ).symm
  | z =>
    simp only [nativeCouplingPauli, ha]
    refine ⟨?_, (pauliZ_mul_zProduct_commute p _).symm⟩
    change xProduct (logicalXFaces hL) * pauliZ p = pauliZ p * xProduct (logicalXFaces hL)
    simpa using xProduct_commute_zProduct_of_even _ _ evenX

/-- In the physical model with both single-face couplings at orientation
01 deleted, two self-adjoint involutions anticommute and are fixed for
every allowed Hamiltonian shift and retained rate. -/
theorem native_removed_zero_one_orientation_fixed_logical_qubit (hL : 5 ≤ L) :
    ∃ S T : Finset (PhysicalFace (L := L)),
      (∀ p ∈ S ∪ T, p.val.first = 0 ∧ p.val.second = 1) ∧
      let A := xProduct S
      let B := zProduct T
      Aᴴ = A ∧ Bᴴ = B ∧ A * A = 1 ∧ B * B = 1 ∧ A * B = -(B * A) ∧
        ∀ (wX wZ : Edge (Fin L) → ℝ) (HLS : NativeOperator L)
          (rate : SingleFaceLabel L → ℝ → ℝ),
          HLS ∈ nativeStabilizerAlgebra hL →
          (∀ a : SingleFaceLabel L, a.face.first = 0 ∧ a.face.second = 1 → ∀ ω, rate a ω = 0) →
          ∀ Y : NativeOperator L,
            Matrix.trace (A * nativeDaviesGenerator hL wX wZ HLS rate Y) = 0 ∧
            Matrix.trace (B * nativeDaviesGenerator hL wX wZ HLS rate Y) = 0 ∧
            Matrix.trace ((Complex.I • (A * B)) * nativeDaviesGenerator hL wX wZ HLS rate Y) = 0 := by
  let S := logicalXFaces (L := L) hL
  let T := logicalZFaces (L := L)
  have anticommute : xProduct S * zProduct T = -(zProduct T * xProduct S) := by
    have card : (S.filter fun p => p ∈ T).card = 1 := by
      rw [show (S.filter fun p => p ∈ T) = S ∩ T from rfl]
      exact logical_faces_inter_card hL
    rw [xProduct_mul_zProduct, pauliCommutationSign, card, pow_one, neg_smul, one_smul]
  have thirdSelfAdjoint : (Complex.I • (xProduct S * zProduct T))ᴴ =
      Complex.I • (xProduct S * zProduct T) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      xProduct_selfAdjoint, zProduct_selfAdjoint,
      show star Complex.I = -Complex.I by simp, neg_smul, ← smul_neg, ← anticommute]
  have supported : ∀ p ∈ S ∪ T, p.val.first = 0 ∧ p.val.second = 1 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hx | hz
    · exact physical_orientation01_of_coord p ((mem_logicalXFaces hL p).mp hx).1
    · exact physical_orientation01_of_coord p ((mem_physicalPlane _ _ p).mp hz).1
  refine ⟨S, T, supported, xProduct_selfAdjoint S, zProduct_selfAdjoint T,
    xProduct_mul_self S, zProduct_mul_self T, anticommute, ?_⟩
  intro wX wZ HLS rate hel deleted Y
  have hc : ∀ c, Commute (Complex.I • (xProduct S * zProduct T)) (nativeStabilizerCheck hL c) :=
    fun c => ((logical_checks_commute hL c).1.mul_left (logical_checks_commute hL c).2).smul_left _
  have hr : ∀ a : SingleFaceLabel L, ¬ (a.face.first = 0 ∧ a.face.second = 1) →
      Commute (Complex.I • (xProduct S * zProduct T)) (nativeCouplingPauli a) :=
    fun a h => ((logical_couplings_commute hL a h).1.mul_left (logical_couplings_commute hL a h).2).smul_left _
  exact ⟨native_removed_zero_one_orientation_trace_fixed hL wX wZ HLS rate _
      (xProduct_selfAdjoint S) hel (fun c => (logical_checks_commute hL c).1)
      (fun a h => (logical_couplings_commute hL a h).1) deleted Y,
    native_removed_zero_one_orientation_trace_fixed hL wX wZ HLS rate _
      (zProduct_selfAdjoint T) hel (fun c => (logical_checks_commute hL c).2)
      (fun a h => (logical_couplings_commute hL a h).2) deleted Y,
    native_removed_zero_one_orientation_trace_fixed hL wX wZ HLS rate _
      thirdSelfAdjoint hel hc hr deleted Y⟩

/-- Dressing by a listed stabilizer preserves the physical conjugation
channel on outputs of the native Gibbs encoder. -/
theorem native_thermal_dressed_conjugation_eq (hL : 5 ≤ L) (R : R1BData (L := L))
    (wX wZ : Edge (Fin L) → ℝ) (V : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ)
    (hV : Vᴴ * V = 1) (hVcode : nativeSyndromeProjector hL zeroSyndrome * V = V)
    (c : Check (L := L)) (P : NativeOperator L) (X : Matrix (Fin 64) (Fin 64) ℂ) :
    let ρ := thermalEncoder hL R wX wZ V X
    let G := nativeStabilizerCheck hL c
    (P * G) * ρ * (P * G)ᴴ = P * ρ * Pᴴ :=
  native_dressed_coupling_conjugation_eq hL c P (thermalEncoder hL R wX wZ V X)
    (native_thermal_encoder_commutes_check hL R wX wZ V hV hVcode c X)

end
end PaperA.NativeCheckAlgebra
-/
-- P1 END PaperA.NativeDressedCouplingGeometry

-- P1 SOURCE PaperA.NativeRestrictedBath block
/-
module

public import PaperA.NativeDavies

/-! A trace-pairing criterion for fixed observables of a restricted bath. -/

@[expose] public section
namespace PaperA.NativeDavies

noncomputable section
open scoped Classical Matrix
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativeChecks PaperA.NativeCheckAlgebra PaperA.NativePauli

variable {L : ℕ} [NeZero L]

private theorem commute_factor (O G : NativeOperator L) (h : Commute O G) (b : Bool) :
    Commute O (stabilizerFactor G b) := by
  unfold stabilizerFactor
  exact ((Commute.one_right O).add_right (h.smul_right _)).smul_right _

private theorem commute_projector (hL : 5 ≤ L) (O : NativeOperator L)
    (checks : ∀ c, Commute O (nativeStabilizerCheck hL c)) (s : Syndrome (L := L)) :
    Commute O (nativeSyndromeProjector hL s) := by
  unfold nativeSyndromeProjector stabilizerProjector
  apply Commute.list_prod_right
  intro A hA
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hA
  exact commute_factor O _ (checks c) _

private theorem commute_stabilizer_algebra (hL : 5 ≤ L) (O : NativeOperator L)
    (checks : ∀ c, Commute O (nativeStabilizerCheck hL c))
    (H : NativeOperator L) (hH : H ∈ nativeStabilizerAlgebra hL) : Commute O H := by
  change H ∈ Algebra.adjoin ℂ (Set.range (nativeStabilizerCheck hL)) at hH
  induction hH using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨c, rfl⟩ := hA
    exact checks c
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Commute.one_right O).smul_right r
  | add A B _ _ ha hb => exact ha.add_right hb
  | mul A B _ _ ha hb => exact ha.mul_right hb

private theorem trace_commutator_zero (O H Y : NativeOperator L) (h : Commute O H) :
    Matrix.trace (O * (H * Y - Y * H)) = 0 := by
  have rotate : Matrix.trace (O * (Y * H)) = Matrix.trace (O * (H * Y)) := by
    rw [Matrix.trace_mul_cycle' O Y H, ← Matrix.mul_assoc H O Y, ← h.eq, Matrix.mul_assoc O H Y]
  rw [Matrix.mul_sub, Matrix.trace_sub, rotate, sub_self]

private theorem trace_dissipator_zero (O A Y : NativeOperator L) (oh : Oᴴ = O)
    (comm : Commute O A) : Matrix.trace (O * daviesDissipator A Y) = 0 := by
  have adj : Commute O Aᴴ := by
    change O * Aᴴ = Aᴴ * O
    simpa only [Matrix.conjTranspose_mul, oh] using
      congrArg Matrix.conjTranspose comm.eq.symm
  let B := Aᴴ * A
  have bcomm : Commute O B := adj.mul_right comm
  have jump : Matrix.trace (O * (A * Y * Aᴴ)) = Matrix.trace (O * (B * Y)) := by
    calc
      _ = Matrix.trace (Aᴴ * (O * (A * Y))) := Matrix.trace_mul_cycle' O (A * Y) Aᴴ
      _ = Matrix.trace (O * (B * Y)) := by
        rw [← Matrix.mul_assoc Aᴴ O (A * Y), ← adj.eq, Matrix.mul_assoc O Aᴴ (A * Y),
          ← Matrix.mul_assoc Aᴴ A Y]
  have right : Matrix.trace (O * (Y * B)) = Matrix.trace (O * (B * Y)) := by
    rw [Matrix.trace_mul_cycle' O Y B, ← Matrix.mul_assoc B O Y, ← bcomm.eq,
      Matrix.mul_assoc O B Y]
  change Matrix.trace (O * (A * Y * Aᴴ - (1 / 2 : ℂ) • (B * Y + Y * B))) = 0
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_add, jump, right]
  change Matrix.trace (O * (B * Y)) - (1 / 2 : ℂ) *
    (Matrix.trace (O * (B * Y)) + Matrix.trace (O * (B * Y))) = 0
  ring

/-- In the bath with the 01 orientation deleted, an observable commuting
with the stabilizers and every retained coupling has zero Heisenberg
derivative, expressed in the trace pairing with every physical matrix. -/
theorem native_removed_zero_one_orientation_trace_fixed
    (hL : 5 ≤ L) (wX wZ : Edge (Fin L) → ℝ)
    (HLS : NativeOperator L) (rate : SingleFaceLabel L → ℝ → ℝ)
    (O : NativeOperator L) (oh : Oᴴ = O) (hel : HLS ∈ nativeStabilizerAlgebra hL)
    (checks : ∀ c, Commute O (nativeStabilizerCheck hL c))
    (couplings : ∀ a : SingleFaceLabel L, ¬ (a.face.first = 0 ∧ a.face.second = 1) →
      Commute O (nativeCouplingPauli a))
    (deleted : ∀ a : SingleFaceLabel L, a.face.first = 0 ∧ a.face.second = 1 → ∀ ω, rate a ω = 0)
    (Y : NativeOperator L) :
    Matrix.trace (O * nativeDaviesGenerator hL wX wZ HLS rate Y) = 0 := by
  let H := nativeHamiltonian hL wX wZ + HLS
  have hc : Commute O H := by
    apply Commute.add_right _ (commute_stabilizer_algebra hL O checks HLS hel)
    unfold nativeHamiltonian
    exact Commute.sum_right _ _ _ (fun c _ => (commute_factor O _ (checks c) true).smul_right _)
  have hd : ∀ a : SingleFaceLabel L, ∀ ω : ℝ,
      Matrix.trace (O * ((rate a ω : ℂ) • daviesDissipator
        (nativeDaviesJump hL wX wZ a ω) Y)) = 0 := by
    intro a ω
    by_cases removed : a.face.first = 0 ∧ a.face.second = 1
    · simp [deleted a removed ω]
    · have hp : Commute O (nativeFrequencyProjector hL wX wZ a ω) := by
        unfold nativeFrequencyProjector
        exact Commute.sum_right _ _ _ (fun s _ => commute_projector hL O checks s)
      have hj : Commute O (nativeDaviesJump hL wX wZ a ω) :=
        (couplings a removed).mul_right hp
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_dissipator_zero O _ Y oh hj, smul_zero]
  change Matrix.trace (O * ((-Complex.I) • (H * Y - Y * H) +
    ∑ a : SingleFaceLabel L, ∑ ω ∈ bohrFrequencies hL wX wZ a,
      (rate a ω : ℂ) • daviesDissipator (nativeDaviesJump hL wX wZ a ω) Y)) = 0
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
    trace_commutator_zero O H Y hc, smul_zero, zero_add, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_eq_zero (fun ω _ => hd a ω)

end
end PaperA.NativeDavies
-/
-- P1 END PaperA.NativeRestrictedBath
