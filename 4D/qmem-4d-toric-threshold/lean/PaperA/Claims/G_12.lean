module

public import PaperA.DaviesComparison
public import PaperA.DiagonalPauliComparison
public import PaperA.EntanglementWitness
public import PaperA.ExactPauliLift
public import PaperA.LogicalFiber
public import PaperA.LogicalSignDecomposition
public import PaperA.MeasurePrepare
public import PaperA.NativeCodeIsometry
public import PaperA.PauliBlockChannel
public import PaperA.PauliCommonDeadline
public import PaperA.PauliDiamondNorm
public import PaperA.PauliFiberDecay
public import PaperA.PauliGibbs
public import PaperA.PauliKilledReduction
public import PaperA.PauliQuotient
public import PaperA.PauliSlabKilledBridge
public import PaperA.PauliSlabSpectralReduction
public import PaperA.PauliSourceBound
public import PaperA.RecoveryComparison
public import PaperA.SlabFineHaloComparison
public import PaperA.SlabFineHaloScale
public import PaperA.SlabFineLatticePaths
public import PaperA.SlabFineLocalResults
public import PaperA.SlabLocalDeadline
public import PaperA.SlabStrictHotDeadline
public import PaperA.SyndromePreparation

/-!
# G.12 · Common deadline for arbitrary encodings

Paper label: ae:thm:arbitrary-qubit.

Checked Lean declarations:
- `PaperA.EntanglementWitness.entanglementBreaking_diamond_distance_ge`
- `PaperA.EntanglementWitness.diamond_distance_ge_of_entanglementBreaking_approx`
- `PaperA.MeasurePrepare.measurePrepare_entanglementBreaking`
- `PaperA.RecoveryComparison.native_recovery_error_ge`
- `PaperA.DaviesComparison.native_approximation_le`
- `PaperA.DaviesComparison.native_deadline_of_diagonal_bound`
- `PaperA.SyndromePreparation.syndromeGenerator_mulVec`
- `PaperA.SyndromePreparation.nativeComparisonMap_entanglementBreaking`
- `PaperA.SyndromePreparation.nativeEvolutionMap_syndromeState`
- `PaperA.PauliQuotient.nativeCheckLabels_span`
- `PaperA.PauliQuotient.syndrome_marginal`
- `PaperA.PauliQuotient.preparedState_eq_quotient_marginal`
- `PaperA.LogicalFiber.logicalKernelCoordinates`
- `PaperA.LogicalFiber.syndromeFiber_card`
- `PaperA.LogicalFiber.pauliClass_card`
- `PaperA.LogicalFiber.logicalAverage_eq_fiber_average`
- `PaperA.LogicalFiber.logicalAverage_idempotent`
- `PaperA.LogicalFiber.generator_comp_logicalAverage`
- `PaperA.PauliBlockChannel.blockChannel_of_representatives`
- `PaperA.PauliBlockChannel.amplify_blockChannel_of_representatives`
- `PaperA.PauliBlockChannel.blockChannel_isChannel`
- `PaperA.PauliBlockChannel.blockChannel_move`
- `PaperA.ExactPauliLift.amplify_blockChannel_supported`
- `PaperA.ExactPauliLift.referenceDaviesGenerator_blockChannel`
- `PaperA.ExactPauliLift.nativeHeatBathGenerator_blockChannel`
- `PaperA.ExactPauliLift.nativeEvolutionMap_comp_blockChannel`
- `PaperA.ExactPauliLift.amplify_nativeEvolution_comp_blockChannel`
- `PaperA.ExactPauliLift.pauliKernel_probability`
- `PaperA.PauliDiamondNorm.diamondNorm_signed_blockChannel_le`
- `PaperA.PauliDiamondNorm.diamondNorm_signed_blockChannel_eq_of_trace_orthogonal`
- `PaperA.PauliDiamondNorm.blockEmbedding_trace_orthogonal`
- `PaperA.PauliDiamondNorm.diamondNorm_signed_blockChannel`
- `PaperA.DiagonalPauliComparison.twirl_blockChannel`
- `PaperA.DiagonalPauliComparison.centeredPauliRow_eq_sub_logicalAverage`
- `PaperA.DiagonalPauliComparison.diamondNorm_blockChannel_sub_prepared`
- `PaperA.DiagonalPauliComparison.nativeDiagonal_error_le_of_row_bound`
- `PaperA.DiagonalPauliComparison.native_deadline_of_pauli_row_bound`
- `PaperA.PauliGibbs.pauliGibbsWeight_sum`
- `PaperA.PauliGibbs.generator_detailedBalance`
- `PaperA.PauliGibbs.kernel_detailedBalance`
- `PaperA.PauliGibbs.pauliGibbsWeight_stationary`
- `PaperA.PauliGibbs.pauliDensity_evolve`
- `PaperA.PauliGibbs.pauliPointMassDensity_evolve`
- `PaperA.PauliGibbs.logicalAverage_evolve`
- `PaperA.PauliGibbs.logicalAverage_centeredPointMassDensity`
- `PaperA.PauliGibbs.centeredPointMassDensity_evolve`
- `PaperA.PauliGibbs.centeredPointMassDensity_normSq`
- `PaperA.DiagonalPauliComparison.centeredPauliRow_eq_weight_mul_evolve`
- `PaperA.PauliFiberDecay.pauliDirichletForm_eq_neg_weighted`
- `PaperA.PauliFiberDecay.weightedNormSq_evolve_le_of_gap`
- `PaperA.PauliFiberDecay.centeredPauliRow_l1_le_of_gap`
- `PaperA.PauliKilledReduction.syndromeModulus_normSq_and_energy`
- `PaperA.PauliKilledReduction.pauliTranslationForm_eq_four_of_odd`
- `PaperA.PauliKilledReduction.pauliDirichletForm_ge_half_of_sign_mode`
- `PaperA.LogicalSignDecomposition.logicalMembraneBasis`
- `PaperA.LogicalSignDecomposition.pauliDirichletForm_ge_half_of_killed`
- `PaperA.PauliSourceBound.inv_syndromeGibbsWeight_le`
- `PaperA.PauliSourceBound.centeredPauliRow_l1_le_envelope`
- `PaperA.PauliSourceBound.nativeDiagonal_error_le_envelope`
- `PaperA.PauliCommonDeadline.diagonalEnvelope_le_of_deadline`
- `PaperA.PauliCommonDeadline.native_common_deadline_of_polynomial_gap`
- `PaperA.PauliCommonDeadline.commonDeadline_le_polynomial`
- `PaperA.NativePauli.exists_nativeCodeIsometry`
- `PaperA.PauliSlabScan.native_common_deadline_of_physicalKilled`
- `PaperA.PauliSlabScan.nativeLogicalFiberGap_ge_half_minKilled`
- `PaperA.NativeCellGap.MacroScanGeometry.native_common_deadline_of_reached_marks`
- `PaperA.NativeCellGap.MacroScanGeometry.native_common_deadline_of_uniform_fine_halo`
- `PaperA.NativeCellGap.MacroScanGeometry.fineSiteLocalGood_of_latticeUniqueness`
- `PaperA.NativeCellGap.MacroScanGeometry.gridUniformFineHaloFailure_of_induced_uniqueness`
- `PaperA.NativeCellGap.exists_gridUniformFineHaloFailure_of_uniform_free_arm`
- `PaperA.NativeCellGap.exists_native_common_deadline_strictHot`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKAnnularHalvingHistory block
/-
module

public import PaperA.FKAnnularHalvingScale

/-! The half-band probability bound on the actual annular stage history. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical
open Filter
open PaperA.FiniteBadEvents PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity
open PaperA.NativeCellGap

/-- In the current history, only the internal bonds in this annulus
have been exposed. -/
def exposedAnnulus (T lo hi : ℕ) (ω : Finset (BoxBond T)) : Finset (BoxBond T) :=
  ω.filter (annulusBond T lo hi)

/-- Count the active classes using the base sample and the revealed
part of its independent sprinkling. -/
def annularActiveCount {T : ℕ} (b r : ℕ) (base seen : Finset (BoxBond T)) : ℕ :=
  letI : DecidableEq (BoxBond T) := Classical.decEq _
  (cubeSeedClasses b r (show base ⊆ base ∪ seen from Finset.subset_union_left)).card

private theorem mem_mapped_restrictTo {E : Type*} (p : E → Prop) (ω : Finset E) (e : E) :
    e ∈ (restrictTo p ω).map ⟨Subtype.val, Subtype.val_injective⟩ ↔ e ∈ ω ∧ p e := by
  constructor
  · intro hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hm
    exact ⟨(mem_restrictTo p ω a).mp ha, a.property⟩
  · rintro ⟨he,hp⟩
    exact Finset.mem_map.mpr ⟨⟨e,hp⟩, (mem_restrictTo p ω _).mpr he, rfl⟩

private theorem union_exposedAnnulus {T lo mid hi : ℕ} (hl : lo ≤ mid) (hh : mid ≤ hi)
    (ω : Finset (BoxBond T)) :
    letI : DecidableEq (BoxBond T) := Classical.decEq _
    exposedAnnulus T mid hi ω ∪
      (restrictTo (annulusBond T lo mid) ω).map ⟨Subtype.val, Subtype.val_injective⟩ =
      exposedAnnulus T lo hi ω := by
  letI : DecidableEq (BoxBond T) := Classical.decEq _
  ext e
  simp only [Finset.mem_union, mem_mapped_restrictTo, exposedAnnulus, Finset.mem_filter]
  have hlo : cubeBond T lo e → cubeBond T mid e :=
    fun h => ⟨fineCube_widen hl h.1, fineCube_widen hl h.2⟩
  have hhi : cubeBond T mid e → cubeBond T hi e :=
    fun h => ⟨fineCube_widen hh h.1, fineCube_widen hh h.2⟩
  unfold annulusBond
  tauto

set_option maxHeartbeats 1600000 in
/-- Eq. `sharp:eq:halving` on each fiber of the actual stage observation.
The right side carries the observation mass, so the estimate also applies
to observations of probability zero. -/
theorem eventually_halvingFailure_on_exposed_history {C σ : ℝ} (hC : 0 < C)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∀ᶠ T : ℕ in atTop, ∀ {b R : ℕ} (hR : R ≤ T) (hb : b ≤ R) (hb₀ : 0 < b)
      (base : Finset (BoxBond T)) (dense : BaseDense T R (densitySpacing C T) base)
      (i : ℕ) (hfit : (i+8)*annularStride T ≤ b) (seen : Finset (BoxBond T)),
      let radius (k : ℕ) := b - k*annularStride T
      let observed (ω : Finset (BoxBond T)) := exposedAnnulus T (radius i) b ω = seen
      eventMass (bernoulliMass σ) (fun ω : Finset (BoxBond T) =>
        (max 1 (annularActiveCount b (radius i) base seen / 2) <
          annularActiveCount b (radius (i+8)) base
            (exposedAnnulus T (radius (i+8)) b ω)) ∧ observed ω) ≤
        (3*80^3 : ℝ) * (T : ℝ)^9 * Real.exp (-((T : ℝ) ^ (1/4 : ℝ))) *
          eventMass (bernoulliMass σ) observed := by
  filter_upwards [eventually_halvingFailure_mass_le hC hσ hσ₁] with T step
  intro b R hR hb hb₀ base dense i hfit seen
  letI : DecidableEq (BoxBond T) := Classical.decEq _
  let d := annularStride T
  let start := b - i*d
  -- Keep the relative level-zero expression in the type of the fresh bonds.
  let first := start - 0*d
  let stop := start - 8*d
  let fresh := annulusBond T stop first
  let past := annulusBond T start b
  let observed (ω : Finset (BoxBond T)) := exposedAnnulus T start b ω = seen
  let stage := base ∪ seen
  have hstage : base ⊆ stage := Finset.subset_union_left
  have hstart : start ≤ b := Nat.sub_le ..
  have hstop : stop ≤ start := Nat.sub_le ..
  have first_eq : first = start := by simp [first]
  have hroom : 8*d ≤ start := by
    dsimp [start]
    change (i+8)*d ≤ b at hfit
    rw [Nat.add_mul] at hfit
    omega
  let oldLift : {e // ¬fresh e} ↪ BoxBond T := ⟨Subtype.val, Subtype.val_injective⟩
  let lift : {e // fresh e} ↪ BoxBond T := ⟨Subtype.val, Subtype.val_injective⟩
  let history (γ : Finset {e // ¬fresh e}) := (γ.map oldLift).filter past = seen
  have history_eq (ω : Finset (BoxBond T)) :
      history (restrictTo (fun e => ¬fresh e) ω) = observed ω := by
    have same : ((restrictTo (fun e => ¬fresh e) ω).map oldLift).filter past =
        exposedAnnulus T start b ω := by
      ext e
      simp only [Finset.mem_filter, oldLift, mem_mapped_restrictTo, exposedAnnulus, past]
      have separate : annulusBond T start b e → ¬ fresh e := fun hp hf =>
        hp.2 (by simpa only [first_eq] using hf.1)
      tauto
    simp only [history, observed, same]
  have mass_eq (inst : Fintype {e // ¬fresh e}) :
      (letI := inst; eventMass (bernoulliMass σ) history) =
      eventMass (bernoulliMass σ) observed := by
    have sameMass (other : Fintype {e // ¬fresh e}) :
        (letI := inst; eventMass (bernoulliMass σ) history) =
          (letI := other; eventMass (bernoulliMass σ) history) := by
      rw [Subsingleton.elim inst other]
    calc
      _ = eventMass (bernoulliMass σ)
          (fun ω => history (restrictTo (fun e => ¬fresh e) ω)) :=
        (sameMass _).trans (bernoulliEvent_restrict (fun e => ¬fresh e) σ history).symm
      _ = _ := congrArg (eventMass (bernoulliMass σ)) (funext history_eq)
  have stepBound := step hstage hR hb hb₀ dense hstart hroom
  dsimp only at stepBound
  simp only [Nat.zero_mul, Nat.sub_zero] at stepBound
  have bound := stepBound history
  rw [mass_eq _] at bound
  simp only [Nat.add_mul, ← Nat.sub_sub]
  change eventMass (bernoulliMass σ) (fun ω : Finset (BoxBond T) =>
    (max 1 (annularActiveCount b start base seen / 2) <
      annularActiveCount b stop base (exposedAnnulus T stop b ω)) ∧ observed ω) ≤ _
  refine (eventMass_mono (bernoulliMass_nonneg hσ.le hσ₁) ?_).trans bound
  intro ω hω
  have graphEq : stage ∪ (restrictTo fresh ω).map lift =
      base ∪ exposedAnnulus T stop b ω := by
    change (base ∪ seen) ∪ (restrictTo fresh ω).map lift = _
    have hseen : exposedAnnulus T first b ω = seen := by simpa only [first_eq] using hω.2
    rw [← hseen, Finset.union_assoc]
    exact congrArg (fun add => base ∪ add)
      (union_exposedAnnulus (lo := stop) (mid := first) (hi := b)
        (by rwa [first_eq]) (by rwa [first_eq]) ω)
  have countEq {s t : Finset (BoxBond T)} (hs : base ⊆ s) (ht : base ⊆ t) (e : s = t) :
      (cubeSeedClasses b stop hs).card = (cubeSeedClasses b stop ht).card := by
    subst t
    rfl
  refine ⟨?_, (history_eq ω).mpr hω.2⟩
  have added : stage ⊆ stage ∪ (restrictTo fresh ω).map lift := Finset.subset_union_left
  change max 1 (annularActiveCount b start base seen / 2) <
    (cubeSeedClasses b stop (hstage.trans added)).card
  calc
    _ < annularActiveCount b stop base (exposedAnnulus T stop b ω) := hω.1
    _ = _ := (countEq (hstage.trans added) Finset.subset_union_left graphEq).symm

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularHalvingHistory

-- P1 SOURCE PaperA.FKAnnularIteration block
/-
module

public import PaperA.FKAnnularHalvingHistory

/-! Iteration of the eight-level halving estimate on one sprinkling sample. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical BigOperators
open Filter
open PaperA.FiniteBadEvents PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity

def annularLevelRadius (T b i : ℕ) : ℕ := b - i * annularStride T

def annularStages (T b inner : ℕ) : ℕ := (b - inner) / annularStride T

/-- Every level uses the same full sprinkling sample, restricted to the
bonds exposed at that level. -/
def annularLevelCount {T : ℕ} (b i : ℕ) (base ω : Finset (BoxBond T)) : ℕ :=
  let r := annularLevelRadius T b i
  annularActiveCount b r base (exposedAnnulus T r b ω)

theorem annularLevelRadius_antitone (T b : ℕ) : Antitone (annularLevelRadius T b) :=
  fun _ _ h => Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) b

theorem inner_le_finalRadius (T b inner : ℕ) (h : inner ≤ b) :
    inner ≤ annularLevelRadius T b (annularStages T b inner) := by
  have fits := Nat.div_mul_le_self (b-inner) (annularStride T)
  unfold annularLevelRadius annularStages
  omega

theorem annularLevelCount_antitone {T : ℕ} (b : ℕ) (base ω : Finset (BoxBond T)) :
    Antitone (fun i => annularLevelCount b i base ω) := by
  letI : DecidableEq (BoxBond T) := Classical.decEq _
  intro i j hij
  let r := annularLevelRadius T b i
  let s := annularLevelRadius T b j
  let first := base ∪ exposedAnnulus T r b ω
  let later := base ∪ exposedAnnulus T s b ω
  have hs : s ≤ r := annularLevelRadius_antitone T b hij
  have keep : first ⊆ later := by
    intro edge he
    rcases Finset.mem_union.mp he with hb | he
    · exact Finset.mem_union_left _ hb
    · obtain ⟨hw, ha⟩ := Finset.mem_filter.mp he
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, annulusBond_mono hs le_rfl ha⟩)
  have addBase : base ⊆ first := Finset.subset_union_left
  change (cubeSeedClasses b s (addBase.trans keep)).card ≤ (cubeSeedClasses b r addBase).card
  exact stageClasses_card_later_le (boxGraph T) addBase keep (boundarySeeds T b base)
    (fun u hu => (mem_cubeVertices u).mpr (fineCube_widen hs ((mem_cubeVertices u).mp hu)))

theorem annularLevelCount_le_seedCount {T : ℕ} (b i : ℕ) (base ω : Finset (BoxBond T)) :
    annularLevelCount b i base ω ≤ (boundarySeeds T b base).card :=
  Finset.card_image_le.trans (Finset.card_le_card Finset.inter_subset_right)

private theorem le_one_of_successful_halvings (count : ℕ → ℕ) (steps : ℕ)
    (initial : count 0 ≤ 2^steps) (success : ∀ j < steps, count (j+1) ≤ max 1 (count j/2)) :
    count steps ≤ 1 := by
  have estimate : ∀ j ≤ steps, count j ≤ 2^(steps-j) := by
    intro j
    induction j with
    | zero => simpa only [Nat.sub_zero] using fun _ => initial
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      rw [show steps-j = (steps-(j+1))+1 by omega, pow_succ] at prev
      refine (success j (by omega)).trans (max_le ?_ ?_)
      · exact Nat.one_le_pow _ _ (by decide)
      · exact (Nat.div_le_div_right prev).trans (by simp)
  simpa only [Nat.sub_self, pow_zero] using estimate steps le_rfl

def annularHalvingBound (T : ℕ) : ℝ :=
  (3*80^3 : ℝ) * (T : ℝ)^9 * Real.exp (-((T : ℝ) ^ (1/4 : ℝ)))

set_option maxHeartbeats 1300000 in
/-- Integrating the bound over all realized histories gives the
unconditional single-step bound for a fixed base configuration. -/
theorem eventually_annularHalvingFailure_mass_le {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∀ᶠ T : ℕ in atTop, ∀ {b R : ℕ} (hR : R ≤ T) (hb : b ≤ R) (hb₀ : 0 < b)
      (base : Finset (BoxBond T)) (dense : BaseDense T R (densitySpacing C T) base)
      (i : ℕ) (hfit : (i+8)*annularStride T ≤ b),
      eventMass (bernoulliMass σ) (fun ω => max 1 (annularLevelCount b i base ω / 2) <
        annularLevelCount b (i+8) base ω) ≤ annularHalvingBound T := by
  filter_upwards [eventually_halvingFailure_on_exposed_history hC hσ hσ₁] with T conditional
  intro b R hR hb hb₀ base dense i hfit
  let observation := exposedAnnulus T (annularLevelRadius T b i) b
  let bad (ω : Finset (BoxBond T)) := max 1 (annularLevelCount b i base ω / 2) <
    annularLevelCount b (i+8) base ω
  have fiber (seen : Finset (BoxBond T)) :
      eventMass (bernoulliMass σ) (fun ω => bad ω ∧ observation ω = seen) ≤
        annularHalvingBound T * eventMass (bernoulliMass σ) (fun ω => observation ω = seen) := by
    refine (eventMass_mono (bernoulliMass_nonneg hσ.le hσ₁) ?_).trans
      (conditional hR hb hb₀ base dense i hfit seen)
    intro ω hω
    refine ⟨?_, hω.2⟩
    change max 1 (annularActiveCount b (annularLevelRadius T b i) base seen / 2) <
      annularLevelCount b (i+8) base ω
    rw [← hω.2]
    exact hω.1
  have bound := eventMass_inter_le_of_fiber (bernoulliMass σ) observation bad
    (fun _ => True) (annularHalvingBound T) fiber
  have full : eventMass (bernoulliMass σ) (fun _ : Finset (BoxBond T) => True) = 1 := by
    simp only [eventMass, ite_true, bernoulliMass_sum]
  rw [full, mul_one] at bound
  simpa only [and_true] using bound

set_option maxHeartbeats 1400000 in
/-- Union bound on one sprinkling sample across consecutive eight-level
blocks, with the remaining levels covered by monotonicity. -/
theorem eventually_finalStage_count_gt_one_mass_le {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∀ᶠ T : ℕ in atTop, ∀ {b inner R : ℕ} (hR : R ≤ T) (hb : b ≤ R) (hb₀ : 0 < b)
      (base : Finset (BoxBond T)) (dense : BaseDense T R (densitySpacing C T) base)
      (enough : (boundarySeeds T b base).card ≤ 2^(annularStages T b inner / 8)),
      eventMass (bernoulliMass σ) (fun ω => 1 <
        annularLevelCount b (annularStages T b inner) base ω) ≤
        ((annularStages T b inner / 8 : ℕ) : ℝ) * annularHalvingBound T := by
  filter_upwards [eventually_annularHalvingFailure_mass_le hC hσ hσ₁] with T step
  intro b inner R hR hb hb₀ base dense enough
  let levels := annularStages T b inner
  let blocks := levels/8
  let bad (j : ℕ) (ω : Finset (BoxBond T)) := max 1 (annularLevelCount b (8*j) base ω / 2) <
    annularLevelCount b (8*j+8) base ω
  have fit : 8*blocks ≤ levels := by simpa [blocks, Nat.mul_comm] using Nat.div_mul_le_self levels 8
  have covered (ω : Finset (BoxBond T)) (hω : 1 < annularLevelCount b levels base ω) :
      ∃ j ∈ Finset.range blocks, bad j ω := by
    by_contra! no
    have success (j : ℕ) (hj : j < blocks) :
        annularLevelCount b (8*(j+1)) base ω ≤ max 1 (annularLevelCount b (8*j) base ω / 2) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.le_of_not_gt (no j (Finset.mem_range.mpr hj))
    have initial : annularLevelCount b (8*0) base ω ≤ 2^blocks :=
      (annularLevelCount_le_seedCount b _ base ω).trans enough
    have last := le_one_of_successful_halvings (fun j => annularLevelCount b (8*j) base ω)
      blocks initial success
    exact (not_lt_of_ge ((annularLevelCount_antitone b base ω fit).trans last)) hω
  have perBlock (j : ℕ) (hj : j ∈ Finset.range blocks) :
      eventMass (bernoulliMass σ) (bad j) ≤ annularHalvingBound T := by
    have hi : 8*j+8 ≤ levels := by
      have := Finset.mem_range.mp hj
      omega
    have fits : (8*j+8)*annularStride T ≤ b :=
      (Nat.mul_le_mul_right _ hi).trans ((Nat.div_mul_le_self (b-inner) _).trans (Nat.sub_le ..))
    exact step hR hb hb₀ base dense (8*j) fits
  calc
    _ ≤ ∑ j ∈ Finset.range blocks, eventMass (bernoulliMass σ) (bad j) :=
      eventMass_le_sum (bernoulliMass_nonneg hσ.le hσ₁) _ _ bad covered
    _ ≤ ∑ _ ∈ Finset.range blocks, annularHalvingBound T := Finset.sum_le_sum perBlock
    _ = _ := by simp [blocks, levels]

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularIteration

-- P1 SOURCE PaperA.FKAnnularLocalConditional block
/-
module

public import PaperA.FKAnnularSuitableUniqueness
public import PaperA.FKBernoulliEmbedding
public import PaperA.FKInducedHaloPair

/-! Appendix I's local uniqueness bound on the actual exterior fibers. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical BigOperators Topology
open Filter PaperA.FiniteBadEvents PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity

universe u

variable {T : ℕ} {W F X Y : Type*} [Fintype F] [Fintype Y]
variable {H : Graph W F} {K : Graph X Y}

/-- Read the original base and sprinkling edges inside the sampling halo. -/
def haloLocalUniquenessFailure (halo : K.Embedding H) (host : (boxGraph T).Embedding H) (R : ℕ)
    (ω γ : Finset {f // f ∈ Set.range halo.edge}) : Prop :=
  let lift : {f // f ∈ Set.range halo.edge} ↪ F := ⟨Subtype.val, Subtype.val_injective⟩
  ¬ LocalUniqueness T R (host.restrict (ω.map lift)) (host.restrict (γ.map lift))

set_option maxHeartbeats 1300000 in
/-- The induced local law can use the actual halo sprinkling field:
restricting it along the lattice embedding gives the same product field. -/
theorem haloLocalUniquenessFailure_mass_eq
    (halo : K.Embedding H) (host : (boxGraph T).Embedding H) (R : ℕ)
    (hinside : ∀ e, host.edge e ∈ Set.range halo.edge) (p σ : ℝ) (outside : Finset F) :
    let inside := (· ∈ Set.range halo.edge)
    eventMass (fun x : Finset {f // inside f} × Finset {f // inside f} =>
      graphLaw (inducedHaloGraph H inside outside) (fun _ => p) x.1 * bernoulliMass σ x.2)
      (fun x => haloLocalUniquenessFailure halo host R x.1 x.2) =
      inducedHaloUniquenessFailure halo host R p σ outside := by
  let inside := (· ∈ Set.range halo.edge)
  let lift : {f // inside f} ↪ F := ⟨Subtype.val, Subtype.val_injective⟩
  let e : BoxBond T ↪ {f // inside f} :=
    ⟨fun f => ⟨host.edge f, hinside f⟩, fun _ _ h => host.edge.injective (congrArg Subtype.val h)⟩
  let μ := graphLaw (inducedHaloGraph H inside outside) (fun _ => p)
  let bad (ω : Finset {f // inside f}) (γ : Finset (BoxBond T)) :=
    ¬ LocalUniqueness T R (host.restrict (ω.map lift)) γ
  have read (γ : Finset {f // inside f}) :
      host.restrict (γ.map lift) = restrictEdges e γ := by
    ext f
    rw [host.mem_restrict, mem_restrictEdges]
    change lift (e f) ∈ γ.map lift ↔ e f ∈ γ
    exact Finset.mem_map' lift
  have testEq (ω γ : Finset {f // inside f}) :
      haloLocalUniquenessFailure halo host R ω γ = bad ω (restrictEdges e γ) := by
    change (¬ LocalUniqueness T R (host.restrict (ω.map lift)) (host.restrict (γ.map lift))) =
      (¬ LocalUniqueness T R (host.restrict (ω.map lift)) (restrictEdges e γ))
    rw [read γ]
  dsimp only
  calc
    _ = ∑ ω, μ ω * eventMass (bernoulliMass σ)
        (fun γ => bad ω (restrictEdges e γ)) := by
      simp only [testEq, eventMass, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero, μ]
      rfl
    _ = ∑ ω, μ ω * eventMass (bernoulliMass σ) (bad ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [bernoulliEvent_restrict_embedding]
    _ = _ := by
      unfold inducedHaloUniquenessFailure
      simp only [eventMass, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero, μ, bad, lift]
      rfl

private theorem host_read_on_halo (halo : K.Embedding H) (host : (boxGraph T).Embedding H)
    (hinside : ∀ e, host.edge e ∈ Set.range halo.edge) (ω : Finset F) :
    host.restrict ((restrictTo (· ∈ Set.range halo.edge) ω).map
      ⟨Subtype.val, Subtype.val_injective⟩) = host.restrict ω := by
  ext e
  simp only [host.mem_restrict]
  exact (Finset.mem_map' (Function.Embedding.subtype (· ∈ Set.range halo.edge))
    (a := ⟨host.edge e, hinside e⟩)).trans (mem_restrictTo _ _ _)

/-- Record both exterior configurations on the original exterior edge labels. -/
def localUniquenessExterior (halo : K.Embedding H) (x : Finset F × Finset F) :
    Finset {f // f ∉ Set.range halo.edge} × Finset {f // f ∉ Set.range halo.edge} :=
  (restrictTo (· ∉ Set.range halo.edge) x.1, restrictTo (· ∉ Set.range halo.edge) x.2)

/-- The finite conditional bound on every atom, expressed without division so
zero-probability observations are included. -/
def LocalUniquenessExteriorBound (halo : K.Embedding H) (host : (boxGraph T).Embedding H)
    (R : ℕ) (p σ ε : ℝ) : Prop :=
  let μ (x : Finset F × Finset F) := graphLaw H (fun _ => p) x.1 * bernoulliMass σ x.2
  ∀ seen,
    eventMass μ (fun x => ¬ LocalUniqueness T R (host.restrict x.1) (host.restrict x.2) ∧
      localUniquenessExterior halo x = seen) ≤
      ε * eventMass μ (fun x => localUniquenessExterior halo x = seen)

set_option maxHeartbeats 1400000 in
/-- The joint exterior of the base and sprinkling fields gives the actual
FK partition and independent internal sprinkling on each observation fiber. -/
theorem localUniquenessExteriorBound_of_inducedHalo [Fintype W]
    (halo : K.Embedding H) (host : (boxGraph T).Embedding H)
    (hinside : ∀ e, host.edge e ∈ Set.range halo.edge) {R : ℕ} {p σ ε : ℝ}
    (hp : 0 < p ∧ p < 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (bound : ∀ fixed, inducedHaloUniquenessFailure halo host R p σ fixed ≤ ε) :
    LocalUniquenessExteriorBound halo host R p σ ε := by
  intro seen
  let inside := (· ∈ Set.range halo.edge)
  let outside := (fun f => ¬ inside f)
  let fixed := seen.1.map (Function.Embedding.subtype outside)
  let C (ω : Finset {f // outside f}) := ω = seen.2
  let A := haloLocalUniquenessFailure halo host R
  let μ (x : Finset F × Finset F) := graphLaw H (fun _ => p) x.1 * bernoulliMass σ x.2
  have agrees (ω : Finset F) : halo.agreesOutside fixed ω ↔ restrictTo outside ω = seen.1 := by
    constructor
    · intro hw
      ext f
      rw [mem_restrictTo, hw f.val f.property]
      exact Finset.mem_map' (Function.Embedding.subtype outside)
    · intro hw f hf
      have h := Finset.ext_iff.mp hw (⟨f,hf⟩ : {f // outside f})
      rw [mem_restrictTo] at h
      exact h.trans (Finset.mem_map' (Function.Embedding.subtype outside)).symm
  have obs (x : Finset F × Finset F) :
      localUniquenessExterior halo x = seen ↔
        halo.agreesOutside fixed x.1 ∧ C (restrictTo outside x.2) := by
    change (restrictTo outside x.1, restrictTo outside x.2) = seen ↔ _
    rw [Prod.ext_iff, agrees]
  have fail (x : Finset F × Finset F) :
      A (restrictTo inside x.1) (restrictTo inside x.2) =
        ¬ LocalUniqueness T R (host.restrict x.1) (host.restrict x.2) := by
    exact congrArg₂ (fun ω γ => ¬ LocalUniqueness T R ω γ)
      (host_read_on_halo halo host hinside x.1) (host_read_on_halo halo host hinside x.2)
  have localBound :
      eventMass (fun x : Finset {f // inside f} × Finset {f // inside f} =>
        graphLaw (inducedHaloGraph H inside fixed) (fun _ => p) x.1 * bernoulliMass σ x.2)
        (fun x => A x.1 x.2) ≤ ε :=
    (haloLocalUniquenessFailure_mass_eq halo host R hinside p σ fixed).trans_le (bound fixed)
  have h := paired_inducedHalo_exterior_le halo (p := fun _ => p) (fun _ => hp) σ hσ
    fixed C A ε localBound
  dsimp only at h
  have sameObs :
      (fun x : Finset F × Finset F => halo.agreesOutside fixed x.1 ∧ C (restrictTo outside x.2)) =
        fun x => localUniquenessExterior halo x = seen :=
    funext fun x => propext (obs x).symm
  have sameFail :
      (fun x : Finset F × Finset F => halo.agreesOutside fixed x.1 ∧ C (restrictTo outside x.2) ∧
        A (restrictTo inside x.1) (restrictTo inside x.2)) =
        fun x => ¬ LocalUniqueness T R (host.restrict x.1) (host.restrict x.2) ∧
          localUniquenessExterior halo x = seen := by
    funext x
    rw [obs, ← fail]
    exact propext (by tauto)
  rw [sameObs, sameFail] at h
  exact h

/-- On an exterior atom of positive mass, the ratio is the usual conditional
probability of failure. -/
theorem localUniqueness_conditionalProbability_le
    {halo : K.Embedding H} {host : (boxGraph T).Embedding H} {R : ℕ} {p σ ε : ℝ}
    (bound : LocalUniquenessExteriorBound halo host R p σ ε)
    (seen : Finset {f // f ∉ Set.range halo.edge} × Finset {f // f ∉ Set.range halo.edge}) :
    let μ (x : Finset F × Finset F) := graphLaw H (fun _ => p) x.1 * bernoulliMass σ x.2
    let past (x : Finset F × Finset F) := localUniquenessExterior halo x = seen
    0 < eventMass μ past →
      eventMass μ (fun x => ¬ LocalUniqueness T R (host.restrict x.1) (host.restrict x.2) ∧ past x) /
        eventMass μ past ≤ ε := by
  dsimp only
  intro positive
  exact (div_le_iff₀ positive).mpr (bound seen)

set_option maxHeartbeats 1400000 in
/-- Eq. `sharp:eq:local-conditional` at a single suitable scale chosen before
the graph, site, or exterior are specified. The free-arm estimate on
unbounded suitable cubes is the infinite-volume input. -/
theorem exists_uniform_localConditional_scale {a C p σ ε : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 < C) (hlarge : 6 ≤ a*C^3)
    (hp : 0 < p ∧ p < 1) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hε : 0 < ε) (minimum : ℕ)
    (suitable : ∀ t₀ : ℕ, ∃ t ≥ t₀,
      let m := densitySpacing C (2*t)
      1 - Real.exp (-(a*(m : ℝ)^3)) ≤ graphEvent (boxGraph t) (fun _ => p)
        (FreeArm t m ⌊a * (t : ℝ)⌋₊)) :
    ∃ t ≥ minimum,
      let s := 2*t
      let R := ⌊(a/8)*(s : ℝ)⌋₊
      ∀ {W F X Y : Type u} [Fintype W] [Fintype F] [Fintype Y]
        {H : Graph W F} {K : Graph X Y} (halo : K.Embedding H) (host : (boxGraph s).Embedding H),
        (∀ e, host.edge e ∈ Set.range halo.edge) →
        LocalUniquenessExteriorBound halo host R p σ ε := by
  have doubleTop : Tendsto (fun t : ℕ => 2*t) atTop atTop :=
    tendsto_atTop_mono (f := fun t : ℕ => t) (by intro t; omega) tendsto_id
  have small : ∀ᶠ t : ℕ in atTop, suitableUniquenessBound C (2*t) < ε :=
    ((tendsto_suitableUniquenessBound_zero hC).comp doubleTop).eventually (gt_mem_nhds hε)
  have estimate := eventually_suitableUniqueness_inducedHalo_le.{u} ha ha₁ hC hlarge hσ hσ₁
  obtain ⟨t₀, recent⟩ := eventually_atTop.mp (estimate.and small)
  obtain ⟨t, ht, arm⟩ := suitable (max t₀ minimum)
  obtain ⟨bound, error⟩ := recent t ((le_max_left _ _).trans ht)
  refine ⟨t, (le_max_right _ _).trans ht, ?_⟩
  dsimp only
  intro W F X Y _ _ _ H K halo host hins
  exact localUniquenessExteriorBound_of_inducedHalo halo host hins hp ⟨hσ.le,hσ₁⟩ fun fixed =>
    (bound halo host hins ⟨hp.1.le, hp.2.le⟩ arm fixed).trans error.le

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularLocalConditional

-- P1 SOURCE PaperA.FKAnnularLocalUniqueness block
/-
module

public import PaperA.FKAnnularIteration

/-! The local uniqueness event in the internal edge set of the full cube. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical
open Filter
open PaperA.FiniteBadEvents PaperA.Ising PaperA.Ising.FreeLatticeBox
open PaperA.FK.LocalArmDensity PaperA.NativeCellGap

def internalCubeBonds (T R : ℕ) (ω : Finset (BoxBond T)) : Finset (BoxBond T) :=
  ω.filter (cubeBond T R)

theorem baseDense_internalCubeBonds {T R m : ℕ} {ω : Finset (BoxBond T)} (dense : BaseDense T R m ω) :
    BaseDense T R m (internalCubeBonds T R ω) := by
  intro i
  obtain ⟨x, y, hx, hy, path⟩ := dense i
  refine ⟨x, y, hx, hy, Relation.ReflTransGen.mono ?_ _ _ path⟩
  intro a b step
  obtain ⟨⟨e, he, ends⟩, ha, hb⟩ := step
  have inside : cubeBond T R e := by
    rcases ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact ⟨hs.symm ▸ ha, hd.symm ▸ hb⟩
    · exact ⟨hs.symm ▸ hb, hd.symm ▸ ha⟩
  exact ⟨⟨e, Finset.mem_filter.mpr ⟨he,inside⟩, ends⟩, ha, hb⟩

/-- Appendix I's event: the base has an internal central arm, and one
component after sprinkling contains every qualifying original base component. -/
def LocalUniqueness (T R : ℕ) (ω γ : Finset (BoxBond T)) : Prop :=
  letI : DecidableEq (BoxBond T) := Classical.decEq _
  let base := internalCubeBonds T R ω
  let full := internalCubeBonds T R (ω ∪ γ)
  InternalArm T R (R/8) (fun _ => T) base ∧
    ∃ a : BoxVertex T, fineCube (fun _ => T) R (CubeCoord a) ∧
      ∀ u x : BoxVertex T, fineCube (fun _ => T) (R/4) (CubeCoord u) →
        componentOf (boxGraph T) base u ∈ boundarySeeds T (R/2) base →
        Reach (boxGraph T) base u x → Reach (boxGraph T) full a x

set_option maxHeartbeats 1300000 in
/-- The central arm supplies a seed. A single terminal class then joins
every required base component using only bonds internal to the full cube. -/
theorem localUniqueness_of_finalCount_le_one {T R m : ℕ} {ω γ : Finset (BoxBond T)}
    (hR : R ≤ T) (hm : m ≤ R/8) (dense : BaseDense T R m ω)
    (few : annularLevelCount (R/2) (annularStages T (R/2) (R/4))
      (internalCubeBonds T R ω) γ ≤ 1) :
    annularLevelCount (R/2) (annularStages T (R/2) (R/4)) (internalCubeBonds T R ω) γ = 1 ∧
      LocalUniqueness T R ω γ := by
  letI : DecidableEq (BoxBond T) := Classical.decEq _
  let b := R/2
  let inner := R/4
  let r := annularLevelRadius T b (annularStages T b inner)
  let base := internalCubeBonds T R ω
  let stage := base ∪ exposedAnnulus T r b γ
  let full := internalCubeBonds T R (ω ∪ γ)
  have hb : b ≤ R := by dsimp [b]; omega
  have hinner : inner ≤ r := inner_le_finalRadius T b inner (by dsimp [b, inner]; omega)
  have keep : base ⊆ stage := Finset.subset_union_left
  have stageFull : stage ⊆ full := by
    intro e he
    rcases Finset.mem_union.mp he with hb | hs
    · obtain ⟨hω, hcube⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hω, hcube⟩
    · obtain ⟨hγ, hannulus⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hγ,
        fineCube_widen hb hannulus.1.1, fineCube_widen hb hannulus.1.2⟩
  have arm : InternalArm T R (R/8) (fun _ => T) base :=
    (baseDense_internalCubeBonds dense).centralArm hR hm
  obtain ⟨a, y, ha, hy, path⟩ := arm
  have basePath : Reach (boxGraph T) base a y :=
    Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ path
  have haSeed : componentOf (boxGraph T) base a ∈ boundarySeeds T b base :=
    boundarySeed_of_arm hb (fineCube_widen (by dsimp [b]; omega) ha) hy basePath
  have active (u : BoxVertex T) (hu : fineCube (fun _ => T) inner (CubeCoord u))
      (hseed : componentOf (boxGraph T) base u ∈ boundarySeeds T b base) :
      componentOf (boxGraph T) stage u ∈ cubeSeedClasses b r keep :=
    (mem_stageClasses (boxGraph T) keep (boundarySeeds T b base) (cubeVertices T r) _).mpr
      ⟨u, (mem_cubeVertices u).mpr (fineCube_widen hinner hu), hseed, rfl⟩
  have haActive := active a (fineCube_widen (by dsimp [inner]; omega) ha) haSeed
  have positive : 0 < (cubeSeedClasses b r keep).card := Finset.card_pos.mpr ⟨_,haActive⟩
  change (cubeSeedClasses b r keep).card ≤ 1 at few
  have one : (cubeSeedClasses b r keep).card = 1 := by omega
  refine ⟨one, ⟨a,y,ha,hy,path⟩, a, fineCube_widen (by omega) ha, ?_⟩
  intro u x hu hseed hx
  have same := Finset.card_le_one.mp few _ haActive _ (active u hu hseed)
  have reaches := (componentOf_eq_iff_reach (boxGraph T) stage a u).mp same
  have joined := reaches.trans (reach_mono _ keep hx)
  exact reach_mono _ stageFull joined

set_option maxHeartbeats 850000 in
/-- Given a dense base, the local uniqueness failure is bounded by the
probability of a failed halving block. -/
theorem eventually_localUniqueness_failure_le_of_seed_capacity {C σ : ℝ} (hC : 0 < C)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∀ᶠ T : ℕ in atTop, ∀ {R : ℕ} (hR : R ≤ T) (hb₀ : 0 < R/2)
      (hm : densitySpacing C T ≤ R/8) (ω : Finset (BoxBond T))
      (dense : BaseDense T R (densitySpacing C T) ω)
      (enough : (boundarySeeds T (R/2) (internalCubeBonds T R ω)).card ≤
        2^(annularStages T (R/2) (R/4) / 8)),
      eventMass (bernoulliMass σ) (fun γ => ¬ LocalUniqueness T R ω γ) ≤
        ((annularStages T (R/2) (R/4) / 8 : ℕ) : ℝ) * annularHalvingBound T := by
  filter_upwards [eventually_finalStage_count_gt_one_mass_le hC hσ hσ₁] with T iteration
  intro R hR hb₀ hm ω dense enough
  refine (eventMass_mono (bernoulliMass_nonneg hσ.le hσ₁) ?_).trans
    (iteration hR (by omega) hb₀ (internalCubeBonds T R ω) (baseDense_internalCubeBonds dense) enough)
  intro γ bad
  by_contra! h
  exact bad (localUniqueness_of_finalCount_le_one hR hm dense h).2

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularLocalUniqueness

-- P1 SOURCE PaperA.FKLocalArmDensity block
/-
module

public import PaperA.FKHaloSubgraphComparison
public import PaperA.IsingXiBoxOffsets
public import PaperA.SlabFineArmPrefixes

/-! Appendix I's simultaneous base-arm event, in the actual finite
four-dimensional lattice cube and uniformly in the exterior configuration. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.NativeCellGap PaperA.FiniteBadEvents

abbrev CubeCoord {T : ℕ} (u : BoxVertex T) : LiftedVertex := fun j => (u j).val

abbrev Grid (R m : ℕ) := Axis → Fin (2 * ((R - m) / m) + 1)

/-- In the shifted coordinates of the radius-`T` cube, the grid is
centered at `T` and every coordinate offset from it is a multiple of `m`. -/
def gridCenter (T R m : ℕ) (i : Grid R m) : LiftedVertex := fun j =>
  T - m * ((R - m) / m) + m * (i j).val

private theorem gridCenter_margin {T R m : ℕ} (hR : R ≤ T) (hm : m ≤ R) (i : Grid R m) (j : Axis) :
    gridCenter T R m i j + m ≤ T + R ∧ T + m ≤ gridCenter T R m i j + R := by
  have hmul : m * ((R - m) / m) ≤ R - m := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hb : (i j).val ≤ 2 * ((R - m) / m) := by have := (i j).isLt; omega
  have hidx := Nat.mul_le_mul_left m hb
  rw [show m * (2 * ((R - m) / m)) = 2 * (m * ((R - m) / m)) by ring] at hidx
  unfold gridCenter
  omega

private theorem gridCenter_room {T R m t : ℕ} (hfit : R + t ≤ T) (hm : m ≤ R) (i : Grid R m) (j : Axis) :
    t ≤ gridCenter T R m i j ∧ gridCenter T R m i j + t ≤ 2 * T := by
  obtain ⟨hl, hh⟩ := gridCenter_margin (by omega : R ≤ T) hm i j
  exact ⟨by omega, by omega⟩

def translatedTest {T R m t : ℕ} (hfit : R + t ≤ T) (hm : m ≤ R) (i : Grid R m) :
    (boxGraph t).Embedding (boxGraph T) :=
  offsetEmbedding (fun j => gridCenter T R m i j - t) (fun j => by
    obtain ⟨hl, hh⟩ := gridCenter_room hfit hm i j
    omega)

/-- The free cube arm appearing in Severo's suitable-scale estimate. -/
def FreeArm (t m d : ℕ) (ω : Finset (BoxBond t)) : Prop :=
  ∃ u v : BoxVertex t, fineCube (fun _ => t) m (CubeCoord u) ∧
    fineCubeBoundary (fun _ => t) d (CubeCoord v) ∧ Reach (boxGraph t) ω u v

theorem FreeArm.mono {t m d : ℕ} {a b : Finset (BoxBond t)} (hab : a ⊆ b) :
    FreeArm t m d a → FreeArm t m d b := by
  rintro ⟨u, v, hu, hv, h⟩
  exact ⟨u, v, hu, hv, reach_mono _ hab h⟩

/-- This witness uses only actual base bonds whose two ends lie in the
central cube. Its start is in the indicated grid cube. -/
def InternalArm (T R m : ℕ) (x : LiftedVertex) (ω : Finset (BoxBond T)) : Prop :=
  ∃ u v : BoxVertex T, fineCube x m (CubeCoord u) ∧ fineCubeBoundary (fun _ => T) R (CubeCoord v) ∧
    Relation.ReflTransGen (fineCubeStep CubeCoord (Step (boxGraph T) ω) (fun _ => T) R) u v

def BaseDense (T R m : ℕ) (ω : Finset (BoxBond T)) : Prop :=
  ∀ i : Grid R m, InternalArm T R m (gridCenter T R m i) ω

/-- A nearest-neighbor bond in shifted box coordinates changes each coordinate by at most one. -/
theorem boxStep_unit {T : ℕ} {ω : Finset (BoxBond T)} (u v : BoxVertex T)
    (h : Step (boxGraph T) ω u v) : fineCube (CubeCoord u) 1 (CubeCoord v) := by
  obtain ⟨e, _, he⟩ := h
  intro j
  rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [← ha, ← hb]
    unfold nearPort
    simp only [boxGraph_src_val, boxGraph_dst_val]
    split <;> omega
  · rw [← ha, ← hb]
    unfold nearPort
    simp only [boxGraph_src_val, boxGraph_dst_val]
    split <;> omega

set_option maxHeartbeats 600000 in
/-- Translate the test and stop its base arm at the central-cube boundary. -/
theorem internalArm_of_freeArm {T R m t d : ℕ} (hfit : R + t ≤ T) (hm : m ≤ R)
    (hfar : 2 * R ≤ d) (i : Grid R m) (ω : Finset (BoxBond T))
    (h : FreeArm t m d ((translatedTest hfit hm i).restrict ω)) :
    InternalArm T R m (gridCenter T R m i) ω := by
  obtain ⟨u, v, hu, hv, path⟩ := h
  let e := translatedTest hfit hm i
  let c := gridCenter T R m i
  have translate (w : BoxVertex t) (j : Axis) : CubeCoord (e.vertex w) j + t = CubeCoord w j + c j := by
    change (w j).val + (c j - t) + t = (w j).val + c j
    have := (gridCenter_room hfit hm i j).1
    change t ≤ c j at this
    omega
  have ux : fineCube c m (CubeCoord (e.vertex u)) := by
    intro j
    obtain ⟨hl, hh⟩ := hu j
    change CubeCoord u j ≤ t + m at hl
    change t ≤ CubeCoord u j + m at hh
    have he := translate u j
    exact ⟨by omega, by omega⟩
  have starts : fineCube (fun _ => T) R (CubeCoord (e.vertex u)) := by
    intro j
    obtain ⟨hb₁,hb₂⟩ := gridCenter_margin (by omega : R ≤ T) hm i j
    change c j + m ≤ T+R at hb₁
    change T + m ≤ c j + R at hb₂
    obtain ⟨h₁,h₂⟩ := ux j
    change CubeCoord (e.vertex u) j ≤ T + R ∧ T ≤ CubeCoord (e.vertex u) j + R
    exact ⟨by omega, by omega⟩
  have leaves : ∃ j, T + R ≤ CubeCoord (e.vertex v) j ∨ CubeCoord (e.vertex v) j + R ≤ T := by
    obtain ⟨j, hj⟩ := hv.2
    obtain ⟨hb₁,hb₂⟩ := gridCenter_margin (by omega : R ≤ T) hm i j
    change c j + m ≤ T+R at hb₁
    change T + m ≤ c j + R at hb₂
    have he := translate v j
    change CubeCoord v j = t + d ∨ t = CubeCoord v j + d at hj
    exact ⟨j, by omega⟩
  have steps (a b : BoxVertex t) (h : Step (boxGraph t) (e.restrict ω) a b) :
      Step (boxGraph T) ω (e.vertex a) (e.vertex b) := by
    obtain ⟨f, hf, he⟩ := h
    refine ⟨e.edge f, (e.mem_restrict _ _).mp hf, ?_⟩
    rw [e.src_eq, e.dst_eq]
    exact he.elim (fun h => Or.inl ⟨congrArg e.vertex h.1, congrArg e.vertex h.2⟩)
      (fun h => Or.inr ⟨congrArg e.vertex h.1, congrArg e.vertex h.2⟩)
  have lifted : Reach (boxGraph T) ω (e.vertex u) (e.vertex v) :=
    Relation.ReflTransGen.lift e.vertex steps _ _ path
  obtain ⟨z, hz, hzpath⟩ := fineCubeReach_boundary_of_exit boxStep_unit starts leaves lifted
  exact ⟨e.vertex u, z, ux, hz, hzpath⟩

/-- In the density event, the central grid cube supplies an internal arm
from the eighth-radius cube used to select the microscopic mark. -/
theorem BaseDense.centralArm {T R m : ℕ} {ω : Finset (BoxBond T)}
    (hR : R ≤ T) (hm : m ≤ R / 8) (h : BaseDense T R m ω) :
    InternalArm T R (R / 8) (fun _ => T) ω := by
  let i : Grid R m := fun _ => ⟨(R - m) / m, by omega⟩
  have hc : gridCenter T R m i = fun _ => T := by
    funext j
    have hmul := Nat.div_mul_le_self (R - m) m
    rw [mul_comm] at hmul
    change T - m * ((R - m) / m) + m * ((R - m) / m) = T
    omega
  have ha := h i
  rw [hc] at ha
  obtain ⟨u, v, hu, hv, hp⟩ := ha
  exact ⟨u, v, fun j => ⟨(hu j).1.trans (Nat.add_le_add_left hm _),
    (hu j).2.trans (Nat.add_le_add_left hm _)⟩, hv, hp⟩

private def translatedInHost {T t R m : ℕ} {W F : Type*} {H : Graph W F}
    (host : (boxGraph T).Embedding H) (hfit : R + t ≤ T) (hm : m ≤ R) (i : Grid R m) :
    (boxGraph t).Embedding H where
  vertex := (translatedTest hfit hm i).vertex.trans host.vertex
  edge := (translatedTest hfit hm i).edge.trans host.edge
  src_eq f := by
    change H.src (host.edge ((translatedTest hfit hm i).edge f)) = _
    rw [host.src_eq, (translatedTest hfit hm i).src_eq]
    rfl
  dst_eq f := by
    change H.dst (host.edge ((translatedTest hfit hm i).edge f)) = _
    rw [host.dst_eq, (translatedTest hfit hm i).dst_eq]
    rfl

/-- The density test reads the physical cube bonds under the FK law
induced by the fixed exterior of the enclosing halo. -/
def baseDensityFailure {T : ℕ} {W F X Y : Type*} [Fintype Y] {H : Graph W F} {K : Graph X Y}
    (halo : K.Embedding H) (host : (boxGraph T).Embedding H) (R m : ℕ) (p : ℝ)
    (outside : Finset F) : ℝ :=
  let inside := (· ∈ Set.range halo.edge)
  let lift : {f // inside f} ↪ F := ⟨Subtype.val, Subtype.val_injective⟩
  letI : Fintype {f // inside f} := Set.fintypeRange halo.edge
  graphEvent (inducedHaloGraph H inside outside) (fun _ => p)
    (fun ω => ¬ BaseDense T R m (host.restrict (ω.map lift)))

set_option maxHeartbeats 1300000 in
/-- Uniform density estimate for every pinned exterior of the enclosing
halo, starting only from the single free-cube arm bound. -/
theorem graphEvent_not_baseDense_inducedHalo_le
    {T t R m d : ℕ} (hfit : R + t ≤ T) (hm : m ≤ R) (hfar : 2 * R ≤ d)
    {W F X Y : Type*} [Fintype W] [Fintype F] [Fintype Y] {H : Graph W F} {K : Graph X Y}
    (halo : K.Embedding H) (host : (boxGraph T).Embedding H)
    (hinside : ∀ e, host.edge e ∈ Set.range halo.edge)
    {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (ε : ℝ)
    (hfree : 1 - ε ≤ graphEvent (boxGraph t) (fun _ => p) (FreeArm t m d))
    (outside : Finset F) :
    baseDensityFailure halo host R m p outside ≤
      ((2 * ((R - m) / m) + 1 : ℕ) : ℝ)^4 * ε := by
  let inside := (· ∈ Set.range halo.edge)
  let F' := {f // inside f}
  let lift : F' ↪ F := ⟨Subtype.val, Subtype.val_injective⟩
  let G := inducedHaloGraph H inside outside
  let test (i : Grid R m) (ω : Finset F') := InternalArm T R m (gridCenter T R m i) (host.restrict (ω.map lift))
  have mass (i : Grid R m) : graphEvent G (fun _ => p) (fun ω => ¬ test i ω) ≤ ε := by
    let e := translatedInHost host hfit hm i
    have hsub (f : BoxBond t) : e.edge f ∈ Set.range halo.edge := hinside _
    have hcomp := graphEvent_inducedHalo_ge_of_range halo e hsub (p := fun _ => p)
      (fun _ => hp) outside (FreeArm t m d) (fun _ _ h => FreeArm.mono h)
    change graphEvent (boxGraph t) (fun _ => p) (FreeArm t m d) ≤
      graphEvent G (fun _ => p) (fun ω => FreeArm t m d (e.restrict (ω.map lift))) at hcomp
    have htest (ω : Finset F') (h : FreeArm t m d (e.restrict (ω.map lift))) : test i ω := by
      apply internalArm_of_freeArm hfit hm hfar i
      have heq : (translatedTest hfit hm i).restrict (host.restrict (ω.map lift)) = e.restrict (ω.map lift) := by
        ext f
        simp only [Graph.Embedding.mem_restrict]
        rfl
      exact heq.symm ▸ h
    have hmono := graphEvent_mono_event G (fun _ => hp) htest
    rw [graphEvent_compl G (fun _ => hp)]
    linarith
  have hevent : baseDensityFailure halo host R m p outside =
      eventMass (graphLaw G (fun _ => p)) (fun ω => ¬ ∀ i, test i ω) := by
    unfold baseDensityFailure BaseDense graphEvent eventMass
    dsimp only [G, inside, test, lift, F']
  rw [hevent]
  calc
    _ ≤ ∑ i : Grid R m, graphEvent G (fun _ => p) (fun ω => ¬ test i ω) := by
      exact eventMass_le_sum (graphLaw_nonneg G (fun _ => hp)) Finset.univ _ _ fun ω h => by
        obtain ⟨i, hi⟩ := not_forall.mp h
        exact ⟨i, Finset.mem_univ _, hi⟩
    _ ≤ ∑ _ : Grid R m, ε := Finset.sum_le_sum fun i _ => mass i
    _ = _ := by
      simp [Grid, Axis]

end
end PaperA.FK.LocalArmDensity
-/
-- P1 END PaperA.FKLocalArmDensity

-- P1 SOURCE PaperA.FKPairedHaloConditioning block
/-
module

public import PaperA.BernoulliHaloConditioning
public import PaperA.FKExteriorConditioning

/-! Conditional local law for the actual pair of independent FK and
sprinkling samples. The exterior partitions the base law through pinned
edges. The retained sprinkling has its original product distribution. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

variable {V E W F : Type*} [Fintype E] [Fintype F]
variable {G : Graph V E} {H : Graph W F}

omit [Fintype E] [Fintype F] in
private theorem eventMass_product {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (A : X → Y → Prop) :
    eventMass (fun x : X × Y => μ x.1 * ν x.2) (fun x => A x.1 x.2) =
      ∑ x, μ x * eventMass ν (A x) := by
  simp only [eventMass, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero]

/-- The exterior FK identity in multiplicative form, which also applies
to the zero-mass case in finite sums. -/
theorem graphEvent_exterior_factor (i : G.Embedding H) {p : F → ℝ} (hp : ∀ f, 0 < p f ∧ p f < 1)
    (fixed : Finset F) (A : Finset F → Prop) :
    graphEvent H p (fun ω => i.agreesOutside fixed ω ∧ A ω) =
      graphEvent H p (i.agreesOutside fixed) * graphEvent H (i.exteriorParameter p fixed) A := by
  by_cases h : graphEvent H p (i.agreesOutside fixed) = 0
  · rw [h, zero_mul]
    have hn (ω : Finset F) : 0 ≤ graphLaw H p ω :=
      graphLaw_nonneg H (fun f => ⟨(hp f).1.le, (hp f).2.le⟩) ω
    refine le_antisymm ?_ ?_
    · have hle := eventMass_mono hn (A := fun ω => i.agreesOutside fixed ω ∧ A ω)
        (B := i.agreesOutside fixed) (fun _ hω => hω.1)
      exact hle.trans_eq h
    · exact Finset.sum_nonneg (fun ω _ => by split <;> first | exact hn ω | exact le_rfl)
  · exact (div_eq_iff h).mp (graphEvent_cond_exterior_eq i hp fixed A) |>.trans (mul_comm _ _)

set_option maxHeartbeats 650000 in
/-- Conditioning on the full exterior of both samples gives the pinned
base FK law and a fresh independent local Bernoulli field. The event may
use the conditioned base and local sprinkling jointly. -/
theorem paired_halo_exterior_factor (i : G.Embedding H) {p : F → ℝ}
    (hp : ∀ f, 0 < p f ∧ p f < 1) (σ : ℝ) (fixed : Finset F)
    (C : Finset {f // f ∉ Set.range i.edge} → Prop)
    (A : Finset F → Finset {f // f ∈ Set.range i.edge} → Prop) :
    let inside := (· ∈ Set.range i.edge)
    eventMass (fun x : Finset F × Finset F => graphLaw H p x.1 * bernoulliMass σ x.2)
      (fun x => i.agreesOutside fixed x.1 ∧ C (restrictTo (fun f => ¬ inside f) x.2) ∧ A x.1 (restrictTo inside x.2)) =
      (graphEvent H p (i.agreesOutside fixed) * eventMass (bernoulliMass σ) C) *
        eventMass (fun x : Finset F × Finset {f // inside f} =>
          graphLaw H (i.exteriorParameter p fixed) x.1 * bernoulliMass σ x.2) (fun x => A x.1 x.2) := by
  let inside := (· ∈ Set.range i.edge)
  let frozen := i.agreesOutside fixed
  let q := i.exteriorParameter p fixed
  let μ := graphLaw H p
  let μ' := graphLaw H q
  let ν : Finset {f // inside f} → ℝ := bernoulliMass σ
  let m := eventMass (bernoulliMass σ) C
  let n := graphEvent H p frozen
  dsimp only
  rw [eventMass_product μ (bernoulliMass σ) (fun ω γ =>
      frozen ω ∧ C (restrictTo (fun f => ¬ inside f) γ) ∧ A ω (restrictTo inside γ)),
    eventMass_product μ' ν A]
  have hslice (ω : Finset F) : μ ω * eventMass (bernoulliMass σ)
      (fun γ => frozen ω ∧ C (restrictTo (fun f => ¬ inside f) γ) ∧ A ω (restrictTo inside γ)) =
      (if frozen ω then μ ω * eventMass ν (A ω) else 0) * m := by
    by_cases hw : frozen ω
    · simp only [hw, true_and, m, ν]
      rw [show (fun γ => C (restrictTo (fun f => ¬ inside f) γ) ∧ A ω (restrictTo inside γ)) =
        (fun γ => A ω (restrictTo inside γ) ∧ C (restrictTo (fun f => ¬ inside f) γ)) by
        funext γ; exact propext and_comm]
      rw [bernoulli_halo_exterior_factor inside σ (A ω) C]
      simp only [ite_true, mul_assoc]
      apply congrArg (μ ω * ·)
      apply congrArg₂ (· * ·)
      · exact congrArg₂ (fun (I : Fintype (Finset {f // inside f})) (J : Fintype {f // inside f}) =>
          @eventMass _ I (@bernoulliMass _ J σ) (A ω)) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      · exact congrArg₂ (fun (I : Fintype (Finset {f // ¬inside f})) (J : Fintype {f // ¬inside f}) =>
          @eventMass _ I (@bernoulliMass _ J σ) C) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    · simp [hw, eventMass]
  simp only [hslice, ← Finset.sum_mul]
  have hflip (mass : Finset F → ℝ) :
      (∑ ω, mass ω * eventMass ν (A ω)) = (∑ γ, eventMass mass (fun ω => A ω γ) * ν γ) := by
    simp only [eventMass, Finset.mul_sum, Finset.sum_mul, mul_ite, mul_zero, ite_mul, zero_mul]
    exact Finset.sum_comm
  let restrictedMass (ω : Finset F) := if frozen ω then μ ω else 0
  have hsum : (∑ ω, if frozen ω then μ ω * eventMass ν (A ω) else 0) =
      n * ∑ ω, μ' ω * eventMass ν (A ω) := by
    calc
      _ = ∑ ω, restrictedMass ω * eventMass ν (A ω) := by
        apply Finset.sum_congr rfl
        intro ω _
        by_cases hw : frozen ω <;> simp [restrictedMass, hw]
      _ = ∑ γ, eventMass restrictedMass (fun ω => A ω γ) * ν γ := hflip restrictedMass
      _ = ∑ γ, graphEvent H p (fun ω => frozen ω ∧ A ω γ) * ν γ := by
        apply Finset.sum_congr rfl
        intro γ _
        apply congrArg (· * ν γ)
        unfold graphEvent eventMass
        apply Finset.sum_congr rfl
        intro ω _
        by_cases hw : frozen ω <;> by_cases ha : A ω γ <;> simp [restrictedMass, hw, ha, μ]
      _ = ∑ γ, (n * graphEvent H q (fun ω => A ω γ)) * ν γ := by
        exact Finset.sum_congr rfl (fun γ _ => congrArg (· * ν γ) (graphEvent_exterior_factor i hp fixed _))
      _ = _ := by
        simp only [mul_assoc, ← Finset.mul_sum]
        exact congrArg (n * ·) (hflip μ').symm
  rw [hsum]
  ring

end
end PaperA.FK
-/
-- P1 END PaperA.FKPairedHaloConditioning

-- P1 SOURCE PaperA.PauliBlockChannel block
/-
module

public import PaperA.PauliQuotient
public import PaperA.NativeCodeSpace

/-! The physical block map on a Pauli class is independent of its representative. -/

@[expose] public section
namespace PaperA.PauliBlockChannel
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix
open Matrix PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativePauliProducts PaperA.NativeChecks PaperA.NativeCheckActions
open PaperA.NativeCSSChains PaperA.NativeCheckAlgebra PaperA.NativeCodeSpace PaperA.NativeDavies
open PaperA.PauliQuotient PaperA.DiamondNorm PaperA.QuantumChannels

variable {L : ℕ} [NeZero L]

def binarySupport (a : PhysicalFace (L := L) → ZMod 2) : Finset (PhysicalFace (L := L)) :=
  Finset.univ.filter (fun p => a p ≠ 0)

private theorem support_bit (a : PhysicalFace (L := L) → ZMod 2) (p : PhysicalFace (L := L)) :
    decide (p ∈ binarySupport a) = decide (a p = 1) := by
  by_cases h : a p = 0
  · simp [binarySupport, h]
  · simp [binarySupport, zmod_two_eq_one_of_ne_zero _ h]

private theorem xProduct_binary_add (a b : PhysicalFace (L := L) → ZMod 2) :
    xProduct (binarySupport (a + b)) = xProduct (binarySupport a) * xProduct (binarySupport b) := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  funext u
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, xProduct_mulVec_apply]
  congr 1
  funext p
  simp only [toggleFaces, support_bit, Pi.add_apply, zmod2_decide_add_eq_one, Bool.xor_assoc]

private theorem zProduct_binary_add (a b : PhysicalFace (L := L) → ZMod 2) :
    zProduct (binarySupport (a + b)) = zProduct (binarySupport a) * zProduct (binarySupport b) := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  funext u
  have h (c : PhysicalFace (L := L) → ZMod 2) :
      (∑ p ∈ binarySupport c, bitCoefficient (u p)) = ∑ p, c p * bitCoefficient (u p) := by
    rw [binarySupport, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hc : c p = 0
    · simp [hc]
    · simp [zmod_two_eq_one_of_ne_zero _ hc]
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, zProduct_mulVec_apply, h,
    Pi.add_apply, add_mul, Finset.sum_add_distrib, coefficientSign_add, mul_assoc]

def zWord (c : TwoChain L) : NativeOperator L :=
  zProduct (binarySupport (fun p => c.val (faceKey p.val)))

def xWord (hL : 5 ≤ L) (c : TwoChain L) : NativeOperator L :=
  xProduct (binarySupport (fun p => c.val (dualFaceWord hL p)))

private theorem zWord_add (c b : TwoChain L) : zWord (c + b) = zWord c * zWord b :=
  zProduct_binary_add _ _

private theorem xWord_add (hL : 5 ≤ L) (c b : TwoChain L) : xWord hL (c + b) = xWord hL c * xWord hL b :=
  xProduct_binary_add _ _

private theorem zWord_zero : zWord (0 : TwoChain L) = 1 := by
  have h : binarySupport (fun _ : PhysicalFace (L := L) => (0 : ZMod 2)) = ∅ := by
    simp [binarySupport]
  change zProduct (binarySupport (fun _ => 0)) = 1
  rw [h, zProduct_empty]

private theorem xWord_zero (hL : 5 ≤ L) : xWord hL 0 = 1 := by
  have h : binarySupport (fun _ : PhysicalFace (L := L) => (0 : ZMod 2)) = ∅ := by
    simp [binarySupport]
  change xProduct (binarySupport (fun _ => 0)) = 1
  rw [h, xProduct_empty]

private theorem zWord_check (hL : 5 ≤ L) (e : {e : Edge (Fin L) // legalEdge e}) :
    zWord (cubeGenerator (zCheckCube hL e)) = nativeStabilizerCheck hL (Sum.inr e.val) := by
  have h : binarySupport (fun p : PhysicalFace (L := L) =>
      (cubeGenerator (zCheckCube hL e)).val (faceKey p.val)) = dualEdgeZSupport e.val := by
    ext p
    rw [zCheckLabel_eq, binarySupport, dualEdgeZSupport]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.mem_support_iff]
    rw [show (recode faceKey (dualEdgeCubeBoundary e.val)) (faceKey p.val) = dualEdgeCubeBoundary e.val p.val from
      Finsupp.mapDomain_apply' {q | legalFace q} _ (dualEdgeCubeBoundary_valid e.val)
        (fun _ ha _ hb hab => faceKey_injective hL ha hb hab) p.property]
  unfold zWord
  rw [h]
  simp only [nativeStabilizerCheck, ite_eq_left e.property, dualEdgeZCheck, zProduct]

private theorem xWord_check (hL : 5 ≤ L) (e : {e : Edge (Fin L) // legalEdge e}) :
    xWord hL (cubeGenerator (xCheckCube hL e)) = nativeStabilizerCheck hL (Sum.inl e.val) := by
  have h : binarySupport (fun p : PhysicalFace (L := L) =>
      (cubeGenerator (xCheckCube hL e)).val (dualFaceWord hL p)) = primalEdgeXSupport e.val := by
    ext p
    simp only [binarySupport, Finset.mem_filter, Finset.mem_univ, true_and]
    change (d 4 (atom (xCheckDualCubeWord e.val))) (dualFaceWord hL p) ≠ 0 ↔ _
    rw [xSupport_coeff hL e.val e.property]
    by_cases hp : p ∈ primalEdgeXSupport e.val <;> simp [hp]
  unfold xWord
  rw [h]
  simp only [nativeStabilizerCheck, ite_eq_left e.property, primalEdgeXCheck, xProduct]

private theorem fixes_zeroProjector_of_mem_span (hL : 5 ≤ L) (F : TwoChain L → NativeOperator L)
    (hzero : F 0 = 1) (hadd : ∀ a b, F (a + b) = F a * F b)
    (S : Set (TwoChain L))
    (hS : ∀ a ∈ S, F a * nativeSyndromeProjector hL zeroSyndrome = nativeSyndromeProjector hL zeroSyndrome)
    {a : TwoChain L} (ha : a ∈ Submodule.span (ZMod 2) S) :
    F a * nativeSyndromeProjector hL zeroSyndrome = nativeSyndromeProjector hL zeroSyndrome := by
  refine Submodule.span_induction hS (by rw [hzero, Matrix.one_mul]) ?_ ?_ ha
  · intro c d _ _ hc hd
    rw [hadd, mul_assoc, hd, hc]
  · intro r c _ hc
    by_cases hr : r = 0
    · rw [hr, zero_smul, hzero, Matrix.one_mul]
    · rw [zmod_two_eq_one_of_ne_zero _ hr, one_smul, hc]

private theorem zWord_boundary_fixes (hL : 5 ≤ L) {c : TwoChain L} (hc : c ∈ cubeBoundaries L) :
    zWord c * nativeSyndromeProjector hL zeroSyndrome = nativeSyndromeProjector hL zeroSyndrome := by
  rw [← (nativeCheckLabels_span hL).1] at hc
  apply fixes_zeroProjector_of_mem_span hL zWord zWord_zero zWord_add _ ?_ hc
  rintro _ ⟨e, rfl⟩
  rw [Function.comp_apply, zWord_check]
  exact nativeCheck_mul_zeroProjector hL _

private theorem xWord_boundary_fixes (hL : 5 ≤ L) {c : TwoChain L} (hc : c ∈ cubeBoundaries L) :
    xWord hL c * nativeSyndromeProjector hL zeroSyndrome = nativeSyndromeProjector hL zeroSyndrome := by
  rw [← (nativeCheckLabels_span hL).2] at hc
  apply fixes_zeroProjector_of_mem_span hL (xWord hL) (xWord_zero hL) (xWord_add hL) _ ?_ hc
  rintro _ ⟨e, rfl⟩
  rw [Function.comp_apply, xWord_check]
  exact nativeCheck_mul_zeroProjector hL _

/-- Physical Pauli representative in the native X-then-Z convention. -/
def wordPauli (hL : 5 ≤ L) (z x : TwoChain L) : NativeOperator L := xWord hL x * zWord z

theorem wordPauli_adjoint_mul (hL : 5 ≤ L) (z x : TwoChain L) :
    (wordPauli hL z x)ᴴ * wordPauli hL z x = 1 := by
  have hX : (xWord hL x)ᴴ * xWord hL x = 1 := by
    unfold xWord xProduct
    apply finsetProduct_unitary
    intro p _
    rw [pauliX_selfAdjoint, pauliX_mul_self]
  have hZ : (zWord z)ᴴ * zWord z = 1 := by
    unfold zWord zProduct
    apply finsetProduct_unitary
    intro p _
    rw [pauliZ_selfAdjoint, pauliZ_mul_self]
  rw [wordPauli, Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc (xWord hL x)ᴴ,
    hX, Matrix.one_mul, hZ]

private theorem wordPauli_mul_eq_smul (hL : 5 ≤ L) (z x z' x' : TwoChain L) :
    ∃ c : ℂ, c * c = 1 ∧ wordPauli hL z x * wordPauli hL z' x' =
      c • wordPauli hL (z + z') (x + x') := by
  let A := binarySupport (fun p : PhysicalFace (L := L) => x'.val (dualFaceWord hL p))
  let B := binarySupport (fun p : PhysicalFace (L := L) => z.val (faceKey p.val))
  let c := pauliCommutationSign A B
  have hc : c * c = 1 := by
    simp only [c, pauliCommutationSign, ← mul_pow, neg_mul_neg, mul_one, one_pow]
  have hcomm : zWord z * xWord hL x' = c • (xWord hL x' * zWord z) := by
    have h : xWord hL x' * zWord z = c • (zWord z * xWord hL x') :=
      xProduct_mul_zProduct A B
    rw [h, smul_smul, hc, one_smul]
  refine ⟨c, hc, ?_⟩
  unfold wordPauli
  rw [zWord_add, xWord_add]
  calc
    _ = xWord hL x * ((zWord z * xWord hL x') * zWord z') := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcomm, Matrix.smul_mul, Matrix.mul_smul]; simp only [Matrix.mul_assoc]

private theorem exists_nonzero_face_coefficient (hL : 5 ≤ L) {c : TwoChain L} (hc : c ≠ 0) :
    ∃ p : PhysicalFace (L := L), c.val (faceKey p.val) ≠ 0 := by
  by_contra! h
  apply hc
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  change c.val w = 0
  by_contra hw
  obtain ⟨p, hp, he⟩ := every_face hL w (c.property (Finsupp.mem_support_iff.mpr hw))
  exact hw (he ▸ h ⟨p, hp⟩)

private theorem trace_eq_zero_of_anticommute (A S : NativeOperator L)
    (hS : S * S = 1) (h : S * A = -(A * S)) : Matrix.trace A = 0 := by
  have htrace : Matrix.trace (S * A * S) = Matrix.trace A := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS, Matrix.one_mul]
  rw [h, Matrix.neg_mul, Matrix.mul_assoc, hS, Matrix.mul_one, Matrix.trace_neg] at htrace
  linear_combination -(1 / 2 : ℂ) * htrace

private theorem trace_wordPauli_of_ne_zero (hL : 5 ≤ L) (z x : TwoChain L)
    (h : z ≠ 0 ∨ x ≠ 0) : Matrix.trace (wordPauli hL z x) = 0 := by
  let A := binarySupport (fun p : PhysicalFace (L := L) => x.val (dualFaceWord hL p))
  let B := binarySupport (fun p : PhysicalFace (L := L) => z.val (faceKey p.val))
  change Matrix.trace (xProduct A * zProduct B) = 0
  rcases h with hz | hx
  · obtain ⟨p, hp⟩ := exists_nonzero_face_coefficient hL hz
    have hmem : p ∈ B := by simp [B, binarySupport, hp]
    apply trace_eq_zero_of_anticommute _ (pauliX p) (pauliX_mul_self p)
    have hneg : pauliX p * zProduct B = -(zProduct B * pauliX p) := by
      simpa only [ite_eq_left hmem, neg_smul, one_smul] using pauliX_mul_zProduct p B
    rw [← Matrix.mul_assoc, pauliX_mul_xProduct_commute, Matrix.mul_assoc, hneg,
      Matrix.mul_neg, Matrix.mul_assoc]
  · obtain ⟨p, hp⟩ := exists_nonzero_face_coefficient hL hx
    let q := dualToPhysicalFace hL p
    have hmem : q ∈ A := by
      simp only [A, binarySupport, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [q, dualFaceWord, Equiv.symm_apply_apply] using hp
    have hsign : pauliCommutationSign A {q} = -1 := by
      have hfilter : A.filter (fun f => f ∈ ({q} : Finset _)) = {q} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.right, fun hf => ⟨hf.symm ▸ hmem, hf⟩⟩
      rw [pauliCommutationSign, hfilter, Finset.card_singleton, pow_one]
    have hneg : pauliZ q * xProduct A = -(xProduct A * pauliZ q) := by
      have hcomm := xProduct_mul_zProduct A {q}
      rw [zProduct_singleton, hsign, neg_smul, one_smul] at hcomm
      rw [hcomm, neg_neg]
    apply trace_eq_zero_of_anticommute _ (pauliZ q) (pauliZ_mul_self q)
    rw [← Matrix.mul_assoc, hneg, Matrix.neg_mul, Matrix.mul_assoc, pauliZ_mul_zProduct_commute,
      ← Matrix.mul_assoc]

private theorem nativeCheck_eq_boundary_word (hL : 5 ≤ L) (c : Check (L := L)) :
    ∃ z x : TwoChain L, z ∈ cubeBoundaries L ∧ x ∈ cubeBoundaries L ∧
      nativeStabilizerCheck hL c = wordPauli hL z x := by
  have hgenerator (w : {w : Word L 4 // degree w = 3}) : cubeGenerator w ∈ cubeBoundaries L := by
    rw [cubeBoundaries_eq_span]
    exact Submodule.subset_span ⟨w, rfl⟩
  cases c with
  | inl e =>
    by_cases he : legalEdge e
    · refine ⟨0, cubeGenerator (xCheckCube hL ⟨e, he⟩), Submodule.zero_mem _, hgenerator _, ?_⟩
      rw [wordPauli, zWord_zero, Matrix.mul_one, xWord_check]
    · refine ⟨0, 0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
      simp [nativeStabilizerCheck, he, wordPauli, xWord_zero, zWord_zero]
  | inr e =>
    by_cases he : legalEdge e
    · refine ⟨cubeGenerator (zCheckCube hL ⟨e, he⟩), 0, hgenerator _, Submodule.zero_mem _, ?_⟩
      rw [wordPauli, xWord_zero, Matrix.one_mul, zWord_check]
    · refine ⟨0, 0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
      simp [nativeStabilizerCheck, he, wordPauli, xWord_zero, zWord_zero]

private theorem trace_wordPauli_mul_projector_of_not_boundary (hL : 5 ≤ L) (s : Syndrome (L := L))
    (z x : TwoChain L) (h : ¬ (z ∈ cubeBoundaries L ∧ x ∈ cubeBoundaries L)) :
    Matrix.trace (wordPauli hL z x * nativeSyndromeProjector hL s) = 0 := by
  let F (c : Check (L := L)) := stabilizerFactor (nativeStabilizerCheck hL c) (syndromeBit s c)
  have hprod (cs : List (Check (L := L))) (z x : TwoChain L)
      (h : ¬ (z ∈ cubeBoundaries L ∧ x ∈ cubeBoundaries L)) :
      Matrix.trace (wordPauli hL z x * (cs.map F).prod) = 0 := by
    induction cs generalizing z x with
    | nil =>
      rw [List.map_nil, List.prod_nil, Matrix.mul_one]
      apply trace_wordPauli_of_ne_zero hL
      by_contra! hn
      exact h ⟨hn.1.symm ▸ Submodule.zero_mem _, hn.2.symm ▸ Submodule.zero_mem _⟩
    | cons a cs ih =>
      obtain ⟨u, v, hu, hv, ha⟩ := nativeCheck_eq_boundary_word hL a
      obtain ⟨c, _, hc⟩ := wordPauli_mul_eq_smul hL z x u v
      have hshift : ¬ (z + u ∈ cubeBoundaries L ∧ x + v ∈ cubeBoundaries L) := by
        rintro ⟨hz, hx⟩
        apply h
        exact ⟨by simpa using (cubeBoundaries L).sub_mem hz hu,
          by simpa using (cubeBoundaries L).sub_mem hx hv⟩
      have hF : F a = (1 / 2 : ℂ) •
          (1 + (if syndromeBit s a then (-1 : ℂ) else 1) • nativeStabilizerCheck hL a) := rfl
      rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, hF]
      simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
        ha, hc, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
        ih z x h, ih (z + u) (x + v) hshift, smul_zero, add_zero]
  exact hprod Finset.univ.toList z x h

/-- Distinct Pauli classes have zero cross trace after compression to a native syndrome. -/
theorem trace_wordPauli_adjoint_mul_syndromeProjector (hL : 5 ≤ L) (s : Syndrome (L := L))
    (z x z' x' : TwoChain L) (h : (sectorClass z, sectorClass x) ≠ (sectorClass z', sectorClass x')) :
    Matrix.trace ((wordPauli hL z x)ᴴ * wordPauli hL z' x' * nativeSyndromeProjector hL s) = 0 := by
  let P := wordPauli hL z x
  let P' := wordPauli hL z' x'
  let W := wordPauli hL (z' - z) (x' - x)
  obtain ⟨c, hc, heq⟩ := wordPauli_mul_eq_smul hL z x (z' - z) (x' - x)
  rw [add_sub_cancel, add_sub_cancel] at heq
  have hw : W = c • (Pᴴ * P') := by
    have he := congrArg (fun T => Pᴴ * T) heq
    change Pᴴ * (P * W) = Pᴴ * (c • P') at he
    rw [← Matrix.mul_assoc, show Pᴴ * P = 1 from wordPauli_adjoint_mul hL z x,
      Matrix.one_mul, Matrix.mul_smul] at he
    exact he
  have hprod : Pᴴ * P' = c • W := by rw [hw, smul_smul, hc, one_smul]
  change Matrix.trace ((Pᴴ * P') * nativeSyndromeProjector hL s) = 0
  rw [hprod, Matrix.smul_mul, Matrix.trace_smul]
  have hdiff : ¬ (z' - z ∈ cubeBoundaries L ∧ x' - x ∈ cubeBoundaries L) := by
    rintro ⟨hz, hx⟩
    exact h (Prod.ext (((Submodule.Quotient.eq _).2 hz).symm) (((Submodule.Quotient.eq _).2 hx).symm))
  rw [trace_wordPauli_mul_projector_of_not_boundary hL s _ _ hdiff, smul_zero]

private theorem sub_mem_of_sectorClass_eq {a b : TwoChain L} (h : sectorClass a = sectorClass b) :
    a - b ∈ cubeBoundaries L := (Submodule.Quotient.eq (cubeBoundaries L)).1 h

private theorem commutationSign_unit (A B : Finset (PhysicalFace (L := L))) :
    pauliCommutationSign A B * star (pauliCommutationSign A B) = 1 := by
  simp only [pauliCommutationSign, star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, mul_one, one_pow]

variable {J : Type*} [Fintype J]

omit [Fintype J] in
/-- Replacing a representative changes its action on the zero-syndrome code
only by a scalar phase. -/
theorem wordPauli_mul_eq_phase (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) J ℂ)
    (hV : nativeSyndromeProjector hL zeroSyndrome * V = V)
    {z z' x x' : TwoChain L} (hz : sectorClass z = sectorClass z') (hx : sectorClass x = sectorClass x') :
    ∃ c : ℂ, c * star c = 1 ∧ wordPauli hL z x * V = c • (wordPauli hL z' x' * V) := by
  let a := x - x'
  let b := z - z'
  have ha : a ∈ cubeBoundaries L := sub_mem_of_sectorClass_eq hx
  have hb : b ∈ cubeBoundaries L := sub_mem_of_sectorClass_eq hz
  have haV : xWord hL a * V = V := by
    calc
      _ = xWord hL a * (nativeSyndromeProjector hL zeroSyndrome * V) := congrArg _ hV.symm
      _ = _ := by rw [← Matrix.mul_assoc, xWord_boundary_fixes hL ha, hV]
  have hbV : zWord b * V = V := by
    calc
      _ = zWord b * (nativeSyndromeProjector hL zeroSyndrome * V) := congrArg _ hV.symm
      _ = _ := by rw [← Matrix.mul_assoc, zWord_boundary_fixes hL hb, hV]
  have hax : xWord hL x = xWord hL x' * xWord hL a := by
    rw [← xWord_add, show x' + a = x from add_sub_cancel x' x]
  have hbz : zWord z = zWord z' * zWord b := by
    rw [← zWord_add, show z' + b = z from add_sub_cancel z' z]
  let A := binarySupport (fun p : PhysicalFace (L := L) => a.val (dualFaceWord hL p))
  let B := binarySupport (fun p : PhysicalFace (L := L) => z'.val (faceKey p.val))
  let c := pauliCommutationSign A B
  have hcomm : xWord hL a * zWord z' = c • (zWord z' * xWord hL a) := xProduct_mul_zProduct A B
  refine ⟨c, commutationSign_unit A B, ?_⟩
  unfold wordPauli
  rw [hax, hbz]
  calc
    _ = xWord hL x' * (xWord hL a * (zWord z' * (zWord b * V))) := by simp only [Matrix.mul_assoc]
    _ = xWord hL x' * ((xWord hL a * zWord z') * V) := by rw [hbV, Matrix.mul_assoc]
    _ = _ := by
      rw [hcomm, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc (zWord z'), haV, Matrix.mul_assoc]

/-- The linear map induced by a single rectangular matrix. -/
def sandwich {I K : Type*} [Fintype I] (U : Matrix K I ℂ) : Matrix I I ℂ →ₗ[ℂ] Matrix K K ℂ where
  toFun Y := U * Y * Uᴴ
  map_add' Y Z := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Y := by simp only [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem sandwich_phase {I K : Type*} [Fintype I] (U : Matrix K I ℂ) (c : ℂ) (hc : c * star c = 1) :
    sandwich (c • U) = sandwich U := by
  apply LinearMap.ext
  intro Y
  change (c • U) * Y * (c • U)ᴴ = U * Y * Uᴴ
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]

theorem sandwich_comp {I K M : Type*} [Fintype I] [Fintype K] (U : Matrix M K ℂ) (V : Matrix K I ℂ) :
    (sandwich U).comp (sandwich V) = sandwich (U * V) := by
  apply LinearMap.ext
  intro Y
  change U * (V * Y * Vᴴ) * Uᴴ = (U * V) * Y * (U * V)ᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem amplify_sandwich {I K R : Type*} [Fintype I] [Fintype R] [DecidableEq R] (U : Matrix K I ℂ) :
    amplify R (sandwich U) = sandwich (U ⊗ₖ (1 : Matrix R R ℂ)) := by
  apply amplify_eq_of_kronecker
  intro A B
  change (U ⊗ₖ (1 : Matrix R R ℂ)) * (A ⊗ₖ B) * (U ⊗ₖ (1 : Matrix R R ℂ))ᴴ = (U * A * Uᴴ) ⊗ₖ B
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem sandwich_isChannel {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    (U : Matrix K I ℂ) (hU : Uᴴ * U = 1) : IsChannel (sandwich U) := by
  refine ⟨fun Y => ?_, fun d Y hY => ?_⟩
  · change Matrix.trace (U * Y * Uᴴ) = Matrix.trace Y
    rw [Matrix.trace_mul_comm (U * Y) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  · rw [amplify_sandwich]
    exact hY.mul_mul_conjTranspose_same _

def chooseSectorRepresentative (q : SectorClass L) : TwoChain L :=
  Classical.choose ((cubeBoundaries L).mkQ_surjective q)

theorem sectorClass_chooseSectorRepresentative (q : SectorClass L) :
    sectorClass (chooseSectorRepresentative q) = q := Classical.choose_spec ((cubeBoundaries L).mkQ_surjective q)

/-- The physical block of Eq. `eq:B-lift-block` on a Pauli class. -/
def blockChannel (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) J ℂ) (q : PauliClass L) :
    Matrix J J ℂ →ₗ[ℂ] NativeOperator L :=
  sandwich (wordPauli hL (chooseSectorRepresentative q.1) (chooseSectorRepresentative q.2) * V)

theorem blockChannel_of_representatives (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) J ℂ)
    (hV : nativeSyndromeProjector hL zeroSyndrome * V = V) (z x : TwoChain L) :
    blockChannel hL V (sectorClass z, sectorClass x) = sandwich (wordPauli hL z x * V) := by
  unfold blockChannel
  obtain ⟨c, hc, he⟩ := wordPauli_mul_eq_phase hL V hV
    (sectorClass_chooseSectorRepresentative (sectorClass z))
    (sectorClass_chooseSectorRepresentative (sectorClass x))
  rw [he, sandwich_phase _ _ hc]

theorem blockChannel_zero (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) J ℂ)
    (hV : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    blockChannel hL V 0 = sandwich V := by
  have h : sectorClass (0 : TwoChain L) = 0 := (cubeBoundaries L).mkQ.map_zero
  have he := blockChannel_of_representatives hL V hV (0 : TwoChain L) (0 : TwoChain L)
  change blockChannel hL V ((0, 0) : PauliClass L) = sandwich V
  simpa only [h, wordPauli, xWord_zero, zWord_zero, Matrix.one_mul] using he

theorem amplify_blockChannel_of_representatives {R : Type*} [Fintype R] [DecidableEq R]
    (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) J ℂ)
    (hV : nativeSyndromeProjector hL zeroSyndrome * V = V) (z x : TwoChain L) :
    amplify R (blockChannel hL V (sectorClass z, sectorClass x)) =
      sandwich ((wordPauli hL z x * V) ⊗ₖ (1 : Matrix R R ℂ)) := by
  rw [blockChannel_of_representatives hL V hV, amplify_sandwich]

theorem blockChannel_isChannel [DecidableEq J] (hL : 5 ≤ L)
    (V : Matrix (PhysicalConfig (L := L)) J ℂ) (hV : Vᴴ * V = 1) (q : PauliClass L) :
    IsChannel (blockChannel hL V q) := by
  unfold blockChannel
  apply sandwich_isChannel
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wordPauli hL _ _)ᴴ,
    wordPauli_adjoint_mul, Matrix.one_mul, hV]

private theorem binarySupport_atom (key : PhysicalFace (L := L) → Word L 4)
    (hk : Function.Injective key) (p : PhysicalFace (L := L)) :
    binarySupport (fun q => atom (key p) (key q)) = {p} := by
  ext q
  simp only [binarySupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  change Finsupp.single (key p) (1 : ZMod 2) (key q) ≠ 0 ↔ q = p
  by_cases h : q = p
  · subst q
    simp
  · simp [h, hk.ne h]

private theorem zWord_face (hL : 5 ≤ L) (p : PhysicalFace (L := L)) :
    zWord (faceChain hL p) = pauliZ p := by
  change zProduct (binarySupport (fun q => atom (faceKey p.val) (faceKey q.val))) = _
  rw [binarySupport_atom (fun q => faceKey q.val) (fun q r h => Subtype.ext
    (faceKey_injective hL q.property r.property h)), zProduct_singleton]

private theorem xWord_face (hL : 5 ≤ L) (p : PhysicalFace (L := L)) :
    xWord hL (faceChain hL ((dualToPhysicalFace hL).symm p)) = pauliX p := by
  change xProduct (binarySupport (fun q => atom (dualFaceWord hL p) (dualFaceWord hL q))) = _
  have he : Function.Injective (dualFaceWord (L := L) hL) := by
    intro q r h
    apply (dualToPhysicalFace hL).symm.injective
    exact Subtype.ext (faceKey_injective hL
      ((dualToPhysicalFace hL).symm q).property ((dualToPhysicalFace hL).symm r).property h)
  rw [binarySupport_atom _ he, xProduct_singleton]

private theorem sectorClass_add (c d : TwoChain L) : sectorClass (c + d) = sectorClass c + sectorClass d :=
  map_add (cubeBoundaries L).mkQ c d

/-- A physical face Pauli followed by the block map is the block of the
corresponding single jump on the classical quotient. -/
theorem blockChannel_move (hL : 5 ≤ L) (V : Matrix (PhysicalConfig (L := L)) J ℂ)
    (hV : nativeSyndromeProjector hL zeroSyndrome * V = V) (a : SingleFaceLabel L) (q : PauliClass L) :
    blockChannel hL V (move hL a q) = (sandwich (nativeCouplingPauli a)).comp (blockChannel hL V q) := by
  obtain ⟨qz, qx⟩ := q
  obtain ⟨z, hz⟩ := (cubeBoundaries L).mkQ_surjective qz
  obtain ⟨x, hx⟩ := (cubeBoundaries L).mkQ_surjective qx
  change sectorClass z = qz at hz
  change sectorClass x = qx at hx
  subst qz
  subst qx
  rw [blockChannel_of_representatives hL V hV z x, sandwich_comp]
  let p : PhysicalFace (L := L) := ⟨a.face, a.legal⟩
  cases ha : a.kind with
  | x =>
    let u := faceChain hL ((dualToPhysicalFace hL).symm p)
    have he : move hL a (sectorClass z, sectorClass x) = (sectorClass z, sectorClass (u + x)) := by
      unfold move labelClass
      rw [ha]
      change (sectorClass z + 0, sectorClass x + sectorClass u) = _
      rw [add_zero, sectorClass_add, add_comm (sectorClass u)]
    rw [he, blockChannel_of_representatives hL V hV]
    simp only [wordPauli]
    rw [xWord_add hL u x, show xWord hL u = pauliX p from xWord_face hL p]
    simp only [nativeCouplingPauli, ha, p, Matrix.mul_assoc]
  | z =>
    let u := faceChain hL p
    have he : move hL a (sectorClass z, sectorClass x) = (sectorClass (u + z), sectorClass x) := by
      unfold move labelClass
      rw [ha]
      change (sectorClass z + sectorClass u, sectorClass x + 0) = _
      rw [add_zero, sectorClass_add, add_comm (sectorClass u)]
    rw [he, blockChannel_of_representatives hL V hV]
    let A := binarySupport (fun p : PhysicalFace (L := L) => x.val (dualFaceWord hL p))
    let B := binarySupport (fun p : PhysicalFace (L := L) => u.val (faceKey p.val))
    let c := pauliCommutationSign A B
    have hc : xWord hL x * zWord u = c • (zWord u * xWord hL x) := xProduct_mul_zProduct A B
    have hp : wordPauli hL (u + z) x * V = c • (nativeCouplingPauli a * (wordPauli hL z x * V)) := by
      simp only [wordPauli]
      rw [zWord_add u z, ← Matrix.mul_assoc (xWord hL x) (zWord u), hc, Matrix.smul_mul, Matrix.smul_mul,
        show zWord u = pauliZ p from zWord_face hL p]
      simp only [nativeCouplingPauli, ha, p, Matrix.mul_assoc]
    rw [hp, sandwich_phase _ _ (commutationSign_unit A B)]

end
end PaperA.PauliBlockChannel
-/
-- P1 END PaperA.PauliBlockChannel

-- P1 SOURCE PaperA.SlabCellCoercivity block
/-
module

public import PaperA.PauliSlabKilledBridge
public import PaperA.SlabPotentialRate

/-! The coercivity step in Appendix U from conditional variance and the
projected potential to the full-space killed form. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.ThermalFrame PaperA.PauliGibbs
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabGibbs
open PaperA.PauliSlabPotential PaperA.PauliKilledReduction PaperA.ThermalDynamics
open PaperA.FiniteChainEvolution

variable {L k : ℕ} [NeZero L]

private theorem syndromeGibbsWeight_pos (w : ℝ) (s : Syndrome (L := L)) :
    0 < syndromeGibbsWeight (fun _ => w) (fun _ => w) s := by
  unfold syndromeGibbsWeight ThermalFrame.gibbsWeight
  exact div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)

theorem physicalAveragedSlabPotential_le_one (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ) (hw : 0 ≤ w)
    (j : SlabDirection) (s : Syndrome (L := L)) :
    physicalAveragedSlabPotential hL hk hsize r hr hmesh w j s ≤ 1 := by
  rw [physicalAveragedSlabPotential_eq_one_sub_mean_badMass]
  apply sub_le_self
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro B _
  unfold physicalSlabBadMass
  apply Finset.sum_nonneg
  intro η _
  split
  · rw [bernoulliMass_eq_pow]
    have hu := Real.exp_pos (-w)
    have hu' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
    exact mul_nonneg (pow_nonneg hu.le _) (pow_nonneg (sub_nonneg.mpr hu') _)
  · exact le_rfl

private theorem syndromePotentialForm_projected_le (w : ℝ) (v g m : Syndrome (L := L) → ℝ)
    (hv₀ : ∀ s, 0 ≤ v s) (hv₁ : ∀ s, v s ≤ 1) :
    syndromePotentialForm w v m ≤
      2 * syndromePotentialForm w v g + 2 * syndromeWeightedNormSq w (fun s => g s - m s) := by
  unfold syndromePotentialForm syndromeWeightedNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  let ν := syndromeGibbsWeight (fun _ => w) (fun _ => w) s
  have hν : 0 ≤ ν := (syndromeGibbsWeight_pos w s).le
  have hsq : (m s) ^ 2 ≤ 2 * (g s) ^ 2 + 2 * (g s - m s) ^ 2 := by
    nlinarith only [sq_nonneg (2 * g s - m s)]
  change ν * v s * (m s) ^ 2 ≤ 2 * (ν * v s * (g s) ^ 2) + 2 * (ν * (g s - m s) ^ 2)
  calc
    _ ≤ ν * v s * (2 * (g s) ^ 2 + 2 * (g s - m s) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hν (hv₀ s))
    _ = 2 * (ν * v s * (g s) ^ 2) + (2 * (ν * (g s - m s) ^ 2)) * v s := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (hv₁ s))

/-- Conditional variance and a projected potential bound control the
killed form for every real function, including constants. -/
theorem syndromeKilled_ge_cellCoercivity (hL : 5 ≤ L) (w γ Γ ρ cellGap : ℝ)
    (hΓ : 0 ≤ Γ) (hρ₁ : ρ ≤ 1) (hgap : 0 ≤ cellGap)
    (v g m : Syndrome (L := L) → ℝ) (hv₀ : ∀ s, 0 ≤ v s) (hv₁ : ∀ s, v s ≤ 1)
    (horth : syndromeWeightedNormSq w g =
      syndromeWeightedNormSq w m + syndromeWeightedNormSq w (fun s => g s - m s))
    (hmean : ρ * syndromeWeightedNormSq w m ≤ syndromePotentialForm w v m)
    (hvar : cellGap * syndromeWeightedNormSq w (fun s => g s - m s) ≤ syndromeDirichletForm hL w γ g) :
    ρ * min (cellGap / 3) (Γ / 2) * syndromeWeightedNormSq w g ≤
      syndromeDirichletForm hL w γ g + Γ * syndromePotentialForm w v g := by
  let a := syndromeWeightedNormSq w (fun s => g s - m s)
  let b := syndromePotentialForm w v g
  let c := min (cellGap / 3) (Γ / 2)
  have hc : 0 ≤ c := le_min (by positivity) (by positivity)
  have ha : 0 ≤ a := by
    unfold a syndromeWeightedNormSq
    exact Finset.sum_nonneg fun s _ => mul_nonneg (syndromeGibbsWeight_pos w s).le (sq_nonneg _)
  have hb : 0 ≤ b := by
    unfold b syndromePotentialForm
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (mul_nonneg (syndromeGibbsWeight_pos w s).le (hv₀ s)) (sq_nonneg _)
  have hN : ρ * syndromeWeightedNormSq w g ≤ 3 * a + 2 * b := by
    calc
      _ = ρ * syndromeWeightedNormSq w m + ρ * a := by rw [horth, mul_add]
      _ ≤ (2 * b + 2 * a) + ρ * a :=
        add_le_add (hmean.trans (syndromePotentialForm_projected_le w v g m hv₀ hv₁)) le_rfl
      _ ≤ _ := by linarith only [mul_le_of_le_one_left ha hρ₁]
  have hc₁ : 3 * c ≤ cellGap := by
    have := min_le_left (cellGap / 3) (Γ / 2)
    change c ≤ cellGap / 3 at this
    linarith
  have hc₂ : 2 * c ≤ Γ := by
    have := min_le_right (cellGap / 3) (Γ / 2)
    change c ≤ Γ / 2 at this
    linarith
  change ρ * c * syndromeWeightedNormSq w g ≤ syndromeDirichletForm hL w γ g + Γ * b
  calc
    _ = c * (ρ * syndromeWeightedNormSq w g) := by ring
    _ ≤ c * (3 * a + 2 * b) := mul_le_mul_of_nonneg_left hN hc
    _ = (3 * c) * a + (2 * c) * b := by ring
    _ ≤ cellGap * a + Γ * b :=
      add_le_add (mul_le_mul_of_nonneg_right hc₁ ha) (mul_le_mul_of_nonneg_right hc₂ hb)
    _ ≤ _ := add_le_add hvar le_rfl

/-- The conservative cell coercivity constant appearing in Appendix U. -/
def cellCoercivityConstant (w : ℝ) (edgeBound : ℕ) : ℝ :=
  min (2 * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * edgeBound))) (1 / 2)

/-- The three estimates about the product-orbit conditional expectation
give the per-direction killed comparison with the paper's coefficient. -/
theorem syndromeKilled_ge_cellCoercivity_physical
    (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    (w γ ρ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hΓ : filmGamma L k r w γ ≤ γ / 3) (edgeBound : ℕ)
    (j : SlabDirection) (g m : Syndrome (L := L) → ℝ)
    (horth : syndromeWeightedNormSq w g =
      syndromeWeightedNormSq w m + syndromeWeightedNormSq w (fun s => g s - m s))
    (hmean : ρ * syndromeWeightedNormSq w m ≤ syndromePotentialForm w
      (physicalAveragedSlabPotential hL hk hsize r hr hmesh w j) m)
    (hvar : (2 * γ * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * edgeBound))) *
        syndromeWeightedNormSq w (fun s => g s - m s) ≤ syndromeDirichletForm hL w γ g) :
    cellCoercivityConstant w edgeBound * filmGamma L k r w γ * ρ * syndromeWeightedNormSq w g ≤
      syndromeDirichletForm hL w γ g +
        filmGamma L k r w γ * syndromePotentialForm w
          (physicalAveragedSlabPotential hL hk hsize r hr hmesh w j) g := by
  let Γ := filmGamma L k r w γ
  let v := physicalAveragedSlabPotential hL hk hsize r hr hmesh w j
  let a := 2 * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * edgeBound))
  let cellGap := 2 * γ * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * edgeBound))
  have hΓ₀ : 0 ≤ Γ := by dsimp [Γ, filmGamma, filmKappa, filmPathScale]; positivity
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have hgap₀ : 0 ≤ cellGap := by dsimp [cellGap]; positivity
  have hmin : cellCoercivityConstant w edgeBound * Γ ≤ min (cellGap / 3) (Γ / 2) := by
    change min a (1 / 2) * Γ ≤ min (cellGap / 3) (Γ / 2)
    apply le_min
    · calc
        _ ≤ a * Γ := mul_le_mul_of_nonneg_right (min_le_left _ _) hΓ₀
        _ ≤ a * (γ / 3) := mul_le_mul_of_nonneg_left hΓ ha₀
        _ = _ := by dsimp [a, cellGap]; ring
    · calc
        _ ≤ (1 / 2 : ℝ) * Γ := mul_le_mul_of_nonneg_right (min_le_right _ _) hΓ₀
        _ = _ := by ring
  have hn : 0 ≤ syndromeWeightedNormSq w g := by
    unfold syndromeWeightedNormSq
    exact Finset.sum_nonneg fun s _ => mul_nonneg (syndromeGibbsWeight_pos w s).le (sq_nonneg _)
  calc
    _ ≤ min (cellGap / 3) (Γ / 2) * ρ * syndromeWeightedNormSq w g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin hρ₀) hn
    _ = ρ * min (cellGap / 3) (Γ / 2) * syndromeWeightedNormSq w g := by ring
    _ ≤ _ := syndromeKilled_ge_cellCoercivity hL w γ Γ ρ cellGap hΓ₀ hρ₁ hgap₀ v g m
      (physicalAveragedSlabPotential_nonneg hL hk hsize r hr hmesh w hw j)
      (physicalAveragedSlabPotential_le_one hL hk hsize r hr hmesh w hw j) horth hmean hvar

/-- From the projected cell estimates and ρ ≥ 1/2, obtain the
polynomial killed bound with the explicit constants of Appendix U. -/
theorem syndromeKilled_polynomial_of_cellEstimates
    (hL : 5 ≤ L) (hk : 2 ≤ k) (hsize : 2 * k ≤ L) (r : ℕ) (hr : 20 ≤ r) (hmesh : 6 * r < L)
    (w c γ ρ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (hρ₀ : (1 / 2 : ℝ) ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hrlog : (r : ℝ) ≤ (4 / c) * Real.log (L : ℝ) + 1) (edgeBound : ℕ)
    (j : SlabDirection) (g m : Syndrome (L := L) → ℝ)
    (horth : syndromeWeightedNormSq w g =
      syndromeWeightedNormSq w m + syndromeWeightedNormSq w (fun s => g s - m s))
    (hmean : ρ * syndromeWeightedNormSq w m ≤ syndromePotentialForm w
      (physicalAveragedSlabPotential hL (by omega : 0 < k) (by omega : k < L)
        r (by omega : 0 < r) hmesh w j) m)
    (hvar : (2 * γ * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * edgeBound))) *
        syndromeWeightedNormSq w (fun s => g s - m s) ≤ syndromeDirichletForm hL w γ g) :
    let A := 2 * filmGammaConstant k w / cellCoercivityConstant w edgeBound
    (γ / (A * (L : ℝ) ^ filmGammaExponent k w c)) * syndromeWeightedNormSq w g ≤
      syndromeDirichletForm hL w γ g +
        filmGamma L k r w γ * syndromePotentialForm w
          (physicalAveragedSlabPotential hL (by omega : 0 < k) (by omega : k < L)
            r (by omega : 0 < r) hmesh w j) g := by
  let a := cellCoercivityConstant w edgeBound
  let C := filmGammaConstant k w
  let p := filmGammaExponent k w c
  let P := (L : ℝ) ^ p
  let Γ := filmGamma L k r w γ
  have ha : 0 < a := by
    unfold a cellCoercivityConstant
    exact lt_min (by positivity) (by norm_num)
  have hC : 0 < C := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    unfold C filmGammaConstant
    positivity
  have hP : 0 < P := by
    have hL' : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    unfold P
    positivity
  have hρ : 0 ≤ ρ := by linarith
  obtain ⟨hl, hu⟩ := filmGamma_polynomial L k r hsize hmesh hk hr w c γ hw hγ hrlog
  have hkilled := syndromeKilled_ge_cellCoercivity_physical hL (by omega) (by omega) r (by omega) hmesh w γ
    ρ hw hγ hρ hρ₁ hu edgeBound j g m horth hmean hvar
  have hΓ : 0 ≤ Γ := (div_nonneg hγ (mul_pos hC hP).le).trans hl
  have hcoef : γ / ((2 * C / a) * P) ≤ a * Γ * ρ := by
    calc
      _ = a * (γ / (C * P)) * (1 / 2) := by
        field_simp [ha.ne', hC.ne', hP.ne']
      _ ≤ a * Γ * (1 / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl ha.le) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hρ₀ (mul_nonneg ha.le hΓ)
  have hn : 0 ≤ syndromeWeightedNormSq w g := by
    unfold syndromeWeightedNormSq
    exact Finset.sum_nonneg fun s _ => mul_nonneg (syndromeGibbsWeight_pos w s).le (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right hcoef hn).trans hkilled

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.SlabCellCoercivity

-- P1 SOURCE PaperA.SlabCoordinateCheckPaths block
/-
module

public import PaperA.SlabCoordinatePaths
public import PaperA.PauliSlabAxisFrame

/-! Move an actual torus bond path in the transverse block to the check-edge
labels of the corresponding physical slab. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Slab
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabGibbs PaperA.PauliSlabPotential
open PaperA.ThermalDynamics PaperA.Ising

variable {L k : ℕ} [NeZero L]

/-- Lifted transverse coordinates in the same fixed free block. -/
def liftedInSlabBlock (B : SlabBlock L k) (x : LiftedVertex) : Prop :=
  ∀ t : Fin 2, (B t).val * k ≤ x (Fin.natAdd 2 t) ∧ x (Fin.natAdd 2 t) < ((B t).val + 1) * k

theorem projectLiftedVertex_inBlock (j : SlabDirection) (B : SlabBlock L k)
    (frame : Equiv.Perm Axis)
    (hframe : ∀ t : Fin 2, frame (Fin.natAdd 2 t) = transverseAxis (tangentDirection j) t)
    {x : LiftedVertex} (hx : liftedInSlabBlock B x) (t : Fin 2) :
    inBlock k (B t) (projectLiftedVertex frame x (transverseAxis (tangentDirection j) t)) := by
  rw [← hframe t, projectLiftedVertex_frame]
  have hb : ((B t).val + 1) * k ≤ L :=
    (Nat.mul_le_mul_right k (Nat.succ_le_of_lt (B t).isLt)).trans (Nat.div_mul_le_self L k)
  change _ ≤ ((x _ : ℕ) : Fin L).val ∧ ((x _ : ℕ) : Fin L).val < _
  rw [Fin.val_natCast, Nat.mod_eq_of_lt ((hx t).2.trans_le hb)]
  exact hx t

omit [NeZero L] in
theorem liftedInSlabBlock_of_between (B : SlabBlock L k) {x y z : LiftedVertex}
    (hx : liftedInSlabBlock B x) (hy : liftedInSlabBlock B y)
    (hz : ∀ a, min (x a) (y a) ≤ z a ∧ z a ≤ max (x a) (y a)) :
    liftedInSlabBlock B z := by
  intro t
  exact ⟨(le_min (hx t).1 (hy t).1).trans (hz _).1, (hz _).2.trans_lt (max_lt (hx t).2 (hy t).2)⟩

theorem coordinatePathBonds_shapesInSlab (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (frame : Equiv.Perm Axis)
    (hframe : ∀ t : Fin 2, frame (Fin.natAdd 2 t) = transverseAxis (tangentDirection j) t)
    {x y : LiftedVertex} (hx : liftedInSlabBlock B x) (hy : liftedInSlabBlock B y)
    {e : Bond L} (he : e ∈ coordinatePathBonds hL frame x y) :
    shapeInSlab k j B e.val.shape := by
  obtain ⟨p, q, hp, hq, hp', hq'⟩ := coordinatePathBonds_lifted_endpoints hL frame x y he
  intro t
  change inBlock k (B t) ((graph L).src e _) ∧ inBlock k (B t) ((graph L).dst e _)
  rw [← hp, ← hq]
  exact ⟨projectLiftedVertex_inBlock j B frame hframe (liftedInSlabBlock_of_between B hx hy hp') t,
    projectLiftedVertex_inBlock j B frame hframe (liftedInSlabBlock_of_between B hx hy hq') t⟩

/-- Assign the unique sector tag of the physical slab to a geometric bond. -/
def bondAsSlabEdge (j : SlabDirection) (B : SlabBlock L k) (e : Bond L)
    (he : shapeInSlab k j B e.val.shape) : SlabInternalEdge k j B :=
  match hj : slabKind j with
  | .x => ⟨Sum.inr e.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, e.property, he⟩⟩
  | .z => ⟨Sum.inl e.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, e.property, he⟩⟩

@[simp] theorem edgeBond_bondAsSlabEdge (j : SlabDirection) (B : SlabBlock L k) (e : Bond L)
    (he : shapeInSlab k j B e.val.shape) : edgeBond (bondAsSlabEdge j B e he) = e := by
  unfold bondAsSlabEdge
  split <;> rfl

/-- The same finite bond set, with the original slab-check labels. -/
def slabBondSet (j : SlabDirection) (B : SlabBlock L k) (A : Finset (Bond L))
    (hA : ∀ e ∈ A, shapeInSlab k j B e.val.shape) : Finset (SlabInternalEdge k j B) :=
  A.attach.map
    ⟨fun e => bondAsSlabEdge j B e.val (hA e.val e.property),
      fun e f h => Subtype.ext (by simpa only [edgeBond_bondAsSlabEdge] using congrArg edgeBond h)⟩

theorem slabBondSet_card (j : SlabDirection) (B : SlabBlock L k) (A : Finset (Bond L))
    (hA : ∀ e ∈ A, shapeInSlab k j B e.val.shape) : (slabBondSet j B A hA).card = A.card := by
  simp [slabBondSet]

theorem edgeBond_mem_of_mem_slabBondSet (j : SlabDirection) (B : SlabBlock L k) (A : Finset (Bond L))
    (hA : ∀ e ∈ A, shapeInSlab k j B e.val.shape)
    {a : SlabInternalEdge k j B} (ha : a ∈ slabBondSet j B A hA) : edgeBond a ∈ A := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp ha
  change edgeBond (bondAsSlabEdge j B e.val (hA _ e.property)) ∈ A
  simpa only [edgeBond_bondAsSlabEdge] using e.property

theorem slabBondSet_disjoint (j : SlabDirection) (B : SlabBlock L k) {A C : Finset (Bond L)}
    (hA : ∀ e ∈ A, shapeInSlab k j B e.val.shape) (hC : ∀ e ∈ C, shapeInSlab k j B e.val.shape)
    (hd : Disjoint A C) : Disjoint (slabBondSet j B A hA) (slabBondSet j B C hC) := by
  apply Finset.disjoint_left.mpr
  intro e h₁ h₂
  exact Finset.disjoint_left.mp hd (edgeBond_mem_of_mem_slabBondSet j B A hA h₁)
    (edgeBond_mem_of_mem_slabBondSet j B C hC h₂)

theorem slabBondSet_reach (j : SlabDirection) (B : SlabBlock L k) (A : Finset (Bond L))
    (hA : ∀ e ∈ A, shapeInSlab k j B e.val.shape) (u v : SlabVertex j B)
    (h : Reach (graph L) A u.val v.val) :
    Reach (slabGraph j B) (slabBondSet j B A hA) u v := by
  let G := slabGraph j B
  let P := slabBondSet j B A hA
  have lift (z : Vertex L) (hz : Reach (graph L) A u.val z) :
      ∀ w : SlabVertex j B, w.val = z → Reach G P u w := by
    induction hz with
    | refl =>
      intro w hw
      obtain rfl : w = u := Subtype.ext hw
      exact Relation.ReflTransGen.refl
    | @tail z z' _ hzz' ih =>
      intro w hw
      obtain ⟨e, he, heends⟩ := hzz'
      let a := bondAsSlabEdge j B e (hA e he)
      have ha : a ∈ P := Finset.mem_map.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
      have hsrc : (G.src a).val = (graph L).src e := by
        change (graph L).src (edgeBond (bondAsSlabEdge j B e (hA e he))) = _
        rw [edgeBond_bondAsSlabEdge]
      have hdst : (G.dst a).val = (graph L).dst e := by
        change (graph L).dst (edgeBond (bondAsSlabEdge j B e (hA e he))) = _
        rw [edgeBond_bondAsSlabEdge]
      rcases heends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact (ih (G.src a) (hsrc.trans h₁)).tail
          ⟨a, ha, Or.inl ⟨rfl, Subtype.ext ((hdst.trans h₂).trans hw.symm)⟩⟩
      · exact (ih (G.dst a) (hdst.trans h₂)).tail
          ⟨a, ha, Or.inr ⟨Subtype.ext ((hsrc.trans h₁).trans hw.symm), rfl⟩⟩
  exact lift v.val h v rfl

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCoordinateCheckPaths

-- P1 SOURCE PaperA.SlabFineCellMarks block
/-
module

public import PaperA.SlabFineReachedSeams
public import PaperA.SlabFineBoundaryMark

/-! The reached component is assembled from the real microscopic marks of
one cell. Its open edges use only that cell's first-stage pair. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ContractibleCell
open PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan PaperA.ThermalDynamics

variable {L ell k s R h r : ℕ} [NeZero L]
variable {j : SlabDirection} {B : SlabBlock L k}
variable (g : MacroScanGeometry L ell r) (hk : 0 < k) (hproper : k < L)
variable (v : CoarseVertex (L / ell))

local notation "Part" => (some (B,v) : Option (GridCell L k ell))
local notation "Cell" => gridCellArcs j hk hproper g.cell_pos g.cell_size (B,v)
local notation "Pair" => GridFirstStagePair j hk hproper g.cell_pos g.cell_size Part
local notation "Sites" => GridFineSite L ell s h v
local notation "sideSet" => fineSide (fineCellCount_pos L ell s h (Prod.fst v)) (fineCellCount_pos L ell s h (Prod.snd v))
local notation "sideCount" => min (fineCellCount L ell s h (Prod.fst v)) (fineCellCount L ell s h (Prod.snd v))

/-- Restrict the union of the two cell samples to the actual slab labels. -/
def fineCellOpenEdges (a : Pair) : Finset (SlabInternalEdge k j B) :=
  restrictEdges (slabEdgeEmbedding j B)
    ((gridFirstStageUnion j hk hproper g.cell_pos g.cell_size Part a).map
      (gridPartEmbedding j hk hproper g.cell_pos g.cell_size Part))

theorem fineCellOpenEdges_subset_firstStage (hL : 5 ≤ L) (a : g.GridStageSample hk hproper j) :
    fineCellOpenEdges g hk hproper v (a Part) ⊆
      restrictEdges (slabEdgeEmbedding j B) (g.gridFirstStageChecks hL hk hproper j a) := by
  intro e he
  obtain ⟨q, hq, hv⟩ := Finset.mem_map.mp ((mem_restrictEdges _ _ e).mp he)
  apply (mem_restrictEdges _ _ e).mpr
  rw [← hv]
  exact (mem_assembleEdges (gridCheckPartition hL j hk hproper g.cell_pos g.cell_size) _ Part q).mpr hq

omit [NeZero L] in
private theorem inBalancedCell_of_box {z : Vertex L} (hz : ∀ a, (Cell a).contains (z a)) :
    vertexInBalancedCell g.cell_pos g.cell_size (slabAxisFrame j) z v := by
  have h₀ := hz (slabAxisFrame j 0)
  have h₁ := hz (slabAxisFrame j 1)
  rw [gridCellArcs_frame] at h₀ h₁
  exact ⟨h₀, h₁⟩

theorem fineCellOpenEdges_endpoints (hL : 5 ≤ L) (a : Pair) (e : SlabInternalEdge k j B)
    (he : e ∈ fineCellOpenEdges g hk hproper v a) :
    vertexInBalancedCell g.cell_pos g.cell_size (slabAxisFrame j) ((slabGraph j B).src e).val v ∧
      vertexInBalancedCell g.cell_pos g.cell_size (slabAxisFrame j) ((slabGraph j B).dst e).val v := by
  obtain ⟨q, _, hv⟩ := Finset.mem_map.mp ((mem_restrictEdges _ _ e).mp he)
  have hq : q.val = e.val := hv
  have hb : (boxEdgeBond q).val = (edgeBond e).val := congrArg (Sum.elim id id) hq
  have hshape := boxBond_shape hL q
  rw [hb] at hshape
  exact ⟨inBalancedCell_of_box g hk hproper v (fun a => (hshape a).1),
    inBalancedCell_of_box g hk hproper v (fun a => (hshape a).2)⟩

/-- Microscopic marks for one actual first-stage pair. At a bad site the
chosen root may be the fine centre of a singleton mark. -/
structure FineCellMicroscopicMarks (a : Pair) (bad : Sites → Pair → Prop) (R : ℕ) where
  mark : Sites → RootedSlabMark j B
  opened : ∀ z, ¬bad z a → (mark z).edges ⊆ fineCellOpenEdges g hk hproper v a
  rootLift : ∀ z, ∃ x : LiftedVertex, (∀ a, nearPort R (gridFineCenter B v z a) (x a)) ∧
    (mark z).root.val = projectLiftedVertex (slabAxisFrame j) x
  overlap : ∀ x y, rectangleNearest x y → ¬ bad x a → ¬ bad y a →
    ∃ z, markContains (mark x) z ∧ markContains (mark y) z

theorem FineCellMicroscopicMarks.rootInCell {a : Pair} {bad : Sites → Pair → Prop}
    (M : g.FineCellMicroscopicMarks hk hproper v a bad R) (hR : R ≤ s)
    (hwidth : 2 * s + 3 ≤ ell) (hthick : 2 * s + 3 ≤ k) (z : Sites) :
    vertexInBalancedCell g.cell_pos g.cell_size (slabAxisFrame j) (M.mark z).root.val v := by
  obtain ⟨x, hx, hr⟩ := M.rootLift z
  rw [hr]
  apply inBalancedCell_of_box g hk hproper v
  apply gridFineHalo_in_cell j B v g.cell_pos g.cell_size hk hproper hwidth hthick z x
  intro a
  obtain ⟨hi, lo⟩ := hx a
  exact ⟨by omega, by omega⟩

set_option maxHeartbeats 850000 in
/-- The boundary event for the given cell sample supplies a connected
open mark reaching the prescribed rows on all four actual faces. -/
theorem exists_fineCellSideMarks_of_goodBoundary (a : Pair) (bad : Sites → Pair → Prop)
    (M : g.FineCellMicroscopicMarks hk hproper v a bad R) (hR : R ≤ s)
    (hwidth : 2 * s + 3 ≤ ell) (hthick : 2 * s + 3 ≤ k)
    (hgood : goodBoundary rectangleNearest bad sideSet sideCount a) :
    ∃ C : RootedSlabMark j B, C.edges ⊆ fineCellOpenEdges g hk hproper v a ∧
      vertexInBalancedCell g.cell_pos g.cell_size (slabAxisFrame j) C.root.val v ∧
      Nonempty (FineCellSideMarks v C s R h) := by
  let e (i : Fin 4) := fineSideEmbedding (fineCellCount_pos L ell s h v.1) (fineCellCount_pos L ell s h v.2) i
  obtain ⟨C, x, rows, _, hroot, hopen, hmissed, hreach⟩ :=
    exists_cell_mark_of_goodBoundary rectangleNearest bad a sideCount _ e M.mark M.overlap hgood
  refine ⟨C, ?_, ?_, ⟨⟨rows, hmissed, ?_⟩⟩⟩
  · intro f hf
    obtain ⟨z, hz, he⟩ := hopen f hf
    exact M.opened z hz he
  · rw [hroot]
    exact FineCellMicroscopicMarks.rootInCell g hk hproper v M hR hwidth hthick x
  · intro i q hq
    obtain ⟨p, hp, hr⟩ := M.rootLift (e i q)
    exact ⟨p, hp, (M.mark (e i q)).root, hr,
      hreach i q hq (M.mark (e i q)).root Relation.ReflTransGen.refl⟩

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabFineCellMarks

-- P1 SOURCE PaperA.SlabFineHaloGeometry block
/-
module

public import PaperA.SlabSeamConnectorGeometry
public import PaperA.SlabCellPartition
public import PaperA.RectangularBadCrossing

/-! The fine lattice of Appendix U uses actual balanced-cell widths,
including the long cells. The extra endpoint of every incident bond fits
in the enlarged fine halo. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabFilling PaperA.PauliSlabScan

variable {L ell k s h : ℕ} [NeZero L]

abbrev GridFineSite (L ell s h : ℕ) (v : CoarseVertex (L / ell)) :=
  RectangleSite (finePortRowCount (balancedCellWidth L ell v.1) s h)
    (finePortRowCount (balancedCellWidth L ell v.2) s h)

/-- Fine centres in the slab frame, with the original first tangent
positions and a shared central transverse vertex in each slab. -/
def gridFineCenter (B : SlabBlock L k) (v : CoarseVertex (L / ell))
    (z : GridFineSite L ell s h v) : LiftedVertex := fun a =>
  match a.val with
  | 0 => finePortCenter (balancedCut L ell v.1.val) s h z.1.val
  | 1 => finePortCenter (balancedCut L ell v.2.val) s h z.2.val
  | 2 => (B 0).val * k + k / 2
  | _ => (B 1).val * k + k / 2

omit [NeZero L] in
private theorem balancedArc_span (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (v : Fin (L / ell)) :
    (balancedArc hℓ hsize v).width + 1 = balancedCellWidth L ell v := by
  have hv := (balancedCut_cell_bounds hℓ hsize v).1
  change balancedCut L ell (v.val + 1) - balancedCut L ell v.val - 1 + 1 = _
  unfold balancedCellWidth
  omega

omit [NeZero L] in
/-- Each fine centre has room for a radius `s + 1` lifted cube. This
covers the endpoints of edges incident to the radius `s` cube. -/
theorem gridFineCenter_margin (j : SlabDirection) (B : SlabBlock L k) (v : CoarseVertex (L / ell))
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (hk : 0 < k) (hproper : k < L)
    (htangent : 2 * s + 3 ≤ ell) (htrans : 2 * s + 3 ≤ k)
    (z : GridFineSite L ell s h v) (a : Axis) :
    let C := gridCellArcs j hk hproper hℓ hsize (B, v) (slabAxisFrame j a)
    C.start.val + s + 1 ≤ gridFineCenter B v z a ∧
      gridFineCenter B v z a + s + 2 ≤ C.start.val + C.width + 1 := by
  dsimp only
  rw [gridCellArcs_frame]
  have h₀ := finePortCenter_bounds (balancedCut L ell v.1.val) (balancedCellWidth L ell v.1) s h
    (htangent.trans (balancedCellWidth_bounds v.1).1) z.1
  have h₁ := finePortCenter_bounds (balancedCut L ell v.2.val) (balancedCellWidth L ell v.2) s h
    (htangent.trans (balancedCellWidth_bounds v.2).1) z.2
  have hcut (i : Fin (L / ell)) : (balancedArc hℓ hsize i).start.val = balancedCut L ell i.val := rfl
  fin_cases a
  · change (balancedArc hℓ hsize v.1).start.val + s + 1 ≤ _ ∧
      _ + s + 2 ≤ (balancedArc hℓ hsize v.1).start.val + (balancedArc hℓ hsize v.1).width + 1
    simpa only [gridFineCenter, hcut, Nat.add_assoc, balancedArc_span] using h₀
  · change (balancedArc hℓ hsize v.2).start.val + s + 1 ≤ _ ∧
      _ + s + 2 ≤ (balancedArc hℓ hsize v.2).start.val + (balancedArc hℓ hsize v.2).width + 1
    simpa only [gridFineCenter, hcut, Nat.add_assoc, balancedArc_span] using h₁
  · change (B 0).val * k + s + 1 ≤ (B 0).val * k + k / 2 ∧
      (B 0).val * k + k / 2 + s + 2 ≤ (B 0).val * k + (k - 1) + 1
    omega
  · change (B 1).val * k + s + 1 ≤ (B 1).val * k + k / 2 ∧
      (B 1).val * k + k / 2 + s + 2 ≤ (B 1).val * k + (k - 1) + 1
    omega

omit [NeZero L] in
/-- All four balanced-cell coordinate charts have unwrapped lifts. -/
theorem gridCellAxis_end_le_period (j : SlabDirection) (B : SlabBlock L k) (v : CoarseVertex (L / ell))
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (hk : 0 < k) (hproper : k < L) (a : Axis) :
    let C := gridCellArcs j hk hproper hℓ hsize (B, v) (slabAxisFrame j a)
    C.start.val + C.width + 1 ≤ L := by
  have ht (w : Fin (L / ell)) : (balancedArc hℓ hsize w).start.val + (balancedArc hℓ hsize w).width + 1 ≤ L := by
    have h := balancedCut_cell_bounds hℓ hsize w
    change balancedCut L ell w.val + (balancedCut L ell (w.val + 1) - balancedCut L ell w.val - 1) + 1 ≤ L
    omega
  have hn (t : Fin 2) : (B t).val * k + (k - 1) + 1 ≤ L := by
    have hbd := (Nat.mul_le_mul_right k (Nat.succ_le_of_lt (B t).isLt)).trans (Nat.div_mul_le_self L k)
    rw [Nat.succ_mul] at hbd
    omega
  dsimp only
  rw [gridCellArcs_frame]
  fin_cases a
  · exact ht v.1
  · exact ht v.2
  · exact hn 0
  · exact hn 1

private theorem arc_contains_lift {C : Arc L} {x : ℕ} (hC : C.start.val + C.width + 1 ≤ L)
    (hlo : C.start.val ≤ x) (hhi : x ≤ C.start.val + C.width) : C.contains (x : Fin L) := by
  have hx : x < L := by omega
  change (((x : Fin L) - C.start).val) ≤ C.width
  rw [Fin.val_sub, Fin.val_natCast, Nat.mod_eq_of_lt hx, show L - C.start.val + x = L + (x - C.start.val) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : x - C.start.val < L)]
  omega

/-- The projected enlarged halo is contained coordinate by coordinate in
the physical cell, including sites next to a fine-lattice boundary. -/
theorem gridFineHalo_in_cell (j : SlabDirection) (B : SlabBlock L k) (v : CoarseVertex (L / ell))
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (hk : 0 < k) (hproper : k < L)
    (htangent : 2 * s + 3 ≤ ell) (htrans : 2 * s + 3 ≤ k)
    (z : GridFineSite L ell s h v) (x : LiftedVertex)
    (hx : ∀ a, nearPort (s + 1) (gridFineCenter B v z a) (x a)) :
    ∀ a, (gridCellArcs j hk hproper hℓ hsize (B, v) a).contains
      (projectLiftedVertex (slabAxisFrame j) x a) := by
  intro a
  obtain ⟨b, rfl⟩ := (slabAxisFrame j).surjective a
  rw [projectLiftedVertex_frame]
  have hlohi := gridFineCenter_margin j B v hℓ hsize hk hproper htangent htrans z b
  dsimp only at hlohi
  obtain ⟨hlo, hhi⟩ := hlohi
  obtain ⟨hb₁, hb₂⟩ := hx b
  exact arc_contains_lift (gridCellAxis_end_le_period j B v hℓ hsize hk hproper b) (by omega) (by omega)

/-- The square index neighborhood used in the greedy thinning. -/
def fineHaloNeighbors {W H : ℕ} (J : ℕ) (u : RectangleSite W H) : Finset (RectangleSite W H) :=
  Finset.univ.filter fun v => nearPort J u.1.val v.1.val ∧ nearPort J u.2.val v.2.val

@[simp] theorem mem_fineHaloNeighbors {W H : ℕ} (J : ℕ) (u v : RectangleSite W H) :
    v ∈ fineHaloNeighbors J u ↔ nearPort J u.1.val v.1.val ∧ nearPort J u.2.val v.2.val := by
  simp [fineHaloNeighbors]

theorem fineHaloNeighbors_card_le {W H : ℕ} (J : ℕ) (u : RectangleSite W H) :
    (fineHaloNeighbors J u).card ≤ (2 * J + 1)^2 := by
  let e : RectangleSite W H ↪ ℕ × ℕ := ⟨fun v => (v.1.val, v.2.val), fun _ _ he =>
    Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))⟩
  let X := Finset.Icc (u.1.val - J) (u.1.val + J)
  let Y := Finset.Icc (u.2.val - J) (u.2.val + J)
  have hsub : (fineHaloNeighbors J u).map e ⊆ X ×ˢ Y := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩ := (mem_fineHaloNeighbors J u v).mp hv
    change (v.1.val, v.2.val) ∈ X ×ˢ Y
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hx₁⟩, Finset.mem_Icc.mpr ⟨by omega, hy₁⟩⟩
  calc
    _ = ((fineHaloNeighbors J u).map e).card := (Finset.card_map e).symm
    _ ≤ (X ×ˢ Y).card := Finset.card_le_card hsub
    _ ≤ _ := by
      rw [Finset.card_product, pow_two]
      apply Nat.mul_le_mul <;> simp only [X, Y, Nat.card_Icc] <;> omega

private theorem nearPort_indices_of_common_halo (start s h J x y z : ℕ)
    (hs : 0 < s) (hh : 0 < h) (hJ : 4 * s ≤ h * J)
    (hx : nearPort (s + 1) (finePortCenter start s h x) z)
    (hy : nearPort (s + 1) (finePortCenter start s h y) z) : nearPort J x y := by
  have hbound {a b : ℕ} (hab : b < a) : h * b + h ≤ h * a := by
    have hmul := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hab)
    simpa only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] using hmul
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  unfold finePortCenter at hx₁ hx₂ hy₁ hy₂
  constructor
  · by_contra! hne
    have hmul := hbound hne
    rw [Nat.mul_add] at hmul
    omega
  · by_contra! hne
    have hmul := hbound hne
    rw [Nat.mul_add] at hmul
    omega

omit [NeZero L] in
/-- A common lifted vertex of two enlarged halos forces the fine sites
into each other's greedy neighborhoods. -/
theorem gridFineHalo_near_of_common_lift (B : SlabBlock L k) (v : CoarseVertex (L / ell))
    (u z : GridFineSite L ell s h v) (x : LiftedVertex) (J : ℕ)
    (hs : 0 < s) (hh : 0 < h) (hJ : 4 * s ≤ h * J)
    (hu : ∀ a, nearPort (s + 1) (gridFineCenter B v u a) (x a))
    (hz : ∀ a, nearPort (s + 1) (gridFineCenter B v z a) (x a)) :
    z ∈ fineHaloNeighbors J u :=
  (mem_fineHaloNeighbors J u z).mpr
    ⟨nearPort_indices_of_common_halo (balancedCut L ell v.1.val) s h J _ _ _ hs hh hJ (hu 0) (hz 0),
      nearPort_indices_of_common_halo (balancedCut L ell v.2.val) s h J _ _ _ hs hh hJ (hu 1) (hz 1)⟩

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineHaloGeometry

-- P1 SOURCE PaperA.SlabFineLatticeDensity block
/-
module

public import PaperA.FKLocalArmDensity
public import PaperA.SlabFineSamplingEdges

/-! Embed the four-dimensional local lattice cube in the physical
balanced-cell sampling halo, preserving its actual check labels. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ContractibleCell
open PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry PaperA.FK.LocalArmDensity
open PaperA.SlabNetworkFilms PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.ThermalDynamics

variable {L ell k s h : ℕ} [NeZero L]
variable (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (v : CoarseVertex (L / ell))
variable (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (hk : 0 < k) (hproper : k < L)
variable (hwidth : 2 * s + 3 ≤ ell) (hthick : 2 * s + 3 ≤ k)
variable (z : GridFineSite L ell s h v)

local notation "Cell" => gridCellArcs j hk hproper hℓ hsize (B,v)
local notation "CheckGraph" => PaperA.ContractibleCell.boxGraph hL (slabKind j) Cell
local notation "Lattice" => PaperA.Ising.FreeLatticeBox.boxGraph s
local notation "LatticeV" => PaperA.Ising.FreeLatticeBox.BoxVertex s
local notation "LatticeE" => PaperA.Ising.FreeLatticeBox.BoxBond s
local notation "frame" => slabAxisFrame j
local notation "center" => gridFineCenter B v z

def fineLatticeLift (u : LatticeV) : LiftedVertex := fun a =>
  center a - s + (u a).val

include j hℓ hsize hk hproper hwidth hthick in
theorem fineLatticeLift_bounds (u : LatticeV) (a : Axis) :
    nearPort s (center a) (fineLatticeLift B v z u a) ∧ fineLatticeLift B v z u a < L := by
  have margin := gridFineCenter_margin j B v hℓ hsize hk hproper hwidth hthick z a
  have ending := gridCellAxis_end_le_period j B v hℓ hsize hk hproper a
  dsimp only at margin ending
  have hu := (u a).isLt
  unfold fineLatticeLift nearPort
  exact ⟨⟨by omega, by omega⟩, by omega⟩

def fineLatticeVertex (u : LatticeV) : PaperA.ContractibleCell.BoxVertex Cell :=
  ⟨projectLiftedVertex frame (fineLatticeLift B v z u),
    gridFineHalo_in_cell j B v hℓ hsize hk hproper hwidth hthick z _ fun a => by
      obtain ⟨h₁,h₂⟩ := (fineLatticeLift_bounds j B v hℓ hsize hk hproper hwidth hthick z u a).1
      exact ⟨by omega, by omega⟩⟩

theorem fineLatticeVertex_coord (u : LatticeV) (a : Axis) :
    ((fineLatticeVertex j B v hℓ hsize hk hproper hwidth hthick z u).val (frame a)).val =
      center a - s + (u a).val := by
  change ((projectLiftedVertex frame (fineLatticeLift B v z u)) (frame a)).val = _
  rw [projectLiftedVertex_frame, Fin.val_natCast,
    Nat.mod_eq_of_lt (fineLatticeLift_bounds j B v hℓ hsize hk hproper hwidth hthick z u a).2]
  rfl

theorem fineLatticeVertex_injective :
    Function.Injective (fineLatticeVertex j B v hℓ hsize hk hproper hwidth hthick z) := by
  intro u w he
  funext a
  apply Fin.ext
  have hv := congrArg (fun q : PaperA.ContractibleCell.BoxVertex Cell => (q.val (frame a)).val) he
  rw [fineLatticeVertex_coord, fineLatticeVertex_coord] at hv
  omega

local notation "φ" => fineLatticeVertex j B v hℓ hsize hk hproper hwidth hthick z

def fineLatticeBond (e : LatticeE) : Bond L :=
  bondOfAnchor hL (frame e.val.1) (φ ((Lattice).src e)).val

theorem fineLatticeBond_endpoints (e : LatticeE) :
    (FK.Torus.graph L).src (fineLatticeBond hL j B v hℓ hsize hk hproper hwidth hthick z e) =
        (φ ((Lattice).src e)).val ∧
      (FK.Torus.graph L).dst (fineLatticeBond hL j B v hℓ hsize hk hproper hwidth hthick z e) =
        (φ ((Lattice).dst e)).val := by
  let d := e.val.1
  let x := (φ ((Lattice).src e)).val
  let y := (φ ((Lattice).dst e)).val
  have coord (a : Axis) : (y (frame a)).val = (x (frame a)).val + (if a = d then 1 else 0) := by
    change ((φ ((Lattice).dst e)).val (frame a)).val = ((φ ((Lattice).src e)).val (frame a)).val + _
    rw [fineLatticeVertex_coord, fineLatticeVertex_coord, PaperA.Ising.FreeLatticeBox.boxGraph_dst_val,
      PaperA.Ising.FreeLatticeBox.boxGraph_src_val, Nat.add_assoc]
  have next : (x (frame d)).val + 1 = (y (frame d)).val := by simpa using (coord d).symm
  have step : x (frame d) + 1 = y (frame d) := by
    apply Fin.ext
    rw [Fin.val_add_one_of_lt' (by rw [next]; exact (y (frame d)).isLt)]
    exact next
  have increasing : x (frame d) ≤ x (frame d) + 1 := by
    rw [step]
    change (x (frame d)).val ≤ (y (frame d)).val
    omega
  change (FK.Torus.graph L).src (bondOfAnchor hL (frame d) x) = x ∧
    (FK.Torus.graph L).dst (bondOfAnchor hL (frame d) x) = y
  rw [graph_src_bondOfAnchor, graph_dst_bondOfAnchor, min_eq_left increasing, max_eq_right increasing, step]
  constructor
  · simp
  · funext b
    obtain ⟨a, rfl⟩ := (frame).surjective b
    by_cases ha : a = d
    · subst a
      rw [Function.update_self]
    · rw [Function.update_of_ne (fun he => ha ((frame).injective he))]
      apply Fin.ext
      simpa [ha] using (coord a).symm

def fineLatticeCheck (e : LatticeE) : BoxEdge (slabKind j) Cell :=
  let b := fineLatticeBond hL j B v hℓ hsize hk hproper hwidth hthick z e
  ⟨sectorCheck (slabKind j) b.val, sectorCheck_mem_boxChecks b.property (by
    have legal : legal (· ∈ ({b.val.axis} : Finset Axis)) b.val.shape := by
      simpa [legalEdge] using b.property
    apply inside_word_of_shapeInCell hL Cell
      (gridCellArcs_proper hL j hk hproper hℓ hsize (B,v)) {b.val.axis} b.val.shape legal
    obtain ⟨hl, hr⟩ := fineLatticeBond_endpoints hL j B v hℓ hsize hk hproper hwidth hthick z e
    change (FK.Torus.graph L).src b = _ at hl
    change (FK.Torus.graph L).dst b = _ at hr
    intro a
    change (Cell a).contains ((FK.Torus.graph L).src b a) ∧ (Cell a).contains ((FK.Torus.graph L).dst b a)
    rw [hl, hr]
    exact ⟨(φ ((Lattice).src e)).property a, (φ ((Lattice).dst e)).property a⟩)⟩

theorem boxEdgeBond_fineLatticeCheck (e : LatticeE) :
    boxEdgeBond (fineLatticeCheck hL j B v hℓ hsize hk hproper hwidth hthick z e) =
      fineLatticeBond hL j B v hℓ hsize hk hproper hwidth hthick z e := by
  apply Subtype.ext
  simp only [fineLatticeCheck, boxEdgeBond]
  cases slabKind j <;> rfl

set_option maxHeartbeats 850000 in
/-- The radius-`s` free cube uses the same physical vertices and edge
labels as the central subgraph of the balanced-cell sampling halo. -/
def fineLatticeEmbedding : Graph.Embedding Lattice CheckGraph where
  vertex := ⟨φ, fineLatticeVertex_injective j B v hℓ hsize hk hproper hwidth hthick z⟩
  edge :=
    ⟨fineLatticeCheck hL j B v hℓ hsize hk hproper hwidth hthick z, by
      intro a b he
      have h := congrArg boxEdgeBond he
      rw [boxEdgeBond_fineLatticeCheck, boxEdgeBond_fineLatticeCheck] at h
      have hb := bondOfAnchor_injective hL
        (a₁ := (frame a.val.1, (φ ((Lattice).src a)).val))
        (a₂ := (frame b.val.1, (φ ((Lattice).src b)).val)) h
      apply Subtype.ext
      apply Prod.ext
      · exact (frame).injective (congrArg Prod.fst hb)
      · exact fineLatticeVertex_injective j B v hℓ hsize hk hproper hwidth hthick z
          (Subtype.ext (congrArg Prod.snd hb))⟩
  src_eq e := by
    apply Subtype.ext
    change (FK.Torus.graph L).src (boxEdgeBond (fineLatticeCheck hL j B v hℓ hsize hk hproper hwidth hthick z e)) =
      (φ ((Lattice).src e)).val
    rw [boxEdgeBond_fineLatticeCheck]
    exact (fineLatticeBond_endpoints hL j B v hℓ hsize hk hproper hwidth hthick z e).1
  dst_eq e := by
    apply Subtype.ext
    change (FK.Torus.graph L).dst (boxEdgeBond (fineLatticeCheck hL j B v hℓ hsize hk hproper hwidth hthick z e)) =
      (φ ((Lattice).dst e)).val
    rw [boxEdgeBond_fineLatticeCheck]
    exact (fineLatticeBond_endpoints hL j B v hℓ hsize hk hproper hwidth hthick z e).2

theorem fineLatticeEmbedding_edge_mem_halo (e : LatticeE) :
    (fineLatticeEmbedding hL j B v hℓ hsize hk hproper hwidth hthick z).edge e ∈
      Set.range (gridFineHaloEmbedding hL j B v hℓ hsize hk hproper z).edge := by
  let i := fineLatticeEmbedding hL j B v hℓ hsize hk hproper hwidth hthick z
  apply (mem_gridFineHalo_range hL j B v hℓ hsize hk hproper z _).mpr
  left
  intro a
  change nearPort s (center a) (((CheckGraph).src (i.edge e)).val (frame a)).val
  rw [i.src_eq]
  change nearPort s (center a) ((φ ((Lattice).src e)).val (frame a)).val
  rw [fineLatticeVertex_coord]
  exact (fineLatticeLift_bounds j B v hℓ hsize hk hproper hwidth hthick z ((Lattice).src e) a).1

/-- The base-field probability of failing the density test on a cell halo
after its exterior bonds have been fixed. -/
abbrev gridFineHalo_densityFailure (R m : ℕ) (p : ℝ) (outside : Finset (BoxEdge (slabKind j) Cell)) : ℝ :=
  baseDensityFailure (gridFineHaloEmbedding hL j B v hℓ hsize hk hproper z)
    (fineLatticeEmbedding hL j B v hℓ hsize hk hproper hwidth hthick z) R m p outside

set_option maxHeartbeats 1600000 in
/-- The Appendix I base-arm density bound applies on each actual
cell halo used by Appendix U, for every fixed exterior. -/
theorem gridFineHalo_baseDensity_failure_le {t R m d : ℕ}
    (hfit : R + t ≤ s) (hm : m ≤ R) (hfar : 2 * R ≤ d) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (ε : ℝ)
    (hfree : 1 - ε ≤ graphEvent (PaperA.Ising.FreeLatticeBox.boxGraph t) (fun _ => p) (FreeArm t m d))
    (outside : Finset (BoxEdge (slabKind j) Cell)) :
    gridFineHalo_densityFailure hL j B v hℓ hsize hk hproper hwidth hthick z R m p outside ≤
      ((2 * ((R - m) / m) + 1 : ℕ) : ℝ)^4 * ε :=
  graphEvent_not_baseDense_inducedHalo_le hfit hm hfar (gridFineHaloEmbedding hL j B v hℓ hsize hk hproper z)
    (fineLatticeEmbedding hL j B v hℓ hsize hk hproper hwidth hthick z)
    (fineLatticeEmbedding_edge_mem_halo hL j B v hℓ hsize hk hproper hwidth hthick z) hp ε hfree outside

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineLatticeDensity

-- P1 SOURCE PaperA.SlabFineLatticePaths block
/-
module

public import PaperA.FKAnnularLocalUniqueness
public import PaperA.SlabFineLatticeCoordinates

/-! Translate open paths of a fine-site cube without changing the
physical edges read from the first-stage bonded configurations. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped Classical
open PaperA.ContractibleCell PaperA.FK PaperA.FK.Slab PaperA.FK.AnnularHalving
open PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan PaperA.SlabNetworkFilms

variable {L ell k s R h r : ℕ} [NeZero L]
variable {j : SlabDirection} {B : SlabBlock L k}
variable (g : MacroScanGeometry L ell r) (hk : 0 < k) (hproper : k < L)
variable (v : CoarseVertex (L / ell)) (hL : 5 ≤ L)
variable (hwidth : 2 * s + 3 ≤ ell) (hthick : 2 * s + 3 ≤ k)
variable (z : GridFineSite L ell s h v)

local notation "c" => gridFineCenter B v z
local notation "G" => slabGraph j B
local notation "lat" => PaperA.Ising.FreeLatticeBox.boxGraph s
local notation "Cell" => gridCellArcs j hk hproper g.cell_pos g.cell_size (B,v)
local notation "Raw" => BoxEdge (slabKind j) Cell
local notation "Part" => (some (B,v) : Option (GridCell L k ell))
local notation "host" => fineLatticeEmbedding hL j B v g.cell_pos g.cell_size hk hproper hwidth hthick z
local notation "slabHost" => fineLatticeSlabEmbedding j B v g.cell_pos g.cell_size hk hproper hwidth hthick z hL
local notation "φ" => fineLatticeSlabVertex j B v g.cell_pos g.cell_size hk hproper hwidth hthick z
local notation "checkLabel" => gridPartEmbedding j hk hproper g.cell_pos g.cell_size Part
local notation "slabLabel" => slabEdgeEmbedding j B
local notation "slabEdges[" A "]" => restrictEdges slabLabel (Finset.map checkLabel A)
local notation "latticeEdges[" A "]" => internalCubeBonds s R (Graph.Embedding.restrict host A)
local notation "cubeStep[" A "]" => fineCubeStep slabFineCoord (Step G (slabEdges[A])) c R

private theorem fineLatticeSlabEdge_open_iff (A : Finset Raw) (b : BoxBond s) :
    (slabHost).edge b ∈ slabEdges[A] ↔ b ∈ (host).restrict A := by
  rw [mem_restrictEdges, (host).mem_restrict]
  exact Finset.mem_map' checkLabel (a := (host).edge b)

set_option maxHeartbeats 1300000 in
/-- Inside the fine cube, an open step uses precisely the same original
check label before and after the lattice coordinate translation. -/
theorem fineLatticeStep_iff (hR : R ≤ s) (A : Finset Raw) (u w : BoxVertex s) :
    Step lat latticeEdges[A] u w ↔ cubeStep[A] (φ u) (φ w) := by
  let i := slabHost
  have cube (a : BoxVertex s) :
      fineCube c R (slabFineCoord (φ a)) ↔ fineCube (fun _ => s) R (CubeCoord a) :=
    fineCube_fineLatticeSlabVertex_iff j B v g.cell_pos g.cell_size hk hproper hwidth hthick z a R
  have src (b : BoxBond s) : (G).src (i.edge b) = φ ((lat).src b) := i.src_eq b
  have dst (b : BoxBond s) : (G).dst (i.edge b) = φ ((lat).dst b) := i.dst_eq b
  constructor
  · rintro ⟨b, hb, ends⟩
    obtain ⟨opened, hs, hd⟩ := Finset.mem_filter.mp hb
    have hm := (g.fineLatticeSlabEdge_open_iff hk hproper v hL hwidth hthick z A b).mpr opened
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨⟨i.edge b, hm, Or.inl ⟨src b, dst b⟩⟩, (cube _).mpr hs, (cube _).mpr hd⟩
    · exact ⟨⟨i.edge b, hm, Or.inr ⟨src b, dst b⟩⟩, (cube _).mpr hd, (cube _).mpr hs⟩
  · rintro ⟨⟨e, he, ends⟩, hu, hw⟩
    have hs : fineCube c R (slabFineCoord ((G).src e)) :=
      ends.elim (fun x => x.1.symm ▸ hu) (fun x => x.1.symm ▸ hw)
    have hd : fineCube c R (slabFineCoord ((G).dst e)) :=
      ends.elim (fun x => x.2.symm ▸ hw) (fun x => x.2.symm ▸ hu)
    obtain ⟨b, label⟩ := exists_fineLatticeBond_of_internal_slabEdge j B v g.cell_pos
      g.cell_size hk hproper hwidth hthick z hL e (fineCube_widen hR hs) (fineCube_widen hR hd)
    have eq : i.edge b = e := Subtype.ext label
    have opened := (g.fineLatticeSlabEdge_open_iff hk hproper v hL hwidth hthick z A b).mp (eq.symm ▸ he)
    rw [← eq, src] at hs
    rw [← eq, dst] at hd
    refine ⟨b, Finset.mem_filter.mpr ⟨opened, (cube _).mp hs, (cube _).mp hd⟩, ?_⟩
    rw [← eq, src, dst] at ends
    exact ends.imp (fun x => ⟨i.vertex.injective x.1, i.vertex.injective x.2⟩)
      (fun x => ⟨i.vertex.injective x.1, i.vertex.injective x.2⟩)

set_option maxHeartbeats 1300000 in
/-- The full open-path relation in a physical fine cube agrees with
reachability on the translated internal lattice bonds. -/
theorem fineLatticeReach_iff (hR : R ≤ s) (A : Finset Raw) (u w : BoxVertex s) :
    Reach lat latticeEdges[A] u w ↔ Relation.ReflTransGen cubeStep[A] (φ u) (φ w) := by
  have step := g.fineLatticeStep_iff hk hproper v hL hwidth hthick z hR A
  constructor
  · intro path
    exact Relation.ReflTransGen.lift φ (fun x y h => (step x y).mp h) u w path
  · have read {x : SlabVertex j B} (path : Relation.ReflTransGen cubeStep[A] (φ u) x) :
        ∃ b : BoxVertex s, φ b = x ∧ Reach lat latticeEdges[A] u b := by
      induction path with
      | refl => exact ⟨u, rfl, .refl⟩
      | tail _ last ih =>
        obtain ⟨a, rfl, earlier⟩ := ih
        obtain ⟨b, rfl⟩ := exists_fineLatticeSlabVertex_of_fineCube j B v g.cell_pos
          g.cell_size hk hproper hwidth hthick z _ (fineCube_widen hR last.2.2)
        exact ⟨b, rfl, earlier.tail ((step a b).mpr last)⟩
    intro path
    obtain ⟨b, same, lifted⟩ := read path
    have eq := fineLatticeSlabVertex_injective j B v g.cell_pos g.cell_size hk hproper hwidth hthick z same
    simpa only [eq] using lifted

set_option maxHeartbeats 1900000 in
/-- The lattice's central arm and common sprinkled component certify the
original physical microscopic test on the very same pair of samples. -/
theorem fineSiteLocalGood_of_latticeUniqueness
    (hh : 0 < h) (hhR : 32 * h ≤ R) (hR : R ≤ s)
    (a : GridFirstStagePair j hk hproper g.cell_pos g.cell_size Part)
    (good : LocalUniqueness s R ((host).restrict a.1) ((host).restrict a.2)) :
    g.fineSiteLocalGood hk hproper v a z R := by
  letI : DecidableEq (BoxBond s) := Classical.decEq _
  let allEdges := gridFirstStageUnion j hk hproper g.cell_pos g.cell_size Part a
  let base := latticeEdges[a.1]
  let full := latticeEdges[allEdges]
  have union : (host).restrict allEdges = (host).restrict a.1 ∪ (host).restrict a.2 := by
    ext e
    simp only [Graph.Embedding.mem_restrict, Finset.mem_union, allEdges, gridFirstStageUnion]
  have cube (u : BoxVertex s) (radius : ℕ) :
      fineCube c radius (slabFineCoord (φ u)) ↔ fineCube (fun _ => s) radius (CubeCoord u) :=
    fineCube_fineLatticeSlabVertex_iff j B v g.cell_pos g.cell_size hk hproper hwidth hthick z u radius
  have boundary (u : BoxVertex s) (radius : ℕ) :
      fineCubeBoundary c radius (slabFineCoord (φ u)) ↔ fineCubeBoundary (fun _ => s) radius (CubeCoord u) :=
    fineCubeBoundary_fineLatticeSlabVertex_iff j B v g.cell_pos g.cell_size hk hproper hwidth hthick z u radius
  have liftFull (u w : BoxVertex s) (path : Reach lat full u w) :
      Reach G (g.fineSiteUnionEdges hk hproper v a z R) (φ u) (φ w) := by
    have mapped := (g.fineLatticeReach_iff hk hproper v hL hwidth hthick z hR allEdges u w).mp path
    refine Relation.ReflTransGen.mono ?_ _ _ mapped
    rintro x y ⟨⟨e, he, ends⟩, hx, hy⟩
    have hs : fineCube c R (slabFineCoord ((G).src e)) :=
      ends.elim (fun h => h.1.symm ▸ hx) (fun h => h.1.symm ▸ hy)
    have hd : fineCube c R (slabFineCoord ((G).dst e)) :=
      ends.elim (fun h => h.2.symm ▸ hy) (fun h => h.2.symm ▸ hx)
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hs, hd⟩, ends⟩
  have common : ∃ t : BoxVertex s, ∀ u w : BoxVertex s,
      fineCube (fun _ => s) (R/4) (CubeCoord u) →
      componentOf lat base u ∈ boundarySeeds s (R/2) base →
      Reach lat base u w → Reach lat full t w := by
    obtain ⟨t, _, ht⟩ := good.2
    exact ⟨t, fun u w hu seed path => by
      change Reach lat (internalCubeBonds s R ((host).restrict allEdges)) t w
      rw [union]
      exact ht u w hu seed path⟩
  obtain ⟨u, w, hu, hw, path⟩ := good.1
  obtain ⟨t, ht⟩ := common
  refine g.fineSiteLocalGood_of_common_seed_component hk hproper v hL hwidth hthick hh hhR hR a z
    ⟨φ u, φ w, (cube u _).mpr hu, (boundary w _).mpr hw, ?_⟩ ⟨φ t, ?_⟩
  · exact (g.fineLatticeReach_iff hk hproper v hL hwidth hthick z hR a.1 u w).mp
      (Relation.ReflTransGen.mono (fun _ _ hp => hp.1) _ _ path)
  · intro p q hp hq path
    obtain ⟨p', rfl⟩ := exists_fineLatticeSlabVertex_of_fineCube j B v g.cell_pos
      g.cell_size hk hproper hwidth hthick z p (fineCube_widen (by omega) hp)
    obtain ⟨q', rfl⟩ := exists_fineLatticeSlabVertex_of_fineCube j B v g.cell_pos
      g.cell_size hk hproper hwidth hthick z q (fineCube_widen (by omega) hq.1)
    have reach := (g.fineLatticeReach_iff hk hproper v hL hwidth hthick z hR a.1 p' q').mpr path
    have inside := (cube p' _).mp hp
    have hit := (boundary q' _).mp hq
    have seed := boundarySeed_of_arm (le_refl (R/2)) (fineCube_widen (by omega : R/4 ≤ R/2) inside) hit reach
    exact liftFull t p' (ht p' p' inside seed .refl)

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabFineLatticePaths

-- P1 SOURCE PaperA.SlabFineMicroscopic block
/-
module

public import PaperA.SlabFineArmPrefixes
public import PaperA.SlabFineCellMarks
public import PaperA.SlabCoordinateCheckPaths

/-! The local base-arm and uniqueness test produces intersecting microscopic
marks of the actual first-stage pair. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Slab PaperA.Ising PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan

variable {L ell k s R h r : ℕ} [NeZero L]
variable {j : SlabDirection} {B : SlabBlock L k}
variable (g : MacroScanGeometry L ell r) (hk : 0 < k) (hproper : k < L)
variable (v : CoarseVertex (L / ell))

local notation "Part" => (some (B,v) : Option (GridCell L k ell))
local notation "Pair" => GridFirstStagePair j hk hproper g.cell_pos g.cell_size Part
local notation "Site" => GridFineSite L ell s h v
local notation "Vtx" => SlabVertex j B
local notation "G" => slabGraph j B

def slabFineCoord (p : Vtx) : LiftedVertex := fun a => (p.val (slabAxisFrame j a)).val

private theorem project_slabFineCoord (p : Vtx) : projectLiftedVertex (slabAxisFrame j) (slabFineCoord p) = p.val := by
  funext a
  obtain ⟨b, rfl⟩ := (slabAxisFrame j).surjective a
  rw [projectLiftedVertex_frame]
  apply Fin.ext
  exact Nat.mod_eq_of_lt (p.val (slabAxisFrame j b)).isLt

/-- The first coordinate of the local pair gives the actual base edges. -/
def fineCellBaseEdges (a : Pair) : Finset (SlabInternalEdge k j B) :=
  restrictEdges (slabEdgeEmbedding j B) (a.1.map (gridPartEmbedding j hk hproper g.cell_pos g.cell_size Part))

/-- Union of the base and sprinkled edges internal to the full fine cube. -/
def fineSiteUnionEdges (a : Pair) (z : Site) (R : ℕ) : Finset (SlabInternalEdge k j B) :=
  (g.fineCellOpenEdges hk hproper v a).filter fun e =>
    fineCube (gridFineCenter B v z) R (slabFineCoord ((G).src e)) ∧
      fineCube (gridFineCenter B v z) R (slabFineCoord ((G).dst e))

local notation "baseStep[" a "," z "," R "]" =>
  fineCubeStep slabFineCoord (Step G (g.fineCellBaseEdges hk hproper v a)) (gridFineCenter B v z) R

/-- Choose the start of a base arm as the root of the sprinkled component.
That component must contain the start of every base crossing from the
quarter cube to the half-cube boundary, with base paths inside the full cube. -/
def fineSiteLocalGood (a : Pair) (z : Site) (R : ℕ) : Prop :=
  ∃ root : Vtx, fineCube (gridFineCenter B v z) (R / 8) (slabFineCoord root) ∧
    (∃ tip : Vtx, fineCubeBoundary (gridFineCenter B v z) R (slabFineCoord tip) ∧
      Relation.ReflTransGen (baseStep[a,z,R]) root tip) ∧
    ∀ p q : Vtx, fineCube (gridFineCenter B v z) (R / 4) (slabFineCoord p) →
      fineCubeBoundary (gridFineCenter B v z) (R / 2) (slabFineCoord q) →
      Relation.ReflTransGen (baseStep[a,z,R]) p q →
      Reach G (g.fineSiteUnionEdges hk hproper v a z R) root p

private theorem fin_next_near (hL : 5 ≤ L) {c R : ℕ} (hm₀ : R + 1 ≤ c) (hm₁ : c + R + 2 ≤ L)
    {u w : Fin L} (hu : nearPort R c u.val) (hw : nearPort R c w.val)
    (he : u + 1 = w) : nearPort 1 u.val w.val := by
  obtain ⟨hu₁, hu₂⟩ := hu
  have h₁ : (1 : Fin L).val = 1 := by
    change ((1 : ℕ) : Fin L).val = 1
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 1 < L)]
  have hnext : u.val + 1 < L := by omega
  have hval := congrArg Fin.val he
  rw [Fin.val_add, h₁, Nat.mod_eq_of_lt hnext] at hval
  exact ⟨by omega, by omega⟩

private theorem baseStep_unit (hL : 5 ≤ L) (hwidth : 2 * s + 3 ≤ ell) (hthick : 2 * s + 3 ≤ k)
    (hR : R ≤ s) {a : Pair} {z : Site} (x y : Vtx)
    (hs : (baseStep[a,z,R]) x y) : fineCube (slabFineCoord x) 1 (slabFineCoord y) := by
  have ends (e : SlabInternalEdge k j B)
      (hl : fineCube (gridFineCenter B v z) R (slabFineCoord ((G).src e)))
      (hr : fineCube (gridFineCenter B v z) R (slabFineCoord ((G).dst e))) :
      fineCube (slabFineCoord ((G).src e)) 1 (slabFineCoord ((G).dst e)) := by
    intro d
    have margin := gridFineCenter_margin j B v g.cell_pos g.cell_size hk hproper hwidth hthick z d
    have period := gridCellAxis_end_le_period j B v g.cell_pos g.cell_size hk hproper d
    dsimp only at margin period
    have hc₀ : R + 1 ≤ gridFineCenter B v z d := by omega
    have hc₁ : gridFineCenter B v z d + R + 2 ≤ L := by omega
    have hleg := (edgeBond e).property (slabAxisFrame j d)
    let l := ((G).src e).val (slabAxisFrame j d)
    let u := ((G).dst e).val (slabAxisFrame j d)
    change nearPort 1 l.val u.val
    by_cases active : slabAxisFrame j d = (edgeBond e).val.axis
    · have nb : neighbors l u := (hleg.2.1 active).2
      rcases nb with nb | nb
      · exact fin_next_near hL hc₀ hc₁ (hl d) (hr d) nb
      · have rev := fin_next_near hL hc₀ hc₁ (hr d) (hl d) nb
        exact ⟨rev.2,rev.1⟩
    · have eq : l = u := hleg.2.2 active
      exact ⟨by rw [eq]; omega, by rw [eq]; omega⟩
  obtain ⟨⟨e, _, he⟩, hx, hy⟩ := hs
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ends e hx hy
  · intro d
    have rev := ends e hy hx d
    exact ⟨rev.2,rev.1⟩

set_option maxHeartbeats 850000 in
/-- The paper's common sprinkled component for the crossing base
components can be rooted at the start of the distinguished base arm. -/
theorem fineSiteLocalGood_of_common_seed_component (hL : 5 ≤ L)
    (hwidth : 2 * s + 3 ≤ ell) (hthick : 2 * s + 3 ≤ k) (hh : 0 < h) (hhR : 32 * h ≤ R)
    (hR : R ≤ s) (a : Pair) (z : Site)
    (arm : ∃ root tip : Vtx, fineCube (gridFineCenter B v z) (R / 8) (slabFineCoord root) ∧
      fineCubeBoundary (gridFineCenter B v z) R (slabFineCoord tip) ∧
      Relation.ReflTransGen (baseStep[a,z,R]) root tip)
    (common : ∃ t : Vtx, ∀ p q : Vtx, fineCube (gridFineCenter B v z) (R / 4) (slabFineCoord p) →
      fineCubeBoundary (gridFineCenter B v z) (R / 2) (slabFineCoord q) →
      Relation.ReflTransGen (baseStep[a,z,R]) p q →
      Reach G (g.fineSiteUnionEdges hk hproper v a z R) t p) :
    g.fineSiteLocalGood hk hproper v a z R := by
  obtain ⟨root, tip, hroot, htip, harm⟩ := arm
  obtain ⟨t, hm⟩ := common
  have same : fineCube (gridFineCenter B v z) h (gridFineCenter B v z) :=
    fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  obtain ⟨hstart, q, hout, path⟩ := fineCubeArm_crosses_neighbor
    (g.baseStep_unit hk hproper v hL hwidth hthick hR (a := a) (z := z))
    hh hhR same hroot htip harm
  have path' : Relation.ReflTransGen (baseStep[a,z,R]) root q :=
    Relation.ReflTransGen.mono (fun _ _ hp => hp.1) _ _ path
  refine ⟨root, hroot, ⟨tip, htip, harm⟩, ?_⟩
  intro p q' hp hq hpath
  exact mark_connected ⟨t, g.fineSiteUnionEdges hk hproper v a z R⟩
    (hm root q hstart hout path') (hm p q' hp hq hpath)

private def fineCenterVertex (z : Site) : Vtx :=
  ⟨projectLiftedVertex (slabAxisFrame j) (gridFineCenter B v z), fun t =>
    projectLiftedVertex_inBlock j B (slabAxisFrame j) (slabAxisFrame_transverse j) (by
      intro t
      fin_cases t
      · change (B 0).val * k ≤ (B 0).val * k + k / 2 ∧
          (B 0).val * k + k / 2 < ((B 0).val + 1) * k
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · change (B 1).val * k ≤ (B 1).val * k + k / 2 ∧
          (B 1).val * k + k / 2 < ((B 1).val + 1) * k
        rw [Nat.add_mul, Nat.one_mul]
        omega) t⟩

include g hproper in
private theorem coord_fineCenterVertex (hwidth : 2 * s + 3 ≤ ell) (hthick : 2 * s + 3 ≤ k) (z : Site) :
    slabFineCoord (fineCenterVertex (j := j) (B := B) hk v z) = gridFineCenter B v z := by
  funext d
  change ((projectLiftedVertex (slabAxisFrame j) (gridFineCenter B v z)) (slabAxisFrame j d)).val = _
  rw [projectLiftedVertex_frame, Fin.val_natCast]
  apply Nat.mod_eq_of_lt
  have margin := gridFineCenter_margin j B v g.cell_pos g.cell_size hk hproper hwidth hthick z d
  have period := gridCellAxis_end_le_period j B v g.cell_pos g.cell_size hk hproper d
  dsimp only at margin period
  omega

set_option maxHeartbeats 1500000 in
/-- The original local tests give open fine-cell marks whose neighboring
components share a physical vertex. The common vertex is the start of the
base arm in the second cube. -/
theorem nonempty_fineCellMicroscopicMarks_of_localGood (hL : 5 ≤ L)
    (hwidth : 2 * s + 3 ≤ ell) (hthick : 2 * s + 3 ≤ k) (hh : 0 < h) (hhR : 32 * h ≤ R)
    (hR : R ≤ s) (a : Pair) : Nonempty (g.FineCellMicroscopicMarks (s := s) (h := h) hk hproper v a
      (fun (z : Site) a => ¬g.fineSiteLocalGood hk hproper v a z R) R) := by
  let good (z : Site) := g.fineSiteLocalGood hk hproper v a z R
  let root (z : Site) : Vtx :=
    if hz : good z then Classical.choose hz else fineCenterVertex (j := j) (B := B) hk v z
  have data (z : Site) (hz : good z) :
      fineCube (gridFineCenter B v z) (R / 8) (slabFineCoord (root z)) ∧
        (∃ tip : Vtx, fineCubeBoundary (gridFineCenter B v z) R (slabFineCoord tip) ∧
          Relation.ReflTransGen (baseStep[a,z,R]) (root z) tip) ∧
        ∀ p q : Vtx, fineCube (gridFineCenter B v z) (R / 4) (slabFineCoord p) →
          fineCubeBoundary (gridFineCenter B v z) (R / 2) (slabFineCoord q) →
          Relation.ReflTransGen (baseStep[a,z,R]) p q →
          Reach G (g.fineSiteUnionEdges hk hproper v a z R) (root z) p := by
    simpa only [root, dif_pos hz] using Classical.choose_spec hz
  let M (z : Site) : RootedSlabMark j B := ⟨root z, g.fineSiteUnionEdges hk hproper v a z R⟩
  refine ⟨⟨M, fun z _ => Finset.filter_subset _ _, ?_, ?_⟩⟩
  · intro z
    refine ⟨slabFineCoord (root z), ?_, (project_slabFineCoord (root z)).symm⟩
    by_cases hz : good z
    · intro d
      obtain ⟨h₁,h₂⟩ := (data z hz).1 d
      exact ⟨by omega, by omega⟩
    · have exactCenter := coord_fineCenterVertex g hk hproper v (j := j) (B := B) hwidth hthick z
      simp only [root, dif_neg hz, exactCenter]
      exact fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  · intro x y hxy hx hy
    have gx : good x := Classical.not_not.mp hx
    have gy : good y := Classical.not_not.mp hy
    obtain ⟨tip, htip, arm⟩ := (data y gy).2.1
    have near := gridFineCenter_near_of_nearest B v hxy
    obtain ⟨hstart, q, hout, path⟩ := fineCubeArm_crosses_neighbor
      (g.baseStep_unit hk hproper v hL hwidth hthick hR (a := a) (z := y))
      hh hhR near (data y gy).1 htip arm
    have path' : Relation.ReflTransGen (baseStep[a,x,R]) (root y) q :=
      Relation.ReflTransGen.mono (fun _ _ hp => ⟨hp.1.1, hp.2.1, hp.2.2⟩) _ _ path
    exact ⟨root y, (data x gx).2.2 (root y) q hstart hout path', Relation.ReflTransGen.refl⟩

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabFineMicroscopic

-- P1 SOURCE PaperA.SlabFineMicroscopicHalo block
/-
module

public import PaperA.SlabFineMicroscopic
public import PaperA.SlabFineCellBad

/-! The local base-arm and uniqueness test reads only the original
incident-edge sampling halo. Its joint failure bound can use the exact
conditional FK law on that halo. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.ContractibleCell PaperA.FK PaperA.FK.Slab PaperA.Ising PaperA.FiniteBadEvents
open PaperA.SlabNetworkFilms PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan

variable {L ell k s R h r : ℕ} [NeZero L]
variable {j : SlabDirection} {B : SlabBlock L k}
variable (g : MacroScanGeometry L ell r) (hk : 0 < k) (hproper : k < L)
variable (v : CoarseVertex (L / ell)) (hL : 5 ≤ L)

local notation "Part" => (some (B,v) : Option (GridCell L k ell))
local notation "Pair" => GridFirstStagePair j hk hproper g.cell_pos g.cell_size Part
local notation "Cell" => gridCellArcs j hk hproper g.cell_pos g.cell_size (B,v)
local notation "Raw" => BoxEdge (slabKind j) Cell
local notation "CellGraph" => boxGraph hL (slabKind j) Cell
local notation "Site" => GridFineSite L ell s h v
local notation "G" => slabGraph j B
local notation "embed" => gridPartEmbedding j hk hproper g.cell_pos g.cell_size Part
local notation "hit" => gridFineHaloHit hL j B v g.cell_pos g.cell_size hk hproper
local notation "halo" => gridFineHaloEmbedding hL j B v g.cell_pos g.cell_size hk hproper
local notation "liftEdges[" A "]" => restrictEdges (slabEdgeEmbedding j B) (Finset.map embed A)
local notation "baseStep[" a "," z "," R "]" =>
  fineCubeStep slabFineCoord (Step G (g.fineCellBaseEdges hk hproper v a)) (gridFineCenter B v z) R

private theorem mem_liftEdges_filter_iff (z : Site) (hR : R ≤ s) (A : Finset Raw)
    {e : SlabInternalEdge k j B}
    (hs : fineCube (gridFineCenter B v z) R (slabFineCoord ((G).src e))) :
    e ∈ liftEdges[A.filter (hit z)] ↔ e ∈ liftEdges[A] := by
  constructor
  · intro hm
    obtain ⟨f, hf, he⟩ := Finset.mem_map.mp ((mem_restrictEdges _ _ e).mp hm)
    exact (mem_restrictEdges _ _ e).mpr (Finset.mem_map.mpr ⟨f, (Finset.mem_filter.mp hf).1, he⟩)
  · intro hm
    obtain ⟨f, hf, he⟩ := Finset.mem_map.mp ((mem_restrictEdges _ _ e).mp hm)
    have eq : f.val = e.val := he
    have hb : (boxEdgeBond f).val = (edgeBond e).val := congrArg (Sum.elim id id) eq
    have inside : hit z f := by
      left
      intro d
      have hcoord : (((CellGraph).src f).val (slabAxisFrame j d)).val = slabFineCoord ((G).src e) d := by
        have hbond : boxEdgeBond f = edgeBond e := Subtype.ext hb
        change ((FK.Torus.graph L).src (boxEdgeBond f) (slabAxisFrame j d)).val =
          ((FK.Torus.graph L).src (edgeBond e) (slabAxisFrame j d)).val
        rw [hbond]
      rw [hcoord]
      obtain ⟨h₁,h₂⟩ := hs d
      exact ⟨by omega, by omega⟩
    exact (mem_restrictEdges _ _ e).mpr (Finset.mem_map.mpr ⟨f, Finset.mem_filter.mpr ⟨hf,inside⟩, he⟩)

/-- Keeping only the incident-halo base and sprinkling edges preserves
the microscopic test at the actual fine site. -/
theorem fineSiteLocalGood_iff_halo_filter (z : Site) (hR : R ≤ s) (a : Pair) :
    g.fineSiteLocalGood hk hproper v (a.1.filter (hit z), a.2.filter (hit z)) z R ↔
      g.fineSiteLocalGood hk hproper v a z R := by
  let a' : Pair := (a.1.filter (hit z), a.2.filter (hit z))
  change g.fineSiteLocalGood hk hproper v a' z R ↔ _
  have eqStep : baseStep[a',z,R] = baseStep[a,z,R] := by
    funext x y
    apply propext
    constructor <;> rintro ⟨⟨e, he, ends⟩, hx, hy⟩
    · have hsrc : fineCube (gridFineCenter B v z) R (slabFineCoord ((G).src e)) :=
        ends.elim (fun h => h.1.symm ▸ hx) (fun h => h.1.symm ▸ hy)
      exact ⟨⟨e, (g.mem_liftEdges_filter_iff hk hproper v hL z hR a.1 hsrc).mp he, ends⟩, hx, hy⟩
    · have hsrc : fineCube (gridFineCenter B v z) R (slabFineCoord ((G).src e)) :=
        ends.elim (fun h => h.1.symm ▸ hx) (fun h => h.1.symm ▸ hy)
      exact ⟨⟨e, (g.mem_liftEdges_filter_iff hk hproper v hL z hR a.1 hsrc).mpr he, ends⟩, hx, hy⟩
  have eqUnion : g.fineSiteUnionEdges hk hproper v a' z R = g.fineSiteUnionEdges hk hproper v a z R := by
    let unionEdges : Finset Raw := gridFirstStageUnion j hk hproper g.cell_pos g.cell_size Part a
    have filter_union : gridFirstStageUnion j hk hproper g.cell_pos g.cell_size Part a' = unionEdges.filter (hit z) := by
      ext f
      simp only [gridFirstStageUnion, unionEdges, a', Finset.mem_union, Finset.mem_filter]
      tauto
    ext e
    simp only [fineSiteUnionEdges, Finset.mem_filter, fineCellOpenEdges, filter_union]
    constructor
    · rintro ⟨he,hs,hd⟩
      exact ⟨(g.mem_liftEdges_filter_iff hk hproper v hL z hR unionEdges hs).mp he, hs, hd⟩
    · rintro ⟨he,hs,hd⟩
      exact ⟨(g.mem_liftEdges_filter_iff hk hproper v hL z hR unionEdges hs).mpr he, hs, hd⟩
  unfold fineSiteLocalGood
  rw [eqStep, eqUnion]

def fineSiteHaloFailure (z : Site) (R : ℕ)
    (x y : Finset {f : Raw // f ∈ Set.range (halo z).edge}) : Prop :=
  let emb : {f : Raw // f ∈ Set.range (halo z).edge} ↪ Raw := ⟨Subtype.val, Subtype.val_injective⟩
  ¬g.fineSiteLocalGood hk hproper v (x.map emb, y.map emb) z R

set_option maxHeartbeats 1300000 in
/-- The conditional bound applies to the same microscopic tests used
to select the open marks and define the site-thinning event. -/
theorem gridFineJointBad_of_microscopic_halo (htangent : 2 * s + 3 ≤ ell) (htrans : 2 * s + 3 ≤ k)
    (J : ℕ) (hs : 0 < s) (hh : 0 < h) (hJ : 4 * s ≤ h * J) (hR : R ≤ s)
    (p₀ σ : ℝ) (hp : 0 < p₀ ∧ p₀ < 1) (hσ : 0 ≤ σ ∧ σ ≤ 1) (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (localBound : ∀ (z : Site) fixed, let inside := (· ∈ Set.range (halo z).edge)
      eventMass (fun x : Finset {f // inside f} × Finset {f // inside f} =>
        graphLaw (inducedHaloGraph CellGraph inside fixed) (fun _ => p₀) x.1 * bernoulliMass σ x.2)
        (fun x => g.fineSiteHaloFailure hk hproper v hL z R x.1 x.2) ≤ b ^ ((2 * J + 1)^2))
    (A : Finset Site) :
    eventMass (gridFirstStagePairMass hL j hk hproper g.cell_pos g.cell_size p₀ σ Part)
      (allBad (fun z a => ¬g.fineSiteLocalGood hk hproper v a z R) A) ≤ b ^ A.card := by
  have test (z : Site) (a : Pair) :
      g.fineSiteHaloFailure hk hproper v hL z R
        (restrictTo (· ∈ Set.range (halo z).edge) a.1) (restrictTo (· ∈ Set.range (halo z).edge) a.2) ↔
          ¬g.fineSiteLocalGood hk hproper v a z R := by
    let emb : {f : Raw // f ∈ Set.range (halo z).edge} ↪ Raw := ⟨Subtype.val, Subtype.val_injective⟩
    have cuts (A : Finset Raw) : (restrictTo (· ∈ Set.range (halo z).edge) A).map emb = A.filter (hit z) := by
      ext f
      rw [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨⟨f', h⟩, hm, eq⟩
        change f' = f at eq
        subst f'
        exact ⟨(mem_restrictTo _ _ _).mp hm, (mem_gridFineHalo_range hL j B v g.cell_pos g.cell_size hk hproper z f).mp h⟩
      · rintro ⟨hm, hz⟩
        let edge : {f : Raw // f ∈ Set.range (halo z).edge} :=
          ⟨f, (mem_gridFineHalo_range hL j B v g.cell_pos g.cell_size hk hproper z f).mpr hz⟩
        exact ⟨edge, (mem_restrictTo _ _ _).mpr hm, rfl⟩
    change (¬g.fineSiteLocalGood hk hproper v
      ((restrictTo _ a.1).map emb, (restrictTo _ a.2).map emb) z R) ↔ _
    rw [cuts a.1, cuts a.2, g.fineSiteLocalGood_iff_halo_filter hk hproper v hL z hR a]
  refine (le_of_eq ?_).trans (gridFineJointBad_of_local_estimates hL j B v g.cell_pos g.cell_size hk hproper
    htangent htrans J hs hh hJ p₀ σ hp hσ b hb₀ hb₁ (fun z => g.fineSiteHaloFailure hk hproper v hL z R) localBound A)
  apply congrArg
  funext a
  apply propext
  constructor
  · intro h z hz
    exact (test z a).mpr (h z hz)
  · intro h z hz
    exact (test z a).mp (h z hz)

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabFineMicroscopicHalo

-- P1 SOURCE PaperA.SlabLocalDeadline block
/-
module

public import PaperA.SlabMacroReferenceFromPorts
public import PaperA.PauliSlabKilledBridge

/-! The common deadline and the arbitrary encoder/recovery bound from
the actual first-stage cell estimates in the two slab directions. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped Classical Matrix
open PaperA.FK PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.PauliCommonDeadline
open PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra
open PaperA.DiamondNorm PaperA.QuantumChannels PaperA.SyndromePreparation PaperA.DaviesComparison

variable {L ell k s R h r : ℕ} [NeZero L] [NeZero (L / ell)] [NeZero (L / r)]

local notation "density₁[" p₀ "," p₁ "]" => (p₁ - p₀) / 2
local notation "threshold[" w "]" => 2 * Real.exp (-w) / (1 + Real.exp (-w))
local notation "density₂[" w "," p₁ "]" => min ((threshold[w] - p₁) / 2) (Real.exp (-w) / 2)

set_option maxHeartbeats 1000000 in
/-- The G.12 bounds at the manuscript's logarithmic mesh. The deductions
through the physical generator and all encoders use the original cell
probabilities and port conditions as the remaining local inputs. -/
theorem native_common_deadline_of_reached_marks (g : MacroScanGeometry L ell r)
    (hL : 5 ≤ L) (hL₇ : 7 ≤ L) (hk : 2 ≤ k) (hwidth : 2 * k ≤ L)
    (hwcell : 2 * s + 3 ≤ ell) (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R)
    (htrim : 32 * finePortTrim s R h ≤ finePortRowCount ell s h)
    (hW : 2 * connectorBandWidth s R h < ell)
    (w p₀ p₁ δ c γ : ℝ) (hw : 0 < w) (hp₀ : 0 < p₀) (h₁ : p₀ < p₁) (h₂ : p₁ < threshold[w])
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ ((160 : ℝ)⁻¹)^2) (hδ : seamBridgeFailure ell s R h (density₂[w,p₁]) ≤ δ)
    (hc : 0 < c) (hcs : c ≤ seamDecay ell) (hγ : 0 < γ)
    (hr : r = ⌈(4 / c) * Real.log (L : ℝ)⌉₊) (hr₂₀ : 20 ≤ r)
    (good : (j : SlabDirection) → (i : Option (GridCell L k ell)) →
      GridFirstStagePair j (by omega : 0 < k) (by omega : k < L) g.cell_pos g.cell_size i → Bool)
    (hrate : ∀ j i, 1 - δ ≤ gridGoodCellRate hL j (by omega) (by omega) g.cell_pos g.cell_size p₀ (density₁[p₀,p₁]) (good j) i)
    (marks : ∀ j B, g.GridReachedMarks hL (by omega) (by omega) B s R h (good j))
    (HLS : NativeOperator L) (ha : HLS ∈ nativeStabilizerAlgebra hL) (hs : HLSᴴ = HLS)
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) (t : ℝ)
    (ht : commonDeadline L w γ (2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2))
      (filmGammaExponent k w c) ε ≤ t) :
    let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
    let p := filmGammaExponent k w c
    (diamondNorm (nativeEvolutionMap hL w γ HLS t - nativeComparisonMap hL w γ t) ≤ ε ∧
      ∀ (m : ℕ), 2 ≤ m → ∀ (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] NativeOperator L), IsChannel E →
        ∀ (F : NativeOperator L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ), IsChannel F →
          2 * (1 - (m : ℝ)⁻¹) - ε ≤
            diamondNorm (F.comp ((nativeEvolutionMap hL w γ HLS t).comp E) - LinearMap.id)) ∧
    commonDeadline L w γ A p ε ≤
      commonDeadlineConstant w A * γ⁻¹ * (L : ℝ) ^ p * ((L : ℝ) ^ 4 + Real.log (2 / ε)) := by
  let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
  let p := filmGammaExponent k w c
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA : 0 < A := by dsimp [A, filmGammaConstant, cellCoercivityConstant]; positivity
  have hp : 0 ≤ p := by dsimp [p, filmGammaExponent]; positivity
  refine native_common_deadline_of_physicalKilled (L := L) (k := k) hL (by omega) (by omega) r g.mesh_pos g.mesh_short
    w γ A p hw hγ hA hp ?_ HLS ha hs ε hε₀ hε₁ t ht
  intro j f
  exact g.syndromeKilled_polynomial_of_reached_marks hL hL₇ hk hwidth hwcell hh hR hRh htrim hW
    w p₀ p₁ δ c γ hw hp₀ h₁ h₂ hδ₀ hδ₁ hδ hc hcs hγ.le hr hr₂₀ (good j) (hrate j) (marks j) f

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabLocalDeadline

-- P1 SOURCE PaperA.SlabMacroBadEvents block
/-
module

public import PaperA.FiniteBernoulliFields
public import PaperA.BadStarPaths
public import PaperA.SlabNetworkFilms
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Appendix U's macro-site joint failure bound on independent primitive
indicators. Each site has five witnesses, and each primitive serves at
most two distinct sites. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

variable {Site Primitive : Type*} [Fintype Site] [Fintype Primitive]

omit [Fintype Primitive] in
private theorem selectedPrimitive_card (slot : Site → Fin 5 → Primitive)
    (hcap : ∀ a, (Finset.univ.filter fun s => ∃ d, slot s d = a).card ≤ 2)
    (S : Finset Site) (d : ↥S → Fin 5) :
    S.card ≤ 2 * (Finset.univ.image fun s : ↥S => slot s.val (d s)).card := by
  let f (s : ↥S) := slot s.val (d s)
  let roots (a : Primitive) := Finset.univ.filter fun s : ↥S => f s = a
  let e : ↥S ↪ Site := ⟨Subtype.val, Subtype.val_injective⟩
  have hroot (a : Primitive) : (roots a).card ≤ 2 := by
    have hsub : (roots a).map e ⊆ Finset.univ.filter (fun s => ∃ d, slot s d = a) := by
      intro s hs
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d v, (Finset.mem_filter.mp hv).2⟩⟩
    exact (Finset.card_map e).symm.le.trans ((Finset.card_le_card hsub).trans (hcap a))
  calc
    S.card = (Finset.univ : Finset ↥S).card := by simp
    _ = ∑ a ∈ Finset.univ.image f, (roots a).card := Finset.card_eq_sum_card_image f Finset.univ
    _ ≤ ∑ _ ∈ Finset.univ.image f, 2 := Finset.sum_le_sum (fun a _ => hroot a)
    _ = _ := by simp [Nat.mul_comm, f]

/-- A set of `t` bad macro sites costs at most `5^t δ^⌈t/2⌉` under the
independent Bernoulli failure law of the site and bond primitives. -/
theorem bernoulli_all_bad_macros_le (slot : Site → Fin 5 → Primitive)
    (hcap : ∀ a, (Finset.univ.filter fun s => ∃ d, slot s d = a).card ≤ 2)
    (S : Finset Site) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    eventMass (bernoulliMass δ) (fun bad => ∀ s ∈ S, ∃ d, slot s d ∈ bad) ≤
      (5 : ℝ) ^ S.card * δ ^ ((S.card + 1) / 2) := by
  let A (bad : Finset Primitive) := ∀ s ∈ S, ∃ d, slot s d ∈ bad
  let used (d : ↥S → Fin 5) := Finset.univ.image fun s : ↥S => slot s.val (d s)
  let B (d : ↥S → Fin 5) (bad : Finset Primitive) := used d ⊆ bad
  have hcover (bad : Finset Primitive) (hb : A bad) : ∃ d ∈ (Finset.univ : Finset (↥S → Fin 5)), B d bad := by
    have hex (s : ↥S) := hb s.val s.property
    choose d hd using hex
    refine ⟨d, Finset.mem_univ _, ?_⟩
    intro a ha
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    exact hd s
  have hB (d : ↥S → Fin 5) : eventMass (bernoulliMass δ) (B d) ≤ δ ^ ((S.card + 1) / 2) := by
    have h := selectedPrimitive_card slot hcap S d
    change S.card ≤ 2 * (used d).card at h
    have he : eventMass (bernoulliMass δ) (B d) = ∑ bad, coveringWeight δ (used d) bad := by
      unfold eventMass coveringWeight
      apply Finset.sum_congr rfl
      intro bad _
      by_cases hb : used d ⊆ bad <;> simp [B, hb]
    rw [he, sum_coveringWeight]
    exact pow_le_pow_of_le_one hδ₀ hδ₁ (by omega)
  calc
    _ ≤ ∑ d : ↥S → Fin 5, eventMass (bernoulliMass δ) (B d) :=
      eventMass_le_sum (bernoulliMass_nonneg hδ₀ hδ₁) Finset.univ A B hcover
    _ ≤ ∑ _ : ↥S → Fin 5, δ ^ ((S.card + 1) / 2) := Finset.sum_le_sum (fun d _ => hB d)
    _ = _ := by simp [nsmul_eq_mul]

/-- The value `δ ≤ 160⁻²` gives the `32⁻ᵗ` joint bound used in the
macro rectangle crossing estimate. -/
theorem bernoulli_all_bad_macros_le_one_over_32 (slot : Site → Fin 5 → Primitive)
    (hcap : ∀ a, (Finset.univ.filter fun s => ∃ d, slot s d = a).card ≤ 2)
    (S : Finset Site) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ((160 : ℝ)⁻¹)^2) :
    eventMass (bernoulliMass δ) (fun bad => ∀ s ∈ S, ∃ d, slot s d ∈ bad) ≤ (1 / 32 : ℝ) ^ S.card := by
  apply (bernoulli_all_bad_macros_le slot hcap S δ hδ₀ (hδ.trans (by norm_num))).trans
  let n := (S.card + 1) / 2
  have hn : S.card ≤ 2 * n := by dsimp [n]; omega
  have hpow : δ ^ n ≤ ((160 : ℝ)⁻¹) ^ S.card := by
    calc
      _ ≤ (((160 : ℝ)⁻¹)^2)^n := pow_le_pow_left₀ hδ₀ hδ _
      _ = ((160 : ℝ)⁻¹) ^ (2 * n) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  calc
    _ ≤ (5 : ℝ) ^ S.card * ((160 : ℝ)⁻¹) ^ S.card := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-- A primitive succeeds at `true` and fails at `false`. -/
def primitiveSuccessMass (p : ℝ) (x : Bool) : ℝ := if x then p else 1 - p

/-- Couple a lower success indicator to an actual one. The support forces
the implication when requested, and leaves dummy interfaces unconstrained. -/
def primitiveThinningMass (a p : ℝ) (force : Bool) (x y : Bool) : ℝ :=
  if force then
    match x, y with
    | true, true => a
    | true, false => 0
    | false, true => p - a
    | false, false => 1 - p
  else primitiveSuccessMass a x * primitiveSuccessMass p y

theorem primitiveThinningMass_nonneg {a p : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (force x y : Bool) (hforce : force = true → a ≤ p) : 0 ≤ primitiveThinningMass a p force x y := by
  by_cases hf : force = true
  · have h := hforce hf
    cases x <;> cases y <;> simp [primitiveThinningMass, hf, ha, hp', h]
  · have hx : 0 ≤ primitiveSuccessMass a x := by cases x <;> simp [primitiveSuccessMass, ha, ha']
    have hy : 0 ≤ primitiveSuccessMass p y := by cases y <;> simp [primitiveSuccessMass, hp, hp']
    simpa [primitiveThinningMass, hf] using mul_nonneg hx hy

theorem primitiveThinningMass_sum_upper (a p : ℝ) (force x : Bool) :
    ∑ y, primitiveThinningMass a p force x y = primitiveSuccessMass a x := by
  cases force <;> cases x <;> simp [Fintype.univ_bool, primitiveThinningMass, primitiveSuccessMass] <;> ring

theorem primitiveThinningMass_sum_lower (a p : ℝ) (force y : Bool) :
    ∑ x, primitiveThinningMass a p force x y = primitiveSuccessMass p y := by
  cases force <;> cases y <;> simp [Fintype.univ_bool, primitiveThinningMass, primitiveSuccessMass] <;> ring

/-- At a fixed first stage, thin independent actual primitives to independent
lower primitives of a common success probability. -/
def conditionalPrimitiveThinningMass {Stage Index : Type*} [Fintype Index]
    (a : ℝ) (force : Stage → Index → Bool) (p : Stage → Index → ℝ)
    (s : Stage) (x y : Index → Bool) : ℝ :=
  ∏ i, primitiveThinningMass a (p s i) (force s i) (x i) (y i)

theorem conditionalPrimitiveThinning_nonneg {Stage Index : Type*} [Fintype Index]
    (a : ℝ) (force : Stage → Index → Bool) (p : Stage → Index → ℝ) (s : Stage) (x y : Index → Bool)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : ∀ i, 0 ≤ p s i ∧ p s i ≤ 1)
    (hforce : ∀ i, force s i = true → a ≤ p s i) : 0 ≤ conditionalPrimitiveThinningMass a force p s x y :=
  Finset.prod_nonneg fun i _ => primitiveThinningMass_nonneg ha ha' (hp i).1 (hp i).2 _ _ _ (hforce i)

theorem conditionalPrimitiveThinning_actual {Stage Index : Type*} [Fintype Index]
    (a : ℝ) (force : Stage → Index → Bool) (p : Stage → Index → ℝ) (s : Stage) (y : Index → Bool) :
    ∑ x, conditionalPrimitiveThinningMass a force p s x y = ∏ i, primitiveSuccessMass (p s i) (y i) := by
  unfold conditionalPrimitiveThinningMass
  rw [← Fintype.prod_sum (fun i b => primitiveThinningMass a (p s i) (force s i) b (y i))]
  simp only [primitiveThinningMass_sum_lower]

/-- The first-stage mass factors from the entire lower primitive field. -/
theorem conditionalPrimitiveThinning_independent {Stage Index : Type*} [Fintype Index]
    (a : ℝ) (μ : Stage → ℝ) (force : Stage → Index → Bool) (p : Stage → Index → ℝ)
    (s : Stage) (x : Index → Bool) :
    ∑ y, μ s * conditionalPrimitiveThinningMass a force p s x y = μ s * ∏ i, primitiveSuccessMass a (x i) := by
  unfold conditionalPrimitiveThinningMass
  rw [← Finset.mul_sum, ← Fintype.prod_sum]
  simp only [primitiveThinningMass_sum_upper]

/-- The lower field's failed primitives, read as a set, have the independent
Bernoulli law used by the macro-site witness count. -/
theorem conditionalPrimitiveThinning_failure_field {Stage Index : Type*} [Fintype Index]
    (δ : ℝ) (μ : Stage → ℝ) (force : Stage → Index → Bool) (p : Stage → Index → ℝ)
    (s : Stage) (bad : Finset Index) :
    (∑ y, μ s * conditionalPrimitiveThinningMass (1 - δ) force p s (fun i => decide (i ∉ bad)) y) =
      μ s * bernoulliMass δ bad := by
  rw [conditionalPrimitiveThinning_independent, bernoulliMass, selected]
  apply congrArg (μ s * ·)
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ bad <;> simp [primitiveSuccessMass, hi]

theorem conditionalPrimitiveThinning_forbidden {Stage Index : Type*} [Fintype Index]
    (a : ℝ) (force : Stage → Index → Bool) (p : Stage → Index → ℝ) (s : Stage) (x y : Index → Bool)
    (i : Index) (hf : force s i = true) (hx : x i = true) (hy : y i = false) :
    conditionalPrimitiveThinningMass a force p s x y = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [primitiveThinningMass, hf, hx, hy]

/-- Choose a fixed cell size meeting the trimming and width conditions and
both macro error budgets, with the microscopic scales and reserved density fixed. -/
theorem exists_cell_size_for_macro_errors (s R h P₀ Dport : ℕ) (hh : 0 < h) (hD : 0 < Dport)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀,
      let N := (ℓ - 2 * s - 3) / h + 1
      let M := N / (4 * Dport)
      100 * (s + R + h + 2) < ℓ ∧ 32 * P₀ ≤ N ∧ 2 ≤ N ∧
        max (2 / (2 : ℝ) ^ (10 * N)) (Real.exp (-(M : ℝ) * ζ ^ (32 * (s + 1)))) ≤ ((160 : ℝ)⁻¹)^2 := by
  let q := ζ ^ (32 * (s + 1))
  have hq : 0 < q := pow_pos hζ _
  let m₀ := ⌈Real.log ((160 : ℝ) ^ 2) / q⌉₊
  let N₀ := max (max 2 (32 * P₀)) (4 * Dport * m₀)
  refine ⟨max (100 * (s + R + h + 2) + 1) (2 * s + 3 + h * N₀), ?_⟩
  intro ℓ hℓ
  let N := (ℓ - 2 * s - 3) / h + 1
  let M := N / (4 * Dport)
  have hwide : 100 * (s + R + h + 2) < ℓ :=
    Nat.lt_of_succ_le ((le_max_left _ _).trans hℓ)
  have hcount : N₀ ≤ N := by
    have hsize : 2 * s + 3 + h * N₀ ≤ ℓ := (le_max_right _ _).trans hℓ
    have hdiv : N₀ ≤ (ℓ - 2 * s - 3) / h := (Nat.le_div_iff_mul_le hh).mpr (by
      rw [Nat.mul_comm N₀ h]
      omega)
    exact hdiv.trans (Nat.le_succ _)
  have htwo : 2 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hcount)
  have htrim : 32 * P₀ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hcount)
  have hm : m₀ ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < 4 * Dport)).mpr (by
    rw [Nat.mul_comm m₀]
    exact (le_max_right _ _).trans hcount)
  have hcell : 2 / (2 : ℝ) ^ (10 * N) ≤ ((160 : ℝ)⁻¹)^2 := by
    have hpow : (2 : ℝ)^20 ≤ (2 : ℝ)^(10 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow).trans (by norm_num)
  have hbridge : Real.exp (-(M : ℝ) * q) ≤ ((160 : ℝ)⁻¹)^2 := by
    have hm' : (m₀ : ℝ) ≤ M := by exact_mod_cast hm
    have hlog := (div_le_iff₀ hq).mp ((Nat.le_ceil (Real.log ((160 : ℝ)^2) / q)).trans hm')
    calc
      _ ≤ Real.exp (-Real.log ((160 : ℝ)^2)) :=
        Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg hlog)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; norm_num
  exact ⟨hwide, htrim, htwo, max_le hcell hbridge⟩

open PaperA.SlabNetworkFilms

variable {n : ℕ} [NeZero n]

/-- The site primitive and its four incident bond primitives on the
periodic cell grid, using the same oriented edges as the scan geometry. -/
def macroPrimitiveSlot (v : CoarseVertex n) (d : Fin 5) : CoarseVertex n ⊕ CoarseEdge n :=
  match d.val with
  | 0 => .inl v
  | 1 => .inr (.inl v)
  | 2 => .inr (.inr v)
  | 3 => .inr (.inl (stepX.symm v))
  | _ => .inr (.inr (stepY.symm v))

theorem macroPrimitiveSlot_capacity (a : CoarseVertex n ⊕ CoarseEdge n) :
    (Finset.univ.filter fun v => ∃ d, macroPrimitiveSlot v d = a).card ≤ 2 := by
  cases a with
  | inl u =>
    have hs : (Finset.univ.filter fun v => ∃ d, macroPrimitiveSlot v d = Sum.inl u) ⊆ {u} := by
      intro v hv
      obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hv).2
      fin_cases d <;> simp [macroPrimitiveSlot] at hd
      simp [hd]
    exact (Finset.card_le_card hs).trans (by simp)
  | inr e =>
    have hs : (Finset.univ.filter fun v => ∃ d, macroPrimitiveSlot v d = Sum.inr e) ⊆
        {edgeStart e, edgeEnd e} := by
      intro v hv
      obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hv).2
      fin_cases d
      · simp [macroPrimitiveSlot] at hd
      · change Sum.inr (Sum.inl v) = Sum.inr e at hd
        injection hd with he
        subst e
        simp [edgeStart]
      · change Sum.inr (Sum.inr v) = Sum.inr e at hd
        injection hd with he
        subst e
        simp [edgeStart]
      · change Sum.inr (Sum.inl (stepX.symm v)) = Sum.inr e at hd
        injection hd with he
        subst e
        simp [edgeEnd]
      · change Sum.inr (Sum.inr (stepY.symm v)) = Sum.inr e at hd
        injection hd with he
        subst e
        simp [edgeEnd]
    exact (Finset.card_le_card hs).trans (by simpa using Finset.card_insert_le (edgeStart e) {edgeEnd e})

set_option maxHeartbeats 600000 in
/-- The joint macro-site bad-event bound on the actual torus of cells. -/
theorem periodicMacro_all_bad_le (S : Finset (CoarseVertex n)) (δ : ℝ)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ((160 : ℝ)⁻¹)^2) :
    eventMass (bernoulliMass δ) (fun bad => ∀ s ∈ S, ∃ d, macroPrimitiveSlot s d ∈ bad) ≤
      (1 / 32 : ℝ) ^ S.card := by
  refine bernoulli_all_bad_macros_le_one_over_32 (Site := CoarseVertex n) (Primitive := CoarseVertex n ⊕ CoarseEdge n)
    (macroPrimitiveSlot (n := n)) ?_ S δ hδ₀ hδ
  intro a
  apply (le_of_eq ?_).trans (macroPrimitiveSlot_capacity (n := n) a)
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The eight star steps on the periodic cell grid. -/
def macroStarStep (v : CoarseVertex n) (d : Fin 8) : CoarseVertex n :=
  match d.val with
  | 0 => stepX v
  | 1 => stepX.symm v
  | 2 => stepY v
  | 3 => stepY.symm v
  | 4 => stepX (stepY v)
  | 5 => stepX (stepY.symm v)
  | 6 => stepX.symm (stepY v)
  | _ => stepX.symm (stepY.symm v)

def macroStar (v w : CoarseVertex n) : Prop := ∃ d, macroStarStep v d = w

set_option maxHeartbeats 600000 in
/-- The rectangle crossing tail on the cell grid, given the planar bad-star
blocking alternative for the specified rectangle. -/
theorem periodicMacro_crossing_failure_le_of_blocker (δ : ℝ)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ((160 : ℝ)⁻¹)^2)
    (starts : Finset (CoarseVertex n)) (W H : ℕ) (hW : starts.card ≤ W) (hH : 0 < H)
    (failure : Finset (CoarseVertex n ⊕ CoarseEdge n) → Prop)
    (blocker : ∀ bad, failure bad → ∃ (t : ℕ) (v : CoarseVertex n) (A : Finset (CoarseVertex n)),
      H ≤ t ∧ v ∈ starts ∧ A.card = t ∧ SiteWalk macroStar v (t - 1) A ∧
        (∀ u ∈ A, ∃ d, macroPrimitiveSlot u d ∈ bad)) :
    eventMass (bernoulliMass δ) failure ≤ (W : ℝ) * (1 / 4 : ℝ) ^ H :=
  crossing_failure_le_of_bad_star_path (bernoulliMass δ) (bernoulliMass_nonneg hδ₀ (hδ.trans (by norm_num)))
    (fun u bad => ∃ d, macroPrimitiveSlot u d ∈ bad) (fun A => periodicMacro_all_bad_le A δ hδ₀ hδ)
    macroStar macroStarStep (fun _ _ h => h) starts W H hW hH failure blocker

end
end PaperA.FK
-/
-- P1 END PaperA.SlabMacroBadEvents

-- P1 SOURCE PaperA.SlabMacroGridTail block
/-
module

public import PaperA.SlabMacroStageTail

/-! The two-stage bound instantiated with Appendix U's actual product of
free FK / first-sprinkling pairs on the balanced partition. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L ell k s R h r : ℕ} [NeZero L] [NeZero (L / ell)] [NeZero (L / r)]
variable {j : SlabDirection} {B : SlabBlock L k}

local instance gridTailDecEq : DecidableEq (Option (GridCell L k ell)) := Classical.decEq _

/-- Put the union of each cell's two first-stage samples on the global
check edges using the balanced partition. -/
def gridFirstStageChecks (g : MacroScanGeometry L ell r) (hL : 5 ≤ L) (hk : 0 < k)
    (hproper : k < L) (j : SlabDirection)
    (a : ∀ i, GridFirstStagePair j hk hproper g.cell_pos g.cell_size i) : Finset (Check (L := L)) :=
  assembleEdges (gridCheckPartition hL j hk hproper g.cell_pos g.cell_size)
    (fun i => gridFirstStageUnion j hk hproper g.cell_pos g.cell_size i (a i))

set_option maxHeartbeats 650000 in
/-- For the actual first-stage pair law, the local good-cell and connector
inputs imply the seam tail for the original physical network event. -/
theorem physical_network_failure_tail_of_grid_first_stage
    (g : MacroScanGeometry L ell r) (hL : 5 ≤ L) (hk : 0 < k) (hproper : k < L)
    (hcutoff : Real.log 2 ≤ seamDecay ell * (r : ℝ))
    (hW : 2 * connectorBandWidth s R h < ell)
    (p₀ σ ζ δ : ℝ) (hp : 0 ≤ p₀ ∧ p₀ ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ ((160 : ℝ)⁻¹)^2)
    (hδ : seamBridgeFailure ell s R h ζ ≤ δ)
    (good : (i : Option (GridCell L k ell)) → GridFirstStagePair j hk hproper g.cell_pos g.cell_size i → Bool)
    (hrate : ∀ i, 1 - δ ≤ gridGoodCellRate hL j hk hproper g.cell_pos g.cell_size p₀ σ good i)
    (J : (∀ i, GridFirstStagePair j hk hproper g.cell_pos g.cell_size i) → Finset (SeamKey L ell))
    (f : ∀ a, ∀ i : ↥(J a), SeamConnectorFamily j B s R h i.val)
    (hmarks : ∀ a bad γ,
      slabSiteStageMass hL j hk hproper g.cell_pos g.cell_size B p₀ σ δ good a (siteFailures bad) *
        seamStageCoupling (J a) (f a) ζ δ (fun i => decide (i ∉ seamFailures L ell bad)) γ ≠ 0 →
      Nonempty (g.PhysicalMacroMarks
        (restrictEdges (slabEdgeEmbedding j B) (g.gridFirstStageChecks hL hk hproper j a ∪ γ))
        (goodMacroSite bad))) :
    (∑ a, gridFirstStageProductMass hL j hk hproper g.cell_pos g.cell_size p₀ σ a *
      eventMass (bernoulliMass ζ) (fun γ => ¬physicalSlabGraphGood hL j B hk hproper r g.mesh_pos g.mesh_short
        (restrictEdges (slabEdgeEmbedding j B) (g.gridFirstStageChecks hL hk hproper j a ∪ γ)))) ≤
      20 * (L : ℝ)^2 * Real.exp (-(seamDecay ell * r)) := by
  have hd : δ ≤ 1 := hδ₁.trans (by norm_num)
  refine g.physical_network_failure_tail_of_two_stages hL hk hproper hcutoff hW ζ δ hζ₀ hζ₁ hδ₀ hδ₁ hδ
    (g.gridFirstStageChecks hL hk hproper j)
    (gridFirstStageProductMass hL j hk hproper g.cell_pos g.cell_size p₀ σ) J f
    (slabSiteStageMass hL j hk hproper g.cell_pos g.cell_size B p₀ σ δ good) ?_
    (slabSiteStageMass_actual hL j hk hproper g.cell_pos g.cell_size B p₀ σ δ good)
    (slabSiteStageMass_lower hL j hk hproper g.cell_pos g.cell_size B p₀ σ δ hp hd good hrate) hmarks
  intro a bad
  unfold slabSiteStageMass
  apply Finset.sum_nonneg
  intro allBad _
  split
  · unfold gridGoodCellCoupling
    exact realizedPrimitiveMass_nonneg _ _ _ _ _ _ _
      (Finset.prod_nonneg (fun i _ => gridFirstStagePairMass_nonneg hL j hk hproper g.cell_pos g.cell_size
        p₀ σ hp hσ i (a i))) (sub_nonneg.mpr hd) (by linarith)
      (fun i => (sub_nonneg.mpr hd).trans (hrate i)) (fun i _ => hrate i)
  · exact le_rfl

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabMacroGridTail

-- P1 SOURCE PaperA.SlabMacroReferenceFromPorts block
/-
module

public import PaperA.SlabMacroReferenceTail
public import PaperA.SlabGridReachedPorts

/-! Appendix U's comparison on the original reference field and its
killed form, obtained from the uniformly good first-stage cells. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliKilledReduction PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L ell k s R h r : ℕ} [NeZero L] [NeZero (L / ell)] [NeZero (L / r)]
variable {j : SlabDirection} {B : SlabBlock L k}

local instance macroPortsDecEq : DecidableEq (Option (GridCell L k ell)) := Classical.decEq _

local notation "density₁[" p₀ "," p₁ "]" => (p₁ - p₀) / 2
local notation "threshold[" w "]" => 2 * Real.exp (-w) / (1 + Real.exp (-w))
local notation "density₂[" w "," p₁ "]" => min ((threshold[w] - p₁) / 2) (Real.exp (-w) / 2)

set_option maxHeartbeats 850000 in
/-- The seam tail under the original reference field follows from the
first-stage good-cell rate and reached ports at the manuscript's densities. -/
theorem gridReference_failure_tail_of_reached_marks (g : MacroScanGeometry L ell r)
    (hL : 5 ≤ L) (hk : 0 < k) (hproper : k < L)
    (hwcell : 2 * s + 3 ≤ ell) (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R)
    (htrim : 32 * finePortTrim s R h ≤ finePortRowCount ell s h)
    (hW : 2 * connectorBandWidth s R h < ell)
    (w p₀ p₁ δ : ℝ) (hw : 0 < w) (hp₀ : 0 < p₀) (h₁ : p₀ < p₁) (h₂ : p₁ < threshold[w])
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ ((160 : ℝ)⁻¹)^2) (hδ : seamBridgeFailure ell s R h (density₂[w,p₁]) ≤ δ)
    (good : (i : Option (GridCell L k ell)) → GridFirstStagePair j hk hproper g.cell_pos g.cell_size i → Bool)
    (hrate : ∀ i, 1 - δ ≤ gridGoodCellRate hL j hk hproper g.cell_pos g.cell_size p₀ (density₁[p₀,p₁]) good i)
    (marks : g.GridReachedMarks hL hk hproper B s R h good) :
    gridReferenceEvent hL j hk hproper g.cell_pos g.cell_size w
      (fun ω => ¬slabNetworkOnChecks hL j hk hproper B r g.mesh_pos g.mesh_short ω) ≤
      20 * (L : ℝ)^2 * Real.exp (-(seamDecay ell * r)) := by
  let σ : ℝ := density₁[p₀,p₁]
  let ζ : ℝ := density₂[w,p₁]
  have hu := Real.exp_pos (-w)
  have hu' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hq : threshold[w] < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hp : 0 ≤ p₀ ∧ p₀ ≤ 1 := ⟨hp₀.le, by linarith⟩
  have hσ : 0 ≤ σ ∧ σ ≤ 1 := ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩
  have hζ₀ : 0 ≤ ζ := le_min (by linarith) (by linarith)
  have hζ₁ : ζ ≤ 1 := (min_le_right _ _).trans (by linarith)
  obtain ⟨J, f, hmarks⟩ := g.exists_grid_connectors_of_reached_marks hL hk hproper hwcell hh hR hRh htrim
    (by omega : connectorBandWidth s R h < ell) p₀ σ ζ δ good marks
  exact (g.gridReference_failure_le_pair_sum hL hk hproper j B w p₀ p₁ hw hp₀ h₁ h₂).trans
    (g.physical_network_failure_tail_of_grid_first_stage hL hk hproper g.log_two_le_seamDecay_mul
      hW p₀ σ ζ δ hp hσ hζ₀ hζ₁ hδ₀ hδ₁ hδ good hrate J f hmarks)

set_option maxHeartbeats 900000 in
/-- The original logarithmic-scale killed inequality once the local FK
construction provides the uniform good-cell and port inputs. -/
theorem syndromeKilled_polynomial_of_reached_marks (g : MacroScanGeometry L ell r)
    (hL : 5 ≤ L) (hL₇ : 7 ≤ L) (hk : 2 ≤ k) (hwidth : 2 * k ≤ L)
    (hwcell : 2 * s + 3 ≤ ell) (hh : 0 < h) (hR : R ≤ s) (hRh : 32 * h ≤ R)
    (htrim : 32 * finePortTrim s R h ≤ finePortRowCount ell s h)
    (hW : 2 * connectorBandWidth s R h < ell)
    (w p₀ p₁ δ c γ : ℝ) (hw : 0 < w) (hp₀ : 0 < p₀) (h₁ : p₀ < p₁) (h₂ : p₁ < threshold[w])
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ ((160 : ℝ)⁻¹)^2) (hδ : seamBridgeFailure ell s R h (density₂[w,p₁]) ≤ δ)
    (hc : 0 < c) (hcs : c ≤ seamDecay ell) (hγ : 0 ≤ γ)
    (hr : r = ⌈(4 / c) * Real.log (L : ℝ)⌉₊) (hr₂₀ : 20 ≤ r)
    (good : (i : Option (GridCell L k ell)) →
      GridFirstStagePair j (by omega : 0 < k) (by omega : k < L) g.cell_pos g.cell_size i → Bool)
    (hrate : ∀ i, 1 - δ ≤ gridGoodCellRate hL j (by omega) (by omega) g.cell_pos g.cell_size p₀ (density₁[p₀,p₁]) good i)
    (marks : ∀ B, g.GridReachedMarks hL (by omega) (by omega) B s R h good)
    (f : Syndrome (L := L) → ℝ) :
    let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
    (γ / (A * (L : ℝ) ^ filmGammaExponent k w c)) * syndromeWeightedNormSq w f ≤
      syndromeDirichletForm hL w γ f + filmGamma L k r w γ * syndromePotentialForm w
        (physicalAveragedSlabPotential hL (by omega : 0 < k) (by omega : k < L) r
          g.mesh_pos g.mesh_short w j) f := by
  subst r
  apply syndromeKilled_polynomial_of_gridReference_logMesh (L := L) (k := k) (ell := ell)
    (hL := hL) (hk := by omega) (hproper := by omega) (hwidth := hwidth) (hℓ := g.cell_pos) (hsize := g.cell_size)
    (w := w) (c := c) (γ := γ) (hw := hw) (hc := hc) (hγ := hγ)
    (hmesh := g.mesh_short) (hr := hr₂₀) (j := j) (g := f) <;> try omega
  dsimp only
  intro B
  apply g.gridReferenceSlabGoodMass_ge_half_of_macro_tail hL hL₇ (by omega) (by omega) j B w c hw.le hc hcs rfl
  exact g.gridReference_failure_tail_of_reached_marks hL (by omega) (by omega) hwcell hh hR hRh htrim hW
    w p₀ p₁ δ hw hp₀ h₁ h₂ hδ₀ hδ₁ hδ good hrate (marks B)

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabMacroReferenceFromPorts

-- P1 SOURCE PaperA.SlabMacroSiteMarginal block
/-
module

public import PaperA.SlabMacroPrimitiveProduct
public import PaperA.SlabCellFirstStage

/-! The lower site field of an individual slab is the actual restriction
of the independent good-cell thinning on the full balanced grid. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents

/-- Failure sets and Boolean success fields are the same finite sample
space. -/
def failureBitsEquiv (I : Type*) [Fintype I] : Finset I ≃ (I → Bool) where
  toFun bad i := decide (i ∉ bad)
  invFun x := Finset.univ.filter fun i => x i = false
  left_inv bad := by
    ext i
    simp
  right_inv x := by
    funext i
    cases h : x i <;> simp [h]


/-- An injectively indexed subfield of a Bernoulli field has the prescribed
point mass on the indexed set. -/
theorem bernoulli_restriction_point {A E : Type*} [Fintype A] [Fintype E]
    (e : A ↪ E) (δ : ℝ) (s : Finset A) :
    eventMass (bernoulliMass δ) (fun x => restrictEdges e x = s) = bernoulliMass δ s := by
  let p := (· ∈ Set.range e)
  let t : A ≃ {v : E // p v} := Equiv.ofInjective e e.injective
  let emb : {v : E // p v} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  have he (v : A) : emb (t v) = e v := rfl
  have hm (x : Finset E) : (restrictEdges e x).map t.toEmbedding = restrictEdges emb x := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
      exact (mem_restrictEdges _ _ _).mpr (by rw [show emb (t.toEmbedding a) = e a from he a]; exact (mem_restrictEdges _ _ _).mp ha)
    · intro hz
      let a := t.symm z
      have ha : t a = z := t.apply_symm_apply z
      refine Finset.mem_map.mpr ⟨a, (mem_restrictEdges _ _ _).mpr ?_, ha⟩
      rw [← he a, ha]
      exact (mem_restrictEdges _ _ _).mp hz
  have hP : (fun x => restrictEdges e x = s) =
      fun x => restrictEdges emb x = s.map t.toEmbedding := by
    funext x
    exact propext ⟨fun h => (hm x).symm.trans (congrArg (Finset.map t.toEmbedding) h),
      fun h => Finset.map_injective t.toEmbedding ((hm x).trans h)⟩
  rw [hP, bernoulliEvent_restrict p δ (· = s.map t.toEmbedding)]
  unfold eventMass
  rw [Finset.sum_eq_single (s.map t.toEmbedding)]
  · simp only [ite_true]
    unfold bernoulliMass selected
    symm
    refine Finset.prod_equiv t (fun _ => by simp only [Finset.mem_univ]) ?_
    intro a _
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  · intro a _ ha
    exact ite_eq_right ha
  · simp

end
end PaperA.FK

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.ThermalDynamics

variable {L k ell : ℕ} [NeZero L]

/-- View one slab's macro cell sites as members of the full cell grid. -/
def slabCellSiteEmbedding (B : SlabBlock L k) :
    CoarseVertex (L / ell) ↪ Option (GridCell L k ell) :=
  ⟨fun v => some (B, v), fun _ _ h => congrArg Prod.snd (Option.some_inj.mp h)⟩

variable (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
  (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)

local notation "Grid" => GridCell L k ell
local notation "Pair" => GridFirstStagePair j hk hproper hℓ hsize
local instance macroSiteStageDecEq : DecidableEq (Option Grid) := Classical.decEq _

/-- Preserve the whole cell first stage and retain only the lower site
bits of the specified slab. -/
def slabSiteStageMass (B : SlabBlock L k) (p₀ σ δ : ℝ)
    (good : (i : Option Grid) → Pair i → Bool)
    (x : ∀ i : Option Grid, Pair i) (bad : Finset (CoarseVertex (L / ell))) : ℝ :=
  ∑ allBad : Finset (Option Grid), if restrictEdges (slabCellSiteEmbedding B) allBad = bad then
    gridGoodCellCoupling hL j hk hproper hℓ hsize p₀ σ δ good (fun i => decide (i ∉ allBad)) x else 0

theorem slabSiteStageMass_lower (B : SlabBlock L k) (p₀ σ δ : ℝ) (hp : 0 ≤ p₀ ∧ p₀ ≤ 1) (hδ : δ ≤ 1)
    (good : (i : Option Grid) → Pair i → Bool)
    (hrate : ∀ i, 1 - δ ≤ gridGoodCellRate hL j hk hproper hℓ hsize p₀ σ good i)
    (bad : Finset (CoarseVertex (L / ell))) :
    (∑ x, slabSiteStageMass hL j hk hproper hℓ hsize B p₀ σ δ good x bad) = bernoulliMass δ bad := by
  unfold slabSiteStageMass
  rw [Finset.sum_comm]
  calc
    _ = eventMass (bernoulliMass δ) (fun x => restrictEdges (slabCellSiteEmbedding B) x = bad) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro A _
      by_cases ha : restrictEdges (slabCellSiteEmbedding B) A = bad
      · simp only [ha, ite_true]
        exact gridGoodCellCoupling_lower hL j hk hproper hℓ hsize p₀ σ δ hp hδ good hrate A
      · simp [ha]
    _ = _ := bernoulli_restriction_point (slabCellSiteEmbedding B) δ bad

theorem slabSiteStageMass_actual (B : SlabBlock L k) (p₀ σ δ : ℝ)
    (good : (i : Option Grid) → Pair i → Bool) (x : ∀ i : Option Grid, Pair i) :
    (∑ bad, slabSiteStageMass hL j hk hproper hℓ hsize B p₀ σ δ good x bad) =
      gridFirstStageProductMass hL j hk hproper hℓ hsize p₀ σ x := by
  unfold slabSiteStageMass
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact (Equiv.sum_comp (failureBitsEquiv (Option Grid))
    (fun lower => gridGoodCellCoupling hL j hk hproper hℓ hsize p₀ σ δ good lower x)).trans
      (gridGoodCellCoupling_actual hL j hk hproper hℓ hsize p₀ σ δ good x)


theorem slabSiteStageMass_forbidden (B : SlabBlock L k) (p₀ σ δ : ℝ)
    (good : (i : Option Grid) → Pair i → Bool)
    (x : ∀ i : Option Grid, Pair i) (bad : Finset (CoarseVertex (L / ell))) (v : CoarseVertex (L / ell))
    (hv : v ∉ bad) (hbad : good (slabCellSiteEmbedding B v) (x (slabCellSiteEmbedding B v)) = false) :
    slabSiteStageMass hL j hk hproper hℓ hsize B p₀ σ δ good x bad = 0 := by
  unfold slabSiteStageMass
  apply Finset.sum_eq_zero
  intro A _
  by_cases ha : restrictEdges (slabCellSiteEmbedding B) A = bad
  · have hnot : slabCellSiteEmbedding B v ∉ A := by
      intro hh
      exact hv (ha ▸ (mem_restrictEdges _ _ _).mpr hh)
    rw [ite_eq_left ha]
    exact gridGoodCellCoupling_forbidden hL j hk hproper hℓ hsize p₀ σ δ good _ x _
      (decide_eq_true hnot) hbad
  · exact ite_eq_right ha

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabMacroSiteMarginal

-- P1 SOURCE PaperA.SlabMacroStageTail block
/-
module

public import PaperA.SlabMacroSiteMarginal
public import Mathlib.Data.Finset.Sum

/-! The finite seam estimate directly on the two-stage experiment, summing
the actual first-stage samples and the actual reserved field. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L ell k s R h r : ℕ} [NeZero L] [NeZero (L / ell)] [NeZero (L / r)]
variable {j : SlabDirection} {B : SlabBlock L k}

/-- Separate primitive failures into their actual site labels and
physical seam labels. -/
def primitiveFailureEquiv (L ell : ℕ) :
    MacroFailures (L / ell) ≃ Finset (CoarseVertex (L / ell)) × Finset (SeamKey L ell) :=
  Finset.sumEquiv.toEquiv.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.finsetCongr (coarseEdgeSeamKey L ell)))

omit [NeZero L] [NeZero (L / ell)] [NeZero (L / r)] in
private theorem primitiveFailureEquiv_apply (bad : MacroFailures (L / ell)) :
    primitiveFailureEquiv L ell bad = (siteFailures bad, seamFailures L ell bad) := by
  apply Prod.ext
  · ext v
    change v ∈ bad.toLeft ↔ v ∈ siteFailures bad
    simp only [siteFailures, Finset.mem_toLeft, mem_restrictEdges, Function.Embedding.coeFn_mk]
  · ext i
    change i ∈ bad.toRight.map (coarseEdgeSeamKey L ell).toEmbedding ↔ i ∈ seamFailures L ell bad
    simp only [seamFailures, Finset.mem_map_equiv, Finset.mem_toRight, mem_restrictEdges,
      Function.Embedding.coeFn_mk]

set_option maxHeartbeats 1300000 in
/-- The probability of failure in the two-stage experiment, with the
original physical slab event, is bounded by the manuscript's seam tail
when the first-stage data supply the prescribed marks. -/
theorem physical_network_failure_tail_of_two_stages {Stage : Type*} [Fintype Stage]
    (g : MacroScanGeometry L ell r) (hL : 5 ≤ L) (hk : 0 < k) (hproper : k < L)
    (hcutoff : Real.log 2 ≤ seamDecay ell * (r : ℝ))
    (hW : 2 * connectorBandWidth s R h < ell)
    (ζ δ : ℝ) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ ((160 : ℝ)⁻¹)^2) (hδ : seamBridgeFailure ell s R h ζ ≤ δ)
    (first : Stage → Finset (Check (L := L))) (firstMass : Stage → ℝ)
    (J : Stage → Finset (SeamKey L ell)) (f : ∀ a, ∀ i : ↥(J a), SeamConnectorFamily j B s R h i.val)
    (μ : Stage → Finset (CoarseVertex (L / ell)) → ℝ)
    (hμ : ∀ a bad, 0 ≤ μ a bad)
    (hactual : ∀ a, ∑ bad, μ a bad = firstMass a)
    (hsite : ∀ bad, ∑ a, μ a bad = bernoulliMass δ bad)
    (hmarks : ∀ a bad γ, μ a (siteFailures bad) *
      seamStageCoupling (J a) (f a) ζ δ (fun i => decide (i ∉ seamFailures L ell bad)) γ ≠ 0 →
      Nonempty (g.PhysicalMacroMarks (restrictEdges (slabEdgeEmbedding j B) (first a ∪ γ)) (goodMacroSite bad))) :
    (∑ a, firstMass a * eventMass (bernoulliMass ζ)
      (fun γ => ¬physicalSlabGraphGood hL j B hk hproper r g.mesh_pos g.mesh_short
        (restrictEdges (slabEdgeEmbedding j B) (first a ∪ γ)))) ≤
      20 * (L : ℝ)^2 * Real.exp (-(seamDecay ell * r)) := by
  let fail (a : Stage) (γ : Finset (Check (L := L))) := ¬physicalSlabGraphGood hL j B hk hproper r g.mesh_pos g.mesh_short
      (restrictEdges (slabEdgeEmbedding j B) (first a ∪ γ))
  let missed (b : MacroFailures (L / ell)) := ∃ t, ¬g.testCrossing t b
  let W (b : MacroFailures (L / ell)) (a : Stage) (γ : Finset (Check (L := L))) :=
    μ a (siteFailures b) * seamStageCoupling (J a) (f a) ζ δ (fun i => decide (i ∉ seamFailures L ell b)) γ
  have hd : δ ≤ 1 := hδ₁.trans (by norm_num)
  have hWnonneg (b a γ) : 0 ≤ W b a γ :=
    mul_nonneg (hμ a _) (seamStageCoupling_nonneg (J a) (f a) ζ δ hζ₀ hζ₁ hδ₀ hd hδ _ _)
  have hmarg (a : Stage) (γ : Finset (Check (L := L))) :
      (∑ b, W b a γ) = firstMass a * bernoulliMass ζ γ := by
    let es := primitiveFailureEquiv L ell
    have hsplit (b : Finset (CoarseVertex (L / ell)) × Finset (SeamKey L ell)) :
        W (es.symm b) a γ = μ a b.1 * seamStageCoupling (J a) (f a) ζ δ (fun i => decide (i ∉ b.2)) γ := by
      have hh := primitiveFailureEquiv_apply (es.symm b)
      change es (es.symm b) = _ at hh
      rw [es.apply_symm_apply] at hh
      have h₁ : siteFailures (es.symm b) = b.1 := (congrArg Prod.fst hh).symm
      have h₂ : seamFailures L ell (es.symm b) = b.2 := (congrArg Prod.snd hh).symm
      dsimp only [W]
      rw [h₁, h₂]
    have hf : (∑ bad : Finset (SeamKey L ell),
        seamStageCoupling (J a) (f a) ζ δ (fun i => decide (i ∉ bad)) γ) = bernoulliMass ζ γ := by
      refine Eq.trans ?_ (seamStageCoupling_actual (J a) (f a) ζ δ γ)
      refine Finset.sum_equiv (failureBitsEquiv (SeamKey L ell))
        (fun _ => by simp only [Finset.mem_univ]) ?_
      intro bad _
      apply congrArg (fun bits => seamStageCoupling (J a) (f a) ζ δ bits γ)
      funext i
      by_cases hi : i ∈ bad <;> simp [failureBitsEquiv, hi]
    rw [← Equiv.sum_comp es.symm, Fintype.sum_prod_type]
    simp_rw [hsplit, ← Finset.mul_sum, hf]
    rw [← Finset.sum_mul, hactual]
  have hcover (b a γ) (hf : fail a γ) (hn : W b a γ ≠ 0) : missed b := by
    by_contra h
    obtain ⟨M⟩ := hmarks a b γ hn
    exact hf (physical_network_of_scan_tests hL hk hproper b M (fun t => not_not.mp (fun ht => h ⟨t, ht⟩)))
  calc
    _ = ∑ a, ∑ γ, if fail a γ then ∑ b, W b a γ else 0 := by
      unfold eventMass
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro γ _
      by_cases hf : fail a γ
      · have ht := hf
        unfold fail at ht
        simp [hf, ht, hmarg]
      · have ht := hf
        unfold fail at ht
        simp [hf, ht]
    _ = ∑ b, ∑ a, ∑ γ, if fail a γ then W b a γ else 0 := by
      have he (a γ) : (if fail a γ then ∑ b, W b a γ else 0) = ∑ b, if fail a γ then W b a γ else 0 := by
        by_cases hf : fail a γ <;> simp [hf]
      simp_rw [he]
      calc
        _ = ∑ a, ∑ b, ∑ γ, if fail a γ then W b a γ else 0 := by
          exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ ≤ ∑ b, ∑ a, ∑ γ, if missed b then W b a γ else 0 := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro γ _
      by_cases hf : fail a γ
      · by_cases hw : W b a γ = 0
        · simp [hw]
        · simp [hf, hcover b a γ hf hw]
      · by_cases hb : missed b <;> simp [hf, hb, hWnonneg b a γ]
    _ = eventMass (bernoulliMass δ) missed := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : missed b
      · simp only [hb, ite_true]
        exact combined_primitive_failure_mass g.cell_pos g.cell_size hW ζ δ hζ₀ hζ₁ hd hδ J f μ hsite b
      · simp [hb]
    _ ≤ _ := g.original_scan_crossing_failure_tail hcutoff δ hδ₀ hδ₁ missed (fun _ x => x)

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabMacroStageTail

-- P1 SOURCE PaperA.SlabStrictHotDeadline block
/-
module

public import PaperA.SlabFineStrictHotVerified
public import PaperA.PauliSlabKilledBridge

/-! The common deadline for arbitrary encodings throughout the same
strict-hot interval as the native killed-form theorem. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Matrix
open PaperA.Ising.Xi PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliSlabScan PaperA.PauliSlabPotential PaperA.PauliCommonDeadline
open PaperA.NativePauli PaperA.NativeDavies PaperA.NativeCheckAlgebra
open PaperA.QuantumChannels PaperA.DiamondNorm PaperA.SyndromePreparation PaperA.DaviesComparison

/-- G.12. The killed-form constants and size threshold are chosen jointly
for all rate scales, accuracies, encoders, and decoders. -/
theorem exists_native_common_deadline_strictHot {w : ℝ} (hw : 0 < w)
    (hot : w < plusCriticalPenalty) :
    ∃ (A p : ℝ) (L₀ : ℕ), 0 < A ∧ 0 ≤ p ∧
      ∀ L ≥ L₀, ∀ [NeZero L], ∃ hL : 5 ≤ L,
        ∀ γ > 0, ∀ (HLS : NativeOperator L), HLS ∈ nativeStabilizerAlgebra hL → HLSᴴ = HLS →
          ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ t ≥ commonDeadline L w γ A p δ,
            (diamondNorm (nativeEvolutionMap hL w γ HLS t - nativeComparisonMap hL w γ t) ≤ δ ∧
              ∀ (m : ℕ), 2 ≤ m →
                ∀ (E : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] NativeOperator L), IsChannel E →
                  ∀ (F : NativeOperator L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ), IsChannel F →
                    2 * (1 - (m : ℝ)⁻¹) - δ ≤
                      diamondNorm (F.comp ((nativeEvolutionMap hL w γ HLS t).comp E) - LinearMap.id)) ∧
            commonDeadline L w γ A p δ ≤
              commonDeadlineConstant w A * γ⁻¹ * (L : ℝ) ^ p * ((L : ℝ) ^ 4 + Real.log (2 / δ)) := by
  obtain ⟨k,ell,rMin,c,hk,_,L₀,all⟩ := exists_strictHot_killed hw hot
  let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell+1)^2 * k^2)
  let p := filmGammaExponent k w c
  have constants : 0 < A ∧ 0 ≤ p := by
    let L := L₀+5
    letI : NeZero L := ⟨by dsimp [L]; omega⟩
    obtain ⟨_,_,_,_,positive,exponent,_⟩ := all L (by dsimp [L]; omega)
    exact ⟨positive,exponent⟩
  refine ⟨A,p,L₀,constants.1,constants.2,?_⟩
  intro L above inst
  obtain ⟨g,hL,hproper,_,hA,hp,kill⟩ := all L above
  refine ⟨hL,?_⟩
  intro γ hγ HLS ha hs δ hδ0 hδ1 t ht
  exact native_common_deadline_of_physicalKilled hL hk hproper _ g.mesh_pos g.mesh_short w γ A p
    hw hγ hA hp (fun j f => kill j γ hγ.le f) HLS ha hs δ hδ0 hδ1 t ht

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabStrictHotDeadline
