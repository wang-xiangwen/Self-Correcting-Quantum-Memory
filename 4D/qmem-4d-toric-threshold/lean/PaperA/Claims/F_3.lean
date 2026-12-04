module

public import PaperA.BernoulliConnectorPaths
public import PaperA.FKHalfBoxAnalyticLimit
public import PaperA.FKHalfBoxComplexContact
public import PaperA.FKHalfBoxWettingClosure
public import PaperA.FKHalfBoxWettingPressure
public import PaperA.FKHaloJointBad
public import PaperA.FKHaloQuotient
public import PaperA.FKInducedHaloPair
public import PaperA.IsingLayeredWetting
public import PaperA.IsingLayeredWettingFields
public import PaperA.IsingLeeYangActivity
public import PaperA.IsingLeeYangLocalResponse
public import PaperA.IsingLeeYangPartialField
public import PaperA.RectangleCrossingsMeet
public import PaperA.RectangleJunctionCrossing
public import PaperA.RectangleSiteSeparation
public import PaperA.SlabCellCoercivity
public import PaperA.SlabCellConditionalVariance
public import PaperA.SlabCellFirstStage
public import PaperA.SlabCellGap
public import PaperA.SlabCellGlobalVariance
public import PaperA.SlabCellHotMesh
public import PaperA.SlabCellPartition
public import PaperA.SlabCellProductOrbits
public import PaperA.SlabCellProjection
public import PaperA.SlabCellReference
public import PaperA.SlabCellSeamGeometry
public import PaperA.SlabCellSprinkling
public import PaperA.SlabFineAllSizes
public import PaperA.SlabFineBoundaryMark
public import PaperA.SlabFineBoundaryRate
public import PaperA.SlabFineBoundarySeparator
public import PaperA.SlabFineBoundarySites
public import PaperA.SlabFineCellBad
public import PaperA.SlabFineDensityEstimate
public import PaperA.SlabFineHaloComparison
public import PaperA.SlabFineHaloScale
public import PaperA.SlabFineHotParameters
public import PaperA.SlabFineLatticePaths
public import PaperA.SlabFineLocalResults
public import PaperA.SlabFineMicroscopic
public import PaperA.SlabFineMicroscopicHalo
public import PaperA.SlabFineMicroscopicScale
public import PaperA.SlabFineSamplingEdges
public import PaperA.SlabFineScaleChoice
public import PaperA.SlabFineSeamLifts
public import PaperA.SlabFineStageMarks
public import PaperA.SlabFineStrictHot
public import PaperA.SlabFineStrictHotVerified
public import PaperA.SlabGridReachedPorts
public import PaperA.SlabMacroBadEvents
public import PaperA.SlabMacroGridTail
public import PaperA.SlabMacroMarkPaths
public import PaperA.SlabMacroPrimitiveProduct
public import PaperA.SlabMacroReferenceFromPorts
public import PaperA.SlabMacroReferenceTail
public import PaperA.SlabMacroScanNetwork
public import PaperA.SlabMacroScanTail
public import PaperA.SlabMacroScanTests
public import PaperA.SlabMacroSiteMarginal
public import PaperA.SlabMacroStageTail
public import PaperA.SlabMacroTubePaths
public import PaperA.SlabPotentialRate
public import PaperA.SlabSeamConnectorFamily
public import PaperA.SlabSeamConnectorProbability
public import PaperA.SlabSeamPortRows
public import PaperA.SlabSeamPrimitiveCoupling

/-!
# F.3 · Native killed-form inequality throughout the strict hot side

Paper label: ae:thm:kill.

Checked Lean declarations:
- `PaperA.PauliSlabScan.filmGamma_logarithmicMesh`
- `PaperA.PauliSlabScan.syndromeKilled_ge_cellCoercivity_physical`
- `PaperA.PauliSlabScan.syndromeKilled_polynomial_of_cellEstimates`
- `PaperA.NativeCellGap.slabCell_gap`
- `PaperA.NativeCellGap.nativeCellGibbs_eq_product`
- `PaperA.NativeCellGap.nativeCellProduct_variance_le`
- `PaperA.NativeCellGap.cellOrbitMean_weightedNormSq_split`
- `PaperA.NativeCellGap.cellOrbitVariance_integral`
- `PaperA.NativeCellGap.syndromeDirichletForm_ge_cellConditionalVariance`
- `PaperA.NativeCellGap.existsUnique_gridCell_of_slabVertex`
- `PaperA.NativeCellGap.gridCellArcs_proper`
- `PaperA.NativeCellGap.gridCellChecks_disjoint`
- `PaperA.NativeCellGap.gridCellLabels_disjoint`
- `PaperA.NativeCellGap.gridOrbit_checkCoefficient_eq`
- `PaperA.NativeCellGap.gridOrbitMean_eq_product`
- `PaperA.NativeCellGap.syndromeDirichletForm_ge_gridVariance`
- `PaperA.NativeCellGap.gridOrbitMean_averagedSlabPotential_ge`
- `PaperA.NativeCellGap.syndromePotentialForm_gridOrbit`
- `PaperA.NativeCellGap.exists_logarithmicMesh_sizes`
- `PaperA.NativeCellGap.syndromeKilled_polynomial_of_slabProjectedPotential_logMesh`
- `PaperA.NativeCellGap.gridReferenceEvent_le_orbitMean`
- `PaperA.NativeCellGap.gridReferenceSlabGoodMass_le_projected`
- `PaperA.NativeCellGap.gridReservedSlabGoodMass_le_reference`
- `PaperA.NativeCellGap.gridReferenceSlabGoodMass_ge_half_of_seamTail`
- `PaperA.NativeCellGap.syndromeKilled_polynomial_of_gridReference_logMesh`
- `PaperA.NativeCellGap.gridCellShape_excluded_of_tangentSeam`
- `PaperA.FK.bernoulli_connector_failure_le_exp`
- `PaperA.FK.conditionalPrimitiveThinning_failure_field`
- `PaperA.FK.exists_cell_size_for_macro_errors`
- `PaperA.FK.periodicMacro_all_bad_le`
- `PaperA.FK.periodicMacro_crossing_failure_le_of_blocker`
- `PaperA.NativeCellGap.exists_separatedPortRows`
- `PaperA.NativeCellGap.exists_seamConnectorFamily`
- `PaperA.NativeCellGap.seamConnector_firstStage_failure_le`
- `PaperA.NativeCellGap.seamConnector_indicators_product`
- `PaperA.NativeCellGap.gridFirstStagePairs_event`
- `PaperA.NativeCellGap.gridGoodCellCoupling_lower`
- `PaperA.NativeCellGap.seamStageCoupling_lower`
- `PaperA.NativeCellGap.exists_enlargedMacroMarks_of_connectors`
- `PaperA.NativeCellGap.framedSlabEdge_insideWord_of_endpoints`
- `PaperA.NativeCellGap.physicalSlabGraphGood_of_joined_marks`
- `PaperA.FiniteBadEvents.RectangleContour.badStar_bottom_top_of_no_good_left_right`
- `PaperA.FiniteBadEvents.perpendicular_crossings_meet`
- `PaperA.FiniteBadEvents.corridor_crossing_meets_vertical_junction`
- `PaperA.NativeCellGap.MacroScanGeometry.original_scan_crossing_failure_tail`
- `PaperA.NativeCellGap.MacroScanGeometry.physical_network_of_scan_tests`
- `PaperA.NativeCellGap.MacroScanGeometry.physical_network_failure_tail_of_coupling`
- `PaperA.NativeCellGap.MacroScanGeometry.combined_primitive_failure_mass`
- `PaperA.NativeCellGap.MacroScanGeometry.physicalMacroMarks_of_primitive_support`
- `PaperA.NativeCellGap.slabSiteStageMass_lower`
- `PaperA.NativeCellGap.slabSiteStageMass_actual`
- `PaperA.NativeCellGap.slabSiteStageMass_forbidden`
- `PaperA.NativeCellGap.MacroScanGeometry.physical_network_failure_tail_of_two_stages`
- `PaperA.NativeCellGap.MacroScanGeometry.physical_network_failure_tail_of_grid_first_stage`
- `PaperA.NativeCellGap.MacroScanGeometry.gridReservedEvent_eq_pair_sum`
- `PaperA.NativeCellGap.MacroScanGeometry.gridReference_failure_le_pair_sum`
- `PaperA.NativeCellGap.MacroScanGeometry.exists_grid_connectors_of_reached_marks`
- `PaperA.NativeCellGap.MacroScanGeometry.gridReference_failure_tail_of_reached_marks`
- `PaperA.NativeCellGap.MacroScanGeometry.syndromeKilled_polynomial_of_reached_marks`
- `PaperA.FK.graphEvent_pinned_eq_on_induced_halo`
- `PaperA.FK.paired_inducedHalo_exterior_factor`
- `PaperA.FK.paired_joint_bad_le_of_induced_halos`
- `PaperA.NativeCellGap.gridFineHalo_ranges_disjoint`
- `PaperA.FiniteBadEvents.fineRectangle_goodBoundary_mass`
- `PaperA.NativeCellGap.exists_cell_mark_of_goodBoundary`
- `PaperA.NativeCellGap.gridGoodCellRate_ge_of_boundary_component`
- `PaperA.NativeCellGap.exists_balanced_cell_scale_for_seams`
- `PaperA.NativeCellGap.gridFineJointBad_of_local_estimates`
- `PaperA.NativeCellGap.eventually_logarithmicMacroGeometry`
- `PaperA.NativeCellGap.nextBalancedCut_add_seamPeriodShift`
- `PaperA.NativeCellGap.MacroScanGeometry.nonempty_gridReachedMarks_of_microscopic`
- `PaperA.FiniteBadEvents.fineRectangle_boundaryShadow`
- `PaperA.NativeCellGap.MacroScanGeometry.nonempty_fineCellMicroscopicMarks_of_localGood`
- `PaperA.NativeCellGap.MacroScanGeometry.gridFineJointBad_of_microscopic_halo`
- `PaperA.NativeCellGap.fineMicroscopic_parameters`
- `PaperA.NativeCellGap.MacroScanGeometry.syndromeKilled_polynomial_of_uniform_fine_halo`
- `PaperA.NativeCellGap.exists_logarithmic_killed_of_uniform_fine_halo`
- `PaperA.NativeCellGap.gridFineHalo_densityFailure_le_power`
- `PaperA.NativeCellGap.strict_hot_wired_intensity`
- `PaperA.NativeCellGap.exists_logarithmic_killed_with_admissible_triple`
- `PaperA.NativeCellGap.MacroScanGeometry.fineSiteLocalGood_of_latticeUniqueness`
- `PaperA.NativeCellGap.MacroScanGeometry.gridUniformFineHaloFailure_of_induced_uniqueness`
- `PaperA.NativeCellGap.exists_gridUniformFineHaloFailure_of_uniform_free_arm`
- `PaperA.NativeCellGap.exists_strictHot_killed_of_surfaceThreshold_le_wired`
- `PaperA.Ising.LeeYang.activityPartition_ne_zero`
- `PaperA.Ising.LeeYang.activityPartition_field_norm_lower`
- `PaperA.Ising.LeeYang.activitySpinResponse_norm_le`
- `PaperA.FK.LocalArmDensity.halfBoxContactComplex_norm_le`
- `PaperA.FK.LocalArmDensity.halfBoxContactSpinLimit_analytic`
- `PaperA.FK.LocalArmDensity.freeSurfaceThreshold_le_wired_of_high_field`
- `PaperA.Ising.layeredLogRatio_le_remove_bottom`
- `PaperA.Ising.layeredBottomMagnetization_bounds_free`
- `PaperA.FK.LocalArmDensity.freeSurfaceThreshold_le_wired_of_wetting_domainComparison`
- `PaperA.NativeCellGap.exists_strictHot_killed`
- `PaperA.FK.LocalArmDensity.freeSurfaceThreshold_le_wired`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FiniteEdgeSprinkling block
/-
module

public import PaperA.FiniteBernoulliFields
public import PaperA.FKFiniteSprinkling
public import PaperA.PauliSlabOrbitForm

/-! Independent sprinkling preserves comparison on increasing events and
factors over an exact partition of the edge set. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteBadEvents PaperA.PauliSlabScan

variable {E : Type*} [Fintype E]

def bernoulliEnlargedMass (u : ℝ) (μ : Finset E → ℝ) (ω : Finset E) : ℝ :=
  ∑ x, μ x * bernoulliUnionMass u x ω

theorem bernoulliEnlargedMass_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) {μ : Finset E → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (ω : Finset E) : 0 ≤ bernoulliEnlargedMass u μ ω :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (bernoulliUnionMass_nonneg hu hu' x ω)

omit [Fintype E] in
def emptyEdgeMass (ω : Finset E) : ℝ := if ω = ∅ then 1 else 0

theorem bernoulliEnlargedMass_empty (u : ℝ) (ω : Finset E) :
    bernoulliEnlargedMass u emptyEdgeMass ω = bernoulliMass u ω := by
  unfold bernoulliEnlargedMass emptyEdgeMass
  rw [Finset.sum_eq_single ∅]
  · simp [bernoulliUnionMass]
  · intro x _ hx
    simp [hx]
  · simp

theorem eventMass_bernoulliEnlarged (u : ℝ) (μ : Finset E → ℝ) (A : Finset E → Prop) :
    eventMass (bernoulliEnlargedMass u μ) A =
      ∑ γ, bernoulliMass u γ * eventMass μ (fun x => A (x ∪ γ)) := by
  calc
    _ = ∑ x : Finset E, μ x * eventMass (bernoulliUnionMass u x) A := by
      unfold eventMass bernoulliEnlargedMass
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : A ω <;> simp [h]
    _ = ∑ x : Finset E, μ x * eventMass (bernoulliMass u) (fun γ => A (x ∪ γ)) := by
      simp only [eventMass, sum_good_unionMass]
    _ = _ := by
      unfold eventMass
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro γ _
      apply Finset.sum_congr rfl
      intro x _
      split <;> simp [mul_comm]

theorem eventMass_bernoulliEnlarged_mono {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) {μ ν : Finset E → ℝ}
    (hμν : ∀ P : Finset E → Prop, (∀ a b, a ⊆ b → P a → P b) → eventMass μ P ≤ eventMass ν P)
    (A : Finset E → Prop) (hA : ∀ a b, a ⊆ b → A a → A b) :
    eventMass (bernoulliEnlargedMass u μ) A ≤ eventMass (bernoulliEnlargedMass u ν) A := by
  simp only [eventMass_bernoulliEnlarged]
  apply Finset.sum_le_sum
  intro γ _
  apply mul_le_mul_of_nonneg_left _ (bernoulliMass_nonneg hu hu' γ)
  exact hμν _ (fun a b hab => hA _ _ (Finset.union_subset_union hab (Finset.Subset.refl _)))

private def boolEdgeEquiv : (E → Bool) ≃ Finset E where
  toFun x := Finset.univ.filter fun e => x e = true
  invFun s e := decide (e ∈ s)
  left_inv x := by funext e; cases hx : x e <;> simp [hx]
  right_inv s := by ext e; simp

theorem bernoulliEvent_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (P : Finset E → Prop) (hP : ∀ x y, x ⊆ y → P x → P y) :
    eventMass (bernoulliMass a) P ≤ eventMass (bernoulliMass b) P := by
  let e : (E → Bool) ≃ Finset E := boolEdgeEquiv
  let coin (p : ℝ) (v : Bool) : ℝ := if v then p else 1 - p
  have hr (p : ℝ) : eventMass (bernoulliMass p) P =
      eventMass (fun x : E → Bool => ∏ i, coin p (x i)) (fun x => P (e x)) := by
    unfold eventMass
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro x _
    have hm : bernoulliMass p (e x) = ∏ i, coin p (x i) := by
      unfold bernoulliMass selected
      apply Finset.prod_congr rfl
      intro i _
      cases hx : x i <;> simp [e, boolEdgeEquiv, coin, hx]
    simp only [hm]
  rw [hr a, hr b]
  apply productEvent_mono (X := fun _ : E => Bool) (fun _ => coin a) (fun _ => coin b)
  · intro i v
    cases v <;> simp [coin] <;> linarith
  · intro i v
    cases v <;> simp [coin] <;> linarith
  · intro i A hA
    have hft : A false → A true := hA false true (by decide)
    by_cases ht : A true <;> by_cases hf : A false
    · simp [eventMass, Fintype.univ_bool, coin, ht, hf]
    · simp [eventMass, Fintype.univ_bool, coin, ht, hf, hab]
    · exact False.elim (ht (hft hf))
    · simp [eventMass, Fintype.univ_bool, ht, hf]
  · intro x y hxy
    apply hP
    intro i hi
    change i ∈ Finset.univ.filter (fun a => x a = true) at hi
    change i ∈ Finset.univ.filter (fun a => y a = true)
    have h := hxy i
    have hx := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases hy : y i
    · exact False.elim ((by decide : ¬ true ≤ false) (by simpa only [hx, hy] using h))
    · rfl

variable {V : Type*} [Fintype V] (G : Graph V E)

/-- The first FK field and both independent Bernoulli fields are lower
than the final FK law on each increasing event. -/
theorem twoSprinkledEvent_le {p₀ p₁ p₂ σ ζ : ℝ} (hp₀ : 0 < p₀) (hp₂ : p₂ < 1)
    (hσ : 0 < σ) (hgap₁ : 2 * σ ≤ p₁ - p₀) (hζ : 0 < ζ) (hgap₂ : 2 * ζ ≤ p₂ - p₁)
    (P : Finset E → Prop) (hP : ∀ a b, a ⊆ b → P a → P b) :
    eventMass (bernoulliEnlargedMass ζ (sprinkledPoint G p₀ σ)) P ≤
      graphEvent G (fun _ => p₂) P := by
  have hp₁ : 0 < p₁ := by linarith
  have hp₁' : p₁ < 1 := by linarith
  calc
    _ ≤ eventMass (bernoulliEnlargedMass ζ (graphLaw G (fun _ => p₁))) P :=
      eventMass_bernoulliEnlarged_mono hζ.le (by linarith)
        (fun A hA => finite_sprinkling G hp₀ hp₁' hσ hgap₁ A hA) P hP
    _ ≤ _ := finite_sprinkling G hp₁ hp₂ hζ hgap₂ P hP

variable {I : Type*} [Fintype I] {Edge : I → Type*} [∀ i, Fintype (Edge i)]

/-- Adding one independent field on all physical edges equals adding its
restrictions independently to the already independent edge blocks. -/
theorem productEvent_bernoulliEnlarged (e : (Σ i, Edge i) ≃ E) (u : ℝ)
    (μ : ∀ i, Finset (Edge i) → ℝ) (A : Finset E → Prop) :
    (∑ x : ∀ i, Finset (Edge i), (∏ i, μ i (x i)) *
      eventMass (bernoulliMass u) (fun γ => A (assembleEdges e x ∪ γ))) =
      eventMass (fun ω : ∀ i, Finset (Edge i) => ∏ i, bernoulliEnlargedMass u (μ i) (ω i))
        (fun ω => A (assembleEdges e ω)) := by
  let W (x : ∀ i, Finset (Edge i)) := ∏ i, μ i (x i)
  let B (ω : ∀ i, Finset (Edge i)) := A (assembleEdges e ω)
  let M (x ω : ∀ i, Finset (Edge i)) := ∏ i, bernoulliUnionMass u (x i) (ω i)
  have he (x : ∀ i, Finset (Edge i)) : (edgeFieldsEquiv e).symm (assembleEdges e x) = x :=
    (edgeFieldsEquiv e).symm_apply_apply x
  have hpoint (ω : ∀ i, Finset (Edge i)) : (∑ x : ∀ i, Finset (Edge i), W x * M x ω) =
      ∏ i, bernoulliEnlargedMass u (μ i) (ω i) := by
    simp only [W, M, bernoulliEnlargedMass, Fintype.prod_sum, Finset.prod_mul_distrib]
  change (∑ x, W x * eventMass (bernoulliMass u) (fun γ => A (assembleEdges e x ∪ γ))) = _
  calc
    _ = ∑ x, W x * eventMass (M x) B := by
      apply Finset.sum_congr rfl
      intro x _
      apply congrArg (W x * ·)
      simpa only [he, M, B] using bernoulliUnionEvent_assembleEdges e u (assembleEdges e x) A
    _ = ∑ ω, if B ω then ∑ x, W x * M x ω else 0 := by
      simp only [eventMass, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : B ω <;> simp [h]
    _ = _ := by simp only [eventMass, hpoint, B]

end
end PaperA.FK
-/
-- P1 END PaperA.FiniteEdgeSprinkling

-- P1 SOURCE PaperA.FiniteProductVariance block
/-
module

public import PaperA.FiniteCayleyGap

/-! Conditional variance tensorization for a finite product of coordinate
probability weights. -/

@[expose] public section
namespace PaperA.FiniteProductVariance

noncomputable section
open scoped BigOperators Classical
open PaperA.FiniteCayleyGap

variable {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]

def productWeight (μ : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ := ∏ i, μ i (x i)

theorem productWeight_sum (μ : ∀ i, X i → ℝ) (hμ : ∀ i, ∑ z, μ i z = 1) :
    ∑ x, productWeight μ x = 1 := by
  unfold productWeight
  rw [← Fintype.prod_sum]
  simp [hμ]

def coordinateAverage (μ : ∀ i, X i → ℝ) (i : I) (f : (∀ i, X i) → ℝ) :
    (∀ i, X i) → ℝ := fun x => ∑ z, μ i z * f (Function.update x i z)

omit [Fintype I] [∀ i, Fintype (X i)] in
private theorem update_comm (x : ∀ i, X i) {i j : I} (h : i ≠ j) (a : X i) (b : X j) :
    Function.update (Function.update x i a) j b = Function.update (Function.update x j b) i a := by
  funext l
  by_cases hi : l = i
  · subst l
    simp [Function.update_of_ne h]
  by_cases hj : l = j
  · subst l
    simp [Function.update_of_ne h.symm]
  · simp [Function.update_of_ne hi, Function.update_of_ne hj]

omit [Fintype I] in
private theorem coordinateAverage_update (μ : ∀ i, X i → ℝ) (i : I)
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) (a : X i) :
    coordinateAverage μ i f (Function.update x i a) = coordinateAverage μ i f x := by
  simp [coordinateAverage]

omit [Fintype I] in
private theorem coordinateAverage_comm (μ : ∀ i, X i → ℝ)
    (f : (∀ i, X i) → ℝ) {i j : I} (h : i ≠ j) :
    coordinateAverage μ i (coordinateAverage μ j f) =
      coordinateAverage μ j (coordinateAverage μ i f) := by
  funext x
  simp only [coordinateAverage, Finset.mul_sum, ← mul_assoc, update_comm x h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

omit [Fintype I] in
private theorem coordinateAverage_sub (μ : ∀ i, X i → ℝ) (i : I)
    (f g : (∀ i, X i) → ℝ) :
    coordinateAverage μ i (fun x => f x - g x) =
      fun x => coordinateAverage μ i f x - coordinateAverage μ i g x := by
  funext x
  simp [coordinateAverage, mul_sub, Finset.sum_sub_distrib]

private def swapCoordinate (i : I) : Equiv.Perm ((∀ i, X i) × X i) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by rintro ⟨x, a⟩; simp
  right_inv := by rintro ⟨x, a⟩; simp

omit [∀ i, Fintype (X i)] in
private theorem productWeight_swap (μ : ∀ i, X i → ℝ) (i : I) (x : ∀ i, X i) (a : X i) :
    productWeight μ (Function.update x i a) * μ i (x i) = productWeight μ x * μ i a := by
  unfold productWeight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, μ j (Function.update x i a j)) =
      ∏ j ∈ Finset.univ.erase i, μ j (x j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, Function.update_self]
  ring

theorem finiteMean_coordinateAverage (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i, ∑ z, μ i z = 1) (i : I) (f : (∀ i, X i) → ℝ) :
    finiteMean (productWeight μ) (coordinateAverage μ i f) = finiteMean (productWeight μ) f := by
  let g (p : (∀ i, X i) × X i) := productWeight μ p.1 * μ i p.2 * f (Function.update p.1 i p.2)
  have hg (p : (∀ i, X i) × X i) :
      g (swapCoordinate i p) = productWeight μ p.1 * μ i p.2 * f p.1 := by
    rcases p with ⟨x, a⟩
    change productWeight μ (Function.update x i a) * μ i (x i) *
      f (Function.update (Function.update x i a) i (x i)) = _
    rw [productWeight_swap]
    simp
  calc
    _ = ∑ p, g p := by
      simp [finiteMean, coordinateAverage, Fintype.sum_prod_type, g, Finset.mul_sum, mul_assoc]
    _ = ∑ p, g (swapCoordinate i p) := (Equiv.sum_comp (swapCoordinate i) g).symm
    _ = _ := by
      simp only [hg, Fintype.sum_prod_type, finiteMean, mul_right_comm _ _ (f _),
        mul_assoc, ← Finset.mul_sum, hμ, mul_one]

omit [Fintype I] in
private theorem coordinateAverage_sq_le (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i, ∑ z, μ i z = 1) (h₀ : ∀ i z, 0 ≤ μ i z)
    (i : I) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    coordinateAverage μ i f x ^ 2 ≤ coordinateAverage μ i (fun x => f x ^ 2) x := by
  let a := coordinateAverage μ i f x
  have h : 0 ≤ ∑ z, μ i z * (f (Function.update x i z) - a) ^ 2 :=
    Finset.sum_nonneg fun z _ => mul_nonneg (h₀ i z) (sq_nonneg _)
  have he (z : X i) : μ i z * (f (Function.update x i z) - a) ^ 2 =
      μ i z * f (Function.update x i z) ^ 2 - 2 * a * (μ i z * f (Function.update x i z)) + a^2 * μ i z := by ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ, mul_one] at h
  change a^2 ≤ _
  change 0 ≤ coordinateAverage μ i (fun x => f x ^ 2) x - 2 * a * a + a^2 at h
  linarith

def coordinateDeviation (μ : ∀ i, X i → ℝ) (i : I) (f : (∀ i, X i) → ℝ) : ℝ :=
  finiteMean (productWeight μ) fun x => (f x - coordinateAverage μ i f x)^2

private theorem variance_split (μ : ∀ i, X i → ℝ) (hμ : ∀ i, ∑ z, μ i z = 1)
    (i : I) (f : (∀ i, X i) → ℝ) :
    finiteVariance (productWeight μ) f =
      finiteVariance (productWeight μ) (coordinateAverage μ i f) + coordinateDeviation μ i f := by
  let m := coordinateAverage μ i f
  let c := finiteMean (productWeight μ) f
  let cross (x : ∀ i, X i) := (m x - c) * (f x - m x)
  have hcross : coordinateAverage μ i cross = 0 := by
    funext x
    change (∑ z, μ i z * cross (Function.update x i z)) = 0
    have hc (z : X i) : μ i z * cross (Function.update x i z) =
        (m x - c) * (μ i z * f (Function.update x i z) - μ i z * m x) := by
      unfold cross m
      rw [coordinateAverage_update]
      ring
    simp only [hc, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul]
    change (m x - c) * (m x - m x) = 0
    ring
  have hzero : finiteMean (productWeight μ) cross = 0 := by
    rw [← finiteMean_coordinateAverage μ hμ i cross, hcross]
    simp [finiteMean]
  have he (x : ∀ i, X i) : productWeight μ x * (f x - c)^2 =
      productWeight μ x * (m x - c)^2 + productWeight μ x * (f x - m x)^2 +
        2 * (productWeight μ x * cross x) := by unfold cross; ring
  unfold finiteVariance coordinateDeviation
  rw [finiteMean_coordinateAverage μ hμ i f]
  change (∑ x, productWeight μ x * (f x - c)^2) =
    (∑ x, productWeight μ x * (m x - c)^2) + ∑ x, productWeight μ x * (f x - m x)^2
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ + 2 * finiteMean (productWeight μ) cross = _
  rw [hzero, mul_zero, add_zero]

private theorem deviation_average_le (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i, ∑ z, μ i z = 1) (h₀ : ∀ i z, 0 ≤ μ i z)
    (f : (∀ i, X i) → ℝ) {i j : I} (h : i ≠ j) :
    coordinateDeviation μ j (coordinateAverage μ i f) ≤ coordinateDeviation μ j f := by
  let g (x : ∀ i, X i) := f x - coordinateAverage μ j f x
  unfold coordinateDeviation
  rw [← finiteMean_coordinateAverage μ hμ i (fun x => g x ^ 2)]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun l _ => h₀ l _)
  change (coordinateAverage μ i f x - coordinateAverage μ j (coordinateAverage μ i f) x)^2 ≤ _
  rw [← coordinateAverage_comm μ f h, ← congrFun (coordinateAverage_sub μ i f (coordinateAverage μ j f)) x]
  exact coordinateAverage_sq_le μ hμ h₀ i g x

private theorem variance_partial_average (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i, ∑ z, μ i z = 1) (h₀ : ∀ i z, 0 ≤ μ i z) (s : Finset I)
    (f : (∀ i, X i) → ℝ) :
    ∃ g, (∀ i ∈ s, ∀ x a, g (Function.update x i a) = g x) ∧
      (∀ i, (∀ x a, f (Function.update x i a) = f x) →
        ∀ x a, g (Function.update x i a) = g x) ∧
      finiteVariance (productWeight μ) f ≤
        (∑ i ∈ s, coordinateDeviation μ i f) + finiteVariance (productWeight μ) g := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨f, by simp, fun _ h => h, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg, hpreserve, hvar⟩ := ih (coordinateAverage μ i f)
    refine ⟨g, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hpreserve j (coordinateAverage_update μ j f)
      · exact hg j hj
    · intro j hfj
      apply hpreserve j
      intro x a
      by_cases hji : j = i
      · subst j
        exact coordinateAverage_update μ i f x a
      · unfold coordinateAverage
        exact Finset.sum_congr rfl fun z _ => by rw [update_comm x hji, hfj]
    · rw [Finset.sum_insert hi, variance_split μ hμ i f]
      have hdev := Finset.sum_le_sum fun j hj =>
        deviation_average_le μ hμ h₀ f (fun he : i = j => hi (he.symm ▸ hj))
      linarith

theorem coordinateDeviation_eq_mean_variance (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i, ∑ z, μ i z = 1) (i : I) (f : (∀ i, X i) → ℝ) :
    coordinateDeviation μ i f = finiteMean (productWeight μ)
      (fun x => finiteVariance (μ i) (fun z => f (Function.update x i z))) := by
  unfold coordinateDeviation
  rw [← finiteMean_coordinateAverage μ hμ i (fun x => (f x - coordinateAverage μ i f x)^2)]
  simp [coordinateAverage, finiteVariance, finiteMean]

/-- Efron–Stein inequality for arbitrary real functions and finite product
probability weights. -/
theorem finiteVariance_le_sum_coordinateVariance (μ : ∀ i, X i → ℝ)
    (hμ : ∀ i, ∑ z, μ i z = 1) (h₀ : ∀ i z, 0 ≤ μ i z) (f : (∀ i, X i) → ℝ) :
    finiteVariance (productWeight μ) f ≤ ∑ i, finiteMean (productWeight μ)
      (fun x => finiteVariance (μ i) (fun z => f (Function.update x i z))) := by
  obtain ⟨g, hg, _, hvar⟩ := variance_partial_average μ hμ h₀ Finset.univ f
  have hconst (y : ∀ i, X i) (s : Finset I) (x : ∀ i, X i) (h : ∀ i ∉ s, x i = y i) :
      g x = g y := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have he : x = y := funext (fun i => h i (by simp))
      rw [he]
    | @insert i s hi ih =>
      rw [← hg i (Finset.mem_univ _) x (y i)]
      apply ih
      intro j hj
      by_cases he : j = i
      · subst j
        simp
      · rw [Function.update_of_ne he]
        exact h j (by simp [he, hj])
  have hzero : finiteVariance (productWeight μ) g = 0 := by
    unfold finiteVariance
    apply Finset.sum_eq_zero
    intro x _
    have hm : finiteMean (productWeight μ) g = g x := by
      unfold finiteMean
      calc
        _ = ∑ y, productWeight μ y * g x := Finset.sum_congr rfl fun y _ =>
          congrArg (fun a => productWeight μ y * a) (hconst x Finset.univ y (by simp))
        _ = _ := by rw [← Finset.sum_mul, productWeight_sum μ hμ, one_mul]
    simp [hm]
  simpa only [hzero, add_zero, coordinateDeviation_eq_mean_variance μ hμ] using hvar

end
end PaperA.FiniteProductVariance
-/
-- P1 END PaperA.FiniteProductVariance

-- P1 SOURCE PaperA.IsingLeeYangLocalResponse block
/-
module

public import PaperA.IsingLeeYangActivity
public import Mathlib.Analysis.Analytic.Constructions

/-! The activity at a single spin gives a volume-independent estimate
on its complex one-point response. Zero bulk field is allowed. -/

@[expose] public section
namespace PaperA.Ising.LeeYang

noncomputable section
open scoped Classical BigOperators
open Complex Set

variable {V E : Type*} [Fintype V]

private def activityLinearCoefficient (G : FK.Graph V E) (q : E → ℝ)
    (bonds : Finset E) (u : V) (a : V → ℂ) : ℂ :=
  activityPartition G q bonds (Function.update a u 1) -
    activityPartition G q bonds (Function.update a u 0)

private theorem activityPartition_update (G : FK.Graph V E) (q : E → ℝ) (bonds : Finset E)
    (u : V) (a : V → ℂ) (z : ℂ) :
    activityPartition G q bonds (Function.update a u z) =
      activityPartition G q bonds (Function.update a u 0) +
        z * activityLinearCoefficient G q bonds u a := by
  unfold activityLinearCoefficient activityPartition activitySum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hu : u ∈ S
  · have prod (c : ℂ) : (∏ x ∈ S, Function.update a u c x) = (∏ x ∈ S.erase u, a x)*c := by
      rw [← Finset.prod_erase_mul S (Function.update a u c) hu, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) ..
    simp only [prod]
    ring
  · have prod (c : ℂ) : (∏ x ∈ S, Function.update a u c x) = ∏ x ∈ S, a x := by
      apply Finset.prod_congr rfl
      intro x hx
      exact Function.update_of_ne (show x ≠ u from fun he => hu (he ▸ hx)) ..
    simp only [prod, sub_self, mul_zero, add_zero]

private theorem continuous_activityPartition_update (G : FK.Graph V E) (q : E → ℝ) (bonds : Finset E)
    (u : V) (a : V → ℂ) (z : ℂ) :
    Continuous (fun t : ℝ => activityPartition G q bonds
      (Function.update (fun i => (t : ℂ)*a i) u z)) := by
  unfold activityPartition activitySum
  apply continuous_finsetSum
  intro S _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  by_cases h : i = u
  · subst i
    simpa only [Function.update_self] using (continuous_const : Continuous fun _ : ℝ => z)
  · simp only [Function.update_of_ne h]
    fun_prop

private theorem activityLinearCoefficient_norm_le (G : FK.Graph V E) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (bonds : Finset E) (u : V) (a : V → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖activityLinearCoefficient G q bonds u a‖ ≤
      ‖activityPartition G q bonds (Function.update a u 0)‖ := by
  let d (t : ℝ) (i : V) := (t : ℂ)*a i
  let A (t : ℝ) := activityPartition G q bonds (Function.update (d t) u 0)
  let B (t : ℝ) := activityLinearCoefficient G q bonds u (d t)
  have open_le (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : ‖B t‖ ≤ ‖A t‖ := by
    by_contra! h
    have Bpos : 0 < ‖B t‖ := (norm_nonneg _).trans_lt h
    let r := -(A t)/(B t)
    have hr : ‖r‖ < 1 := by rw [show r = -(A t)/(B t) from rfl, norm_div, norm_neg, div_lt_one Bpos]; exact h
    have stable := activityPartition_ne_zero G q hq bonds (Function.update (d t) u r) (by
      intro i
      by_cases hi : i = u
      · subst i
        simpa only [Function.update_self] using hr
      · rw [Function.update_of_ne hi]
        change ‖(t : ℂ)*a i‖ < 1
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
        exact (mul_le_of_le_one_right ht.1.le (ha i)).trans_lt ht.2)
    apply stable
    rw [activityPartition_update]
    change A t + r * B t = 0
    rw [show r = -(A t)/(B t) from rfl, div_mul_cancel₀ _ (norm_pos_iff.mp Bpos), add_neg_cancel]
  let S : Set ℝ := {t | ‖B t‖ ≤ ‖A t‖}
  have closed : IsClosed S := by
    apply isClosed_le
    · exact ((continuous_activityPartition_update G q bonds u a 1).sub
        (continuous_activityPartition_update G q bonds u a 0)).norm
    · exact (continuous_activityPartition_update G q bonds u a 0).norm
  have one_in : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have final : (1:ℝ) ∈ S := closure_minimal (fun t ht => open_le t ht) closed one_in
  change ‖B 1‖ ≤ ‖A 1‖ at final
  simpa only [A, B, d, ofReal_one, one_mul] using final

/-- With all other activities in the closed unit disc, inserting the
activity of one spin loses at most the factor one minus its modulus. -/
theorem activityPartition_update_norm_lower (G : FK.Graph V E) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (bonds : Finset E) (u : V) (a : V → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (z : ℂ) :
    (1-‖z‖)*‖activityPartition G q bonds (Function.update a u 0)‖ ≤
      ‖activityPartition G q bonds (Function.update a u z)‖ := by
  let A := activityPartition G q bonds (Function.update a u 0)
  let B := activityLinearCoefficient G q bonds u a
  have hB : ‖B‖ ≤ ‖A‖ := activityLinearCoefficient_norm_le G q hq bonds u a ha
  rw [activityPartition_update G q bonds u a z]
  change (1-‖z‖)*‖A‖ ≤ ‖A+z*B‖
  calc
    _ ≤ ‖A‖-‖z*B‖ := by
      rw [norm_mul]
      linarith only [mul_le_mul_of_nonneg_left hB (norm_nonneg z)]
    _ ≤ _ := by simpa only [norm_neg, sub_neg_eq_add] using norm_sub_norm_le A (-(z*B))

private theorem activityPartition_nonzero_of_nonneg (G : FK.Graph V E) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e) (bonds : Finset E) (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) :
    activityPartition G q bonds (fun i => (a i : ℂ)) ≠ 0 := by
  let weight (S : Finset V) : ℝ :=
    (∏ e ∈ bonds, if decide (G.src e ∈ S) = decide (G.dst e ∈ S) then 1 else q e) *
      ∏ i ∈ S, a i
  have cast : activityPartition G q bonds (fun i => (a i : ℂ)) = ((∑ S, weight S : ℝ) : ℂ) := by
    unfold activityPartition activitySum
    push_cast
    apply Finset.sum_congr rfl
    intro S _
    unfold weight
    push_cast
    congr 1
    apply Finset.prod_congr rfl
    intro e _
    unfold disagreementFactor
    split <;> simp_all
  have nonneg (S : Finset V) : 0 ≤ weight S := by
    apply mul_nonneg _ (Finset.prod_nonneg (fun i _ => ha i))
    apply Finset.prod_nonneg
    intro e _
    split <;> simp only [zero_le_one, hq]
  have empty : weight ∅ = 1 := by simp [weight]
  have lower : 1 ≤ ∑ S, weight S :=
    empty ▸ Finset.single_le_sum (fun S _ => nonneg S) (Finset.mem_univ ∅)
  rw [cast, ofReal_ne_zero]
  linarith

/-- Nonnegative fixed activities, including zero and one, coexist
with any activities in the open disc without a partition zero. -/
theorem activityPartition_ne_zero_of_mixed_fields (G : FK.Graph V E) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (bonds : Finset E) (field : Finset V)
    (a : V → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (inside : ∀ i ∈ field, ‖a i‖ < 1)
    (nonneg : ∀ i ∉ field, ∃ t : ℝ, 0 ≤ t ∧ a i = (t : ℂ)) :
    activityPartition G q bonds a ≠ 0 := by
  induction field using Finset.induction_on generalizing a with
  | empty =>
    choose t ht he using fun i => nonneg i (Finset.notMem_empty i)
    rw [funext he]
    exact activityPartition_nonzero_of_nonneg G q (fun e => (hq e).1) bonds t ht
  | @insert u field hu ih =>
    let b := Function.update a u 0
    have hb : ∀ i, ‖b i‖ ≤ 1 := by
      intro i
      by_cases hi : i = u
      · subst i; simp [b]
      · simpa only [b, Function.update_of_ne hi] using ha i
    have bi : ∀ i ∈ field, ‖b i‖ < 1 := by
      intro i hi
      have ne : i ≠ u := fun h => hu (h ▸ hi)
      simpa only [b, Function.update_of_ne ne] using inside i (Finset.mem_insert_of_mem hi)
    have bn : ∀ i ∉ field, ∃ t : ℝ, 0 ≤ t ∧ b i = (t : ℂ) := by
      intro i hi
      by_cases he : i = u
      · subst i
        exact ⟨0, le_rfl, by simp [b]⟩
      · have ho : i ∉ insert u field := by simp [he,hi]
        simpa only [b, Function.update_of_ne he] using nonneg i ho
    have at_zero := ih b hb bi bn
    have lower := activityPartition_update_norm_lower G q hq bonds u a ha (a u)
    rw [Function.update_eq_self] at lower
    have pos := mul_pos (sub_pos.mpr (inside u (Finset.mem_insert_self ..))) (norm_pos_iff.mpr at_zero)
    exact norm_pos_iff.mp (pos.trans_le lower)

/-- Complex one-point spin response. Changing the sign of one activity
inserts the corresponding spin sign in the finite sum. -/
def activitySpinResponse (G : FK.Graph V E) (q : E → ℝ) (bonds : Finset E)
    (u : V) (a : V → ℂ) : ℂ :=
  activityPartition G q bonds (Function.update a u (-(a u))) / activityPartition G q bonds a

/-- The uniform response bound depends only on the activity of the
observed spin, independent of the number of vertices or field sites. -/
theorem activitySpinResponse_norm_le (G : FK.Graph V E) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (bonds : Finset E) (u : V) (a : V → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hu : ‖a u‖ < 1) :
    ‖activitySpinResponse G q bonds u a‖ ≤ (1+‖a u‖)/(1-‖a u‖) := by
  let A := activityPartition G q bonds (Function.update a u 0)
  let B := activityLinearCoefficient G q bonds u a
  let Z := activityPartition G q bonds a
  have hB : ‖B‖ ≤ ‖A‖ := activityLinearCoefficient_norm_le G q hq bonds u a ha
  have lower : (1-‖a u‖)*‖A‖ ≤ ‖Z‖ := by
    simpa only [Function.update_eq_self] using
      activityPartition_update_norm_lower G q hq bonds u a ha (a u)
  have upper : ‖activityPartition G q bonds (Function.update a u (-(a u)))‖ ≤
      (1+‖a u‖)*‖A‖ := by
    rw [activityPartition_update]
    change ‖A+(-(a u))*B‖ ≤ _
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, norm_neg, add_mul, one_mul]
      have hbmul : ‖a u‖*‖B‖ ≤ ‖a u‖*‖A‖ :=
        mul_le_mul_of_nonneg_left hB (norm_nonneg (a u))
      exact add_le_add_right hbmul ‖A‖)
  have hpos := sub_pos.mpr hu
  unfold activitySpinResponse
  rw [norm_div]
  change ‖activityPartition G q bonds (Function.update a u (-(a u)))‖ / ‖Z‖ ≤ _
  by_cases hZ : ‖Z‖ = 0
  · rw [hZ, div_zero]
    positivity
  apply (div_le_div_iff₀ ((norm_nonneg _).lt_of_ne' hZ) hpos).2
  calc
    _ ≤ ((1+‖a u‖)*‖A‖)*(1-‖a u‖) := mul_le_mul_of_nonneg_right upper hpos.le
    _ = (1+‖a u‖)*((1-‖a u‖)*‖A‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

/-- Analytic activities give an analytic partition function. -/
theorem activityPartition_analyticAt (G : FK.Graph V E) (q : E → ℝ) (bonds : Finset E)
    (a : ℂ → V → ℂ) (z : ℂ) (ha : ∀ i, AnalyticAt ℂ (fun w => a w i) z) :
    AnalyticAt ℂ (fun w => activityPartition G q bonds (a w)) z := by
  unfold activityPartition activitySum
  apply Finset.analyticAt_fun_sum
  intro S _
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ fun i _ => ha i

/-- At every point where the partition is nonzero, the local response
inherits analyticity from the vertex activities. -/
theorem activitySpinResponse_analyticAt (G : FK.Graph V E) (q : E → ℝ) (bonds : Finset E)
    (u : V) (a : ℂ → V → ℂ) (z : ℂ) (ha : ∀ i, AnalyticAt ℂ (fun w => a w i) z)
    (hz : activityPartition G q bonds (a z) ≠ 0) :
    AnalyticAt ℂ (fun w => activitySpinResponse G q bonds u (a w)) z := by
  unfold activitySpinResponse
  refine (activityPartition_analyticAt G q bonds _ z ?_).div
    (activityPartition_analyticAt G q bonds a z ha) hz
  intro i
  by_cases h : i = u
  · subst i
    simp only [Function.update_self]
    have negFun : (fun w : ℂ => -a w u) = -(fun w : ℂ => a w u) := by funext w; rfl
    rw [negFun]
    exact (ha u).neg
  · simpa only [Function.update_of_ne h] using ha i

end
end PaperA.Ising.LeeYang
-/
-- P1 END PaperA.IsingLeeYangLocalResponse

-- P1 SOURCE PaperA.IsingLeeYangPartialField block
/-
module

public import PaperA.IsingLeeYangActivity
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A finite Lee–Yang bound for a field confined to a set of vertices.
The unvaried activities can be one, as required for zero bulk field. -/

@[expose] public section
namespace PaperA.Ising.LeeYang

noncomputable section
open scoped Classical BigOperators
open Complex Polynomial Set

private theorem norm_eval_lower_of_disc_zero_free (P : Polynomial ℂ)
    (zeroFree : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖P.eval 0‖ * (1-‖z‖)^P.natDegree ≤ ‖P.eval z‖ := by
  have factored (x : ℂ) : ‖P.eval x‖ =
      ‖P.leadingCoeff‖ * (P.roots.map (fun r => ‖x-r‖)).prod := by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul, Multiset.norm_prod_map]
  have estimate := Multiset.prod_map_le_prod_map₀ (s := P.roots)
    (fun r => (1-‖z‖)*‖r‖) (fun r => ‖z-r‖)
    (fun r _ => mul_nonneg (sub_nonneg.mpr hz.le) (norm_nonneg r)) (fun r hr => by
      have far : 1 ≤ ‖r‖ := le_of_not_gt (fun h => zeroFree r h (isRoot_of_mem_roots hr))
      calc
        _ ≤ ‖r‖ - ‖z‖ := by nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr far)]
        _ ≤ _ := by simpa only [norm_sub_rev r z] using norm_sub_norm_le r z)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    ← (IsAlgClosed.splits P).natDegree_eq_card_roots] at estimate
  rw [factored 0, factored z]
  simp only [zero_sub, norm_neg]
  rw [mul_assoc, mul_comm _ ((1-‖z‖)^P.natDegree)]
  exact mul_le_mul_of_nonneg_left estimate (norm_nonneg _)

variable {V E : Type*} [Fintype V]

private def activityWithFieldPolynomial (G : FK.Graph V E) (q : E → ℝ) (bonds : Finset E)
    (field : Finset V) (fixed : V → ℝ) : Polynomial ℂ :=
  ∑ S : Finset V,
    C ((∏ e ∈ bonds, disagreementFactor (G.src e) (G.dst e) (q e) S) *
      ∏ v ∈ S, (fixed v : ℂ)) * X ^ (S ∩ field).card

private theorem eval_activityWithFieldPolynomial (G : FK.Graph V E) (q : E → ℝ)
    (bonds : Finset E) (field : Finset V) (fixed : V → ℝ) (z : ℂ) :
    (activityWithFieldPolynomial G q bonds field fixed).eval z =
      activityPartition G q bonds (fun v => (fixed v : ℂ) * if v ∈ field then z else 1) := by
  unfold activityWithFieldPolynomial activityPartition activitySum
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro S _
  have fieldProd : (∏ v ∈ S, if v ∈ field then z else 1) = z ^ (S ∩ field).card := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.prod_const]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Finset.prod_mul_distrib, fieldProd, mul_assoc]

private theorem natDegree_activityWithFieldPolynomial_le (G : FK.Graph V E) (q : E → ℝ)
    (bonds : Finset E) (field : Finset V) (fixed : V → ℝ) :
    (activityWithFieldPolynomial G q bonds field fixed).natDegree ≤ field.card := by
  unfold activityWithFieldPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro S _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Finset.card_le_card fun _ h => (Finset.mem_inter.mp h).2)

private theorem norm_activityPartition_ge_one (G : FK.Graph V E) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e) (bonds : Finset E) (fixed : V → ℝ) (hfixed : ∀ i, 0 ≤ fixed i) :
    1 ≤ ‖activityPartition G q bonds (fun v => (fixed v : ℂ))‖ := by
  let term (S : Finset V) : ℝ :=
    (∏ e ∈ bonds, if decide (G.src e ∈ S) = decide (G.dst e ∈ S) then 1 else q e) *
      ∏ v ∈ S, fixed v
  have cast : activityPartition G q bonds (fun v => (fixed v : ℂ)) = ((∑ S, term S) : ℝ) := by
    unfold activityPartition activitySum
    push_cast
    apply Finset.sum_congr rfl
    intro S _
    unfold term
    push_cast
    congr 1
    apply Finset.prod_congr rfl
    intro e _
    unfold disagreementFactor
    split <;> simp_all
  have nonneg (S : Finset V) : 0 ≤ term S := by
    apply mul_nonneg _ (Finset.prod_nonneg (fun v _ => hfixed v))
    apply Finset.prod_nonneg
    intro e _
    split <;> simp only [zero_le_one, hq]
  have empty : term ∅ = 1 := by simp [term]
  have one_le : 1 ≤ ∑ S, term S :=
    empty ▸ Finset.single_le_sum (fun S _ => nonneg S) (Finset.mem_univ ∅)
  rw [cast, norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun S _ => nonneg S)]
  exact one_le

/-- A common complex activity on the field vertices leaves the graph
partition function nonzero, even with unvaried activities equal to one.
The displayed bound counts only the vertices carrying the variable field. -/
theorem activityPartition_field_norm_lower (G : FK.Graph V E) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (bonds : Finset E) (field : Finset V)
    (fixed : V → ℝ) (hfixed : ∀ v, 0 ≤ fixed v ∧ fixed v ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (1-‖z‖)^field.card ≤ ‖activityPartition G q bonds
      (fun v => (fixed v : ℂ) * if v ∈ field then z else 1)‖ := by
  let Z (r : ℝ) := activityPartition G q bonds
    (fun v => ((r*fixed v : ℝ) : ℂ) * if v ∈ field then z else 1)
  have inside (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : (1-‖z‖)^field.card ≤ ‖Z r‖ := by
    let P := activityWithFieldPolynomial G q bonds field (fun v => r*fixed v)
    have free (x : ℂ) (hx : ‖x‖ < 1) : P.eval x ≠ 0 := by
      rw [eval_activityWithFieldPolynomial]
      apply activityPartition_ne_zero G q hq bonds
      intro v
      have hrv : 0 ≤ r*fixed v := mul_nonneg hr.1.le (hfixed v).1
      have less : r*fixed v < 1 := (mul_le_of_le_one_right hr.1.le (hfixed v).2).trans_lt hr.2
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hrv]
      split
      · exact (mul_le_of_le_one_right hrv hx.le).trans_lt less
      · simpa only [norm_one, mul_one] using less
    have initial : 1 ≤ ‖P.eval 0‖ := by
      dsimp only [P]
      rw [eval_activityWithFieldPolynomial]
      let z₀ (v : V) : ℝ := if v ∈ field then 0 else r*fixed v
      have activities : (fun v => ((r*fixed v : ℝ) : ℂ) * if v ∈ field then 0 else 1) =
          fun v => (z₀ v : ℂ) := by
        funext v
        by_cases hv : v ∈ field <;> simp [hv, z₀]
      rw [activities]
      exact norm_activityPartition_ge_one G q (fun e => (hq e).1) bonds z₀ (fun v => by
        unfold z₀
        split
        · exact le_rfl
        · exact mul_nonneg hr.1.le (hfixed v).1)
    have hdeg : P.natDegree ≤ field.card := natDegree_activityWithFieldPolynomial_le G q bonds field _
    have power : (1-‖z‖)^field.card ≤ (1-‖z‖)^P.natDegree := by
      obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le hdeg
      rw [eq, pow_add]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (sub_nonneg.mpr hz.le) (by linarith [norm_nonneg z]))
    have estimate := power.trans ((le_mul_of_one_le_left (by positivity) initial).trans
      (norm_eval_lower_of_disc_zero_free P free hz))
    change (1-‖z‖)^field.card ≤ ‖Z r‖
    simpa only [eval_activityWithFieldPolynomial, P, Z] using estimate
  let good : Set ℝ := {r | (1-‖z‖)^field.card ≤ ‖Z r‖}
  have subset : Ioo (0:ℝ) 1 ⊆ good := fun r hr => inside r hr
  have closed : IsClosed good := by
    change IsClosed {r : ℝ | (1-‖z‖)^field.card ≤ ‖Z r‖}
    apply isClosed_le continuous_const
    unfold Z activityPartition activitySum
    fun_prop
  have atOne : (1 : ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have final : (1-‖z‖)^field.card ≤ ‖Z 1‖ := closure_minimal subset closed atOne
  simpa only [Z, one_mul] using final

end
end PaperA.Ising.LeeYang
-/
-- P1 END PaperA.IsingLeeYangPartialField

-- P1 SOURCE PaperA.SlabBalancedCutLifts block
/-
module

public import PaperA.SlabMacroMarkGeometry

/-! Lift the balanced periodic cell starts to the line and count the starts
in a closed physical interval. The same index formulas work through the
periodic cut. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid

variable {L ell : ℕ}

/-- Repeat the balanced cell starts at every positive period. -/
def liftedBalancedCut (L ell i : ℕ) : ℕ :=
  (i / (L / ell)) * L + balancedCut L ell (i % (L / ell))

theorem liftedBalancedCut_at_block (q a : ℕ) (ha : a < L / ell) :
    liftedBalancedCut L ell (q * (L / ell) + a) = q * L + balancedCut L ell a := by
  let n := L / ell
  have hn : 0 < n := Nat.zero_lt_of_lt ha
  change ((q * n + a) / n) * L + balancedCut L ell ((q * n + a) % n) = _
  rw [Nat.add_comm (q * n) a, Nat.add_mul_div_right a q hn, Nat.div_eq_of_lt ha, zero_add,
    Nat.mul_comm q n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem liftedBalancedCut_zero (L ell : ℕ) : liftedBalancedCut L ell 0 = 0 := by
  simp [liftedBalancedCut, balancedCut]

theorem liftedBalancedCut_add_period (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : ℕ) :
    liftedBalancedCut L ell (i + L / ell) = liftedBalancedCut L ell i + L := by
  have hn : 0 < L / ell :=
    hℓ.trans_le ((Nat.le_div_iff_mul_le hℓ).mpr (by simpa only [pow_two] using hsize))
  rw [liftedBalancedCut, Nat.add_div_right i hn, Nat.add_mod_right, Nat.add_mul, one_mul]
  simp only [liftedBalancedCut]
  omega

/-- All lifted gaps, including the closing gap, are either `ell` or
`ell+1`. -/
theorem liftedBalancedCut_gap (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : ℕ) :
    liftedBalancedCut L ell i + ell ≤ liftedBalancedCut L ell (i + 1) ∧
      liftedBalancedCut L ell (i + 1) ≤ liftedBalancedCut L ell i + (ell + 1) := by
  let n := L / ell
  let q := i / n
  let a := i % n
  have hn : 0 < n :=
    hℓ.trans_le ((Nat.le_div_iff_mul_le hℓ).mpr (by simpa only [pow_two] using hsize))
  have ha : a < n := Nat.mod_lt _ hn
  have hi : q * n + a = i := Nat.div_add_mod' i n
  have hleft := liftedBalancedCut_at_block q a ha
  rw [hi] at hleft
  have hstep := balancedCut_succ L ell a
  by_cases hb : a + 1 < n
  · have hright := liftedBalancedCut_at_block q (a + 1) hb
    rw [← Nat.add_assoc, hi] at hright
    rw [hleft, hright, hstep]
    split <;> omega
  · have he : a + 1 = n := by omega
    have hij : (q + 1) * n + 0 = i + 1 := by
      calc
        _ = q * n + n := by rw [Nat.add_mul, one_mul, add_zero]
        _ = q * n + (a + 1) := congrArg (q * n + ·) he.symm
        _ = _ := by rw [← Nat.add_assoc, hi]
    have hright := liftedBalancedCut_at_block (q + 1) 0 hn
    rw [hij] at hright
    have hend : balancedCut L ell (a + 1) = L := by
      rw [he, balancedCut_end L ell hℓ hsize]
    rw [hstep] at hend
    rw [hleft, hright, Nat.add_mul, one_mul, show balancedCut L ell 0 = 0 by simp [balancedCut], add_zero]
    split at hend <;> omega

theorem liftedBalancedCut_strictMono (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) :
    StrictMono (liftedBalancedCut L ell) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hx := (liftedBalancedCut_gap hℓ hsize i).1
  omega

theorem liftedBalancedCut_step_bounds (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i k : ℕ) :
    liftedBalancedCut L ell i + k * ell ≤ liftedBalancedCut L ell (i + k) ∧
      liftedBalancedCut L ell (i + k) ≤ liftedBalancedCut L ell i + k * (ell + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg := liftedBalancedCut_gap hℓ hsize (i + k)
    rw [Nat.add_assoc] at hg
    rw [Nat.add_mul, Nat.add_mul, one_mul, one_mul]
    omega

theorem liftedBalancedCut_unbounded (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (x : ℕ) :
    ∃ i, x ≤ liftedBalancedCut L ell i := by
  have h := (liftedBalancedCut_step_bounds hℓ hsize 0 x).1
  rw [liftedBalancedCut_zero, zero_add, zero_add] at h
  exact ⟨x, (Nat.le_mul_of_pos_right _ hℓ).trans h⟩

/-- First cell start at or beyond the lower endpoint of a lifted interval. -/
def firstBalancedCutAt (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (x : ℕ) : ℕ :=
  Nat.find (liftedBalancedCut_unbounded hℓ hsize x)

theorem firstBalancedCutAt_le_iff (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (x i : ℕ) :
    firstBalancedCutAt hℓ hsize x ≤ i ↔ x ≤ liftedBalancedCut L ell i := by
  constructor
  · exact fun h => (Nat.find_spec (liftedBalancedCut_unbounded hℓ hsize x)).trans
      ((liftedBalancedCut_strictMono hℓ hsize).monotone h)
  · exact Nat.find_min' (liftedBalancedCut_unbounded hℓ hsize x)

theorem firstBalancedCutAt_bounds (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (x : ℕ) :
    x ≤ liftedBalancedCut L ell (firstBalancedCutAt hℓ hsize x) ∧
      liftedBalancedCut L ell (firstBalancedCutAt hℓ hsize x) ≤ x + ell := by
  let i := firstBalancedCutAt hℓ hsize x
  have hlo : x ≤ liftedBalancedCut L ell i := Nat.find_spec (liftedBalancedCut_unbounded hℓ hsize x)
  refine ⟨hlo, ?_⟩
  change liftedBalancedCut L ell i ≤ x + ell
  by_cases hi : i = 0
  · rw [hi, liftedBalancedCut_zero]
    exact Nat.zero_le _
  · have he : i - 1 + 1 = i := by omega
    have hl : liftedBalancedCut L ell (i - 1) < x := by
      by_contra! h
      have hh := (firstBalancedCutAt_le_iff hℓ hsize x (i - 1)).mpr h
      change i ≤ i - 1 at hh
      omega
    have hs := (liftedBalancedCut_gap hℓ hsize (i - 1)).2
    rw [he] at hs
    omega

theorem firstBalancedCutAt_mono (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) :
    Monotone (firstBalancedCutAt hℓ hsize) := by
  intro a b hab
  exact (firstBalancedCutAt_le_iff hℓ hsize a _).mpr (hab.trans (firstBalancedCutAt_bounds hℓ hsize b).1)

theorem firstBalancedCutAt_add_period (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (x : ℕ) :
    firstBalancedCutAt hℓ hsize (x + L) = firstBalancedCutAt hℓ hsize x + L / ell := by
  let n := L / ell
  have hc : liftedBalancedCut L ell n = L := by
    simpa only [zero_add, liftedBalancedCut_zero] using liftedBalancedCut_add_period hℓ hsize 0
  have h₁ : firstBalancedCutAt hℓ hsize (x + L) ≤ firstBalancedCutAt hℓ hsize x + n := by
    apply (firstBalancedCutAt_le_iff hℓ hsize (x + L) _).mpr
    rw [liftedBalancedCut_add_period hℓ hsize]
    exact Nat.add_le_add_right (firstBalancedCutAt_bounds hℓ hsize x).1 _
  have hn : n ≤ firstBalancedCutAt hℓ hsize (x + L) := by
    by_contra! h
    have hl := (liftedBalancedCut_strictMono hℓ hsize h).trans_eq hc
    have hu := (firstBalancedCutAt_bounds hℓ hsize (x + L)).1
    omega
  let a := firstBalancedCutAt hℓ hsize (x + L) - n
  have ha : a + n = firstBalancedCutAt hℓ hsize (x + L) := Nat.sub_add_cancel hn
  have hb : x ≤ liftedBalancedCut L ell a := by
    have hh := (firstBalancedCutAt_bounds hℓ hsize (x + L)).1
    rw [← ha, liftedBalancedCut_add_period hℓ hsize] at hh
    omega
  have h₂ := Nat.add_le_add_right ((firstBalancedCutAt_le_iff hℓ hsize x a).mpr hb) n
  exact le_antisymm h₁ (by rwa [ha] at h₂)

/-- Number of cell starts in the closed lifted interval from `lo` to `hi`. -/
def balancedWindowCount (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (lo hi : ℕ) : ℕ :=
  firstBalancedCutAt hℓ hsize (hi + 1) - firstBalancedCutAt hℓ hsize lo

theorem firstBalancedCutAt_add_windowCount (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (lo hi : ℕ)
    (h : lo ≤ hi + 1) :
    firstBalancedCutAt hℓ hsize lo + balancedWindowCount hℓ hsize lo hi =
      firstBalancedCutAt hℓ hsize (hi + 1) := by
  have hl := firstBalancedCutAt_mono hℓ hsize h
  unfold balancedWindowCount
  omega

theorem balancedWindowCount_add_period (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (lo hi : ℕ) :
    balancedWindowCount hℓ hsize (lo + L) (hi + L) = balancedWindowCount hℓ hsize lo hi := by
  unfold balancedWindowCount
  rw [show hi + L + 1 = (hi + 1) + L by omega, firstBalancedCutAt_add_period hℓ hsize,
    firstBalancedCutAt_add_period hℓ hsize, Nat.add_sub_add_right]

/-- In a subwindow, the first index and the last index differ from those
of the enclosing window by an exact integer offset. -/
theorem balancedWindow_subwindow (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (lo hi low high : ℕ)
    (hl : lo ≤ low) (hr : high ≤ hi) (hmid : low ≤ high + 1) :
    let offset := firstBalancedCutAt hℓ hsize low - firstBalancedCutAt hℓ hsize lo
    firstBalancedCutAt hℓ hsize lo + offset = firstBalancedCutAt hℓ hsize low ∧
      offset + balancedWindowCount hℓ hsize low high ≤ balancedWindowCount hℓ hsize lo hi := by
  have h₁ := firstBalancedCutAt_mono hℓ hsize hl
  have h₂ := firstBalancedCutAt_mono hℓ hsize hmid
  have h₃ := firstBalancedCutAt_mono hℓ hsize (Nat.add_le_add_right hr 1)
  dsimp only [balancedWindowCount]
  omega

theorem liftedBalancedCut_in_window_iff (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (lo hi i : ℕ) :
    lo ≤ liftedBalancedCut L ell i ∧ liftedBalancedCut L ell i ≤ hi ↔
      firstBalancedCutAt hℓ hsize lo ≤ i ∧ i < firstBalancedCutAt hℓ hsize (hi + 1) := by
  rw [firstBalancedCutAt_le_iff hℓ hsize lo i, ← not_le,
    firstBalancedCutAt_le_iff hℓ hsize (hi + 1) i, not_le]
  exact and_congr_right (fun _ => Nat.lt_succ_iff.symm)

theorem balancedWindowCount_bounds (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (lo hi : ℕ) (h : lo ≤ hi + 1) :
    let N := balancedWindowCount hℓ hsize lo hi
    hi + 1 ≤ lo + ell + N * (ell + 1) ∧ lo + N * ell ≤ hi + 1 + ell := by
  let a := firstBalancedCutAt hℓ hsize lo
  let b := firstBalancedCutAt hℓ hsize (hi + 1)
  let N := balancedWindowCount hℓ hsize lo hi
  have hab : a + N = b := by
    have hle : a ≤ b := firstBalancedCutAt_mono hℓ hsize h
    change a + (b - a) = b
    omega
  have ha := firstBalancedCutAt_bounds hℓ hsize lo
  have hb := firstBalancedCutAt_bounds hℓ hsize (hi + 1)
  have hc := liftedBalancedCut_step_bounds hℓ hsize a N
  rw [hab] at hc
  change lo ≤ liftedBalancedCut L ell a ∧ liftedBalancedCut L ell a ≤ lo + ell at ha
  change hi + 1 ≤ liftedBalancedCut L ell b ∧ liftedBalancedCut L ell b ≤ hi + 1 + ell at hb
  change hi + 1 ≤ lo + ell + N * (ell + 1) ∧ lo + N * ell ≤ hi + 1 + ell
  omega

theorem balancedWindowCount_le_period (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (lo hi : ℕ) (h : hi < lo + L) :
    balancedWindowCount hℓ hsize lo hi ≤ L / ell := by
  have hindex := firstBalancedCutAt_mono hℓ hsize (show hi + 1 ≤ lo + L by omega)
  rw [firstBalancedCutAt_add_period hℓ hsize lo] at hindex
  unfold balancedWindowCount
  exact Nat.sub_le_iff_le_add.mpr (by simpa only [add_comm] using hindex)

/-- The lifted starts project to the same physical cell starts modulo the
period, even when the chosen window crosses the origin. -/
theorem liftedBalancedCut_project [NeZero L] (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : ℕ) :
    (liftedBalancedCut L ell i : Fin L) = (balancedArc hℓ hsize
      ⟨i % (L / ell), Nat.mod_lt _ (hℓ.trans_le
        ((Nat.le_div_iff_mul_le hℓ).mpr (by simpa only [pow_two] using hsize)))⟩).start := by
  apply Fin.ext
  have hn : 0 < L / ell := hℓ.trans_le ((Nat.le_div_iff_mul_le hℓ).mpr (by simpa only [pow_two] using hsize))
  let j : Fin (L / ell) := ⟨i % (L / ell), Nat.mod_lt _ hn⟩
  have hj : balancedCut L ell (i % (L / ell)) < L :=
    (balancedCut_cell_bounds hℓ hsize j).1.trans_le (balancedCut_cell_bounds hℓ hsize j).2
  rw [Fin.val_natCast, liftedBalancedCut, Nat.mul_comm, Nat.add_comm,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  rfl

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabBalancedCutLifts

-- P1 SOURCE PaperA.SlabCellConditionalVariance block
/-
module

public import PaperA.FiniteProductVariance
public import PaperA.SlabCellProductOrbits

/-! Conditional variance on an actual finite syndrome orbit and comparison
to the native cell Dirichlet forms. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LocalAgreement
open PaperA.FiniteCayleyGap PaperA.FiniteProductVariance

variable {L : ℕ} [NeZero L] {I : Type*} [Fintype I]

/-- Changing a single cell coordinate updates exactly its native move in
the sum of cell increments. -/
theorem sumCellShifts_update_move (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L))
    (x : ∀ i, cellShiftSpace hL (R i)) (i : I) (a : ↥(R i)) :
    sumCellShifts hL R (Function.update x i (x i + cellMove hL (R i) a)) =
      sumCellShifts hL R x + cellMove hL (cellUnionLabels R)
        ⟨a.val, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, a.property⟩⟩ := by
  apply Subtype.ext
  change (sumCellShifts hL R (Function.update x i (x i + cellMove hL (R i) a))).val =
    (sumCellShifts hL R x).val + singleFaceSyndromeDelta hL a.val
  rw [sumCellShifts_val, sumCellShifts_val,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, (Function.update x i (x i + cellMove hL (R i) a) j).val) =
      ∑ j ∈ Finset.univ.erase i, (x j).val :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, Function.update_self]
  change _ + ((x i).val + singleFaceSyndromeDelta hL a.val) = _
  rw [add_assoc]

/-- The native rate of a retained face depends on its own cell syndrome
only, even when the other cell coordinates vary. -/
theorem cellProduct_bohrDrop_eq (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L))
    (E : I → Finset (Check (L := L))) (hE : ∀ i a, a ∈ R i → couplingChecks hL a ⊆ E i)
    (hdis : Pairwise fun i j => Disjoint (E i) (E j)) (base : Syndrome (L := L))
    (x : ∀ i, cellShiftSpace hL (R i)) (i : I) (a : ↥(R i)) (w : ℝ) :
    bohrDrop hL (fun _ => w) (fun _ => w) a.val
      (cellSyndrome hL (cellUnionLabels R) base (sumCellShifts hL R x)) =
    bohrDrop hL (fun _ => w) (fun _ => w) a.val (cellSyndrome hL (R i) base (x i)) := by
  rw [bohrDrop_eq_localCount, bohrDrop_eq_localCount]
  have hc := cellProduct_internal_eq hL R E hE hdis base x i
  have hsub := hE i a.val a.property
  have he (A : Finset (Check (L := L))) :
      A ∩ couplingChecks hL a.val = (A ∩ E i) ∩ couplingChecks hL a.val := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
  unfold localCount
  rw [he, he (syndromeChecks (cellSyndrome hL (R i) base (x i))), hc]

/-- The actual joint cell orbit obeys the variance comparison with a
common finite-cell constant and the original cell Dirichlet forms. -/
theorem nativeCellProduct_variance_le (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L))
    (E : I → Finset (Check (L := L))) (hE : ∀ i a, a ∈ R i → couplingChecks hL a ⊆ E i)
    (hdis : Pairwise fun i j => Disjoint (E i) (E j)) (edgeBound : ℕ)
    (hcard : ∀ i, (E i).card ≤ edgeBound) (base : Syndrome (L := L))
    (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (f : cellShiftSpace hL (cellUnionLabels R) → ℝ) :
    let μ (i : I) := nativeCellGibbs hL (R i) base w
    let Λ := 2 * γ * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * edgeBound))
    Λ * finiteVariance (nativeCellGibbs hL (cellUnionLabels R) base w) f ≤
      ∑ i, finiteMean (productWeight μ) (fun x =>
        nativeCellDirichletForm hL (R i) base w γ
          (fun z => f (sumCellShifts hL R (Function.update x i z)))) := by
  dsimp only
  let μ (i : I) := nativeCellGibbs hL (R i) base w
  let Λ := 2 * γ * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * edgeBound))
  let M := nativeCellGibbs hL (cellUnionLabels R) base w
  let e := cellProductEquiv hL R E hE hdis
  let F (x : ∀ i, cellShiftSpace hL (R i)) := f (sumCellShifts hL R x)
  have hM (x : ∀ i, cellShiftSpace hL (R i)) : M (e x) = productWeight μ x :=
    nativeCellGibbs_eq_product hL R E hE hdis base w x
  have hμ (i : I) : ∑ z, μ i z = 1 := by
    simp only [μ, nativeCellGibbs_eq_boltzmann hL (R i) (E i) (hE i) base w, cellGibbs_sum]
  have hp (i : I) (z : cellShiftSpace hL (R i)) : 0 ≤ μ i z := by
    rw [show μ i z = _ from nativeCellGibbs_eq_boltzmann hL (R i) (E i) (hE i) base w z]
    exact div_nonneg (Real.exp_pos _).le (cellPartition_pos _ _).le
  have hm : finiteMean M f = finiteMean (productWeight μ) F := by
    unfold finiteMean
    rw [← Equiv.sum_comp e.toEquiv (fun z => M z * f z)]
    exact Finset.sum_congr rfl fun x _ => by change M (e x) * F x = _; rw [hM]
  have hv : finiteVariance M f = finiteVariance (productWeight μ) F := by
    unfold finiteVariance
    rw [hm, ← Equiv.sum_comp e.toEquiv (fun z => M z * (f z - finiteMean (productWeight μ) F) ^ 2)]
    exact Finset.sum_congr rfl fun x _ => by change M (e x) * (F x - _) ^ 2 = _; rw [hM]
  change Λ * finiteVariance M f ≤ _
  rw [hv]
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity
  calc
    _ ≤ Λ * ∑ i, finiteMean (productWeight μ)
          (fun x => finiteVariance (μ i) (fun z => F (Function.update x i z))) :=
      mul_le_mul_of_nonneg_left (finiteVariance_le_sum_coordinateVariance μ hμ hp F) hΛ
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      unfold finiteMean
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (nativeCell_gap hL (R i) (E i) (hE i) edgeBound (hcard i) base w γ hw hγ _)
        (Finset.prod_nonneg fun j _ => hp j _)

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCellConditionalVariance

-- P1 SOURCE PaperA.SlabCellFirstStage block
/-
module

public import PaperA.SlabCellSprinkling
public import PaperA.BernoulliPrimitiveCoupling

/-! Retain the two separate first-stage samples in every cell. Local marks
may depend on the base FK clusters and on the sprinkling separately, while
the final physical open-edge event sees their union. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.PauliSlabPotential
open PaperA.LocalAgreement PaperA.ContractibleCell PaperA.FK PaperA.FiniteBadEvents

variable {L k ell : ℕ} [NeZero L]
variable (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
  (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)

local notation "Grid" => GridCell L k ell
local notation "Edges" => gridEdgePart j hk hproper hℓ hsize
local notation "Partition" => gridCheckPartition hL j hk hproper hℓ hsize
local instance stageIndexDecidableEq : DecidableEq (Option Grid) := Classical.decEq _

abbrev GridFirstStagePair (i : Option Grid) :=
  Finset (Edges i) × Finset (Edges i)

/-- The first coordinate is free ordinary FK, and the second is fresh
Bernoulli sprinkling. No external edge is present at this stage. -/
def gridFirstStagePairMass (p₀ σ : ℝ) : (i : Option Grid) → GridFirstStagePair j hk hproper hℓ hsize i → ℝ
  | none, x => emptyEdgeMass x.1 * emptyEdgeMass x.2
  | some i, x =>
    graphLaw (boxGraph hL (slabKind j) (gridCellArcs j hk hproper hℓ hsize i)) (fun _ => p₀) x.1 *
      bernoulliMass σ x.2

omit hL in
def gridFirstStageUnion (i : Option Grid) (x : GridFirstStagePair j hk hproper hℓ hsize i) : Finset (Edges i) :=
  x.1 ∪ x.2

theorem gridFirstStagePairMass_nonneg (p₀ σ : ℝ) (hp : 0 ≤ p₀ ∧ p₀ ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (i : Option Grid) (x : GridFirstStagePair j hk hproper hℓ hsize i) :
    0 ≤ gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ i x := by
  cases i
  · have h (A : Finset (Edges none)) : 0 ≤ emptyEdgeMass A := by unfold emptyEdgeMass; split <;> norm_num
    exact mul_nonneg (h x.1) (h x.2)
  · exact mul_nonneg (graphLaw_nonneg _ (fun _ => hp) _) (bernoulliMass_nonneg hσ.1 hσ.2 _)

theorem gridFirstStagePairMass_sum (p₀ σ : ℝ) (hp : 0 ≤ p₀ ∧ p₀ ≤ 1) (i : Option Grid) :
    ∑ x, gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ i x = 1 := by
  cases i
  · let z : GridFirstStagePair j hk hproper hℓ hsize none := (∅, ∅)
    rw [Finset.sum_eq_single z]
    · simp [gridFirstStagePairMass, z, emptyEdgeMass]
    · intro x _ hx
      simp only [gridFirstStagePairMass]
      by_cases hx₁ : x.1 = ∅
      · have hx₂ : x.2 ≠ ∅ := fun ht => hx (Prod.ext hx₁ ht)
        simp [emptyEdgeMass, hx₂]
      · simp [emptyEdgeMass, hx₁]
    · simp
  · rw [Fintype.sum_prod_type]
    simp [gridFirstStagePairMass, ← Finset.mul_sum, bernoulliMass_sum, graphLaw_sum _ (fun _ => hp)]

theorem gridFirstStagePairMass_union (p₀ σ : ℝ) (i : Option Grid) (ω : Finset (Edges i)) :
    (∑ x, if gridFirstStageUnion j hk hproper hℓ hsize i x = ω then
      gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ i x else 0) =
      gridFirstStageMass hL j hk hproper hℓ hsize p₀ σ i ω := by
  cases i with
  | none =>
    let z : GridFirstStagePair j hk hproper hℓ hsize none := (∅, ∅)
    rw [Finset.sum_eq_single z]
    · have h : gridFirstStageUnion j hk hproper hℓ hsize none z = ∅ := by
        ext a
        change a ∈ ((∅ : Finset (Edges none)) ∪ ∅) ↔ a ∈ (∅ : Finset (Edges none))
        rw [Finset.mem_union, or_self]
      rw [h]
      change (if (∅ : Finset (Edges none)) = ω then emptyEdgeMass z.1 * emptyEdgeMass z.2 else 0) =
        emptyEdgeMass ω
      by_cases hw : ω = ∅
      · subst ω
        simp [z, emptyEdgeMass]
      · simp [emptyEdgeMass, hw, Ne.symm hw]
    · intro x _ hx
      simp only [gridFirstStagePairMass]
      by_cases hx₁ : x.1 = ∅
      · have hx₂ : x.2 ≠ ∅ := fun ht => hx (Prod.ext hx₁ ht)
        simp [emptyEdgeMass, hx₂]
      · simp [emptyEdgeMass, hx₁]
    · simp
  | some i =>
    rw [Fintype.sum_prod_type]
    simp only [gridFirstStageUnion, gridFirstStagePairMass, gridFirstStageMass, sprinkledPoint, bernoulliUnionMass]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases he : gridFirstStageUnion j hk hproper hℓ hsize (some i) (x, y) = ω
    · simp [gridFirstStageUnion] at he
      simp [he]
    · simp [gridFirstStageUnion] at he
      simp [he]

theorem gridFirstStagePairs_event (p₀ σ : ℝ) (P : (∀ i : Option Grid, Finset (Edges i)) → Prop) :
    eventMass (fun x : ∀ i : Option Grid, GridFirstStagePair j hk hproper hℓ hsize i =>
      ∏ i, gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ i (x i))
      (fun x => P (fun i => gridFirstStageUnion j hk hproper hℓ hsize i (x i))) =
      eventMass (fun x : ∀ i : Option Grid, Finset (Edges i) =>
        ∏ i, gridFirstStageMass hL j hk hproper hℓ hsize p₀ σ i (x i)) P := by
  rw [productEvent_pushforward (gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ)
    (gridFirstStageUnion j hk hproper hℓ hsize) P]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : P y
  · simp only [hy, ite_true]
    apply Finset.prod_congr rfl
    intro i _
    refine Eq.trans ?_ (gridFirstStagePairMass_union hL j hk hproper hℓ hsize p₀ σ i (y i))
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : gridFirstStageUnion j hk hproper hℓ hsize i x = y i <;> simp [hx]
  · simp [hy]

/-- A good-cell test can see the full local pair. Its marginal rate is
computed from the actual first-stage pair mass. -/
def gridGoodCellRate (p₀ σ : ℝ)
    (good : (i : Option Grid) → GridFirstStagePair j hk hproper hℓ hsize i → Bool) (i : Option Grid) : ℝ :=
  eventMass (gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ i) (fun x => good i x = true)

theorem gridGoodCellRate_bits_product (p₀ σ : ℝ) (hp : 0 ≤ p₀ ∧ p₀ ≤ 1)
    (good : (i : Option Grid) → GridFirstStagePair j hk hproper hℓ hsize i → Bool) (b : Option Grid → Bool) :
    eventMass (fun x : ∀ i : Option Grid, GridFirstStagePair j hk hproper hℓ hsize i =>
      ∏ i, gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ i (x i))
      (fun x => (fun i => good i (x i)) = b) =
      ∏ i, primitiveSuccessMass (gridGoodCellRate hL j hk hproper hℓ hsize p₀ σ good i) (b i) := by
  rw [productEvent_pushforward (gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ) good (· = b)]
  simp only [eventMass, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Finset.prod_congr rfl
  intro i _
  cases hb : b i
  · have hc := eventMass_compl (gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ i)
      (fun x => good i x = true)
    rw [gridFirstStagePairMass_sum hL j hk hproper hℓ hsize p₀ σ hp i] at hc
    calc
      _ = eventMass (gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ i)
          (fun x => ¬ good i x = true) := by
        unfold eventMass
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : good i x = true <;> simp [hx]
      _ = _ := by
        simp only [primitiveSuccessMass, Bool.false_eq_true, ite_false, gridGoodCellRate]
        linarith
  · rfl

/-- The first-stage mass on the complete array of cell pairs. -/
def gridFirstStageProductMass (p₀ σ : ℝ) (x : ∀ i : Option Grid, GridFirstStagePair j hk hproper hℓ hsize i) : ℝ :=
  ∏ i, gridFirstStagePairMass hL j hk hproper hℓ hsize p₀ σ i (x i)

/-- Thin the good-cell tests while retaining the actual first-stage pair at
each position. The probability of a lower bit is fixed across all cells. -/
def gridGoodCellCoupling (p₀ σ δ : ℝ)
    (good : (i : Option Grid) → GridFirstStagePair j hk hproper hℓ hsize i → Bool)
    (lower : Option Grid → Bool) (x : ∀ i : Option Grid, GridFirstStagePair j hk hproper hℓ hsize i) : ℝ :=
  realizedPrimitiveMass (1 - δ)
    (gridFirstStageProductMass hL j hk hproper hℓ hsize p₀ σ)
    (fun _ => true) (gridGoodCellRate hL j hk hproper hℓ hsize p₀ σ good) (fun x i => good i (x i)) lower x

theorem gridGoodCellCoupling_actual (p₀ σ δ : ℝ)
    (good : (i : Option Grid) → GridFirstStagePair j hk hproper hℓ hsize i → Bool)
    (x : ∀ i : Option Grid, GridFirstStagePair j hk hproper hℓ hsize i) :
    ∑ lower, gridGoodCellCoupling hL j hk hproper hℓ hsize p₀ σ δ good lower x =
      gridFirstStageProductMass hL j hk hproper hℓ hsize p₀ σ x := by
  unfold gridGoodCellCoupling
  exact realizedPrimitiveMass_actual _ _ _ _ _ _

theorem gridGoodCellCoupling_forbidden (p₀ σ δ : ℝ)
    (good : (i : Option Grid) → GridFirstStagePair j hk hproper hℓ hsize i → Bool)
    (lower : Option Grid → Bool) (x : ∀ i : Option Grid, GridFirstStagePair j hk hproper hℓ hsize i)
    (i : Option Grid) (hlower : lower i = true) (hbad : good i (x i) = false) :
    gridGoodCellCoupling hL j hk hproper hℓ hsize p₀ σ δ good lower x = 0 := by
  unfold gridGoodCellCoupling
  exact realizedPrimitiveMass_forbidden _ _ _ _ _ _ _ i rfl hlower hbad

theorem gridGoodCellCoupling_lower (p₀ σ δ : ℝ) (hp : 0 ≤ p₀ ∧ p₀ ≤ 1) (hδ : δ ≤ 1)
    (good : (i : Option Grid) → GridFirstStagePair j hk hproper hℓ hsize i → Bool)
    (hrate : ∀ i, 1 - δ ≤ gridGoodCellRate hL j hk hproper hℓ hsize p₀ σ good i)
    (bad : Finset (Option Grid)) :
    (∑ x, gridGoodCellCoupling hL j hk hproper hℓ hsize p₀ σ δ good (fun i => decide (i ∉ bad)) x) =
      bernoulliMass δ bad := by
  unfold gridGoodCellCoupling
  rw [realizedPrimitiveMass_lower _ _ _ _ _ _ (sub_nonneg.mpr hδ)
    (fun i _ => hrate i) (by exact gridGoodCellRate_bits_product hL j hk hproper hℓ hsize p₀ σ hp good)]
  rw [bernoulliMass, selected]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ bad <;> simp [primitiveSuccessMass, hi]


end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCellFirstStage

-- P1 SOURCE PaperA.SlabCellGlobalVariance block
/-
module

public import PaperA.SlabCellProjection

/-! The cell conditional-variance estimate for the global native form. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LocalAgreement
open PaperA.FiniteCayleyGap PaperA.FiniteProductVariance PaperA.PauliKilledReduction

variable {L : ℕ} [NeZero L] {I : Type*} [Fintype I]

def retainedCellEnergy (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (w γ : ℝ)
    (f : Syndrome (L := L) → ℝ) (s : Syndrome (L := L)) : ℝ :=
  (1 / 2 : ℝ) * ∑ a ∈ R,
    (γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a s))) *
      (f (updateSyndrome hL a s) - f s) ^ 2

private theorem productVariance_le_projected_energy (hL : 5 ≤ L)
    (R : I → Finset (SingleFaceLabel L)) (E : I → Finset (Check (L := L)))
    (hE : ∀ i a, a ∈ R i → couplingChecks hL a ⊆ E i)
    (hdis : Pairwise fun i j => Disjoint (E i) (E j)) (edgeBound : ℕ)
    (hcard : ∀ i, (E i).card ≤ edgeBound) (base : Syndrome (L := L))
    (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (f : Syndrome (L := L) → ℝ) :
    let Λ := 2 * γ * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * edgeBound))
    Λ * finiteVariance (nativeCellGibbs hL (cellUnionLabels R) base w)
        (fun z => f (cellSyndrome hL (cellUnionLabels R) base z)) ≤
      cellOrbitMean hL (cellUnionLabels R) w (fun s => ∑ i, retainedCellEnergy hL (R i) w γ f s) base := by
  let R' := cellUnionLabels R
  let S := cellSyndrome hL R' base
  let M := nativeCellGibbs hL R' base w
  let μ (i : I) := nativeCellGibbs hL (R i) base w
  let e := cellProductEquiv hL R E hE hdis
  let F (i : I) (x : ∀ i, cellShiftSpace hL (R i)) := retainedCellEnergy hL (R i) w γ f (S (e x))
  have hμ (i : I) : ∑ z, μ i z = 1 := nativeCellGibbs_sum hL (R i) w base
  have hD (i : I) (x : ∀ i, cellShiftSpace hL (R i)) :
      nativeCellDirichletForm hL (R i) base w γ
        (fun z => f (S (sumCellShifts hL R (Function.update x i z)))) = coordinateAverage μ i (F i) x := by
    unfold nativeCellDirichletForm coordinateAverage
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    let y := Function.update x i z
    have hy : y i = z := Function.update_self _ _ _
    change (1 / 2 : ℝ) * _ = μ i z * retainedCellEnergy hL (R i) w γ f (S (sumCellShifts hL R y))
    unfold retainedCellEnergy
    rw [mul_left_comm (μ i z) (1 / 2)]
    conv_rhs => rw [Finset.mul_sum, ← Finset.sum_coe_sort]
    apply congrArg (fun t : ℝ => (1 / 2 : ℝ) * t)
    apply Finset.sum_congr rfl
    intro a _
    have hd := cellProduct_bohrDrop_eq hL R E hE hdis base y i a w
    rw [hy] at hd
    rw [hd]
    have hm := sumCellShifts_update_move hL R y i a
    rw [hy] at hm
    have hup : Function.update y i (z + cellMove hL (R i) a) =
        Function.update x i (z + cellMove hL (R i) a) := by simp [y]
    rw [hup] at hm
    have hmove : S (sumCellShifts hL R (Function.update x i (z + cellMove hL (R i) a))) =
        updateSyndrome hL a.val (S (sumCellShifts hL R y)) := by
      unfold S
      rw [hm, cellSyndrome_move]
    change μ i z * _ * (f (S (sumCellShifts hL R
      (Function.update x i (z + cellMove hL (R i) a)))) - f (S (sumCellShifts hL R y)))^2 = _
    rw [hmove]
    ring
  have hcompare := nativeCellProduct_variance_le hL R E hE hdis edgeBound hcard base w γ hw hγ (f ∘ S)
  dsimp only [Function.comp_apply] at hcompare
  refine hcompare.trans_eq ?_
  unfold cellOrbitMean finiteMean
  rw [← Equiv.sum_comp e.toEquiv (fun z => M z * ∑ i, retainedCellEnergy hL (R i) w γ f (S z))]
  simp only [hD]
  change (∑ i, finiteMean (productWeight μ) (coordinateAverage μ i (F i))) =
    ∑ x, M (e x) * ∑ i, F i x
  simp only [finiteMean_coordinateAverage μ hμ]
  simp only [finiteMean, show ∀ x, M (e x) = productWeight μ x from
    nativeCellGibbs_eq_product hL R E hE hdis base w, Finset.mul_sum]
  exact Finset.sum_comm

/-- Appendix U's global conditional-variance bound for any family of
retained face sets whose associated physical check sets are disjoint. -/
theorem syndromeDirichletForm_ge_cellConditionalVariance (hL : 5 ≤ L)
    (R : I → Finset (SingleFaceLabel L)) (E : I → Finset (Check (L := L)))
    (hE : ∀ i a, a ∈ R i → couplingChecks hL a ⊆ E i)
    (hdis : Pairwise fun i j => Disjoint (E i) (E j)) (edgeBound : ℕ)
    (hcard : ∀ i, (E i).card ≤ edgeBound) (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ)
    (f : Syndrome (L := L) → ℝ) :
    let Λ := 2 * γ * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * edgeBound))
    Λ * syndromeWeightedNormSq w (fun s => f s - cellOrbitMean hL (cellUnionLabels R) w f s) ≤
      syndromeDirichletForm hL w γ f := by
  let R' := cellUnionLabels R
  let Λ := 2 * γ * (1 + Real.exp (4 * w))⁻¹ * Real.exp (-(w * edgeBound))
  let W (s : Syndrome (L := L)) := syndromeGibbsWeight (fun _ => w) (fun _ => w) s
  let g (s : Syndrome (L := L)) := ∑ i, retainedCellEnergy hL (R i) w γ f s
  have hW (s : Syndrome (L := L)) : 0 ≤ W s := by
    unfold W syndromeGibbsWeight gibbsWeight
    exact div_nonneg (Real.exp_pos _).le (syndromePartitionFunction_pos _ _).le
  have hlabels : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint R := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a hi hj
    have hcard := couplingChecks_card hL a
    have hn : (couplingChecks hL a).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨χ, hχ⟩ := hn
    exact Finset.disjoint_left.mp (hdis hij) (hE i a hi hχ) (hE j a hj hχ)
  change Λ * _ ≤ _
  rw [← cellOrbitVariance_integral hL R' w f]
  calc
    _ ≤ finiteMean W (cellOrbitMean hL R' w g) := by
      unfold finiteMean
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (productVariance_le_projected_energy hL R E hE hdis edgeBound hcard s w γ hw hγ f) (hW s)
    _ = finiteMean W g := cellOrbitMean_integral hL R' w g
    _ ≤ _ := by
      unfold finiteMean g syndromeDirichletForm
      let aterm (s : Syndrome (L := L)) (a : SingleFaceLabel L) :=
        (γ / (1 + Real.exp (-bohrDrop hL (fun _ => w) (fun _ => w) a s))) *
          (f (updateSyndrome hL a s) - f s) ^ 2
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      simp only [mul_assoc]
      change W s * (∑ i, (1 / 2 : ℝ) * ∑ a ∈ R i, aterm s a) ≤
        (1 / 2 : ℝ) * ∑ a, W s * aterm s a
      rw [← Finset.mul_sum, ← Finset.sum_biUnion hlabels, ← Finset.mul_sum, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (hW s)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => by
        unfold aterm
        positivity)

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCellGlobalVariance

-- P1 SOURCE PaperA.SlabCellPartition block
/-
module

public import PaperA.SlabCellGap
public import PaperA.SlabCellGlobalVariance
public import PaperA.SlabCellCoercivity

/-! The balanced, non-wrapping cell partition of Appendix U and its
conditional-variance bound on the actual native syndrome graph. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliSlabPotential PaperA.PauliSlabFilling PaperA.PauliSlabScan
open PaperA.PauliSlabGibbs
open PaperA.SlabNetworkFilms.ScanMesh PaperA.LocalAgreement PaperA.PauliKilledReduction
open PaperA.FiniteCayleyGap

variable {L k ell : ℕ} [NeZero L]

/-- Boundary after i cells, with the longer intervals first. -/
def balancedCut (L ell i : ℕ) : ℕ := i * ell + min i (L % ell)

theorem balancedCut_succ (L ell i : ℕ) :
    balancedCut L ell (i + 1) = balancedCut L ell i + ell + if i < L % ell then 1 else 0 := by
  by_cases hi : i < L % ell
  · simp only [balancedCut, Nat.min_eq_left hi.le, Nat.min_eq_left (Nat.succ_le_of_lt hi),
      Nat.add_mul, one_mul, ite_eq_left hi]
    omega
  · have h : L % ell ≤ i := Nat.le_of_not_gt hi
    simp only [balancedCut, Nat.min_eq_right h, Nat.min_eq_right (h.trans (Nat.le_succ i)),
      Nat.add_mul, one_mul, ite_eq_right hi]
    omega

theorem balancedCut_strictMono (L ell : ℕ) (hℓ : 0 < ell) : StrictMono (balancedCut L ell) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [balancedCut_succ]
  omega

theorem balancedCut_end (L ell : ℕ) (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) :
    balancedCut L ell (L / ell) = L := by
  have hl : ell ≤ L / ell := (Nat.le_div_iff_mul_le hℓ).2 (by simpa only [pow_two] using hsize)
  have hr : L % ell ≤ L / ell := (Nat.mod_lt _ hℓ).le.trans hl
  rw [balancedCut, Nat.min_eq_right hr, Nat.mul_comm, Nat.add_comm]
  exact Nat.mod_add_div _ _

omit [NeZero L] in
theorem balancedCut_cell_bounds (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : Fin (L / ell)) :
    balancedCut L ell i.val < balancedCut L ell (i.val + 1) ∧ balancedCut L ell (i.val + 1) ≤ L := by
  have hm := balancedCut_strictMono L ell hℓ
  constructor
  · exact hm (Nat.lt_succ_self _)
  · exact (hm.monotone (Nat.succ_le_of_lt i.isLt)).trans_eq (balancedCut_end L ell hℓ hsize)

/-- The local interval uses only vertices strictly below the next cut. -/
def balancedArc (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : Fin (L / ell)) : Arc L :=
  let hb := balancedCut_cell_bounds hℓ hsize i
  ⟨⟨balancedCut L ell i.val, hb.1.trans_le hb.2⟩,
    balancedCut L ell (i.val + 1) - balancedCut L ell i.val - 1, by omega⟩

omit [NeZero L] in
theorem balancedArc_width (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : Fin (L / ell)) :
    (balancedArc hℓ hsize i).width + 1 = ell + if i.val < L % ell then 1 else 0 := by
  change balancedCut L ell (i.val + 1) - balancedCut L ell i.val - 1 + 1 = _
  rw [balancedCut_succ]
  omega

private theorem arc_contains_iff_of_no_wrap (A : Arc L) (hA : A.start.val + A.width < L) (x : Fin L) :
    A.contains x ↔ A.start.val ≤ x.val ∧ x.val ≤ A.start.val + A.width := by
  let a := A.start
  let d := (x - a).val
  change d ≤ A.width ↔ a.val ≤ x.val ∧ x.val ≤ a.val + A.width
  constructor
  · intro h
    have hd : d < L := by omega
    have hd' : ((d : ℕ) : Fin L).val = d := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hd]
    have he : a + (d : Fin L) = x := by simp [d]
    have hx : x.val = a.val + d := by
      rw [← he, Fin.val_add_eq_of_add_lt (by rw [hd']; omega), hd']
    omega
  · intro hx
    have he : L - a.val + x.val = L + (x.val - a.val) := by omega
    change (x - a).val ≤ A.width
    rw [Fin.val_sub, he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : x.val - a.val < L)]
    omega

theorem balancedArc_contains_iff (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : Fin (L / ell)) (x : Fin L) :
    (balancedArc hℓ hsize i).contains x ↔
      balancedCut L ell i.val ≤ x.val ∧ x.val < balancedCut L ell (i.val + 1) := by
  have hb := balancedCut_cell_bounds hℓ hsize i
  have he : (balancedArc hℓ hsize i).start.val + (balancedArc hℓ hsize i).width + 1 =
      balancedCut L ell (i.val + 1) := by
    change balancedCut L ell i.val + (balancedCut L ell (i.val + 1) - balancedCut L ell i.val - 1) + 1 = _
    omega
  rw [arc_contains_iff_of_no_wrap _ (by omega)]
  change balancedCut L ell i.val ≤ x.val ∧ _ ↔ _
  omega

theorem balancedArc_eq_of_contains (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) {i j : Fin (L / ell)} {x : Fin L}
    (hi : (balancedArc hℓ hsize i).contains x) (hj : (balancedArc hℓ hsize j).contains x) : i = j := by
  have hi' := (balancedArc_contains_iff hℓ hsize i x).1 hi
  have hj' := (balancedArc_contains_iff hℓ hsize j x).1 hj
  have hm := (balancedCut_strictMono L ell hℓ).monotone
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hc : balancedCut L ell (i.val + 1) ≤ balancedCut L ell j.val := hm (Nat.succ_le_of_lt h)
    exact False.elim (not_le_of_gt hi'.2 (hc.trans hj'.1))
  · exact h
  · have hc : balancedCut L ell (j.val + 1) ≤ balancedCut L ell i.val := hm (Nat.succ_le_of_lt h)
    exact False.elim (not_le_of_gt hj'.2 (hc.trans hi'.1))

/-- Every vertex belongs to exactly one cell in the tangent partition. -/
theorem existsUnique_balancedArc_contains (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (x : Fin L) :
    ∃! i : Fin (L / ell), (balancedArc hℓ hsize i).contains x := by
  have hp : ∃ n : ℕ, x.val < balancedCut L ell n :=
    ⟨L / ell, by rw [balancedCut_end L ell hℓ hsize]; exact x.isLt⟩
  let n := Nat.find hp
  have hn : x.val < balancedCut L ell n := Nat.find_spec hp
  have hn₀ : 0 < n := by
    by_contra! h
    simp [show n = 0 by omega, balancedCut] at hn
  have hnm : n ≤ L / ell := Nat.find_min' hp (by rw [balancedCut_end L ell hℓ hsize]; exact x.isLt)
  let i : Fin (L / ell) := ⟨n - 1, by omega⟩
  have hi : (balancedArc hℓ hsize i).contains x := by
    apply (balancedArc_contains_iff hℓ hsize i x).2
    have hlo := Nat.find_min hp (show i.val < n by change n - 1 < n; omega)
    refine ⟨le_of_not_gt hlo, ?_⟩
    rwa [show i.val + 1 = n by change n - 1 + 1 = n; omega]
  exact ⟨i, hi, fun _ hj => balancedArc_eq_of_contains hℓ hsize hj hi⟩

/-- The closing periodic bond is a seam, since its endpoints lie in
different balanced intervals. -/
theorem balancedArc_excludes_closing_bond (hℓ : 2 ≤ ell) (hsize : ell ^ 2 ≤ L)
    (i : Fin (L / ell)) (last : Fin L) (hlast : last.val = L - 1) :
    ¬ ((balancedArc (by omega : 0 < ell) hsize i).contains 0 ∧
      (balancedArc (by omega : 0 < ell) hsize i).contains last) := by
  have hpos : 0 < ell := by omega
  have hm : ell ≤ L / ell := (Nat.le_div_iff_mul_le hpos).2 (by simpa only [pow_two] using hsize)
  have hcut := balancedCut_strictMono L ell hpos
  have hfirst : balancedCut L ell 1 < L :=
    (hcut (by omega : 1 < L / ell)).trans_eq (balancedCut_end L ell hpos hsize)
  rintro ⟨h₀, h₁⟩
  have hzero := ((balancedArc_contains_iff hpos hsize i 0).1 h₀).1
  have hi : i.val = 0 := by
    by_contra hi
    have h : balancedCut L ell 0 < balancedCut L ell i.val := hcut (Nat.pos_of_ne_zero hi)
    rw [show balancedCut L ell 0 = 0 by simp [balancedCut]] at h
    change balancedCut L ell i.val ≤ 0 at hzero
    exact (not_le_of_gt h) hzero
  have hx := ((balancedArc_contains_iff hpos hsize i last).1 h₁).2
  rw [hlast, hi, Nat.zero_add] at hx
  omega

abbrev GridCell (L k ell : ℕ) := SlabBlock L k × Fin (L / ell) × Fin (L / ell)

/-- Use the balanced intervals along the two tangent axes and the original
physical packing along the two normal axes. -/
def gridCellArcs (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : GridCell L k ell) : Axis → Arc L :=
  slabCellArcs j (balancedArc hℓ hsize i.2.1) (balancedArc hℓ hsize i.2.2)
    (slabScanArcs i.1 hk hproper)

omit [NeZero L] in
theorem gridCellArcs_frame (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : GridCell L k ell) (a : Axis) :
    gridCellArcs j hk hproper hℓ hsize i (slabAxisFrame j a) =
      box (balancedArc hℓ hsize i.2.1) (balancedArc hℓ hsize i.2.2) (slabScanArcs i.1 hk hproper) a := by
  simp [gridCellArcs, slabCellArcs]

omit [NeZero L] in
/-- Each interval uses fewer than L vertices, so its physical cell can use
the contractible-box chart. -/
theorem gridCellArcs_proper (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : GridCell L k ell) (b : Axis) :
    (gridCellArcs j hk hproper hℓ hsize i b).width + 1 < L := by
  have hsmall : ell + 1 < L := by
    by_cases h : ell ≤ 2
    · omega
    · have hquad : 2 * ell ≤ ell ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right ell (by omega)
      omega
  have hwidth (u : Fin (L / ell)) : (balancedArc hℓ hsize u).width + 1 < L := by
    rw [balancedArc_width]
    split <;> omega
  have htrans (t : Fin 2) : (slabScanArcs i.1 hk hproper t).width + 1 < L := by
    rw [slabScanArcs_width]
    omega
  obtain ⟨a, rfl⟩ := (slabAxisFrame j).surjective b
  rw [gridCellArcs_frame]
  fin_cases a
  · exact hwidth i.2.1
  · exact hwidth i.2.2
  · exact htrans 0
  · exact htrans 1

private theorem blockArc_contains_iff_inBlock (hk : 0 < k) (hproper : k < L)
    (b : Fin (L / k)) (x : Fin L) :
    (blockArc b hk hproper).contains x ↔ inBlock k b x := by
  have hend : (b.val + 1) * k ≤ L :=
    (Nat.mul_le_mul_right k (Nat.succ_le_of_lt b.isLt)).trans (Nat.div_mul_le_self L k)
  have hnowrap : (blockArc b hk hproper).start.val + (blockArc b hk hproper).width < L := by
    change b.val * k + (k - 1) < L
    rw [Nat.add_mul, one_mul] at hend
    omega
  rw [arc_contains_iff_of_no_wrap _ hnowrap]
  change b.val * k ≤ x.val ∧ x.val ≤ b.val * k + (k - 1) ↔
    b.val * k ≤ x.val ∧ x.val < (b.val + 1) * k
  rw [Nat.add_mul, one_mul]
  omega

omit [NeZero L] in
theorem gridCellArcs_transverse (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : GridCell L k ell) (t : Fin 2) :
    gridCellArcs j hk hproper hℓ hsize i (transverseAxis (tangentDirection j) t) =
      blockArc (i.1 t) hk hproper := by
  rw [← slabAxisFrame_transverse, gridCellArcs_frame]
  fin_cases t <;> rfl

/-- A vertex lies in at most one grid cell in the given slab direction. -/
theorem gridCell_eq_of_shared_vertex (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) {i l : GridCell L k ell} (x : Vertex L)
    (hi : ∀ a, (gridCellArcs j hk hproper hℓ hsize i a).contains (x a))
    (hl : ∀ a, (gridCellArcs j hk hproper hℓ hsize l a).contains (x a)) : i = l := by
  apply Prod.ext
  · funext t
    let a := transverseAxis (tangentDirection j) t
    have h₁ : inBlock k (i.1 t) (x a) := (blockArc_contains_iff_inBlock hk hproper _ _).1 (by
      simpa only [a, gridCellArcs_transverse] using hi a)
    have h₂ : inBlock k (l.1 t) (x a) := (blockArc_contains_iff_inBlock hk hproper _ _).1 (by
      simpa only [a, gridCellArcs_transverse] using hl a)
    apply Fin.ext
    rcases lt_trichotomy (i.1 t).val (l.1 t).val with h | h | h
    · exact False.elim (not_le_of_gt h₁.2
        ((Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)).trans h₂.1))
    · exact h
    · exact False.elim (not_le_of_gt h₂.2
        ((Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)).trans h₁.1))
  · apply Prod.ext
    · have h₁ := hi (slabAxisFrame j 0)
      have h₂ := hl (slabAxisFrame j 0)
      rw [gridCellArcs_frame] at h₁ h₂
      exact balancedArc_eq_of_contains hℓ hsize h₁ h₂
    · have h₁ := hi (slabAxisFrame j 1)
      have h₂ := hl (slabAxisFrame j 1)
      rw [gridCellArcs_frame] at h₁ h₂
      exact balancedArc_eq_of_contains hℓ hsize h₁ h₂

/-- The cells of a packed slab cover its vertices with no overlaps. -/
theorem existsUnique_gridCell_of_slabVertex (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (B : SlabBlock L k) (x : Vertex L)
    (hx : ∀ t, inBlock k (B t) (x (transverseAxis (tangentDirection j) t))) :
    ∃! i : GridCell L k ell, i.1 = B ∧
      ∀ a, (gridCellArcs j hk hproper hℓ hsize i a).contains (x a) := by
  obtain ⟨u, hu, _⟩ := existsUnique_balancedArc_contains hℓ hsize (x (slabAxisFrame j 0))
  obtain ⟨v, hv, _⟩ := existsUnique_balancedArc_contains hℓ hsize (x (slabAxisFrame j 1))
  let i : GridCell L k ell := (B, u, v)
  have hi (a : Axis) : (gridCellArcs j hk hproper hℓ hsize i a).contains (x a) := by
    obtain ⟨b, rfl⟩ := (slabAxisFrame j).surjective a
    fin_cases b
    · rw [gridCellArcs_frame]
      exact hu
    · rw [gridCellArcs_frame]
      exact hv
    · have h := (blockArc_contains_iff_inBlock hk hproper _ _).2 (hx 0)
      rw [← slabAxisFrame_transverse] at h
      rw [gridCellArcs_frame]
      exact h
    · have h := (blockArc_contains_iff_inBlock hk hproper _ _).2 (hx 1)
      rw [← slabAxisFrame_transverse] at h
      rw [gridCellArcs_frame]
      exact h
  exact ⟨i, ⟨rfl, hi⟩, fun _ hj => gridCell_eq_of_shared_vertex j hk hproper hℓ hsize x hj.2 hi⟩

def gridCellLabels (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : GridCell L k ell) : Finset (SingleFaceLabel L) :=
  cellLabels hL (slabKind j) (gridCellArcs j hk hproper hℓ hsize i)

def gridCellChecks (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : GridCell L k ell) : Finset (Check (L := L)) :=
  cellChecks (slabKind j) (gridCellArcs j hk hproper hℓ hsize i)

private theorem shapeInSlab_of_shapeInGridCell (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : GridCell L k ell) {s : Shape (Fin L)}
    (hf : shapeInCell (gridCellArcs j hk hproper hℓ hsize i) s) : shapeInSlab k j i.1 s := by
  intro t
  have h := hf (transverseAxis (tangentDirection j) t)
  rw [gridCellArcs_transverse] at h
  exact ⟨(blockArc_contains_iff_inBlock hk hproper _ _).1 h.1,
    (blockArc_contains_iff_inBlock hk hproper _ _).1 h.2⟩

theorem gridCellLabels_subset_slabLabels (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k)
    (hproper : k < L) (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : GridCell L k ell) :
    gridCellLabels hL j hk hproper hℓ hsize i ⊆ slabLabels hL k j i.1 := by
  intro a ha
  obtain ⟨hj, hf⟩ := (Finset.mem_filter.mp ha).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, shapeInSlab_of_shapeInGridCell j hk hproper hℓ hsize i hf⟩

theorem gridCellChecks_subset_slabChecks (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : GridCell L k ell) :
    gridCellChecks j hk hproper hℓ hsize i ⊆ slabChecks k j i.1 := by
  intro c hc
  have h := (Finset.mem_filter.mp hc).2
  cases c <;> apply Finset.mem_filter.mpr
  all_goals
    exact ⟨Finset.mem_univ _, h.1, h.2.1, shapeInSlab_of_shapeInGridCell j hk hproper hℓ hsize i h.2.2⟩

theorem gridCellChecks_disjoint (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) :
    Pairwise fun i l : GridCell L k ell =>
      Disjoint (gridCellChecks j hk hproper hℓ hsize i) (gridCellChecks j hk hproper hℓ hsize l) := by
  intro i l hil
  apply Finset.disjoint_left.mpr
  intro c hi hl
  have h₁ := (Finset.mem_filter.mp hi).2
  have h₂ := (Finset.mem_filter.mp hl).2
  cases c <;> rename_i e
  all_goals
    exact hil (gridCell_eq_of_shared_vertex j hk hproper hℓ hsize
      (fun a => (e.shape a).1) (fun a => (h₁.2.2 a).1) (fun a => (h₂.2.2 a).1))

theorem gridCellLabels_disjoint (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) :
    Pairwise fun i l : GridCell L k ell =>
      Disjoint (gridCellLabels hL j hk hproper hℓ hsize i) (gridCellLabels hL j hk hproper hℓ hsize l) := by
  intro i l hil
  apply Finset.disjoint_left.mpr
  intro a hi hl
  have h₁ := (Finset.mem_filter.mp hi).2.2
  have h₂ := (Finset.mem_filter.mp hl).2.2
  exact hil (gridCell_eq_of_shared_vertex j hk hproper hℓ hsize
    (fun b => ((labelSectorFace hL a).shape b).1) (fun b => (h₁ b).1) (fun b => (h₂ b).1))

/-- Checks outside all cell interiors, including seam checks, retain their
syndrome value throughout the joint orbit. -/
theorem gridOrbit_checkCoefficient_eq (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (s : Syndrome (L := L)) (χ : Check (L := L))
    (hχ : ∀ i, χ ∉ gridCellChecks j hk hproper hℓ hsize i)
    (x : cellShiftSpace hL (cellUnionLabels (gridCellLabels hL j hk hproper hℓ hsize))) :
    checkCoefficient χ (cellSyndrome hL _ s x).val = checkCoefficient χ s.val := by
  let R := cellUnionLabels (gridCellLabels hL j hk hproper hℓ hsize)
  let E := Finset.univ.biUnion (gridCellChecks j hk hproper hℓ hsize)
  have hRE (a : SingleFaceLabel L) (ha : a ∈ R) : couplingChecks hL a ⊆ E := by
    obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
    intro b hb
    exact Finset.mem_biUnion.mpr ⟨i, hi, couplingChecks_subset_cellChecks hL _ _ hai hb⟩
  have hχE : χ ∉ E := by
    intro hc
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
    exact hχ i hi
  change checkCoefficient χ (s.val + x.val) = _
  rw [map_add, cellShift_checkCoefficient_zero hL R E hRE x χ hχE, add_zero]

theorem gridCellChecks_card_le (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : GridCell L k ell) :
    (gridCellChecks j hk hproper hℓ hsize i).card ≤ 4 * (ell + 1)^2 * k^2 := by
  have h (u : Fin (L / ell)) : (balancedArc hℓ hsize u).width ≤ ell := by
    have hW := balancedArc_width hℓ hsize u
    split at hW <;> omega
  exact slabCell_edgeBound hL j ell _ _ _ (h i.2.1) (h i.2.2) (slabScanArcs_width i.1 hk hproper)

def gridOrbitMean (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (w : ℝ) (f : Syndrome (L := L) → ℝ) :
    Syndrome (L := L) → ℝ :=
  cellOrbitMean hL (cellUnionLabels (gridCellLabels hL j hk hproper hℓ hsize)) w f

/-- The conditional expectation on the balanced partition uses the product
of its true affine-cell Gibbs laws. -/
theorem gridOrbitMean_eq_product (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (w : ℝ) (f : Syndrome (L := L) → ℝ)
    (s : Syndrome (L := L)) :
    let R := gridCellLabels hL j hk hproper hℓ hsize
    gridOrbitMean hL j hk hproper hℓ hsize w f s =
      ∑ x : (i : GridCell L k ell) → cellShiftSpace hL (R i),
        (∏ i, nativeCellGibbs hL (R i) s w (x i)) *
          f (cellSyndrome hL (cellUnionLabels R) s (sumCellShifts hL R x)) := by
  let R := gridCellLabels hL j hk hproper hℓ hsize
  let E := gridCellChecks j hk hproper hℓ hsize
  have hE (i : GridCell L k ell) (a : SingleFaceLabel L) (ha : a ∈ R i) :
      couplingChecks hL a ⊆ E i := couplingChecks_subset_cellChecks hL _ _ ha
  have hdis := gridCellChecks_disjoint j hk hproper hℓ hsize
  let e := (cellProductEquiv hL R E hE hdis).toEquiv
  unfold gridOrbitMean cellOrbitMean finiteMean
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  change nativeCellGibbs hL (cellUnionLabels R) s w (sumCellShifts hL R x) * _ = _
  rw [nativeCellGibbs_eq_product hL R E hE hdis]
  rfl

/-- A uniform lower bound after projection in each physical slab passes to
the original slab-averaged potential with the paper's normalization. -/
theorem gridOrbitMean_averagedSlabPotential_ge (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k)
    (hproper : k < L) (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w ρ : ℝ)
    (hslab : ∀ B s, ρ ≤ gridOrbitMean hL j hk hproper hℓ hsize w
      (physicalSlabPotential hL hk hproper r hr hmesh w j B) s)
    (s : Syndrome (L := L)) :
    ρ ≤ gridOrbitMean hL j hk hproper hℓ hsize w
      (physicalAveragedSlabPotential hL hk hproper r hr hmesh w j) s := by
  let R := cellUnionLabels (gridCellLabels hL j hk hproper hℓ hsize)
  let P := gridOrbitMean hL j hk hproper hℓ hsize w
  let f := physicalSlabPotential hL hk hproper r hr hmesh w j
  let q : ℝ := ((L / k : ℕ) : ℝ) ^ 2
  have hq : 0 < q := by
    have hn : 0 < L / k := Nat.div_pos hproper.le hk
    positivity
  have havg : P (physicalAveragedSlabPotential hL hk hproper r hr hmesh w j) s =
      q⁻¹ * ∑ B, P (f B) s := by
    let μ := nativeCellGibbs hL R s w
    let y := cellSyndrome hL R s
    change (∑ x, μ x * (q⁻¹ * ∑ B, f B (y x))) = _
    calc
      _ = q⁻¹ * ∑ x, ∑ B, μ x * f B (y x) := by
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_left_comm, Finset.mul_sum]
      _ = _ := by rw [Finset.sum_comm]; rfl
  change ρ ≤ P (physicalAveragedSlabPotential hL hk hproper r hr hmesh w j) s
  rw [havg]
  calc
    ρ = q⁻¹ * ∑ _ : SlabBlock L k, ρ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, slabBlock_card, Nat.cast_pow]
      change ρ = q⁻¹ * (q * ρ)
      rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun B _ => hslab B s)) (inv_nonneg.mpr hq.le)

/-- Appendix U's conditional-variance estimate for its constructed balanced
physical cell partition, including the original heat-bath scale. -/
theorem syndromeDirichletForm_ge_gridVariance (hL : 5 ≤ L) (j : SlabDirection)
    (hk : 0 < k) (hproper : k < L) (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (f : Syndrome (L := L) → ℝ) :
    let edgeBound : ℕ := 4 * (ell + 1)^2 * k^2
    (2 * γ * (1 + Real.exp (4*w))⁻¹ * Real.exp (-(w * (edgeBound : ℝ)))) *
        syndromeWeightedNormSq w (fun s => f s - gridOrbitMean hL j hk hproper hℓ hsize w f s) ≤
      syndromeDirichletForm hL w γ f :=
  syndromeDirichletForm_ge_cellConditionalVariance hL (gridCellLabels hL j hk hproper hℓ hsize)
    (gridCellChecks j hk hproper hℓ hsize)
    (fun _ _ ha => couplingChecks_subset_cellChecks hL _ _ ha)
    (gridCellChecks_disjoint j hk hproper hℓ hsize) _
    (gridCellChecks_card_le hL j hk hproper hℓ hsize) w γ hw hγ f

/-- In the killed form, integrating a potential against the square of a
grid-orbit conditional mean is the same as first projecting the potential. -/
theorem syndromePotentialForm_gridOrbit (hL : 5 ≤ L) (j : SlabDirection)
    (hk : 0 < k) (hproper : k < L) (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (w : ℝ) (g v : Syndrome (L := L) → ℝ) :
    let m := gridOrbitMean hL j hk hproper hℓ hsize w g
    syndromePotentialForm w v m =
      syndromePotentialForm w (gridOrbitMean hL j hk hproper hℓ hsize w v) m := by
  let R := cellUnionLabels (gridCellLabels hL j hk hproper hℓ hsize)
  let P := cellOrbitMean hL R w
  let m := P g
  let W := syndromeGibbsWeight (L := L) (fun _ => w) (fun _ => w)
  have hp (s : Syndrome (L := L)) :
      P (fun z => v z * (m z)^2) s = P v s * (m s)^2 := by
    change (∑ x, nativeCellGibbs hL R s w x * (v (cellSyndrome hL R s x) *
      (m (cellSyndrome hL R s x))^2)) = (∑ x, nativeCellGibbs hL R s w x * v (cellSyndrome hL R s x)) * (m s)^2
    have hm (x : cellShiftSpace hL R) : m (cellSyndrome hL R s x) = m s :=
      cellOrbitMean_invariant hL R w g s x
    simp only [hm, ← mul_assoc, ← Finset.sum_mul]
  change syndromePotentialForm w v m = syndromePotentialForm w (P v) m
  calc
    _ = finiteMean W (fun s => v s * (m s)^2) := by
      simp only [syndromePotentialForm, finiteMean, W, mul_assoc]
    _ = finiteMean W (P (fun s => v s * (m s)^2)) := (cellOrbitMean_integral hL R w _).symm
    _ = _ := by simp only [finiteMean, hp, syndromePotentialForm, W, mul_assoc]

/-- The polynomial killed-form comparison on the concrete physical cell
partition. Its remaining input is the pointwise projected-potential bound. -/
theorem syndromeKilled_polynomial_of_gridProjectedPotential
    (hL : 5 ≤ L) (hk : 2 ≤ k) (hwidth : 2 * k ≤ L) (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (r : ℕ) (hr : 20 ≤ r) (hmesh : 6 * r < L)
    (w c γ ρ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (hρ₀ : (1 / 2 : ℝ) ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hrlog : (r : ℝ) ≤ (4 / c) * Real.log (L : ℝ) + 1)
    (j : SlabDirection) (g : Syndrome (L := L) → ℝ)
    (hpotential : ∀ s, ρ ≤ gridOrbitMean hL j (by omega : 0 < k) (by omega : k < L)
      hℓ hsize w (physicalAveragedSlabPotential hL (by omega : 0 < k) (by omega : k < L)
        r (by omega : 0 < r) hmesh w j) s) :
    let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
    (γ / (A * (L : ℝ) ^ filmGammaExponent k w c)) * syndromeWeightedNormSq w g ≤
      syndromeDirichletForm hL w γ g + filmGamma L k r w γ * syndromePotentialForm w
        (physicalAveragedSlabPotential hL (by omega : 0 < k) (by omega : k < L)
          r (by omega : 0 < r) hmesh w j) g := by
  let v := physicalAveragedSlabPotential hL (by omega : 0 < k) (by omega : k < L)
    r (by omega : 0 < r) hmesh w j
  let P := gridOrbitMean hL j (by omega : 0 < k) (by omega : k < L) hℓ hsize w
  let m := P g
  have hv : ρ * syndromeWeightedNormSq w m ≤ syndromePotentialForm w v m := by
    rw [syndromePotentialForm_gridOrbit hL j (by omega : 0 < k) (by omega : k < L) hℓ hsize w g v]
    unfold syndromeWeightedNormSq syndromePotentialForm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    let ν := syndromeGibbsWeight (fun _ => w) (fun _ => w) s
    have hν : 0 ≤ ν := (syndromeGibbsLaw (fun _ => w) (fun _ => w)).weight_nonneg s
    change ρ * (ν * (m s)^2) ≤ (ν * P v s) * (m s)^2
    rw [← mul_assoc, mul_comm ρ ν]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpotential s) hν) (sq_nonneg _)
  exact syndromeKilled_polynomial_of_cellEstimates hL hk hwidth r hr hmesh w c γ ρ hw hγ hρ₀ hρ₁ hrlog _
    j g m (cellOrbitMean_weightedNormSq_split hL _ w g) hv
    (syndromeDirichletForm_ge_gridVariance hL j (by omega) (by omega) hℓ hsize w γ hw hγ g)

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCellPartition

-- P1 SOURCE PaperA.SlabCellProductOrbits block
/-
module

public import PaperA.NativeCellGap

/-! Disjoint active edge sets give exact product coordinates and a product
conditional Gibbs measure on each affine orbit of the retained cell moves. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LocalAgreement
open PaperA.FiniteCayleyGap

variable {L : ℕ} [NeZero L] {I : Type*} [Fintype I]

def cellUnionLabels (R : I → Finset (SingleFaceLabel L)) : Finset (SingleFaceLabel L) :=
  Finset.univ.biUnion R

theorem cellShiftSpace_mono (hL : 5 ≤ L) {R R' : Finset (SingleFaceLabel L)} (h : R ⊆ R') :
    cellShiftSpace hL R ≤ cellShiftSpace hL R' := by
  apply Submodule.span_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a.val, h a.property⟩, rfl⟩

theorem cellShiftSpace_le_union (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L)) (i : I) :
    cellShiftSpace hL (R i) ≤ cellShiftSpace hL (cellUnionLabels R) :=
  cellShiftSpace_mono hL (fun _ ha => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩)

/-- Canonical sum of the increments from the distinct cells. -/
def sumCellShifts (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L)) :
    ((i : I) → cellShiftSpace hL (R i)) →ₗ[ZMod 2] cellShiftSpace hL (cellUnionLabels R) :=
  ∑ i, ((cellShiftSpace hL (R i)).inclusion (cellShiftSpace_le_union hL R i)).comp (LinearMap.proj i)

theorem sumCellShifts_val (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L))
    (x : (i : I) → cellShiftSpace hL (R i)) :
    (sumCellShifts hL R x).val = ∑ i, (x i).val := by
  unfold sumCellShifts
  rw [LinearMap.sum_apply]
  change ((cellShiftSpace hL (cellUnionLabels R)).subtype) (∑ i,
    ((cellShiftSpace hL (R i)).inclusion (cellShiftSpace_le_union hL R i)) (x i)) = _
  rw [map_sum]
  rfl

theorem sumCellShifts_surjective (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L)) :
    Function.Surjective (sumCellShifts hL R) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← cellMove_spans hL (cellUnionLabels R)]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  obtain ⟨i, _, ha⟩ := Finset.mem_biUnion.mp a.property
  let x := Function.update (fun j => (0 : cellShiftSpace hL (R j))) i (cellMove hL (R i) ⟨a.val, ha⟩)
  refine ⟨x, Subtype.ext ?_⟩
  rw [sumCellShifts_val, Finset.sum_eq_single i]
  · simp [x, cellMove]
  · intro j _ hj
    simp [x, Function.update_of_ne hj]
  · simp

theorem sumCellShifts_check (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L))
    (E : I → Finset (Check (L := L))) (hE : ∀ i a, a ∈ R i → couplingChecks hL a ⊆ E i)
    (hdis : Pairwise fun i j => Disjoint (E i) (E j))
    (x : (i : I) → cellShiftSpace hL (R i)) (i : I) {χ : Check (L := L)} (hχ : χ ∈ E i) :
    checkCoefficient χ (sumCellShifts hL R x).val = checkCoefficient χ (x i).val := by
  rw [sumCellShifts_val, map_sum, Finset.sum_eq_single i]
  · intro j _ hj
    exact cellShift_checkCoefficient_zero hL (R j) (E j) (hE j) (x j) χ
      (fun h => Finset.disjoint_left.mp (hdis hj) h hχ)
  · simp

theorem sumCellShifts_injective (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L))
    (E : I → Finset (Check (L := L))) (hE : ∀ i a, a ∈ R i → couplingChecks hL a ⊆ E i)
    (hdis : Pairwise fun i j => Disjoint (E i) (E j)) :
    Function.Injective (sumCellShifts hL R) := by
  intro x y he
  funext i
  have hc (χ : Check (L := L)) : checkCoefficient χ (x i).val = checkCoefficient χ (y i).val := by
    by_cases hχ : χ ∈ E i
    · rw [← sumCellShifts_check hL R E hE hdis x i hχ,
        ← sumCellShifts_check hL R E hE hdis y i hχ, he]
    · rw [cellShift_checkCoefficient_zero hL _ _ (hE i) _ _ hχ,
        cellShift_checkCoefficient_zero hL _ _ (hE i) _ _ hχ]
  apply Subtype.ext
  exact Prod.ext (Finsupp.ext (fun a => hc (.inl a))) (Finsupp.ext (fun a => hc (.inr a)))

/-- Disjoint active check sets make the affine orbit an exact product. -/
def cellProductEquiv (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L))
    (E : I → Finset (Check (L := L))) (hE : ∀ i a, a ∈ R i → couplingChecks hL a ⊆ E i)
    (hdis : Pairwise fun i j => Disjoint (E i) (E j)) :
    ((i : I) → cellShiftSpace hL (R i)) ≃ₗ[ZMod 2] cellShiftSpace hL (cellUnionLabels R) :=
  LinearEquiv.ofBijective (sumCellShifts hL R)
    ⟨sumCellShifts_injective hL R E hE hdis, sumCellShifts_surjective hL R⟩

/-- On each cell the joint orbit's syndrome has exactly the internal
coordinates of that cell's own affine syndrome. -/
theorem cellProduct_internal_eq (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L))
    (E : I → Finset (Check (L := L))) (hE : ∀ i a, a ∈ R i → couplingChecks hL a ⊆ E i)
    (hdis : Pairwise fun i j => Disjoint (E i) (E j)) (base : Syndrome (L := L))
    (x : (i : I) → cellShiftSpace hL (R i)) (i : I) :
    syndromeChecks (cellSyndrome hL (cellUnionLabels R) base (sumCellShifts hL R x)) ∩ E i =
      syndromeChecks (cellSyndrome hL (R i) base (x i)) ∩ E i := by
  ext χ
  simp only [Finset.mem_inter, mem_syndromeChecks_iff_coefficient]
  by_cases hχ : χ ∈ E i
  · have hc (P : Finset (SingleFaceLabel L)) (z : cellShiftSpace hL P) :
        checkCoefficient χ (cellSyndrome hL P base z).val =
          checkCoefficient χ base.val + checkCoefficient χ z.val := by
      change checkCoefficient χ (base.val + z.val) = _
      rw [map_add]
    simp only [hc, sumCellShifts_check hL R E hE hdis x i hχ]
  · simp [hχ]

/-- The conditional Gibbs law on the actual joint cell orbit is the
product of the true conditional Gibbs laws of the individual cells. -/
theorem nativeCellGibbs_eq_product (hL : 5 ≤ L) (R : I → Finset (SingleFaceLabel L))
    (E : I → Finset (Check (L := L))) (hE : ∀ i a, a ∈ R i → couplingChecks hL a ⊆ E i)
    (hdis : Pairwise fun i j => Disjoint (E i) (E j)) (base : Syndrome (L := L))
    (w : ℝ) (x : (i : I) → cellShiftSpace hL (R i)) :
    nativeCellGibbs hL (cellUnionLabels R) base w (sumCellShifts hL R x) =
      ∏ i, nativeCellGibbs hL (R i) base w (x i) := by
  let allE := Finset.univ.biUnion E
  let allR := cellUnionLabels R
  let e (i : I) (z : cellShiftSpace hL (R i)) := (syndromeChecks (cellSyndrome hL (R i) base z) ∩ E i).card
  let f (z : cellShiftSpace hL allR) := (syndromeChecks (cellSyndrome hL allR base z) ∩ allE).card
  let F := cellProductEquiv hL R E hE hdis
  have hall (a : SingleFaceLabel L) (ha : a ∈ allR) : couplingChecks hL a ⊆ allE := by
    obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp ha
    intro χ hχ
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hE i a hai hχ⟩
  have hcount (y : (i : I) → cellShiftSpace hL (R i)) :
      f (sumCellShifts hL R y) = ∑ i, e i (y i) := by
    let V := syndromeChecks (cellSyndrome hL allR base (sumCellShifts hL R y))
    have hV : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint (fun i => V ∩ E i) := by
      intro i _ j _ hij
      exact (hdis hij).mono Finset.inter_subset_right Finset.inter_subset_right
    calc
      _ = ∑ i, (V ∩ E i).card := by
        change (V ∩ Finset.univ.biUnion E).card = _
        rw [Finset.inter_biUnion, Finset.card_biUnion hV]
      _ = _ := Finset.sum_congr rfl fun i _ =>
        congrArg Finset.card (cellProduct_internal_eq hL R E hE hdis base y i)
  have he (y : (i : I) → cellShiftSpace hL (R i)) :
      Real.exp (-(w * f (sumCellShifts hL R y))) = ∏ i, Real.exp (-(w * e i (y i))) := by
    rw [hcount, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hZ : cellPartition w f = ∏ i, cellPartition w (e i) := by
    unfold cellPartition
    rw [Fintype.prod_sum]
    calc
      _ = ∑ y : (i : I) → cellShiftSpace hL (R i), Real.exp (-(w * f (sumCellShifts hL R y))) :=
        (Equiv.sum_comp F.toEquiv (fun z => Real.exp (-(w * f z)))).symm
      _ = _ := Finset.sum_congr rfl fun y _ => he y
  rw [nativeCellGibbs_eq_boltzmann hL allR allE hall base w]
  have hEach (i : I) : nativeCellGibbs hL (R i) base w (x i) = cellGibbs w (e i) (x i) :=
    nativeCellGibbs_eq_boltzmann hL (R i) (E i) (hE i) base w (x i)
  simp only [hEach, cellGibbs]
  change Real.exp (-(w * f (sumCellShifts hL R x))) / cellPartition w f = _
  rw [he, hZ, Finset.prod_div_distrib]

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCellProductOrbits

-- P1 SOURCE PaperA.SlabCellProjection block
/-
module

public import PaperA.SlabCellConditionalVariance
public import PaperA.PauliKilledReduction

/-! Conditional expectation on the affine syndrome orbits, with exact
disintegration of the global Gibbs weight. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.LocalAgreement
open PaperA.FiniteCayleyGap PaperA.PauliKilledReduction

variable {L : ℕ} [NeZero L]

def cellOrbitMean (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (w : ℝ)
    (f : Syndrome (L := L) → ℝ) (s : Syndrome (L := L)) : ℝ :=
  finiteMean (nativeCellGibbs hL R s w) (fun z => f (cellSyndrome hL R s z))

private theorem cellSyndrome_add (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L))
    (s : Syndrome (L := L)) (x y : cellShiftSpace hL R) :
    cellSyndrome hL R (cellSyndrome hL R s x) y = cellSyndrome hL R s (x + y) := by
  apply Subtype.ext
  exact add_assoc s.val x.val y.val

private theorem cellSyndrome_twice (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L))
    (s : Syndrome (L := L)) (x : cellShiftSpace hL R) :
    cellSyndrome hL R (cellSyndrome hL R s x) x = s := by
  have hx : x + x = 0 := by
    rw [← two_smul (ZMod 2)]
    have h : (2 : ZMod 2) = 0 := by decide
    rw [h, zero_smul]
  rw [cellSyndrome_add, hx]
  apply Subtype.ext
  exact add_zero s.val

theorem cellOrbitMean_invariant (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (w : ℝ)
    (f : Syndrome (L := L) → ℝ) (s : Syndrome (L := L)) (x : cellShiftSpace hL R) :
    cellOrbitMean hL R w f (cellSyndrome hL R s x) = cellOrbitMean hL R w f s := by
  let e := Equiv.addLeft x
  let W (s : Syndrome (L := L)) := syndromeGibbsWeight (fun _ => w) (fun _ => w) s
  let p (z : cellShiftSpace hL R) := W (cellSyndrome hL R s z)
  let a (z : cellShiftSpace hL R) := f (cellSyndrome hL R s z)
  have hP : (∑ z, p (e z)) = ∑ z, p z := Equiv.sum_comp e p
  unfold cellOrbitMean finiteMean nativeCellGibbs
  simp only [cellSyndrome_add]
  change (∑ z, (p (e z) / ∑ t, p (e t)) * a (e z)) = ∑ z, (p z / ∑ t, p t) * a z
  rw [hP]
  exact Equiv.sum_comp e (fun z => (p z / ∑ t, p t) * a z)

private theorem cellOrbitWeight_pos (w : ℝ) (s : Syndrome (L := L)) :
    0 < syndromeGibbsWeight (fun _ => w) (fun _ => w) s := by
  unfold syndromeGibbsWeight gibbsWeight
  exact div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)

theorem nativeCellGibbs_sum (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L))
    (w : ℝ) (s : Syndrome (L := L)) : ∑ x, nativeCellGibbs hL R s w x = 1 := by
  unfold nativeCellGibbs
  rw [← Finset.sum_div, div_self]
  exact (Finset.sum_pos (fun _ _ => cellOrbitWeight_pos w _) Finset.univ_nonempty).ne'

theorem cellOrbitMean_integral (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (w : ℝ)
    (f : Syndrome (L := L) → ℝ) :
    finiteMean (syndromeGibbsWeight (fun _ => w) (fun _ => w)) (cellOrbitMean hL R w f) =
      finiteMean (syndromeGibbsWeight (fun _ => w) (fun _ => w)) f := by
  let W (s : Syndrome (L := L)) := syndromeGibbsWeight (fun _ => w) (fun _ => w) s
  let K := nativeCellGibbs hL R
  let S := cellSyndrome hL R
  let e : Equiv.Perm (Syndrome (L := L) × cellShiftSpace hL R) :=
    { toFun := fun p => (S p.1 p.2, p.2)
      invFun := fun p => (S p.1 p.2, p.2)
      left_inv := fun p => Prod.ext (cellSyndrome_twice hL R p.1 p.2) rfl
      right_inv := fun p => Prod.ext (cellSyndrome_twice hL R p.1 p.2) rfl }
  let G (p : Syndrome (L := L) × cellShiftSpace hL R) := W p.1 * K p.1 w p.2 * f (S p.1 p.2)
  have hG (p : Syndrome (L := L) × cellShiftSpace hL R) : G (e p) = W p.1 * K p.1 w p.2 * f p.1 := by
    rcases p with ⟨s, x⟩
    change W (S s x) * K (S s x) w x * f (S (S s x) x) = W s * K s w x * f s
    have hden : (∑ z, W (S (S s x) z)) = ∑ z, W (S s z) := by
      simp only [S, cellSyndrome_add]
      exact Equiv.sum_comp (Equiv.addLeft x) (fun z => W (S s z))
    have hx : S (S s x) x = s := cellSyndrome_twice hL R s x
    unfold K nativeCellGibbs
    change W (S s x) * (W (S (S s x) x) / ∑ z, W (S (S s x) z)) * f (S (S s x) x) = _
    rw [hx, hden]
    change W (S s x) * (W s / ∑ z, W (S s z)) * f s =
      W s * (W (S s x) / ∑ z, W (S s z)) * f s
    ring
  calc
    _ = ∑ p, G p := by
      simp [finiteMean, cellOrbitMean, Fintype.sum_prod_type, G, W, K, S, Finset.mul_sum, mul_assoc]
    _ = ∑ p, G (e p) := (Equiv.sum_comp e G).symm
    _ = _ := by
      simp only [hG, Fintype.sum_prod_type, finiteMean, mul_right_comm (W _) _ (f _),
        mul_assoc, ← Finset.mul_sum, K, nativeCellGibbs_sum, mul_one, W]

theorem cellOrbitMean_weightedNormSq_split (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L))
    (w : ℝ) (f : Syndrome (L := L) → ℝ) :
    let m := cellOrbitMean hL R w f
    syndromeWeightedNormSq w f =
      syndromeWeightedNormSq w m + syndromeWeightedNormSq w (fun s => f s - m s) := by
  dsimp only
  let m := cellOrbitMean hL R w f
  let W (s : Syndrome (L := L)) := syndromeGibbsWeight (fun _ => w) (fun _ => w) s
  let t (s : Syndrome (L := L)) := (m s) * (f s - m s)
  have hproj (s : Syndrome (L := L)) : cellOrbitMean hL R w t s = 0 := by
    unfold cellOrbitMean finiteMean
    have hp (x : cellShiftSpace hL R) :
        nativeCellGibbs hL R s w x * t (cellSyndrome hL R s x) =
        m s * (nativeCellGibbs hL R s w x * f (cellSyndrome hL R s x) -
          nativeCellGibbs hL R s w x * m s) := by
      unfold t m
      rw [cellOrbitMean_invariant]
      ring
    simp only [hp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, nativeCellGibbs_sum, one_mul]
    change m s * (m s - m s) = 0
    ring
  have hzero : finiteMean W t = 0 := by
    rw [← cellOrbitMean_integral hL R w t]
    simp [finiteMean, hproj]
  have he (s : Syndrome (L := L)) : W s * (f s)^2 =
      W s * (m s)^2 + W s * (f s - m s)^2 + 2 * (W s * t s) := by unfold t; ring
  unfold syndromeWeightedNormSq
  change (∑ s, W s * (f s)^2) = (∑ s, W s * (m s)^2) + ∑ s, W s * (f s - m s)^2
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ + 2 * finiteMean W t = _
  rw [hzero, mul_zero, add_zero]

theorem cellOrbitVariance_integral (hL : 5 ≤ L) (R : Finset (SingleFaceLabel L)) (w : ℝ)
    (f : Syndrome (L := L) → ℝ) :
    finiteMean (syndromeGibbsWeight (fun _ => w) (fun _ => w)) (fun s =>
      finiteVariance (nativeCellGibbs hL R s w) (fun z => f (cellSyndrome hL R s z))) =
    syndromeWeightedNormSq w (fun s => f s - cellOrbitMean hL R w f s) := by
  let m := cellOrbitMean hL R w f
  let g (s : Syndrome (L := L)) := (f s - m s)^2
  let W (s : Syndrome (L := L)) := syndromeGibbsWeight (fun _ => w) (fun _ => w) s
  have he (s : Syndrome (L := L)) : finiteVariance (nativeCellGibbs hL R s w)
      (fun z => f (cellSyndrome hL R s z)) = cellOrbitMean hL R w g s := by
    change (∑ x, nativeCellGibbs hL R s w x * (f (cellSyndrome hL R s x) - m s)^2) =
      ∑ x, nativeCellGibbs hL R s w x * g (cellSyndrome hL R s x)
    simp [g, m, cellOrbitMean_invariant]
  change finiteMean W _ = finiteMean W g
  simp only [he]
  exact cellOrbitMean_integral hL R w g

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCellProjection

-- P1 SOURCE PaperA.SlabCellReference block
/-
module

public import PaperA.SlabCellHotMesh
public import PaperA.NativeCellFKTransfer
public import PaperA.FiniteBernoulliFields

/-! Appendix U: compare the auxiliary network law on a true joint cell
orbit with independent free FK inside the cells and Bernoulli on the seams. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliSlabPotential PaperA.PauliSlabGibbs PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan
open PaperA.ContractibleCell PaperA.FK PaperA.FiniteBadEvents PaperA.LocalAgreement

variable {L k ell : ℕ} [NeZero L]
variable (hL : 5 ≤ L) (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
  (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)

local notation "Grid" => GridCell L k ell
local notation "Boxes" => gridCellArcs j hk hproper hℓ hsize
local notation "Labels" => (fun i : Grid => boxLabels hL (slabKind j) (Boxes i))
local notation "Checks" => (fun i : Grid => boxChecks (slabKind j) (Boxes i))

local instance gridIndexDecidableEq : DecidableEq (Option Grid) := Classical.decEq _

private theorem gridBoxLabels_eq : Labels = gridCellLabels hL j hk hproper hℓ hsize := by
  funext i
  exact boxLabels_eq_cellLabels hL _ _ (gridCellArcs_proper hL j hk hproper hℓ hsize i)

include hL in
private theorem gridBoxChecks_eq : Checks = gridCellChecks j hk hproper hℓ hsize := by
  funext i
  exact boxChecks_eq_cellChecks hL _ _ (gridCellArcs_proper hL j hk hproper hℓ hsize i)

include hL in
private theorem gridBoxChecks_disjoint : Pairwise fun i l : Grid => Disjoint (Checks i) (Checks l) := by
  rw [gridBoxChecks_eq hL j hk hproper hℓ hsize]
  exact gridCellChecks_disjoint j hk hproper hℓ hsize

abbrev gridEdgePart : Option Grid → Type
  | none => { c : Check (L := L) // ∀ i : Grid, c ∉ Checks i }
  | some i => BoxEdge (slabKind j) (Boxes i)

local notation "Edges" => gridEdgePart j hk hproper hℓ hsize

instance gridEdgePartFintype (i : Option Grid) : Fintype (Edges i) := by
  cases i <;> dsimp only [gridEdgePart] <;> infer_instance

def gridPartEmbedding (i : Option Grid) : Edges i ↪ Check (L := L) := by
  cases i <;> exact ⟨Subtype.val, Subtype.val_injective⟩

def gridCheckPartition : (Σ i, Edges i) ≃ Check (L := L) :=
  Equiv.ofBijective (fun p => gridPartEmbedding j hk hproper hℓ hsize p.1 p.2) (by
    constructor
    · rintro ⟨i, a⟩ ⟨l, b⟩ hab
      have he : i = l := by
        cases i with
        | none =>
          cases l with
          | none => rfl
          | some l =>
            change a.val = b.val at hab
            exact False.elim (a.property l (hab.symm ▸ b.property))
        | some i =>
          cases l with
          | none =>
            change a.val = b.val at hab
            exact False.elim (b.property i (hab ▸ a.property))
          | some l =>
            change a.val = b.val at hab
            congr 1
            by_contra hil
            exact Finset.disjoint_left.mp (gridBoxChecks_disjoint hL j hk hproper hℓ hsize hil)
              a.property (hab.symm ▸ b.property)
      subst l
      exact congrArg (Sigma.mk i) ((gridPartEmbedding j hk hproper hℓ hsize i).injective hab)
    · intro c
      by_cases h : ∃ i : Grid, c ∈ Checks i
      · obtain ⟨i, hi⟩ := h
        exact ⟨⟨some i, ⟨c, hi⟩⟩, rfl⟩
      · exact ⟨⟨none, ⟨c, fun i hc => h ⟨i, hc⟩⟩⟩, rfl⟩)

local notation "Partition" => gridCheckPartition hL j hk hproper hℓ hsize

private theorem gridOrbitMean_eq_boxProduct (w : ℝ) (f : Syndrome (L := L) → ℝ) (s : Syndrome (L := L)) :
    gridOrbitMean hL j hk hproper hℓ hsize w f s =
      ∑ x : (i : Grid) → cellShiftSpace hL (Labels i),
        (∏ i, nativeCellGibbs hL (Labels i) s w (x i)) *
          f (cellSyndrome hL (cellUnionLabels Labels) s (sumCellShifts hL Labels x)) := by
  have h := gridOrbitMean_eq_product hL j hk hproper hℓ hsize w f s
  change gridOrbitMean hL j hk hproper hℓ hsize w f s =
    ∑ x : (i : Grid) → cellShiftSpace hL (gridCellLabels hL j hk hproper hℓ hsize i),
      (∏ i, nativeCellGibbs hL (gridCellLabels hL j hk hproper hℓ hsize i) s w (x i)) *
        f (cellSyndrome hL (cellUnionLabels (gridCellLabels hL j hk hproper hℓ hsize)) s
          (sumCellShifts hL (gridCellLabels hL j hk hproper hℓ hsize) x)) at h
  rw [← gridBoxLabels_eq hL j hk hproper hℓ hsize] at h
  exact h

private theorem gridPart_restrict_none (s : Syndrome (L := L))
    (x : ∀ i : Grid, cellShiftSpace hL (Labels i)) :
    (edgeFieldsEquiv Partition).symm
        (syndromeChecks (cellSyndrome hL (cellUnionLabels Labels) s (sumCellShifts hL Labels x))) none =
      restrictEdges (gridPartEmbedding j hk hproper hℓ hsize none) (syndromeChecks s) := by
  have hE (a : SingleFaceLabel L) (ha : a ∈ cellUnionLabels Labels) :
      couplingChecks hL a ⊆ Finset.univ.biUnion Checks := by
    obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
    intro c hc
    exact Finset.mem_biUnion.mpr ⟨i, hi, couplingChecks_subset_boxChecks hL _ _ hai hc⟩
  have he := cellSyndrome_exterior hL _ _ hE s (sumCellShifts hL Labels x)
  ext c
  have hc : c.val ∉ Finset.univ.biUnion Checks := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact c.property i hi
  have hm := Finset.ext_iff.mp he c.val
  change c ∈ restrictEdges ⟨(fun a => a.val), Subtype.val_injective⟩ _ ↔
    c ∈ restrictEdges ⟨(fun a => a.val), Subtype.val_injective⟩ _
  simpa only [mem_restrictEdges, Function.Embedding.coeFn_mk, Finset.mem_sdiff, hc,
    not_false_eq_true, and_true] using hm

private theorem gridPart_restrict_some (s : Syndrome (L := L))
    (x : ∀ i : Grid, cellShiftSpace hL (Labels i)) (i : Grid) :
    (edgeFieldsEquiv Partition).symm
        (syndromeChecks (cellSyndrome hL (cellUnionLabels Labels) s (sumCellShifts hL Labels x))) (some i) =
      boxDefects (slabKind j) (Boxes i) (cellSyndrome hL (Labels i) s (x i)) := by
  have he := cellProduct_internal_eq hL Labels Checks (fun _ _ ha => couplingChecks_subset_boxChecks hL _ _ ha)
    (gridBoxChecks_disjoint hL j hk hproper hℓ hsize) s x i
  rw [← boxDefects_map (slabKind j) (Boxes i) (cellSyndrome hL (Labels i) s (x i))] at he
  ext c
  change c ∈ restrictEdges ⟨(fun a => a.val), Subtype.val_injective⟩ _ ↔ _
  rw [mem_restrictEdges]
  have hm := Finset.ext_iff.mp he c.val
  rw [Finset.mem_inter, and_iff_left c.property, Finset.mem_map] at hm
  refine hm.trans ⟨?_, fun hc => ⟨c, hc, rfl⟩⟩
  rintro ⟨a, ha, heq⟩
  exact (Subtype.ext heq : a = c) ▸ ha

private def actualFieldMass (w : ℝ) (s : Syndrome (L := L)) : (i : Option Grid) → Finset (Edges i) → ℝ
  | none => bernoulliUnionMass (Real.exp (-w))
      (restrictEdges (gridPartEmbedding j hk hproper hℓ hsize none) (syndromeChecks s))
  | some i => boxAuxiliaryEdgeMarginal hL (slabKind j) (Boxes i) w s

def gridReferenceFieldMass (w : ℝ) : (i : Option Grid) → Finset (Edges i) → ℝ
  | none => bernoulliMass (Real.exp (-w))
  | some i => graphLaw (boxGraph hL (slabKind j) (Boxes i)) (parameter (fun _ => w))

def auxiliarySyndromeEvent (w : ℝ) (P : Finset (Check (L := L)) → Prop)
    (s : Syndrome (L := L)) : ℝ :=
  letI : DecidableEq (Check (L := L)) := Classical.decEq _
  eventMass (bernoulliMass (Real.exp (-w))) (fun η => P (syndromeChecks s ∪ η))

/-- Assemble the independent free FK cell fields and the Bernoulli exterior
field, and evaluate an event in the original physical coordinates. -/
def gridReferenceEvent (w : ℝ) (P : Finset (Check (L := L)) → Prop) : ℝ :=
  eventMass (fun ω : ∀ i, Finset (Edges i) => ∏ i, gridReferenceFieldMass hL j hk hproper hℓ hsize w i (ω i))
    (fun ω => P (assembleEdges Partition ω))

theorem gridReferenceEvent_compl (w : ℝ) (hw : 0 ≤ w) (P : Finset (Check (L := L)) → Prop) :
    gridReferenceEvent hL j hk hproper hℓ hsize w P +
      gridReferenceEvent hL j hk hproper hℓ hsize w (fun ω => ¬ P ω) = 1 := by
  have hsum (i : Option Grid) : ∑ ω : Finset (Edges i), gridReferenceFieldMass hL j hk hproper hℓ hsize w i ω = 1 := by
    cases i with
    | none => exact bernoulliMass_sum _
    | some i => exact graphLaw_sum _ (parameter_mem (fun _ => hw))
  unfold gridReferenceEvent
  rw [eventMass_compl, ← Fintype.prod_sum]
  simp only [hsum, Finset.prod_const_one]

private theorem gridOrbitMean_auxiliarySyndromeEvent (w : ℝ) (P : Finset (Check (L := L)) → Prop)
    (s : Syndrome (L := L)) :
    gridOrbitMean hL j hk hproper hℓ hsize w (auxiliarySyndromeEvent w P) s =
      eventMass (fun ω : ∀ i, Finset (Edges i) => ∏ i, actualFieldMass hL j hk hproper hℓ hsize w s i (ω i))
        (fun ω => P (assembleEdges Partition ω)) := by
  let u := Real.exp (-w)
  let d := edgeFieldsEquiv Partition
  let Y := fun i : Grid => cellShiftSpace hL (Labels i)
  let weight (x : ∀ i, Y i) := ∏ i, nativeCellGibbs hL (Labels i) s w (x i)
  let state (x : ∀ i, Y i) := cellSyndrome hL (cellUnionLabels Labels) s (sumCellShifts hL Labels x)
  let A (ω : ∀ i, Finset (Edges i)) := P (assembleEdges Partition ω)
  let mass (x : ∀ i, Y i) (ω : ∀ i, Finset (Edges i)) :=
    ∏ i, bernoulliUnionMass u (d.symm (syndromeChecks (state x)) i) (ω i)
  have hpoint (ω : ∀ i, Finset (Edges i)) : (∑ x : ∀ i, Y i, weight x * mass x ω) =
      ∏ i, actualFieldMass hL j hk hproper hℓ hsize w s i (ω i) := by
    let b := bernoulliUnionMass u (restrictEdges (gridPartEmbedding j hk hproper hℓ hsize none) (syndromeChecks s)) (ω none)
    let f (i : Grid) (g : Y i) := nativeCellGibbs hL (Labels i) s w g *
      bernoulliUnionMass u (boxDefects (slabKind j) (Boxes i) (cellSyndrome hL (Labels i) s g)) (ω (some i))
    calc
      _ = ∑ x : ∀ i, Y i, b * ∏ i, f i (x i) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [weight, mass, f]
        rw [Fintype.prod_option, Finset.prod_mul_distrib]
        have hnone := gridPart_restrict_none hL j hk hproper hℓ hsize s x
        have hsome (i : Grid) := gridPart_restrict_some hL j hk hproper hℓ hsize s x i
        change (∏ i, nativeCellGibbs hL (Labels i) s w (x i)) *
          (bernoulliUnionMass u (d.symm (syndromeChecks (state x)) none) (ω none) *
            ∏ i : Grid, bernoulliUnionMass u (d.symm (syndromeChecks (state x)) (some i)) (ω (some i))) = _
        simp only [d, state, hnone, hsome, ← mul_assoc, mul_comm _ b, b]
      _ = b * ∏ i, ∑ g : Y i, f i g := by rw [← Finset.mul_sum, ← Fintype.prod_sum]
      _ = _ := by rw [Fintype.prod_option]; rfl
  rw [gridOrbitMean_eq_boxProduct hL j hk hproper hℓ hsize]
  change (∑ x : ∀ i, Y i, weight x * auxiliarySyndromeEvent w P (state x)) = _
  calc
    _ = ∑ x : ∀ i, Y i, weight x * eventMass (mass x) A := by
      apply Finset.sum_congr rfl
      intro x _
      apply congrArg (weight x * ·)
      simpa only [auxiliarySyndromeEvent, mass, A, u, d] using
        bernoulliUnionEvent_assembleEdges Partition u (syndromeChecks (state x)) P
    _ = ∑ ω : ∀ i, Finset (Edges i), if A ω then ∑ x : ∀ i, Y i, weight x * mass x ω else 0 := by
      simp only [eventMass, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hw : A ω <;> simp [hw]
    _ = _ := by simp only [hpoint, eventMass, A]

theorem gridReferenceFieldMass_nonneg (w : ℝ) (hw : 0 ≤ w) (i : Option Grid) (ω : Finset (Edges i)) :
    0 ≤ gridReferenceFieldMass hL j hk hproper hℓ hsize w i ω := by
  cases i with
  | none => exact bernoulliMass_nonneg (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)) ω
  | some i => exact graphLaw_nonneg _ (parameter_mem (fun _ => hw)) ω

private theorem actualFieldMass_nonneg (w : ℝ) (hw : 0 < w) (s : Syndrome (L := L))
    (i : Option Grid) (ω : Finset (Edges i)) : 0 ≤ actualFieldMass hL j hk hproper hℓ hsize w s i ω := by
  cases i with
  | none =>
    exact bernoulliUnionMass_nonneg (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) _ ω
  | some i =>
    dsimp only [actualFieldMass]
    rw [boxAuxiliaryEdgeMarginal_eq_fk_given_charges hL _ _ w hw]
    apply div_nonneg _ (boxAdmissible_pos hL _ _ w hw s).le
    split
    · exact graphLaw_nonneg _ (parameter_mem (fun _ => hw.le)) ω
    · rfl

private theorem referenceFieldMass_event_le (w : ℝ) (hw : 0 < w) (s : Syndrome (L := L))
    (i : Option Grid) (A : Finset (Edges i) → Prop) (hA : ∀ a b, a ⊆ b → A a → A b) :
    eventMass (gridReferenceFieldMass hL j hk hproper hℓ hsize w i) A ≤
      eventMass (actualFieldMass hL j hk hproper hℓ hsize w s i) A := by
  cases i with
  | none =>
    let u := Real.exp (-w)
    let d := restrictEdges (gridPartEmbedding j hk hproper hℓ hsize none) (syndromeChecks s)
    change eventMass (bernoulliMass u) A ≤ ∑ ω, if A ω then bernoulliUnionMass u d ω else 0
    rw [sum_good_unionMass A u d]
    exact eventMass_mono (bernoulliMass_nonneg (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)))
      (fun ω hω => hA ω _ (@Finset.subset_union_right _ (Classical.decEq _) d ω) hω)
  | some i =>
    let μ := boxAuxiliaryEdgeMarginal hL (slabKind j) (Boxes i) w s
    let ν := graphLaw (boxGraph hL (slabKind j) (Boxes i)) (parameter (fun _ => w))
    change eventMass ν A ≤ eventMass μ A
    have hν : ∑ ω, ν ω = 1 := graphLaw_sum _ (parameter_mem (fun _ => hw.le))
    have hμ : ∑ ω, μ ω = 1 := by
      dsimp only [μ]
      simp_rw [boxAuxiliaryEdgeMarginal_eq_fk_given_charges hL _ _ w hw]
      unfold graphLawGiven
      rw [← Finset.sum_div]
      exact div_self (boxAdmissible_pos hL _ _ w hw s).ne'
    have h := boxAuxiliaryGraphEvent_decreasing_le hL (slabKind j) (Boxes i) w hw s
      (fun ω => ¬ A ω) (fun a b hab hb ha => hb (hA a b hab ha))
    change eventMass μ (fun ω => ¬ A ω) ≤ eventMass ν (fun ω => ¬ A ω) at h
    linarith [eventMass_compl μ A, eventMass_compl ν A]

/-- Every increasing physical edge event under the independent-cell law
is bounded by its probability under the actual conditional orbit law. -/
theorem gridReferenceEvent_le_orbitMean (w : ℝ) (hw : 0 < w) (P : Finset (Check (L := L)) → Prop)
    (hP : ∀ a b, a ⊆ b → P a → P b) (s : Syndrome (L := L)) :
    gridReferenceEvent hL j hk hproper hℓ hsize w P ≤
      gridOrbitMean hL j hk hproper hℓ hsize w (auxiliarySyndromeEvent w P) s := by
  rw [gridReferenceEvent, gridOrbitMean_auxiliarySyndromeEvent hL j hk hproper hℓ hsize]
  exact productEvent_mono (X := fun i => Finset (Edges i)) _ _
    (gridReferenceFieldMass_nonneg hL j hk hproper hℓ hsize w hw.le)
    (actualFieldMass_nonneg hL j hk hproper hℓ hsize w hw s)
    (referenceFieldMass_event_le hL j hk hproper hℓ hsize w hw s) _
    (fun a b hab => hP _ _ (assembleEdges_mono Partition hab))

def slabEdgeEmbedding (B : SlabBlock L k) : SlabInternalEdge k j B ↪ Check (L := L) :=
  ⟨Subtype.val, Subtype.val_injective⟩

def slabNetworkOnChecks (B : SlabBlock L k) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    (ω : Finset (Check (L := L))) : Prop :=
  physicalSlabGraphGood hL j B hk hproper r hr hmesh (restrictEdges (slabEdgeEmbedding j B) ω)

set_option maxHeartbeats 600000 in
private theorem physicalSlabPotential_eq_auxiliaryEvent (B : SlabBlock L k)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ) (s : Syndrome (L := L)) :
    physicalSlabPotential hL hk hproper r hr hmesh w j B s =
      auxiliarySyndromeEvent w (slabNetworkOnChecks hL j hk hproper B r hr hmesh) s := by
  have hs : restrictEdges (slabEdgeEmbedding j B) (syndromeChecks s) = internalDefects k j B s := by
    ext e
    simp [slabEdgeEmbedding, internalDefects]
  unfold auxiliarySyndromeEvent slabNetworkOnChecks slabEdgeEmbedding
  rw [bernoulliUnionEvent_restrict (fun c : Check (L := L) => c ∈ slabChecks k j B)
    (Real.exp (-w)) (syndromeChecks s) (physicalSlabGraphGood hL j B hk hproper r hr hmesh)]
  unfold physicalSlabPotential slabSyndromeGoodMass eventMass
  refine Finset.sum_congr ?_ ?_
  · ext η
    simp only [Finset.mem_univ]
  intro η _
  unfold slabEdgeEmbedding at hs
  rw [physicalSlabGood_iff_graphGood, hs]
  refine ite_congr ?_ ?_ (fun _ => rfl)
  · apply congrArg (physicalSlabGraphGood hL j B hk hproper r hr hmesh)
    ext e
    simp only [Finset.mem_union]
  · intro _
    unfold bernoulliMass selected
    refine Finset.prod_congr ?_ ?_
    · ext e
      simp only [Finset.mem_univ]
    · intro e _
      by_cases he : e ∈ η <;> simp [he]

/-- Probability of the original slab network under independent free FK
cell samples and independent Bernoulli seam edges. -/
def gridReferenceSlabGoodMass (B : SlabBlock L k) (r : ℕ) (hr : 0 < r)
    (hmesh : 6 * r < L) (w : ℝ) : ℝ :=
  gridReferenceEvent hL j hk hproper hℓ hsize w (slabNetworkOnChecks hL j hk hproper B r hr hmesh)

/-- The paper's seam-tail estimate, at the exact logarithmic mesh, gives
the required static lower bound for each physical slab. -/
theorem gridReferenceSlabGoodMass_ge_half_of_seamTail (B : SlabBlock L k) (hL₇ : 7 ≤ L)
    (w c : ℝ) (hw : 0 ≤ w) (hc : 0 < c)
    (hr : 0 < ⌈(4 / c) * Real.log (L : ℝ)⌉₊) (hmesh : 6 * ⌈(4 / c) * Real.log (L : ℝ)⌉₊ < L)
    (htail : let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
      gridReferenceEvent hL j hk hproper hℓ hsize w
        (fun ω => ¬ slabNetworkOnChecks hL j hk hproper B r hr hmesh ω) ≤
        20 * (L : ℝ)^2 * Real.exp (-(c * (r : ℝ)))) :
    (1 / 2 : ℝ) ≤ gridReferenceSlabGoodMass hL j hk hproper hℓ hsize B ⌈(4 / c) * Real.log (L : ℝ)⌉₊ hr hmesh w := by
  let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
  have hL₇' : (7 : ℝ) ≤ L := by exact_mod_cast hL₇
  have hLpos : (0 : ℝ) < L := by linarith
  have hceil : (4 / c) * Real.log (L : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hrate : 4 * Real.log (L : ℝ) ≤ c * r := by
    calc
      _ = c * ((4 / c) * Real.log (L : ℝ)) := by field_simp [hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hceil hc.le
  have hexp : Real.exp (-(c * (r : ℝ))) ≤ (((L : ℝ)^4)⁻¹) := by
    calc
      _ ≤ Real.exp (-(4 * Real.log (L : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hrate)
      _ = _ := by
        rw [Real.exp_neg, show 4 * Real.log (L : ℝ) = (↑(4 : ℕ) : ℝ) * Real.log (L : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hLpos]
  have hsmall : 20 * (L : ℝ)^2 * (((L : ℝ)^4)⁻¹) ≤ 1 / 2 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    have hsq : (40 : ℝ) ≤ (L : ℝ)^2 := by nlinarith [sq_nonneg ((L : ℝ) - 7)]
    nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (L : ℝ))]
  have hbad := htail.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans hsmall)
  have hsum := gridReferenceEvent_compl hL j hk hproper hℓ hsize w hw
    (slabNetworkOnChecks hL j hk hproper B r hr hmesh)
  unfold gridReferenceSlabGoodMass
  linarith

/-- Equation (projected-potential) on each actual physical slab. -/
theorem gridReferenceSlabGoodMass_le_projected (B : SlabBlock L k) (r : ℕ) (hr : 0 < r)
    (hmesh : 6 * r < L) (w : ℝ) (hw : 0 < w) (s : Syndrome (L := L)) :
    gridReferenceSlabGoodMass hL j hk hproper hℓ hsize B r hr hmesh w ≤
      gridOrbitMean hL j hk hproper hℓ hsize w
        (physicalSlabPotential hL hk hproper r hr hmesh w j B) s := by
  have hf := funext (physicalSlabPotential_eq_auxiliaryEvent hL j hk hproper B r hr hmesh w)
  rw [hf]
  exact gridReferenceEvent_le_orbitMean hL j hk hproper hℓ hsize w hw _
    (fun _ _ hab ha => physicalSlabGraphGood_mono hL j B hk hproper r hr hmesh
      (restrictEdges_mono (slabEdgeEmbedding j B) hab) ha) s

open PaperA.PauliKilledReduction in
/-- The native killed form with the original constants follows from the static
reference-network bound on each slab at the logarithmic mesh. -/
theorem syndromeKilled_polynomial_of_gridReference_logMesh
    (hL : 5 ≤ L) (hk : 2 ≤ k) (hwidth : 2 * k ≤ L) (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (w c γ : ℝ) (hw : 0 < w) (hc : 0 < c) (hγ : 0 ≤ γ)
    (hmesh : 6 * ⌈(4 / c) * Real.log (L : ℝ)⌉₊ < L)
    (hr : 20 ≤ ⌈(4 / c) * Real.log (L : ℝ)⌉₊)
    (j : SlabDirection) (g : Syndrome (L := L) → ℝ)
    (href : let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
      ∀ B, (1 / 2 : ℝ) ≤ gridReferenceSlabGoodMass hL j (by omega : 0 < k) (by omega : k < L) hℓ hsize
        B r (by dsimp [r]; omega : 0 < r) hmesh w) :
    let r := ⌈(4 / c) * Real.log (L : ℝ)⌉₊
    let A := 2 * filmGammaConstant k w / cellCoercivityConstant w (4 * (ell + 1)^2 * k^2)
    (γ / (A * (L : ℝ) ^ filmGammaExponent k w c)) * syndromeWeightedNormSq w g ≤
      syndromeDirichletForm hL w γ g + filmGamma L k r w γ * syndromePotentialForm w
        (physicalAveragedSlabPotential hL (by omega : 0 < k) (by omega : k < L) r
          (by dsimp [r]; omega : 0 < r) hmesh w j) g := by
  apply syndromeKilled_polynomial_of_slabProjectedPotential_logMesh hL hk hwidth hℓ hsize
    w c γ (1 / 2) hw.le hc hγ le_rfl (by norm_num) hmesh hr j g
  dsimp only
  intro B s
  exact (href B).trans
    (gridReferenceSlabGoodMass_le_projected hL j (by omega) (by omega) hℓ hsize B _ (by omega) hmesh w hw s)

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCellReference

-- P1 SOURCE PaperA.SlabCellSeamGeometry block
/-
module

public import PaperA.SlabCellPartition

/-! The positive physical bonds between consecutive balanced cells,
including the bond crossing the periodic cut. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical
open PaperA.Cubical.Grid PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.SlabNetworkFilms.ScanMesh PaperA.ThermalFrame PaperA.Cubical

variable {L k ell : ℕ} [NeZero L]

def nextBalancedCell (i : Fin (L / ell)) : Fin (L / ell) :=
  ⟨(i.val + 1) % (L / ell), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Last vertex in an interval, before the next positive cell seam. -/
def balancedBoundaryVertex (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : Fin (L / ell)) : Fin L :=
  ⟨balancedCut L ell (i.val + 1) - 1, by
    have h := balancedCut_cell_bounds hℓ hsize i
    omega⟩

/-- The two endpoints of a positive seam bond are in consecutive distinct
intervals, also when the successor is interval zero. -/
theorem balancedBoundaryBond_endpoints (hℓ : 2 ≤ ell) (hsize : ell ^ 2 ≤ L) (i : Fin (L / ell)) :
    let hpos : 0 < ell := by omega
    let x := balancedBoundaryVertex hpos hsize i
    (balancedArc hpos hsize i).contains x ∧
      (balancedArc hpos hsize (nextBalancedCell i)).contains (x + 1) ∧ nextBalancedCell i ≠ i := by
  let hpos : 0 < ell := by omega
  let x := balancedBoundaryVertex hpos hsize i
  let m := L / ell
  have hm : 2 ≤ m := hℓ.trans ((Nat.le_div_iff_mul_le hpos).mpr (by simpa only [pow_two] using hsize))
  have hL : 1 < L := by
    have h := hm.trans (Nat.div_le_self L ell)
    omega
  have hb := balancedCut_cell_bounds hpos hsize i
  have hx : x.val + 1 = balancedCut L ell (i.val + 1) := by
    change balancedCut L ell (i.val + 1) - 1 + 1 = _
    omega
  have hsucc : (x + 1).val = balancedCut L ell (i.val + 1) % L := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hL, hx]
  have hi : i.val + 1 ≤ m := Nat.succ_le_of_lt i.isLt
  change (balancedArc hpos hsize i).contains x ∧
    (balancedArc hpos hsize (nextBalancedCell i)).contains (x + 1) ∧ nextBalancedCell i ≠ i
  refine ⟨(balancedArc_contains_iff hpos hsize i x).mpr (by omega), ?_, ?_⟩
  · apply (balancedArc_contains_iff hpos hsize (nextBalancedCell i) (x + 1)).mpr
    have hnext := (balancedCut_cell_bounds hpos hsize (nextBalancedCell i)).1
    by_cases h : i.val + 1 < m
    · have hindex : (nextBalancedCell i).val = i.val + 1 := Nat.mod_eq_of_lt h
      have hcut : balancedCut L ell (i.val + 1) < L :=
        (balancedCut_strictMono L ell hpos h).trans_eq (balancedCut_end L ell hpos hsize)
      rw [hsucc, Nat.mod_eq_of_lt hcut, ← hindex]
      exact ⟨le_rfl, hnext⟩
    · have hend : i.val + 1 = m := by omega
      have hindex : (nextBalancedCell i).val = 0 := by
        change (i.val + 1) % m = 0
        rw [hend, Nat.mod_self]
      have hzero : (x + 1).val = 0 := by
        rw [hsucc, hend, balancedCut_end L ell hpos hsize, Nat.mod_self]
      have hcut₀ : balancedCut L ell 0 = 0 := by simp [balancedCut]
      rw [hindex, hzero, hcut₀]
      rw [hindex, hcut₀] at hnext
      exact ⟨le_rfl, hnext⟩
  · intro he
    have hval := congrArg Fin.val he
    change (i.val + 1) % m = i.val at hval
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h] at hval
      omega
    · have hend : i.val + 1 = m := by omega
      rw [hend, Nat.mod_self] at hval
      omega

/-- In the reference law the bond has no containing cell, so it is never
sampled as an internal FK edge of a cell. -/
theorem balancedBoundaryBond_excluded (hℓ : 2 ≤ ell) (hsize : ell ^ 2 ≤ L) (i a : Fin (L / ell)) :
    let hpos : 0 < ell := by omega
    let x := balancedBoundaryVertex hpos hsize i
    ¬ ((balancedArc hpos hsize a).contains x ∧ (balancedArc hpos hsize a).contains (x + 1)) := by
  obtain ⟨hi, hj, hne⟩ := balancedBoundaryBond_endpoints hℓ hsize i
  dsimp only
  rintro ⟨h₁, h₂⟩
  exact hne ((balancedArc_eq_of_contains _ hsize hj h₂).trans (balancedArc_eq_of_contains _ hsize h₁ hi))

/-- A physical shape crossing either tangent seam is excluded from all
internal cell checks, in the chosen slab direction. -/
theorem gridCellShape_excluded_of_tangentSeam (j : SlabDirection) (hk : 0 < k) (hproper : k < L)
    (hℓ : 2 ≤ ell) (hsize : ell ^ 2 ≤ L) (i : Fin (L / ell)) (b : Fin 2)
    (cell : GridCell L k ell) (s : Shape (Fin L))
    (hends : let x := balancedBoundaryVertex (by omega : 0 < ell) hsize i
      let a := slabAxisFrame j (⟨b.val, by omega⟩ : Axis)
      s a = (x, x + 1) ∨ s a = (x + 1, x)) :
    ¬ shapeInCell (gridCellArcs j hk hproper (by omega : 0 < ell) hsize cell) s := by
  let a : Axis := ⟨b.val, by omega⟩
  let A := gridCellArcs j hk hproper (by omega : 0 < ell) hsize cell
  let x := balancedBoundaryVertex (by omega : 0 < ell) hsize i
  intro hs
  have hh := hs (slabAxisFrame j a)
  have hv : (A (slabAxisFrame j a)).contains x ∧ (A (slabAxisFrame j a)).contains (x + 1) := by
    change s (slabAxisFrame j a) = (x, x + 1) ∨ s (slabAxisFrame j a) = (x + 1, x) at hends
    rcases hends with he | he <;> rw [he] at hh
    · exact hh
    · exact hh.symm
  dsimp only [A] at hv
  rw [gridCellArcs_frame] at hv
  fin_cases b
  · exact balancedBoundaryBond_excluded hℓ hsize i cell.2.1 hv
  · exact balancedBoundaryBond_excluded hℓ hsize i cell.2.2 hv

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabCellSeamGeometry

-- P1 SOURCE PaperA.SlabFineBoundaryMark block
/-
module

public import PaperA.BoundaryShadow
public import PaperA.SlabRectangleMarks

/-! The boundary-shadow event supplies a common component for all four
sides. Retain the actual microscopic marks along that component and read
the reached boundary positions in their original row indices. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical
open PaperA.FK.Slab PaperA.Ising PaperA.FiniteBadEvents PaperA.PauliSlabPotential PaperA.ThermalDynamics

variable {L k : ℕ} [NeZero L] {j : SlabDirection} {B : SlabBlock L k}
variable {S Ω : Type*} [Fintype S]

set_option maxHeartbeats 650000 in
/-- From the actual reached fine component, obtain a physical cell mark
and a row set on each side. All retained edges are from good fine marks. -/
theorem exists_cell_mark_of_goodBoundary
    (adj : S → S → Prop) (bad : S → Ω → Prop) (a : Ω) (N : ℕ)
    (rowCount : Fin 4 → ℕ) (port : ∀ i, Fin (rowCount i) ↪ S)
    (M : S → RootedSlabMark j B)
    (overlap : ∀ x y, adj x y → ¬ bad x a → ¬ bad y a →
      ∃ z, markContains (M x) z ∧ markContains (M y) z)
    (hgood : goodBoundary adj bad (fun i => Finset.univ.map (port i)) N a) :
    ∃ (C : RootedSlabMark j B) (x : S) (rows : ∀ i, Finset (Fin (rowCount i))),
      ¬ bad x a ∧ C.root = (M x).root ∧
      (∀ e ∈ C.edges, ∃ u, ¬ bad u a ∧ e ∈ (M u).edges) ∧
      (∀ i, 32 * (Finset.univ \ rows i).card ≤ 3 * N) ∧
      ∀ i q, q ∈ rows i → ∀ z, markContains (M (port i q)) z → markContains C z := by
  obtain ⟨x, hx, hside⟩ := hgood
  let A := Finset.univ.filter fun u => goodReach adj bad a x u
  let union := walkMark M A x
  let C := rootedComponentMark union
  let rows (i : Fin 4) := Finset.univ.filter fun q => goodReach adj bad a x (port i q)
  have hg (u : S) (hu : goodReach adj bad a x u) : ¬bad u a := by
    rcases hu with _ | ⟨_, h⟩
    · exact hx
    · exact h.2.2
  have hwalk (u : S) (hu : goodReach adj bad a x u) :
      Relation.ReflTransGen (fun p q => p ∈ A ∧ q ∈ A ∧
        ∃ z, markContains (M p) z ∧ markContains (M q) z) x u := by
    induction hu with
    | refl => exact .refl
    | tail h₀ hstep ih =>
      exact ih.tail ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀.tail hstep⟩,
        overlap _ _ hstep.1 hstep.2.1 hstep.2.2⟩
  refine ⟨C, x, rows, hx, rfl, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.mp (rootedComponentMark_edges_subset union he)
    exact ⟨u, hg u (Finset.mem_filter.mp hu).2, he⟩
  · intro i
    have hmap : (Finset.univ \ rows i).map (port i) =
        (Finset.univ.map (port i)).filter (fun u => ¬ goodReach adj bad a x u) := by
      ext u
      constructor
      · intro hu
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _), ?_⟩
        exact fun h => (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · intro hu
        obtain ⟨hq, hn⟩ := Finset.mem_filter.mp hu
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hq
        exact Finset.mem_map_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hn (Finset.mem_filter.mp h).2⟩)
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map] at hcard
    rw [hcard]
    exact hside i
  · intro i q hq z hz
    have hreached := (Finset.mem_filter.mp hq).2
    have hreach := reach_of_intersecting_marks M A (hwalk (port i q) hreached)
    have hmem : port i q ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreached⟩
    have hsub : (M (port i q)).edges ⊆ union.edges := fun e he => Finset.mem_biUnion.mpr ⟨_, hmem, he⟩
    exact rootedComponentMark_contains union z (hreach.trans (reach_mono _ hsub hz))

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineBoundaryMark

-- P1 SOURCE PaperA.SlabFineDensityEstimate block
/-
module

public import PaperA.FKLocalDensityScale
public import PaperA.SlabFineLatticeDensity

/-! The quantitative local density bound on the actual balanced-cell halo. -/

@[expose] public section
namespace PaperA.NativeCellGap

open PaperA.Cubical PaperA.ContractibleCell
open PaperA.FK PaperA.FK.LocalArmDensity
open PaperA.SlabNetworkFilms PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.ThermalDynamics

variable {L ell k s h : ℕ} [NeZero L]

set_option maxHeartbeats 850000 in
/-- The four-dimensional density failure term is at most
`81 / (s^2 m^4)` for the actual incident halo, uniformly in its exterior. -/
theorem gridFineHalo_densityFailure_le_power
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (v : CoarseVertex (L / ell))
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (hk : 0 < k) (hproper : k < L)
    (hwidth : 2 * s + 3 ≤ ell) (hthick : 2 * s + 3 ≤ k) (z : GridFineSite L ell s h v)
    {t R m d : ℕ} (hfit : R + t ≤ s) (hm₀ : 0 < m) (hm : m ≤ R) (hfar : 2 * R ≤ d)
    {p a : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hexp : 6 * Real.log (s : ℝ) ≤ a * (m : ℝ)^3)
    (hfree : 1 - Real.exp (-(a * (m : ℝ)^3)) ≤
      graphEvent (PaperA.Ising.FreeLatticeBox.boxGraph t) (fun _ => p) (FreeArm t m d))
    (outside : Finset (BoxEdge (slabKind j) (gridCellArcs j hk hproper hℓ hsize (B,v)))) :
    gridFineHalo_densityFailure hL j B v hℓ hsize hk hproper hwidth hthick z R m p outside ≤
      81 / ((s : ℝ)^2 * (m : ℝ)^4) :=
  (gridFineHalo_baseDensity_failure_le hL j B v hℓ hsize hk hproper hwidth hthick z
    hfit hm hfar hp _ hfree outside).trans
      (fourDimensional_density_error_le hm₀ hm (by omega) hexp)

end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabFineDensityEstimate

-- P1 SOURCE PaperA.SlabFineReachedSeams block
/-
module

public import PaperA.SlabFineSeamLifts
public import PaperA.SlabGridReachedPorts

/-! Build the actual connector inputs from the two reached fine faces.
The lifts below preserve the original marked physical endpoints. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.ThermalDynamics

variable {L ell k s R h : ℕ} [NeZero L]
variable {j : SlabDirection} {B : SlabBlock L k}

/-- A vertex reached by a physical mark with a lift in the radius-`R`
cube of the prescribed fine site. -/
def ReachedFineLift (v : CoarseVertex (L / ell)) (z : GridFineSite L ell s h v)
    (M : RootedSlabMark j B) (R : ℕ) : Prop :=
  ∃ x : LiftedVertex, (∀ a, nearPort R (gridFineCenter B v z a) (x a)) ∧
    ∃ y, y.val = projectLiftedVertex (slabAxisFrame j) x ∧ markContains M y

/-- A single cell mark reaches almost every row on each of its four real
fine faces. The missed-row bound uses the shorter side of that cell. -/
structure FineCellSideMarks (v : CoarseVertex (L / ell)) (M : RootedSlabMark j B) (s R h : ℕ) where
  rows : ∀ side, Finset (FineCellSideRow L ell s h v side)
  missed : ∀ side, 32 * (Finset.univ \ rows side).card ≤
    3 * min (fineCellCount L ell s h v.1) (fineCellCount L ell s h v.2)
  reached : ∀ side q, q ∈ rows side → ReachedFineLift v (fineCellSideSite v side q) M R

private theorem orient_near (d : Bool) {R : ℕ} {c x : LiftedVertex}
    (hx : ∀ a, nearPort R (c a) (x a)) (a : Axis) :
    nearPort R (orientSeamLift d c a) (orientSeamLift d x a) := by
  cases d
  · exact hx a
  · exact hx (Equiv.swap (0 : Axis) 1 a)

private theorem near_add (p : ℕ) {R c x : ℕ} (h : nearPort R c x) : nearPort R (c + p) (x + p) := by
  obtain ⟨hl, hh⟩ := h
  exact ⟨by omega, by omega⟩

private theorem liftedInSlabBlock_of_transverse_near (B : SlabBlock L k) (x : LiftedVertex)
    (hR : R ≤ s) (htrans : 2 * s + 3 ≤ k)
    (hx : ∀ t : Fin 2, nearPort R ((B t).val * k + k / 2) (x (Fin.natAdd 2 t))) :
    liftedInSlabBlock B x := by
  intro t
  obtain ⟨hhi, hlo⟩ := hx t
  rw [Nat.add_mul, one_mul]
  exact ⟨by omega, by omega⟩

private theorem complement_card_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (S : Finset α) :
    (Finset.univ \ S.map e.toEmbedding).card = (Finset.univ \ S).card := by
  have h : (Finset.univ \ S).map e.toEmbedding = Finset.univ \ S.map e.toEmbedding := by
    ext b
    simp [Finset.mem_map_equiv]
  rw [← h, Finset.card_map]

set_option maxHeartbeats 850000 in
private theorem facing_lifts_to_ports (hk : 2 * s + 3 ≤ k) (hR : R ≤ s)
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (d : Bool) (i q : Fin (L / ell))
    (left : RootedSlabMark j B) (right : RootedSlabMark j B)
    (row : SeamPortRow s h (d, i, q))
    (ul : FineCellSideRow L ell s h (seamCell d i q) (seamFacingSide d true))
    (ur : FineCellSideRow L ell s h (seamCell d (nextBalancedCell i) q) (seamFacingSide d false))
    (hlRow : ul.val = row.val) (hrRow : ur.val = row.val)
    (hl : ReachedFineLift (seamCell d i q) (fineCellSideSite (seamCell d i q) (seamFacingSide d true) ul) left R)
    (hr : ReachedFineLift (seamCell d (nextBalancedCell i) q)
      (fineCellSideSite (seamCell d (nextBalancedCell i) q) (seamFacingSide d false) ur) right R) :
    ∃ m : SeamPortMarks s R h (d, i, q) row,
      liftedInSlabBlock B m.left ∧ liftedInSlabBlock B m.right ∧
      (∃ x, x.val = projectLiftedVertex (connectorFrame (slabAxisFrame j) d) m.left ∧ markContains left x) ∧
      (∃ x, x.val = projectLiftedVertex (connectorFrame (slabAxisFrame j) d) m.right ∧ markContains right x) := by
  obtain ⟨xl, hnl, vl, hvl, hml⟩ := hl
  obtain ⟨xr, hnr, vr, hvr, hmr⟩ := hr
  let shift := seamPeriodShift L ell i
  let yl := orientSeamLift d xl
  let yr₀ := orientSeamLift d xr
  let yr := shiftSeamLift shift yr₀
  let c (t : Fin 2) := (B t).val * k + k / 2
  obtain ⟨hlc, hlr, hlt⟩ := gridFineCenter_facing B d true i q ul
  obtain ⟨hrc, hrr, hrt⟩ := gridFineCenter_facing B d false (nextBalancedCell i) q ur
  have hcut : balancedCut L ell (i.val + 1) - balancedCellWidth L ell i = balancedCut L ell i.val := by
    unfold balancedCellWidth
    have := (balancedCut_cell_bounds hℓ hsize i).1
    omega
  have hcrL : nearPort R (finePortCenter (balancedCut L ell (i.val + 1) - balancedCellWidth L ell i) s h
      (fineCellCount L ell s h i - 1)) (yl 0) := by
    have hn := orient_near d hnl 0
    rw [hlc] at hn
    simpa only [hcut, if_true] using hn
  have hcrR : nearPort R (finePortCenter (balancedCut L ell (i.val + 1)) s h 0) (yr 0) := by
    have hn := orient_near d hnr 0
    rw [hrc] at hn
    have hs := near_add shift hn
    have he : finePortCenter (balancedCut L ell (nextBalancedCell i).val) s h 0 + shift =
        finePortCenter (balancedCut L ell (i.val + 1)) s h 0 := by
      unfold finePortCenter
      have h := nextBalancedCut_add_seamPeriodShift hℓ hsize i
      change balancedCut L ell (nextBalancedCell i).val + shift = _ at h
      omega
    simpa only [if_false, Bool.false_eq_true, he, yr, yr₀, shiftSeamLift_zeroCoord] using hs
  have hrowL : nearPort R (finePortCenter (balancedCut L ell q.val) s h row.val) (yl 1) := by
    have hn := orient_near d hnl 1
    rwa [hlr, hlRow] at hn
  have hrowR : nearPort R (finePortCenter (balancedCut L ell q.val) s h row.val) (yr 1) := by
    have hn := orient_near d hnr 1
    rw [hrr, hrRow] at hn
    simpa only [yr, yr₀, shiftSeamLift_rowCoord] using hn
  have htrL (t : Fin 2) : nearPort R (c t) (yl (Fin.natAdd 2 t)) := by
    have hn := orient_near d hnl (Fin.natAdd 2 t)
    rwa [hlt t] at hn
  have htrR (t : Fin 2) : nearPort R (c t) (yr (Fin.natAdd 2 t)) := by
    have hn := orient_near d hnr (Fin.natAdd 2 t)
    rw [hrt t] at hn
    simpa only [yr, yr₀, shiftSeamLift_transverse] using hn
  refine ⟨⟨yl, yr, c, hcrL, hcrR, hrowL, hrowR, htrL, htrR⟩,
    liftedInSlabBlock_of_transverse_near B yl hR hk htrL, liftedInSlabBlock_of_transverse_near B yr hR hk htrR,
    ⟨vl, ?_, hml⟩, ⟨vr, ?_, hmr⟩⟩
  · dsimp only [yl]
    rw [project_orientSeamLift]
    exact hvl
  · dsimp only [yr, yr₀, shift]
    rw [project_shiftSeamLift, project_orientSeamLift]
    exact hvr

set_option maxHeartbeats 1000000 in
/-- Align the reached rows of the two neighboring marks and construct the
certificates consumed by `exists_seamConnectorFamily`. -/
theorem reachedPortsInMarks_of_fineCellSides (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (hk : 2 * s + 3 ≤ k) (hR : R ≤ s) (d : Bool) (i q : Fin (L / ell))
    (left right : RootedSlabMark j B)
    (ml : FineCellSideMarks (seamCell d i q) left s R h)
    (mr : FineCellSideMarks (seamCell d (nextBalancedCell i) q) right s R h) :
    ReachedPortsInMarks (s := s) (R := R) (h := h) (d, i, q) left right := by
  let il := finCongr (seamFacingSide_count (s := s) (h := h) d true i q)
  let ir := finCongr (seamFacingSide_count (s := s) (h := h) d false (nextBalancedCell i) q)
  let leftRows : Finset (SeamPortRow s h (d, i, q)) := (ml.rows (seamFacingSide d true)).map il.toEmbedding
  let rightRows : Finset (SeamPortRow s h (d, i, q)) := (mr.rows (seamFacingSide d false)).map ir.toEmbedding
  have hmin (z : Fin (L / ell)) :
      min (fineCellCount L ell s h (seamCell d z q).1) (fineCellCount L ell s h (seamCell d z q).2) ≤
        fineCellCount L ell s h q := by
    cases d
    · exact min_le_right ..
    · exact min_le_left ..
  have hmissL : 32 * (Finset.univ \ leftRows).card ≤ 3 * fineCellCount L ell s h q := by
    change 32 * (Finset.univ \ (ml.rows (seamFacingSide d true)).map il.toEmbedding).card ≤ _
    rw [complement_card_map_equiv]
    exact (ml.missed _).trans (Nat.mul_le_mul_left 3 (hmin i))
  have hmissR : 32 * (Finset.univ \ rightRows).card ≤ 3 * fineCellCount L ell s h q := by
    change 32 * (Finset.univ \ (mr.rows (seamFacingSide d false)).map ir.toEmbedding).card ≤ _
    rw [complement_card_map_equiv]
    exact (mr.missed _).trans (Nat.mul_le_mul_left 3 (hmin (nextBalancedCell i)))
  have hport (row : SeamPortRow s h (d,i,q)) (hr : row ∈ commonPortRows leftRows rightRows (finePortTrim s R h)) :
      ∃ m : SeamPortMarks s R h (d,i,q) row,
        liftedInSlabBlock B m.left ∧ liftedInSlabBlock B m.right ∧
        (∃ x, x.val = projectLiftedVertex (connectorFrame (slabAxisFrame j) d) m.left ∧ markContains left x) ∧
        (∃ x, x.val = projectLiftedVertex (connectorFrame (slabAxisFrame j) d) m.right ∧ markContains right x) := by
    have hm := Finset.mem_filter.mp hr
    have hl := (Finset.mem_inter.mp hm.1).1
    have hr := (Finset.mem_inter.mp hm.1).2
    exact facing_lifts_to_ports hk hR hℓ hsize d i q left right row (il.symm row) (ir.symm row) rfl rfl
      (ml.reached _ _ (Finset.mem_map_equiv.mp hl)) (mr.reached _ _ (Finset.mem_map_equiv.mp hr))
  let ports : ReachedSeamPorts B s R h (d,i,q) :=
    ⟨leftRows, rightRows, hmissL, hmissR, fun row hr => ⟨(hport row hr).choose,
      (hport row hr).choose_spec.1, (hport row hr).choose_spec.2.1⟩⟩
  exact ⟨ports, fun row hr => (hport row hr).choose_spec.2.2⟩

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabFineReachedSeams

-- P1 SOURCE PaperA.SlabMacroMarkGeometry block
/-
module

public import PaperA.SlabSeamConnectorFamily

/-! The cell-index torus uses the same seams as the physical connector
construction. Joining either endpoint mark to a seam path has uniformly
bounded tangent radius. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan
open PaperA.FK.Slab PaperA.ThermalDynamics

variable {L ell k : ℕ} [NeZero L]

/-- Index the positive edges of the cell torus by crossing direction,
normal interval, and row interval. -/
def coarseEdgeSeamKey (L ell : ℕ) : CoarseEdge (L / ell) ≃ SeamKey L ell where
  toFun
    | .inl v => (false, v.1, v.2)
    | .inr v => (true, v.2, v.1)
  invFun
    | (false, i, j) => .inl (i, j)
    | (true, i, j) => .inr (j, i)
  left_inv := by rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rfl
  right_inv := by rintro ⟨d, a, b⟩; cases d <;> rfl

/-- Two points in a periodic coordinate admit a displacement of at most the
specified radius in at least one of the two cyclic directions. -/
def withinCyclicRadius (radius : ℕ) (center x : Fin L) : Prop :=
  (x - center).val ≤ radius ∨ (center - x).val ≤ radius

omit [NeZero L] in
theorem withinCyclicRadius_mono {r R : ℕ} {a x : Fin L} (h : r ≤ R)
    (hx : withinCyclicRadius r a x) : withinCyclicRadius R a x :=
  hx.imp (fun h₁ => h₁.trans h) (fun h₂ => h₂.trans h)

omit [NeZero L] in
private theorem nextBalancedCell_eq_add_one [NeZero (L / ell)] (i : Fin (L / ell)) :
    nextBalancedCell i = i + 1 := by
  apply Fin.ext
  change (i.val + 1) % (L / ell) = (i + 1).val
  rw [Fin.val_add, Fin.val_one', Nat.add_mod i.val 1, Nat.mod_eq_of_lt i.isLt]

theorem balancedArc_next_start (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (i : Fin (L / ell)) :
    (balancedArc hℓ hsize (nextBalancedCell i)).start =
      (balancedArc hℓ hsize i).start + (balancedCellWidth L ell i : Fin L) := by
  have hc := (balancedCut_cell_bounds hℓ hsize i).1
  have hcut : (balancedArc hℓ hsize i).start.val + balancedCellWidth L ell i =
      balancedCut L ell (i.val + 1) := by
    change balancedCut L ell i.val + (balancedCut L ell (i.val + 1) - balancedCut L ell i.val) = _
    omega
  apply Fin.ext
  rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, hcut]
  by_cases hn : i.val + 1 < L / ell
  · have hi : (nextBalancedCell i).val = i.val + 1 := Nat.mod_eq_of_lt hn
    change balancedCut L ell (nextBalancedCell i).val = _
    rw [hi, Nat.mod_eq_of_lt]
    exact (balancedCut_strictMono L ell hℓ hn).trans_eq (balancedCut_end L ell hℓ hsize)
  · have hi : i.val + 1 = L / ell := by have hi := i.isLt; omega
    have hz : (nextBalancedCell i).val = 0 := by
      change (i.val + 1) % (L / ell) = 0
      rw [hi, Nat.mod_self]
    change balancedCut L ell (nextBalancedCell i).val = _
    rw [hz, hi, balancedCut_end L ell hℓ hsize, Nat.mod_self]
    simp [balancedCut]

omit [NeZero L] in
private theorem balancedArc_contains_within (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (i : Fin (L / ell)) {x : Fin L} (hx : (balancedArc hℓ hsize i).contains x) :
    (x - (balancedArc hℓ hsize i).start).val ≤ balancedCellWidth L ell i := by
  change (x - (balancedArc hℓ hsize i).start).val ≤ balancedCellWidth L ell i - 1 at hx
  exact hx.trans (Nat.sub_le _ _)

theorem adjacentBalancedCells_within_radius (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (i : Fin (L / ell)) {x : Fin L}
    (hx : (balancedArc hℓ hsize i).contains x ∨ (balancedArc hℓ hsize (nextBalancedCell i)).contains x) :
    withinCyclicRadius (2 * (ell + 1)) (balancedArc hℓ hsize i).start x ∧
      withinCyclicRadius (2 * (ell + 1)) (balancedArc hℓ hsize (nextBalancedCell i)).start x := by
  let a := (balancedArc hℓ hsize i).start
  let b := (balancedArc hℓ hsize (nextBalancedCell i)).start
  let w := balancedCellWidth L ell i
  have hb : b = a + (w : Fin L) := balancedArc_next_start hℓ hsize i
  have hw : w ≤ ell + 1 := (balancedCellWidth_bounds i).2
  change withinCyclicRadius (2 * (ell + 1)) a x ∧ withinCyclicRadius (2 * (ell + 1)) b x
  rcases hx with hx | hx
  · have hd : (x - a).val ≤ w := balancedArc_contains_within hℓ hsize i hx
    refine ⟨Or.inl (hd.trans (hw.trans (by omega))), Or.inr ?_⟩
    let d := (x - a).val
    have hcast : (x - a : Fin L) + ((w - d : ℕ) : Fin L) = (w : Fin L) := by
      conv_lhs => arg 1; rw [← Fin.cast_val_eq_self (x - a)]
      rw [← Nat.cast_add, Nat.add_comm d, Nat.sub_add_cancel hd]
    have he : b - x = ((w - d : ℕ) : Fin L) := by
      rw [hb, ← hcast]
      abel
    rw [he, Fin.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · have hnext := (balancedCellWidth_bounds (nextBalancedCell i)).2
    have hd : (x - b).val ≤ ell + 1 := (balancedArc_contains_within hℓ hsize _ hx).trans hnext
    refine ⟨Or.inl ?_, Or.inl (hd.trans (by omega))⟩
    have he : x - a = x - b + (w : Fin L) := by rw [hb]; abel
    rw [he, Fin.val_add, Fin.val_natCast]
    have hsum : (x - b).val + w % L ≤ (ell + 1) + (ell + 1) :=
      Nat.add_le_add hd ((Nat.mod_le _ _).trans hw)
    exact (Nat.mod_le _ _).trans (hsum.trans (by omega))

/-- The two tangent coordinates of a physical vertex lie in the specified
balanced cell. The transverse block is carried by the slab vertex itself. -/
def vertexInBalancedCell (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (frame : Equiv.Perm Axis)
    (v : Vertex L) (c : CoarseVertex (L / ell)) : Prop :=
  (balancedArc hℓ hsize c.1).contains (v (frame 0)) ∧ (balancedArc hℓ hsize c.2).contains (v (frame 1))

/-- Each seam path uses vertices only in the two cells indexed by the
endpoints of its positively oriented macro edge. -/
theorem seamCorridor_in_macro_cells [NeZero (L / ell)] (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (frame : Equiv.Perm Axis) (W : ℕ) (hW : W < ell)
    (e : CoarseEdge (L / ell)) {v : Vertex L}
    (hv : v ∈ seamCorridor frame W (coarseEdgeSeamKey L ell e)) :
    vertexInBalancedCell hℓ hsize frame v (edgeStart e) ∨ vertexInBalancedCell hℓ hsize frame v (edgeEnd e) := by
  cases e with
  | inl c =>
    obtain ⟨hx, hy⟩ := hv
    have hrow := trimmedCellInterior_in_cell hℓ hsize W c.2 hy
    have hcol := seamBand_in_adjacentCells hℓ hsize W hW c.1 hx
    rw [nextBalancedCell_eq_add_one] at hcol
    exact hcol.imp (fun h => ⟨h, hrow⟩) (fun h => ⟨h, hrow⟩)
  | inr c =>
    obtain ⟨hy, hx⟩ := hv
    have hcol := trimmedCellInterior_in_cell hℓ hsize W c.1 hx
    have hrow := seamBand_in_adjacentCells hℓ hsize W hW c.2 hy
    rw [nextBalancedCell_eq_add_one] at hrow
    exact hrow.imp (fun h => ⟨hcol, h⟩) (fun h => ⟨hcol, h⟩)

/-- Both tangent coordinates are close to the first vertex of the cell. -/
def vertexNearBalancedStart (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (frame : Equiv.Perm Axis)
    (radius : ℕ) (v : Vertex L) (c : CoarseVertex (L / ell)) : Prop :=
  withinCyclicRadius radius (balancedArc hℓ hsize c.1).start (v (frame 0)) ∧
    withinCyclicRadius radius (balancedArc hℓ hsize c.2).start (v (frame 1))

omit [NeZero L] in
theorem vertexInBalancedCell_near_start (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (frame : Equiv.Perm Axis)
    {v : Vertex L} {c : CoarseVertex (L / ell)} (hv : vertexInBalancedCell hℓ hsize frame v c) :
    vertexNearBalancedStart hℓ hsize frame (2 * (ell + 1)) v c := by
  refine ⟨Or.inl ?_, Or.inl ?_⟩
  · exact (balancedArc_contains_within hℓ hsize c.1 hv.1).trans
      ((balancedCellWidth_bounds c.1).2.trans (by omega))
  · exact (balancedArc_contains_within hℓ hsize c.2 hv.2).trans
      ((balancedCellWidth_bounds c.2).2.trans (by omega))

/-- The two endpoint cells see every connector vertex within the stated
macro radius, even if the connector crosses the periodic origin. -/
theorem seamCorridor_near_macro_starts [NeZero (L / ell)] (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (frame : Equiv.Perm Axis) (W : ℕ) (hW : W < ell)
    (e : CoarseEdge (L / ell)) {v : Vertex L}
    (hv : v ∈ seamCorridor frame W (coarseEdgeSeamKey L ell e)) :
    vertexNearBalancedStart hℓ hsize frame (2 * (ell + 1)) v (edgeStart e) ∧
      vertexNearBalancedStart hℓ hsize frame (2 * (ell + 1)) v (edgeEnd e) := by
  cases e with
  | inl c =>
    obtain ⟨hx, hy⟩ := hv
    have hrow := trimmedCellInterior_in_cell hℓ hsize W c.2 hy
    have hcol := adjacentBalancedCells_within_radius hℓ hsize c.1 (seamBand_in_adjacentCells hℓ hsize W hW c.1 hx)
    rw [nextBalancedCell_eq_add_one] at hcol
    have hy' : withinCyclicRadius (2 * (ell + 1)) (balancedArc hℓ hsize c.2).start (v (frame 1)) :=
      Or.inl ((balancedArc_contains_within hℓ hsize c.2 hrow).trans
        ((balancedCellWidth_bounds c.2).2.trans (by omega)))
    exact ⟨⟨hcol.1, hy'⟩, ⟨hcol.2, hy'⟩⟩
  | inr c =>
    obtain ⟨hy, hx⟩ := hv
    have hcol := trimmedCellInterior_in_cell hℓ hsize W c.1 hx
    have hrow := adjacentBalancedCells_within_radius hℓ hsize c.2 (seamBand_in_adjacentCells hℓ hsize W hW c.2 hy)
    rw [nextBalancedCell_eq_add_one] at hrow
    have hx' : withinCyclicRadius (2 * (ell + 1)) (balancedArc hℓ hsize c.1).start (v (frame 0)) :=
      Or.inl ((balancedArc_contains_within hℓ hsize c.1 hcol).trans
        ((balancedCellWidth_bounds c.1).2.trans (by omega)))
    exact ⟨⟨hx', hrow.1⟩, ⟨hx', hrow.2⟩⟩


end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabMacroMarkGeometry

-- P1 SOURCE PaperA.SlabMacroMarkPaths block
/-
module

public import PaperA.SlabMacroMarkGeometry
public import PaperA.SlabSeamConnectorProbability

/-! Join the reached first-stage cell components using one reserved open
connector per successful seam. Adjacent enlarged marks intersect at a real
slab vertex and use only open edges of bounded tangent radius. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped Classical
open PaperA.FK PaperA.FK.Slab PaperA.Ising PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan PaperA.ThermalDynamics

variable {L ell k s R h : ℕ} [NeZero L] [NeZero (L / ell)]
variable {j : SlabDirection} {B : SlabBlock L k}

/-- A physical mark is the component of its root in the specified edge set. -/
structure RootedSlabMark (j : SlabDirection) (B : SlabBlock L k) where
  root : SlabVertex j B
  edges : Finset (SlabInternalEdge k j B)

def markContains (m : RootedSlabMark j B) (v : SlabVertex j B) : Prop :=
  Reach (slabGraph j B) m.edges m.root v

omit [NeZero (L / ell)] in
theorem mark_connected (m : RootedSlabMark j B) {u v : SlabVertex j B}
    (hu : markContains m u) (hv : markContains m v) : Reach (slabGraph j B) m.edges u v := by
  unfold markContains at hu hv
  rw [← componentOf_eq_iff_reach] at hu hv ⊢
  exact hu.symm.trans hv

/-- Each cell mark keeps its own first-stage edges and the chosen paths on
all incident seams. Unused seams are supplied with the empty edge set. -/
def enlargedMacroMark (C : CoarseVertex (L / ell) → RootedSlabMark j B)
    (bridge : CoarseEdge (L / ell) → Finset (SlabInternalEdge k j B)) (v : CoarseVertex (L / ell)) :
    RootedSlabMark j B :=
  ⟨(C v).root, (C v).edges ∪
    (Finset.univ.filter fun e => edgeStart e = v ∨ edgeEnd e = v).biUnion bridge⟩

theorem enlargedMacroMark_edges_subset (C : CoarseVertex (L / ell) → RootedSlabMark j B)
    (bridge : CoarseEdge (L / ell) → Finset (SlabInternalEdge k j B))
    (A ω : Finset (SlabInternalEdge k j B)) (hC : ∀ v, (C v).edges ⊆ A) (hbridge : ∀ e, bridge e ⊆ ω)
    (v : CoarseVertex (L / ell)) : (enlargedMacroMark C bridge v).edges ⊆ A ∪ ω := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union_left _ (hC v ha)
  · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_union_right _ (hbridge e he)

/-- Successful neighboring marks intersect at the actual right-side
endpoint of the selected connector. -/
theorem enlargedMacroMarks_intersect (C : CoarseVertex (L / ell) → RootedSlabMark j B)
    (bridge : CoarseEdge (L / ell) → Finset (SlabInternalEdge k j B))
    (e : CoarseEdge (L / ell)) (u v : SlabVertex j B)
    (hl : markContains (C (edgeStart e)) u) (hr : markContains (C (edgeEnd e)) v)
    (hb : Reach (slabGraph j B) (bridge e) u v) :
    markContains (enlargedMacroMark C bridge (edgeStart e)) v ∧
      markContains (enlargedMacroMark C bridge (edgeEnd e)) v := by
  constructor
  · have hs : bridge e ⊆ (enlargedMacroMark C bridge (edgeStart e)).edges := by
      intro a ha
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, ha⟩
    exact (reach_mono _ Finset.subset_union_left hl).trans (reach_mono _ hs hb)
  · exact reach_mono _ Finset.subset_union_left hr

/-- Every vertex reached in the enlarged mark lies within the paper's
macro radius, with the original periodic coordinates and free transverse block. -/
theorem enlargedMacroMark_radius (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (W : ℕ) (hW : W < ell)
    (C : CoarseVertex (L / ell) → RootedSlabMark j B)
    (bridge : CoarseEdge (L / ell) → Finset (SlabInternalEdge k j B))
    (hroot : ∀ v, vertexInBalancedCell hℓ hsize (slabAxisFrame j) (C v).root.val v)
    (hC : ∀ v a, a ∈ (C v).edges → ∀ z : SlabVertex j B,
      (slabGraph j B).src a = z ∨ (slabGraph j B).dst a = z →
      vertexInBalancedCell hℓ hsize (slabAxisFrame j) z.val v)
    (hbridge : ∀ e a, a ∈ bridge e → ∀ z : SlabVertex j B,
      (slabGraph j B).src a = z ∨ (slabGraph j B).dst a = z →
      z.val ∈ seamCorridor (slabAxisFrame j) W (coarseEdgeSeamKey L ell e))
    (v : CoarseVertex (L / ell)) (z : SlabVertex j B)
    (hz : markContains (enlargedMacroMark C bridge v) z) :
    vertexNearBalancedStart hℓ hsize (slabAxisFrame j) (3 * (ell + 1)) z.val v := by
  have hn : vertexNearBalancedStart hℓ hsize (slabAxisFrame j) (2 * (ell + 1)) z.val v := by
    change Reach (slabGraph j B) (enlargedMacroMark C bridge v).edges (C v).root z at hz
    induction hz with
    | refl => exact vertexInBalancedCell_near_start hℓ hsize (slabAxisFrame j) (hroot v)
    | @tail x y _ hs _ =>
      obtain ⟨a, ha, he⟩ := hs
      have hy : (slabGraph j B).src a = y ∨ (slabGraph j B).dst a = y :=
        he.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
      rcases Finset.mem_union.mp ha with ha | ha
      · exact vertexInBalancedCell_near_start hℓ hsize (slabAxisFrame j) (hC v a ha y hy)
      · obtain ⟨e, he, hea⟩ := Finset.mem_biUnion.mp ha
        have hnear := seamCorridor_near_macro_starts hℓ hsize (slabAxisFrame j) W hW e (hbridge e a hea y hy)
        rcases (Finset.mem_filter.mp he).2 with h | h
        · exact h ▸ hnear.1
        · exact h ▸ hnear.2
  exact ⟨withinCyclicRadius_mono (by omega) hn.1, withinCyclicRadius_mono (by omega) hn.2⟩

/-- Use one open connector from each successful interface to build connected
marks that intersect at every successful macro edge. The whole family uses
the original first-stage and reserved fields. -/
theorem exists_enlargedMacroMarks_of_connectors (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (hW : connectorBandWidth s R h < ell)
    (C : CoarseVertex (L / ell) → RootedSlabMark j B)
    (A ω : Finset (SlabInternalEdge k j B)) (hCopen : ∀ v, (C v).edges ⊆ A)
    (hroot : ∀ v, vertexInBalancedCell hℓ hsize (slabAxisFrame j) (C v).root.val v)
    (hC : ∀ v a, a ∈ (C v).edges → ∀ z : SlabVertex j B,
      (slabGraph j B).src a = z ∨ (slabGraph j B).dst a = z →
      vertexInBalancedCell hℓ hsize (slabAxisFrame j) z.val v)
    (J : Finset (CoarseEdge (L / ell)))
    (f : ∀ e : ↥J, SeamConnectorFamily j B s R h (coarseEdgeSeamKey L ell e.val))
    (hl : ∀ e : ↥J, ∀ u, markContains (C (edgeStart e.val)) ((f e).leftEnd u))
    (hr : ∀ e : ↥J, ∀ u, markContains (C (edgeEnd e.val)) ((f e).rightEnd u))
    (hopen : ∀ e : ↥J, HasOpenSeamConnector (f e) ω) :
    ∃ M : CoarseVertex (L / ell) → RootedSlabMark j B,
      (∀ v, (M v).root = (C v).root ∧ (M v).edges ⊆ A ∪ ω) ∧
      (∀ v z, markContains (M v) z →
        vertexNearBalancedStart hℓ hsize (slabAxisFrame j) (3 * (ell + 1)) z.val v) ∧
      ∀ e ∈ J, ∃ z, markContains (M (edgeStart e)) z ∧ markContains (M (edgeEnd e)) z := by
  choose row hrow using hopen
  let bridge (e : CoarseEdge (L / ell)) : Finset (SlabInternalEdge k j B) :=
    if he : e ∈ J then (f ⟨e, he⟩).path (row ⟨e, he⟩) else ∅
  have heq (e : ↥J) : bridge e.val = (f e).path (row e) := by
    exact dite_eq_left e.property
  have hbridge (e : CoarseEdge (L / ell)) : bridge e ⊆ ω := by
    by_cases he : e ∈ J
    · exact (heq ⟨e, he⟩).symm ▸ hrow ⟨e, he⟩
    · simp [bridge, he]
  have hcor (e : CoarseEdge (L / ell)) (a : SlabInternalEdge k j B) (ha : a ∈ bridge e)
      (z : SlabVertex j B) (hz : (slabGraph j B).src a = z ∨ (slabGraph j B).dst a = z) :
      z.val ∈ seamCorridor (slabAxisFrame j) (connectorBandWidth s R h) (coarseEdgeSeamKey L ell e) := by
    have he : e ∈ J := by
      by_contra he
      simp [bridge, he] at ha
    let i : ↥J := ⟨e, he⟩
    have hp := (f i).inCorridor (row i) a ((heq i) ▸ ha)
    rcases hz with h | h <;> subst z
    · exact hp.1
    · exact hp.2
  refine ⟨enlargedMacroMark C bridge, fun v => ⟨rfl, enlargedMacroMark_edges_subset C bridge A ω hCopen hbridge v⟩,
    enlargedMacroMark_radius hℓ hsize _ hW C bridge hroot hC hcor, ?_⟩
  intro e he
  let i : ↥J := ⟨e, he⟩
  exact ⟨(f i).rightEnd (row i), enlargedMacroMarks_intersect C bridge e _ _
    (hl i (row i)) (hr i (row i)) ((heq i).symm ▸ (f i).reach (row i))⟩


end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabMacroMarkPaths

-- P1 SOURCE PaperA.SlabMacroMarkPlacement block
/-
module

public import PaperA.SlabMacroScanTests
public import PaperA.SlabRectangleMarks

/-! Each successful macro rectangle gives a connected microscopic mark
inside the appropriate zone or corridor of the original scan. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.PauliSlabFilling PaperA.PauliSlabAuxiliary PaperA.ThermalDynamics

variable {L ell r k : ℕ} [NeZero L] [NeZero (L / ell)]
variable {j : SlabDirection} {B : SlabBlock L k}
variable (g : MacroScanGeometry L ell r)

/-- The physical zone, or the physical tube in the direction of the test. -/
def rectangleArcs (T : Fin 2 → Arc L) (vertical long : Bool) (i l : Fin (L / r)) : Axis → Arc L :=
  if vertical then ScanMesh.box (g.arc l false) (g.arc i long) T
  else ScanMesh.box (g.arc i long) (g.arc l false) T

omit [NeZero (L / ell)] in
private theorem scan_arc_short (i : Fin (L / r)) (long : Bool) : (g.arc i long).width + 1 < L := by
  have h := g.scan.short i
  have hr := g.mesh_pos
  have hs := g.mesh_short
  change 2 * (g.scan.circle.width i + 2 * (r / 10)) < L at h
  rw [g.arc_width]
  cases long <;> simp only [span, Bool.false_eq_true, ite_false, ite_true, zero_add] <;> omega

omit [NeZero (L / ell)] in
theorem rectangleArcs_short (hk : 0 < k) (hproper : k < L) (vertical long : Bool)
    (i l : Fin (L / r)) (a : Axis) : (g.rectangleArcs (slabScanArcs B hk hproper) vertical long i l a).width + 1 < L := by
  have ht (t : Fin 2) : ((slabScanArcs B hk hproper) t).width + 1 < L := by
    rw [slabScanArcs_width B hk hproper t]
    exact hproper
  cases vertical <;> fin_cases a
  · exact g.scan_arc_short i long
  · exact g.scan_arc_short l false
  · exact ht 0
  · exact ht 1
  · exact g.scan_arc_short l false
  · exact g.scan_arc_short i long
  · exact ht 0
  · exact ht 1

omit [NeZero (L / ell)] [NeZero L] in
private theorem transverse_mem_scanArc (hk : 0 < k) (hproper : k < L) (v : SlabVertex j B) (t : Fin 2) :
    (slabScanArcs B hk hproper t).contains (v.val (slabAxisFrame j (Fin.natAdd 2 t))) := by
  rw [slabAxisFrame_transverse]
  let x := v.val (transverseAxis (tangentDirection j) t)
  have h : (B t).val * k ≤ x.val ∧ x.val < ((B t).val + 1) * k := v.property t
  change (x - (blockArc (B t) hk hproper).start).val ≤ k - 1
  have hs : (blockArc (B t) hk hproper).start.val = (B t).val * k := rfl
  have ht := (blockArc (B t) hk hproper).start.isLt
  have he : L - (blockArc (B t) hk hproper).start.val + x.val = L + (x.val - (B t).val * k) := by omega
  rw [Fin.val_sub, he, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  rw [Nat.add_mul, one_mul] at h
  omega

/-- All four physical coordinates of a reached vertex fit the original
tube, including its two free transverse intervals. -/
theorem rectangleArcs_contains_vertex (hk : 0 < k) (hproper : k < L)
    (vertical long : Bool) (i l : Fin (L / r)) (p : RectangleSite (g.count i long) (g.count l false))
    (v : SlabVertex j B)
    (hnear : vertexNearBalancedStart g.cell_pos g.cell_size (slabAxisFrame j) (3 * (ell + 1))
      v.val (g.rectangleEmbedding vertical long i l p)) :
    ∀ a : Axis,
      (g.rectangleArcs (slabScanArcs B hk hproper) vertical long i l a).contains (v.val (slabAxisFrame j a)) := by
  rw [g.rectangleEmbedding_eq] at hnear
  intro a
  cases vertical <;> fin_cases a
  · exact g.arc_contains_of_mark i long p.1 hnear.1
  · exact g.arc_contains_of_mark l false p.2 hnear.2
  · exact transverse_mem_scanArc hk hproper v 0
  · exact transverse_mem_scanArc hk hproper v 1
  · exact g.arc_contains_of_mark l false p.2 hnear.1
  · exact g.arc_contains_of_mark i long p.1 hnear.2
  · exact transverse_mem_scanArc hk hproper v 0
  · exact transverse_mem_scanArc hk hproper v 1

/-- Physical marks read from one macro field. Both good endpoints of a
macro edge have intersecting marks in the same open slab configuration. -/
structure PhysicalMacroMarks (ω : Finset (SlabInternalEdge k j B))
    (good : CoarseVertex (L / ell) → Prop) where
  mark : CoarseVertex (L / ell) → RootedSlabMark j B
  open_edges : ∀ v, (mark v).edges ⊆ ω
  radius : ∀ a v, markContains (mark a) v →
    vertexNearBalancedStart g.cell_pos g.cell_size (slabAxisFrame j) (3 * (ell + 1)) v.val a
  meet : ∀ e : CoarseEdge (L / ell), good (edgeStart e) → good (edgeEnd e) →
    ∃ z, markContains (mark (edgeStart e)) z ∧ markContains (mark (edgeEnd e)) z

namespace PhysicalMacroMarks

variable {g}
variable {ω : Finset (SlabInternalEdge k j B)} {good : CoarseVertex (L / ell) → Prop}
variable (M : g.PhysicalMacroMarks (j := j) (B := B) ω good)

def rectangleMark (vertical long : Bool) (i l : Fin (L / r))
    (path : LeftRightWalk (fun p => good (g.rectangleEmbedding vertical long i l p))) : RootedSlabMark j B :=
  walkMark (fun p => rootedComponentMark (M.mark (g.rectangleEmbedding vertical long i l p)))
    path.sites path.start

theorem rectangleMark_contains_visited (vertical long : Bool) (i l : Fin (L / r))
    (path : LeftRightWalk (fun p => good (g.rectangleEmbedding vertical long i l p)))
    (p : RectangleSite (g.count i long) (g.count l false)) (hp : p ∈ path.sites)
    (v : SlabVertex j B) (hv : markContains (M.mark (g.rectangleEmbedding vertical long i l p)) v) :
    markContains (M.rectangleMark vertical long i l path) v := by
  apply walkMark_contains_mark _ path.walk _ _ hp _ (rootedComponentMark_contains _ _ hv)
  intro x hx y hy hxy
  obtain ⟨e, he⟩ := g.rectangleEmbedding_nearest vertical long i l x y hxy
  have m (a b : RectangleSite (g.count i long) (g.count l false))
      (hs : edgeStart e = g.rectangleEmbedding vertical long i l a)
      (ht : edgeEnd e = g.rectangleEmbedding vertical long i l b)
      (ha : good (g.rectangleEmbedding vertical long i l a)) (hb : good (g.rectangleEmbedding vertical long i l b)) :
      ∃ z, markContains (rootedComponentMark (M.mark (g.rectangleEmbedding vertical long i l a))) z ∧
        markContains (rootedComponentMark (M.mark (g.rectangleEmbedding vertical long i l b))) z := by
    obtain ⟨z, h₁, h₂⟩ := M.meet e (hs.symm ▸ ha) (ht.symm ▸ hb)
    exact ⟨z, rootedComponentMark_contains _ _ (hs ▸ h₁), rootedComponentMark_contains _ _ (ht ▸ h₂)⟩
  rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact m x y hs ht (path.all_good x hx) (path.all_good y hy)
  · obtain ⟨z, h₁, h₂⟩ := m y x hs ht (path.all_good y hy) (path.all_good x hx)
    exact ⟨z, h₂, h₁⟩

set_option maxHeartbeats 600000 in
theorem rectangleMark_root_inside (hL : 5 ≤ L) (hk : 0 < k) (hproper : k < L)
    (vertical long : Bool) (i l : Fin (L / r))
    (path : LeftRightWalk (fun p => good (g.rectangleEmbedding vertical long i l p))) :
    insideWord (g.rectangleArcs (slabScanArcs B hk hproper) vertical long i l)
      (framedVertexWord (M.rectangleMark vertical long i l path).root) := by
  apply framedSlabVertex_insideWord_of_mem hL
  exact g.rectangleArcs_contains_vertex hk hproper vertical long i l path.start _
    (M.radius _ _ Relation.ReflTransGen.refl)

theorem rectangleMark_edges_inside (hL : 5 ≤ L) (hk : 0 < k) (hproper : k < L)
    (vertical long : Bool) (i l : Fin (L / r))
    (path : LeftRightWalk (fun p => good (g.rectangleEmbedding vertical long i l p)))
    (e : SlabInternalEdge k j B) (he : e ∈ (M.rectangleMark vertical long i l path).edges) :
    e ∈ ω ∧ insideWord (g.rectangleArcs (slabScanArcs B hk hproper) vertical long i l) (framedEdgeCode hL j B e) := by
  obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp he
  let c := g.rectangleEmbedding vertical long i l a
  have hm := rootedComponentMark_endpoints (M.mark c) ha
  have hs := g.rectangleArcs_contains_vertex hk hproper vertical long i l a _ (M.radius c _ hm.1)
  have hd := g.rectangleArcs_contains_vertex hk hproper vertical long i l a _ (M.radius c _ hm.2)
  exact ⟨M.open_edges c (rootedComponentMark_edges_subset _ ha),
    framedSlabEdge_insideWord_of_endpoints hL _ (g.rectangleArcs_short hk hproper vertical long i l) _ (fun t => ⟨hs t, hd t⟩)⟩

end PhysicalMacroMarks

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabMacroMarkPlacement

-- P1 SOURCE PaperA.SlabMacroPrimitiveProduct block
/-
module

public import PaperA.SlabMacroScanTail
public import PaperA.SlabSeamPrimitiveCoupling

/-! Combine the thinned site field and the stage-dependent seam couplings
on the primitive labels of the actual macro torus. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabScan PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L ell k s R h : ℕ} [NeZero L] [NeZero (L / ell)]
variable {j : SlabDirection} {B : SlabBlock L k}

/-- Site failures extracted from the failed primitive set. -/
def siteFailures {n : ℕ} (bad : MacroFailures n) : Finset (CoarseVertex n) :=
  restrictEdges ⟨Sum.inl, Sum.inl_injective⟩ bad

/-- Seam failures extracted using the physical seam indexing. -/
def seamFailures (L ell : ℕ) (bad : MacroFailures (L / ell)) : Finset (SeamKey L ell) :=
  restrictEdges ⟨fun i => Sum.inr ((coarseEdgeSeamKey L ell).symm i),
    Sum.inr_injective.comp (coarseEdgeSeamKey L ell).symm.injective⟩ bad

omit [NeZero L] [NeZero (L / ell)] in
theorem primitive_bernoulli_eq_site_mul_seam (δ : ℝ) (bad : MacroFailures (L / ell)) :
    bernoulliMass δ bad = bernoulliMass δ (siteFailures bad) * bernoulliMass δ (seamFailures L ell bad) := by
  unfold bernoulliMass selected
  rw [Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro v _
    have he : v ∈ siteFailures bad ↔ Sum.inl v ∈ bad := mem_restrictEdges _ _ _
    by_cases h : Sum.inl v ∈ bad <;> simp [h, he]
  · rw [← Equiv.prod_comp (coarseEdgeSeamKey L ell).symm]
    apply Finset.prod_congr rfl
    intro i _
    have he : i ∈ seamFailures L ell bad ↔ Sum.inr ((coarseEdgeSeamKey L ell).symm i) ∈ bad :=
      mem_restrictEdges _ _ _
    by_cases h : Sum.inr ((coarseEdgeSeamKey L ell).symm i) ∈ bad <;> simp [h, he]

/-- Summing the actual reserved samples and the whole first stage factors
the two lower fields on the original macro labels. The active interfaces
and their path families may depend on all first-stage data. -/
theorem combined_primitive_failure_mass {Stage : Type*} [Fintype Stage]
    (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L) (hW : 2 * connectorBandWidth s R h < ell)
    (ζ δ : ℝ) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hδ₁ : δ ≤ 1)
    (hδ : seamBridgeFailure ell s R h ζ ≤ δ)
    (J : Stage → Finset (SeamKey L ell))
    (f : ∀ a, ∀ i : ↥(J a), SeamConnectorFamily j B s R h i.val)
    (μ : Stage → Finset (CoarseVertex (L / ell)) → ℝ)
    (hμ : ∀ A, ∑ a, μ a A = bernoulliMass δ A) (bad : MacroFailures (L / ell)) :
    (∑ a : Stage, ∑ ω : Finset (Check (L := L)), μ a (siteFailures bad) *
      seamStageCoupling (J a) (f a) ζ δ (fun i => decide (i ∉ seamFailures L ell bad)) ω) = bernoulliMass δ bad := by
  calc
    _ = ∑ a, μ a (siteFailures bad) * bernoulliMass δ (seamFailures L ell bad) := by
      exact Finset.sum_congr rfl (fun a _ => seamStageCoupling_lower (J a) (f a) hℓ hsize hW
        ζ δ hζ₀ hζ₁ hδ₁ hδ (seamFailures L ell bad) (μ a (siteFailures bad)))
    _ = bernoulliMass δ bad := by
      rw [← Finset.sum_mul, hμ, primitive_bernoulli_eq_site_mul_seam]

omit [NeZero L] in
theorem goodMacroSite_has_lower_site (bad : MacroFailures (L / ell)) {v : CoarseVertex (L / ell)}
    (hv : goodMacroSite bad v) : v ∉ siteFailures bad := by
  rw [siteFailures, mem_restrictEdges]
  intro h
  exact hv ⟨0, h⟩

omit [NeZero L] in
theorem goodMacroSite_has_outgoing_seam (bad : MacroFailures (L / ell)) (e : CoarseEdge (L / ell))
    (hv : goodMacroSite bad (edgeStart e)) : coarseEdgeSeamKey L ell e ∉ seamFailures L ell bad := by
  rw [seamFailures, mem_restrictEdges]
  change Sum.inr ((coarseEdgeSeamKey L ell).symm (coarseEdgeSeamKey L ell e)) ∉ bad
  rw [Equiv.symm_apply_apply]
  cases e with
  | inl v => exact fun hh => hv ⟨1, hh⟩
  | inr v => exact fun hh => hv ⟨2, hh⟩

/-- At every active outgoing interface of a good macro site, positive
coupling mass gives an actual fully open chosen connector. -/
theorem active_goodMacroSite_has_connector (J : Finset (SeamKey L ell))
    (f : ∀ i : ↥J, SeamConnectorFamily j B s R h i.val)
    (ζ δ : ℝ) (bad : MacroFailures (L / ell)) (ω : Finset (Check (L := L))) (e : CoarseEdge (L / ell))
    (he : coarseEdgeSeamKey L ell e ∈ J) (hv : goodMacroSite bad (edgeStart e))
    (h : seamStageCoupling J f ζ δ (fun i => decide (i ∉ seamFailures L ell bad)) ω ≠ 0) :
    HasOpenSeamConnector (f ⟨coarseEdgeSeamKey L ell e, he⟩) (restrictEdges (slabEdgeEmbedding j B) ω) := by
  by_contra hn
  exact h (seamStageCoupling_forbidden J f ζ δ _ ω ⟨coarseEdgeSeamKey L ell e, he⟩
    (decide_eq_true (goodMacroSite_has_outgoing_seam bad e hv)) hn)

/-- On the support of the seam coupling, good lower sites with active
physical interfaces supply all of the mark inputs to the original scan. -/
theorem physicalMacroMarks_of_primitive_support {r : ℕ} (g : MacroScanGeometry L ell r)
    (hW : connectorBandWidth s R h < ell)
    (C : CoarseVertex (L / ell) → RootedSlabMark j B)
    (A ω : Finset (Check (L := L)))
    (hCopen : ∀ v, (C v).edges ⊆ restrictEdges (slabEdgeEmbedding j B) A)
    (hroot : ∀ v, vertexInBalancedCell g.cell_pos g.cell_size (slabAxisFrame j) (C v).root.val v)
    (hC : ∀ v e, e ∈ (C v).edges → ∀ z : SlabVertex j B,
      (slabGraph j B).src e = z ∨ (slabGraph j B).dst e = z →
      vertexInBalancedCell g.cell_pos g.cell_size (slabAxisFrame j) z.val v)
    (J : Finset (SeamKey L ell))
    (f : ∀ i : ↥J, SeamConnectorFamily j B s R h i.val)
    (hport : ∀ (e : CoarseEdge (L / ell)) (he : coarseEdgeSeamKey L ell e ∈ J)
      (u : ↥(f ⟨coarseEdgeSeamKey L ell e, he⟩).rows),
      markContains (C (edgeStart e)) ((f ⟨coarseEdgeSeamKey L ell e, he⟩).leftEnd u) ∧
        markContains (C (edgeEnd e)) ((f ⟨coarseEdgeSeamKey L ell e, he⟩).rightEnd u))
    (bad : MacroFailures (L / ell))
    (hactive : ∀ e : CoarseEdge (L / ell), goodMacroSite bad (edgeStart e) → goodMacroSite bad (edgeEnd e) →
      coarseEdgeSeamKey L ell e ∈ J)
    (ζ δ : ℝ)
    (hnz : seamStageCoupling J f ζ δ (fun i => decide (i ∉ seamFailures L ell bad)) ω ≠ 0) :
    Nonempty (g.PhysicalMacroMarks (restrictEdges (slabEdgeEmbedding j B) (A ∪ ω)) (goodMacroSite bad)) := by
  let G := Finset.univ.filter fun e : CoarseEdge (L / ell) => goodMacroSite bad (edgeStart e) ∧ goodMacroSite bad (edgeEnd e)
  have he (e : ↥G) := (Finset.mem_filter.mp e.property).2
  let active (e : ↥G) : coarseEdgeSeamKey L ell e.val ∈ J := hactive e.val (he e).1 (he e).2
  let f' (e : ↥G) := f ⟨coarseEdgeSeamKey L ell e.val, active e⟩
  have hopen (e : ↥G) : HasOpenSeamConnector (f' e) (restrictEdges (slabEdgeEmbedding j B) ω) :=
    active_goodMacroSite_has_connector J f ζ δ bad ω e.val (active e) (he e).1 hnz
  obtain ⟨M, hM, hR, hmeet⟩ := exists_enlargedMacroMarks_of_connectors g.cell_pos g.cell_size hW C
    (restrictEdges (slabEdgeEmbedding j B) A) (restrictEdges (slabEdgeEmbedding j B) ω)
    hCopen hroot hC G f' (fun e u => (hport e.val (active e) u).1)
    (fun e u => (hport e.val (active e) u).2) hopen
  refine ⟨⟨M, ?_, hR, ?_⟩⟩
  · intro v e hv
    have hm := (hM v).2 hv
    apply (mem_restrictEdges _ _ _).mpr
    rcases Finset.mem_union.mp hm with hm | hm
    · exact Finset.mem_union_left _ ((mem_restrictEdges _ _ _).mp hm)
    · exact Finset.mem_union_right _ ((mem_restrictEdges _ _ _).mp hm)
  · intro e hl hr
    exact hmeet e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hr⟩)


end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabMacroPrimitiveProduct

-- P1 SOURCE PaperA.SlabMacroReferenceTail block
/-
module

public import PaperA.SlabMacroGridTail

/-! Transfer from the actual two-stage sampling experiment to the
reference field in Appendix U. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.FiniteProductVariance PaperA.PauliSlabPotential PaperA.PauliSlabScan
open PaperA.ThermalFrame PaperA.ThermalDynamics

private theorem sum_eventMass_comm {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (P : X → Y → Prop) :
    (∑ x, μ x * eventMass ν (P x)) = (∑ y, eventMass μ (fun x => P x y) * ν y) := by
  simp_rw [eventMass, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  exact Finset.sum_comm

variable {L ell k r : ℕ} [NeZero L]
variable {j : SlabDirection} {B : SlabBlock L k}

local instance gridReferenceTailDecEq : DecidableEq (Option (GridCell L k ell)) := Classical.decEq _

local notation "Pair[" g "," hk "," hproper "," j "]" =>
  GridFirstStagePair j hk hproper (MacroScanGeometry.cell_pos g) (MacroScanGeometry.cell_size g)
local notation "density₁[" p₀ "," p₁ "]" => (p₁ - p₀) / 2
local notation "density₂[" w "," p₁ "]" => min ((2 * Real.exp (-w) / (1 + Real.exp (-w)) - p₁) / 2) (Real.exp (-w) / 2)

/-- The original reserved-field event uses the union of each local pair.
Keeping the two samples as separate coordinates gives exactly the same event mass. -/
theorem gridReservedEvent_eq_pair_sum (g : MacroScanGeometry L ell r) (hL : 5 ≤ L)
    (hk : 0 < k) (hproper : k < L) (j : SlabDirection) (w p₀ p₁ : ℝ)
    (P : Finset (Check (L := L)) → Prop) :
    gridReservedSprinklingEvent hL j hk hproper g.cell_pos g.cell_size w p₀ p₁ P =
      ∑ a : ∀ i, Pair[g,hk,hproper,j] i,
        gridFirstStageProductMass hL j hk hproper g.cell_pos g.cell_size p₀ (density₁[p₀,p₁]) a *
          eventMass (bernoulliMass (density₂[w,p₁])) (fun γ => P (g.gridFirstStageChecks hL hk hproper j a ∪ γ)) := by
  let σ : ℝ := density₁[p₀,p₁]
  let ζ : ℝ := density₂[w,p₁]
  let part := gridCheckPartition hL j hk hproper g.cell_pos g.cell_size
  let m := gridFirstStageMass hL j hk hproper g.cell_pos g.cell_size p₀ σ
  let μ := gridFirstStageProductMass hL j hk hproper g.cell_pos g.cell_size p₀ σ
  let ν : Finset (Check (L := L)) → ℝ := bernoulliMass ζ
  change (∑ x : ∀ i, Finset (gridEdgePart j hk hproper g.cell_pos g.cell_size i),
    (∏ i, m i (x i)) * eventMass ν (fun γ =>
      P (@Max.max _ (@Finset.instMax _ (Classical.decEq _)) (assembleEdges part x) γ))) = _
  have hu (A B : Finset (Check (L := L))) :
      @Max.max _ (@Finset.instMax _ (Classical.decEq _)) A B = A ∪ B := by
    ext c
    simp only [Finset.mem_union]
  simp only [hu]
  rw [sum_eventMass_comm (fun x => ∏ i, m i (x i)) ν (fun x γ => P (assembleEdges part x ∪ γ)),
    sum_eventMass_comm μ ν (fun a γ => P (g.gridFirstStageChecks hL hk hproper j a ∪ γ))]
  apply Finset.sum_congr rfl
  intro γ _
  have hp := gridFirstStagePairs_event hL j hk hproper g.cell_pos g.cell_size p₀ σ
    (fun x => P (assembleEdges part x ∪ γ))
  exact congrArg (· * ν γ) hp.symm

/-- Under the actual product law, success plus failure has mass one. -/
theorem gridReservedEvent_compl (g : MacroScanGeometry L ell r) (hL : 5 ≤ L)
    (hk : 0 < k) (hproper : k < L) (j : SlabDirection) (w p₀ p₁ : ℝ)
    (hp : 0 ≤ p₀ ∧ p₀ ≤ 1) (P : Finset (Check (L := L)) → Prop) :
    gridReservedSprinklingEvent hL j hk hproper g.cell_pos g.cell_size w p₀ p₁ P +
      gridReservedSprinklingEvent hL j hk hproper g.cell_pos g.cell_size w p₀ p₁ (fun ω => ¬ P ω) = 1 := by
  rw [g.gridReservedEvent_eq_pair_sum hL hk hproper j, g.gridReservedEvent_eq_pair_sum hL hk hproper j,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ a : ∀ i, Pair[g,hk,hproper,j] i,
        gridFirstStageProductMass hL j hk hproper g.cell_pos g.cell_size p₀ (density₁[p₀,p₁]) a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_add, eventMass_compl, bernoulliMass_sum, mul_one]
    _ = 1 := productWeight_sum _
      (gridFirstStagePairMass_sum hL j hk hproper g.cell_pos g.cell_size p₀ (density₁[p₀,p₁]) hp)

/-- For the increasing physical network event, domination of success
reverses on its complement in the two normalized probability laws. -/
theorem gridReference_failure_le_reserved (g : MacroScanGeometry L ell r) (hL : 5 ≤ L)
    (hk : 0 < k) (hproper : k < L) (j : SlabDirection) (B : SlabBlock L k)
    (w p₀ p₁ : ℝ) (hw : 0 < w) (hp₀ : 0 < p₀) (h₁ : p₀ < p₁)
    (h₂ : p₁ < 2 * Real.exp (-w) / (1 + Real.exp (-w))) :
    let P := slabNetworkOnChecks hL j hk hproper B r g.mesh_pos g.mesh_short
    gridReferenceEvent hL j hk hproper g.cell_pos g.cell_size w (fun ω => ¬ P ω) ≤
      gridReservedSprinklingEvent hL j hk hproper g.cell_pos g.cell_size w p₀ p₁ (fun ω => ¬ P ω) := by
  dsimp only
  have hu := Real.exp_pos (-w)
  have hu' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hq : 2 * Real.exp (-w) / (1 + Real.exp (-w)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hreserved := g.gridReservedEvent_compl hL hk hproper j w p₀ p₁ ⟨hp₀.le, by linarith⟩
    (slabNetworkOnChecks hL j hk hproper B r g.mesh_pos g.mesh_short)
  have href := gridReferenceEvent_compl hL j hk hproper g.cell_pos g.cell_size w hw.le
    (slabNetworkOnChecks hL j hk hproper B r g.mesh_pos g.mesh_short)
  have hgood := gridReservedSlabGoodMass_le_reference hL j hk hproper g.cell_pos g.cell_size B r
    g.mesh_pos g.mesh_short w p₀ p₁ hw hp₀ h₁ h₂
  unfold gridReferenceSlabGoodMass at hgood
  linarith

/-- A bound for the actual pair experiment is also a bound for the
complement of the reference slab network event. -/
theorem gridReference_failure_le_pair_sum (g : MacroScanGeometry L ell r) (hL : 5 ≤ L)
    (hk : 0 < k) (hproper : k < L) (j : SlabDirection) (B : SlabBlock L k)
    (w p₀ p₁ : ℝ) (hw : 0 < w) (hp₀ : 0 < p₀) (h₁ : p₀ < p₁)
    (h₂ : p₁ < 2 * Real.exp (-w) / (1 + Real.exp (-w))) :
    gridReferenceEvent hL j hk hproper g.cell_pos g.cell_size w
      (fun ω => ¬slabNetworkOnChecks hL j hk hproper B r g.mesh_pos g.mesh_short ω) ≤
    ∑ a : ∀ i, Pair[g,hk,hproper,j] i,
      gridFirstStageProductMass hL j hk hproper g.cell_pos g.cell_size p₀ (density₁[p₀,p₁]) a *
        eventMass (bernoulliMass (density₂[w,p₁])) (fun γ =>
          ¬slabNetworkOnChecks hL j hk hproper B r g.mesh_pos g.mesh_short
            (g.gridFirstStageChecks hL hk hproper j a ∪ γ)) := by
  have h := g.gridReference_failure_le_reserved hL hk hproper j B w p₀ p₁ hw hp₀ h₁ h₂
  dsimp only at h
  rwa [g.gridReservedEvent_eq_pair_sum hL hk hproper j] at h

omit [NeZero L] in
theorem seamDecay_pos (g : MacroScanGeometry L ell r) : 0 < seamDecay ell := by
  unfold seamDecay
  have he : (0 : ℝ) < ell := Nat.cast_pos.mpr g.cell_pos
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

omit [NeZero L] in
/-- The manuscript's macro-rectangle spacing is already sufficient for
the constant absorption in its exponential tail. -/
theorem log_two_le_seamDecay_mul (g : MacroScanGeometry L ell r) :
    Real.log 2 ≤ seamDecay ell * (r : ℝ) := by
  have hs : (100 * ell : ℕ) ≤ r := by have := g.spacing; omega
  have hs' : 100 * (ell : ℝ) ≤ r := by exact_mod_cast hs
  have he : (0 : ℝ) < 200 * ell := mul_pos (by norm_num) (Nat.cast_pos.mpr g.cell_pos)
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  unfold seamDecay
  rw [hlog, div_mul_eq_mul_div]
  apply (le_div_iff₀ he).mpr
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right hs' hl.le]

/-- At the original logarithmic mesh, a reference-field seam tail gives
the required success probability. The inherited decay can be smaller
than the seam rate. -/
theorem gridReferenceSlabGoodMass_ge_half_of_macro_tail (g : MacroScanGeometry L ell r)
    (hL : 5 ≤ L) (hL₇ : 7 ≤ L) (hk : 0 < k) (hproper : k < L)
    (j : SlabDirection) (B : SlabBlock L k) (w c : ℝ) (hw : 0 ≤ w)
    (hc : 0 < c) (hcs : c ≤ seamDecay ell) (hr : r = ⌈(4 / c) * Real.log (L : ℝ)⌉₊)
    (htail : gridReferenceEvent hL j hk hproper g.cell_pos g.cell_size w
      (fun ω => ¬slabNetworkOnChecks hL j hk hproper B r g.mesh_pos g.mesh_short ω) ≤
        20 * (L : ℝ)^2 * Real.exp (-(seamDecay ell * r))) :
    (1 / 2 : ℝ) ≤ gridReferenceSlabGoodMass hL j hk hproper g.cell_pos g.cell_size B r
      g.mesh_pos g.mesh_short w := by
  have hExp : Real.exp (-(seamDecay ell * (r : ℝ))) ≤ Real.exp (-(c * (r : ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcs (Nat.cast_nonneg r)))
  have hbad := htail.trans (mul_le_mul_of_nonneg_left hExp (by positivity))
  subst r
  exact gridReferenceSlabGoodMass_ge_half_of_seamTail hL j hk hproper g.cell_pos g.cell_size B hL₇ w c
    hw hc g.mesh_pos g.mesh_short hbad

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabMacroReferenceTail

-- P1 SOURCE PaperA.SlabMacroScanNetwork block
/-
module

public import PaperA.SlabMacroMarkPlacement

/-! Assemble the original physical network from all four kinds of macro
crossing. The corridor-to-junction contacts are actual common vertices. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped Classical
open PaperA.Cubical.Grid PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan PaperA.ThermalDynamics

variable {L ell r k : ℕ} [NeZero L] [NeZero (L / ell)] [NeZero (L / r)]
variable {j : SlabDirection} {B : SlabBlock L k}
variable {g : MacroScanGeometry L ell r}
variable {ω : Finset (SlabInternalEdge k j B)} {good : CoarseVertex (L / ell) → Prop}

/-- A successful walk for each of the scan rectangles in its own orientation. -/
abbrev ScanWalks (g : MacroScanGeometry L ell r) (good : CoarseVertex (L / ell) → Prop) :=
  ∀ (vertical long : Bool) (i l : Fin (L / r)),
    LeftRightWalk (fun p => good (g.rectangleEmbedding vertical long i l p))

private theorem rectangleNearest_swap {W H : ℕ} {a b : RectangleSite W H}
    (h : rectangleNearest a b) : rectangleNearest a.swap b.swap :=
  h.elim Or.inr Or.inl

omit [NeZero L] [NeZero (L / r)] in
private theorem junction_swapped_embedding (vertical : Bool) (i l : Fin (L / r))
    (p : RectangleSite (g.count l false) (g.count i false)) :
    g.rectangleEmbedding (!vertical) false l i p = g.rectangleEmbedding vertical false i l p.swap := by
  rw [g.rectangleEmbedding_eq, g.rectangleEmbedding_eq]
  cases vertical <;> rfl

variable (M : g.PhysicalMacroMarks (j := j) (B := B) ω good)

omit [NeZero (L / r)] in
private theorem junction_marks_meet (walks : ScanWalks g good) (i l : Fin (L / r)) :
    ∃ z, markContains (M.rectangleMark false false i l (walks false false i l)) z ∧
      markContains (M.rectangleMark true false l i (walks true false l i)) z := by
  let hor := walks false false i l
  let ver := walks true false l i
  have bt : SiteWalkTo rectangleNearest ver.start.swap ver.finish.swap ver.length (ver.sites.image Prod.swap) :=
    ver.walk.map Prod.swap (fun _ _ _ _ h => rectangleNearest_swap h)
  obtain ⟨p, hp, hpB⟩ := perpendicular_crossings_meet hor.walk bt hor.from_left hor.to_right ver.from_left ver.to_right
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hpB
  have he : g.rectangleEmbedding true false l i q = g.rectangleEmbedding false false i l q.swap :=
    junction_swapped_embedding false i l q
  let z := (M.mark (g.rectangleEmbedding false false i l q.swap)).root
  have hz : markContains (M.mark (g.rectangleEmbedding false false i l q.swap)) z := .refl
  exact ⟨z, M.rectangleMark_contains_visited false false i l hor q.swap hp z hz,
    M.rectangleMark_contains_visited true false l i ver q hq z (he.symm ▸ hz)⟩

omit [NeZero (L / r)] in
private theorem corridor_meets_opposite_mark (walks : ScanWalks g good) (vertical : Bool)
    (i l i' : Fin (L / r)) (offset : ℕ) (hfit : offset + g.count i' false ≤ g.count i true)
    (halign : ∀ a : RectangleSite (g.count i' false) (g.count l false),
      g.rectangleEmbedding vertical true i l (rectangleColumnEmbedding offset hfit a) =
        g.rectangleEmbedding vertical false i' l a) :
    ∃ z, markContains (M.rectangleMark vertical true i l (walks vertical true i l)) z ∧
      markContains (M.rectangleMark (!vertical) false l i' (walks (!vertical) false l i')) z := by
  let long := walks vertical true i l
  let cross := walks (!vertical) false l i'
  have bt : SiteWalkTo rectangleNearest cross.start.swap cross.finish.swap cross.length (cross.sites.image Prod.swap) :=
    cross.walk.map Prod.swap (fun _ _ _ _ h => rectangleNearest_swap h)
  obtain ⟨p, hp, hlong⟩ :=
    corridor_crossing_meets_vertical_junction offset (g.window_counts i' false).1 hfit
      long.walk bt long.from_left long.to_right cross.from_left cross.to_right
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  have hidx : g.rectangleEmbedding vertical true i l (rectangleColumnEmbedding offset hfit q.swap) =
      g.rectangleEmbedding (!vertical) false l i' q :=
    (halign q.swap).trans (junction_swapped_embedding vertical i' l q).symm
  let z := (M.mark (g.rectangleEmbedding vertical true i l (rectangleColumnEmbedding offset hfit q.swap))).root
  have hz : markContains (M.mark (g.rectangleEmbedding vertical true i l (rectangleColumnEmbedding offset hfit q.swap))) z := .refl
  exact ⟨z, M.rectangleMark_contains_visited vertical true i l long _ hlong z hz,
    M.rectangleMark_contains_visited (!vertical) false l i' cross q hq z (hidx ▸ hz)⟩

set_option maxHeartbeats 1300000 in
/-- All four families of successful crossings force the original physical
good-network event, with one microscopic junction root for each scan vertex. -/
theorem physical_network_of_scan_walks (M : g.PhysicalMacroMarks (j := j) (B := B) ω good)
    (hL : 5 ≤ L) (hk : 0 < k) (hproper : k < L)
    (walks : ScanWalks g good) :
    physicalSlabGraphGood hL j B hk hproper r g.mesh_pos g.mesh_short ω := by
  let T := slabScanArcs B hk hproper
  let horiz (a : CoarseVertex (L / r)) := M.rectangleMark false false a.1 a.2 (walks false false a.1 a.2)
  let vert (a : CoarseVertex (L / r)) := M.rectangleMark true false a.2 a.1 (walks true false a.2 a.1)
  let A (a : CoarseVertex (L / r)) := joinSlabMarks (horiz a) (vert a)
  let H (e : CoarseEdge (L / r)) :=
    M.rectangleMark (testVertical e) true (testPrimary e) (testSecondary e)
      (walks (testVertical e) true (testPrimary e) (testSecondary e))
  have hs (a : CoarseVertex (L / r)) (c : SlabInternalEdge k j B) (hc : c ∈ (A a).edges) :
      c ∈ ω ∧ insideWord (g.scan.zone T a) (framedEdgeCode hL j B c) := by
    rcases Finset.mem_union.mp hc with he | he
    · exact M.rectangleMark_edges_inside hL hk hproper false false a.1 a.2 (walks false false a.1 a.2) c he
    · exact M.rectangleMark_edges_inside hL hk hproper true false a.2 a.1 (walks true false a.2 a.1) c he
  have ht (e : CoarseEdge (L / r)) (c : SlabInternalEdge k j B) (hc : c ∈ (H e).edges) :
      c ∈ ω ∧ insideWord (g.scan.tube T e) (framedEdgeCode hL j B c) := by
    cases e with
    | inl a => exact M.rectangleMark_edges_inside hL hk hproper false true a.1 a.2 (walks false true a.1 a.2) c hc
    | inr a => exact M.rectangleMark_edges_inside hL hk hproper true true a.2 a.1 (walks true true a.2 a.1) c hc
  have hv (a : CoarseVertex (L / r)) (z : SlabVertex j B) (hz : markContains (vert a) z) :
      markContains (A a) z := by
    obtain ⟨x, h₁, h₂⟩ := junction_marks_meet M walks a.1 a.2
    exact joinSlabMarks_contains_right (horiz a) (vert a) x z h₁ h₂ hz
  have hh (a : CoarseVertex (L / r)) (z : SlabVertex j B) (hz : markContains (horiz a) z) :
      markContains (A a) z := joinSlabMarks_contains_left (horiz a) (vert a) z hz
  refine physicalSlabGraphGood_of_joined_marks hL j B hk hproper r g.mesh_pos g.mesh_short ω A H
    (fun a c hc => (hs a c hc).1) (fun e c hc => (ht e c hc).1) ?_
    (fun a c hc => (hs a c hc).2) (fun e c hc => (ht e c hc).2) ?_ ?_
  · intro a
    exact M.rectangleMark_root_inside hL hk hproper false false a.1 a.2 (walks false false a.1 a.2)
  · intro e
    cases e with
    | inl a =>
      obtain ⟨z, hzH, hzA⟩ := corridor_meets_opposite_mark M walks false a.1 a.2 a.1 0
        (by simpa only [zero_add] using g.first_window_count_le_long a.1) (g.first_rectangle_alignment false a.1 a.2)
      exact ⟨z, hv a z hzA, hzH⟩
    | inr a =>
      obtain ⟨z, hzH, hzA⟩ := corridor_meets_opposite_mark M walks true a.2 a.1 a.2 0
        (by simpa only [zero_add] using g.first_window_count_le_long a.2) (g.first_rectangle_alignment true a.2 a.1)
      exact ⟨z, hh a z hzA, hzH⟩
  · intro e
    cases e with
    | inl a =>
      obtain ⟨d, hd, he⟩ := g.terminal_rectangle_alignment false a.1 a.2
      obtain ⟨z, hzH, hzA⟩ := corridor_meets_opposite_mark M walks false a.1 a.2 (a.1 + 1) d hd he
      exact ⟨z, hv (stepX a) z hzA, hzH⟩
    | inr a =>
      obtain ⟨d, hd, he⟩ := g.terminal_rectangle_alignment true a.2 a.1
      obtain ⟨z, hzH, hzA⟩ := corridor_meets_opposite_mark M walks true a.2 a.1 (a.2 + 1) d hd he
      exact ⟨z, hh (stepY a) z hzA, hzH⟩

/-- The good-site predicate read from failures of the five primitives. -/
def goodMacroSite {n : ℕ} [NeZero n] (bad : Finset (CoarseVertex n ⊕ CoarseEdge n))
    (v : CoarseVertex n) : Prop := ¬∃ d, macroPrimitiveSlot v d ∈ bad

theorem physical_network_of_scan_tests (hL : 5 ≤ L) (hk : 0 < k) (hproper : k < L)
    (bad : Finset (CoarseVertex (L / ell) ⊕ CoarseEdge (L / ell)))
    (marks : g.PhysicalMacroMarks (j := j) (B := B) ω (goodMacroSite bad))
    (tests : ∀ t, g.testCrossing t bad) :
    physicalSlabGraphGood hL j B hk hproper r g.mesh_pos g.mesh_short ω := by
  apply physical_network_of_scan_walks marks hL hk hproper
  intro vertical long i l
  apply Classical.choice
  apply LeftRightWalk.of_crossing
  cases vertical
  · exact tests (long, .inl (i, l))
  · exact tests (long, .inr (l, i))

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabMacroScanNetwork

-- P1 SOURCE PaperA.SlabMacroScanTail block
/-
module

public import PaperA.SlabMacroScanNetwork

/-! Transfer the macro rectangle tail through a joint finite law. The
microscopic failures here use the original physical scan network event. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.FiniteBadEvents PaperA.SlabNetworkFilms
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabScan PaperA.ThermalDynamics

variable {L ell r k : ℕ} [NeZero L] [NeZero (L / ell)] [NeZero (L / r)]
variable {j : SlabDirection} {B : SlabBlock L k}
variable (g : MacroScanGeometry L ell r)

abbrev MacroFailures (n : ℕ) := Finset (CoarseVertex n ⊕ CoarseEdge n)

/-- A Bernoulli primitive marginal and mark witnesses on the support of
the coupling suffice for the paper's static failure tail on the real slab. -/
theorem physical_network_failure_tail_of_coupling (hL : 5 ≤ L) (hk : 0 < k) (hproper : k < L)
    (hcutoff : Real.log 2 ≤ seamDecay ell * (r : ℝ))
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ((160 : ℝ)⁻¹)^2)
    (μ : MacroFailures (L / ell) → Finset (SlabInternalEdge k j B) → ℝ)
    (hμ : ∀ a ω, 0 ≤ μ a ω) (hprimitive : ∀ a, ∑ ω, μ a ω = bernoulliMass δ a)
    (hmarks : ∀ a ω, μ a ω ≠ 0 → Nonempty (g.PhysicalMacroMarks ω (goodMacroSite a))) :
    eventMass (fun ω => ∑ a, μ a ω)
      (fun ω => ¬physicalSlabGraphGood hL j B hk hproper r g.mesh_pos g.mesh_short ω) ≤
        20 * (L : ℝ)^2 * Real.exp (-(seamDecay ell * r)) := by
  let fail (ω : Finset (SlabInternalEdge k j B)) :=
    ¬physicalSlabGraphGood hL j B hk hproper r g.mesh_pos g.mesh_short ω
  let missed (a : MacroFailures (L / ell)) := ∃ t, ¬g.testCrossing t a
  have hcover (a : MacroFailures (L / ell)) (ω : Finset (SlabInternalEdge k j B))
      (hfa : fail ω) (hm : μ a ω ≠ 0) : missed a := by
    by_contra ht
    obtain ⟨M⟩ := hmarks a ω hm
    exact hfa (physical_network_of_scan_tests hL hk hproper a M (fun t => not_not.mp (fun h => ht ⟨t, h⟩)))
  calc
    _ = ∑ a, ∑ ω, if fail ω then μ a ω else 0 := by
      unfold eventMass
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      change @ite ℝ (fail ω) (Classical.propDecidable _) (∑ a, μ a ω) 0 = _
      by_cases hw : fail ω <;> simp [hw]
    _ ≤ ∑ a, ∑ ω, if missed a then μ a ω else 0 := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro ω _
      by_cases h : fail ω
      · by_cases hm : μ a ω = 0
        · simp [hm]
        · simp [h, hcover a ω h hm]
      · by_cases ht : missed a <;> simp [h, ht, hμ a ω]
    _ = eventMass (bernoulliMass δ) missed := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : missed a <;> simp [ha, hprimitive a]
    _ ≤ _ := g.original_scan_crossing_failure_tail hcutoff δ hδ₀ hδ missed (fun _ h => h)

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabMacroScanTail

-- P1 SOURCE PaperA.SlabMacroScanTests block
/-
module

public import PaperA.SlabMacroScanGeometry
public import PaperA.RectangleJunctionCrossing

/-! The four crossing tests per scan vertex, with actual balanced macro
indices in the original junction windows and corridor windows. -/

@[expose] public section
namespace PaperA.NativeCellGap.MacroScanGeometry

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.FiniteBadEvents PaperA.FK PaperA.SlabNetworkFilms

variable {L ell r : ℕ} [NeZero (L / ell)] [NeZero (L / r)]
variable (g : MacroScanGeometry L ell r)

abbrev CrossingTest (L r : ℕ) := Bool × CoarseEdge (L / r)

def testPrimary (e : CoarseEdge (L / r)) : Fin (L / r) := e.elim Prod.fst Prod.snd

def testSecondary (e : CoarseEdge (L / r)) : Fin (L / r) := e.elim Prod.snd Prod.fst

def testVertical (e : CoarseEdge (L / r)) : Bool := e.elim (fun _ => false) (fun _ => true)

def orientMacro (vertical : Bool) : Equiv.Perm (CoarseVertex (L / ell)) :=
  if vertical then Equiv.prodComm _ _ else Equiv.refl _

/-- All tests are read left-to-right in their own coordinates. Vertical
tests swap the physical tangent coordinates. -/
def rectangleEmbedding (vertical long : Bool) (i j : Fin (L / r)) :
    RectangleSite (g.count i long) (g.count j false) ↪ CoarseVertex (L / ell) :=
  (macroRectangleEmbedding ((g.first i : Fin (L / ell)), (g.first j : Fin (L / ell)))
    (g.window_counts i long).2.1 (g.window_counts j false).2.1).trans (orientMacro vertical).toEmbedding

omit [NeZero (L / r)] in
theorem rectangleEmbedding_eq (vertical long : Bool) (i j : Fin (L / r))
    (p : RectangleSite (g.count i long) (g.count j false)) :
    g.rectangleEmbedding vertical long i j p = orientMacro vertical (g.index i long p.1, g.index j false p.2) := by
  apply congrArg (orientMacro vertical)
  apply Prod.ext
  · change (g.first i : Fin (L / ell)) + (p.1.val : Fin (L / ell)) =
      ((g.first i + p.1.val : ℕ) : Fin (L / ell))
    rw [Nat.cast_add]
  · change (g.first j : Fin (L / ell)) + (p.2.val : Fin (L / ell)) =
      ((g.first j + p.2.val : ℕ) : Fin (L / ell))
    rw [Nat.cast_add]

def swapMacroEdge (e : CoarseEdge (L / ell)) : CoarseEdge (L / ell) :=
  e.elim (fun v => .inr v.swap) (fun v => .inl v.swap)

omit [NeZero (L / ell)] in
@[simp] theorem swapMacroEdge_start (e : CoarseEdge (L / ell)) :
    edgeStart (swapMacroEdge e) = (edgeStart e).swap := by cases e <;> rfl

@[simp] theorem swapMacroEdge_end (e : CoarseEdge (L / ell)) :
    edgeEnd (swapMacroEdge e) = (edgeEnd e).swap := by cases e <;> rfl

omit [NeZero (L / r)] in
theorem rectangleEmbedding_nearest (vertical long : Bool) (i j : Fin (L / r))
    (p q : RectangleSite (g.count i long) (g.count j false)) (h : rectangleNearest p q) :
    let em := g.rectangleEmbedding vertical long i j
    ∃ e : CoarseEdge (L / ell),
      (edgeStart e = em p ∧ edgeEnd e = em q) ∨ (edgeStart e = em q ∧ edgeEnd e = em p) := by
  let base : RectangleSite (g.count i long) (g.count j false) ↪ CoarseVertex (L / ell) :=
    macroRectangleEmbedding ((g.first i : Fin (L / ell)), (g.first j : Fin (L / ell)))
      (g.window_counts i long).2.1 (g.window_counts j false).2.1
  obtain ⟨e, he⟩ := macroRectangle_nearest_edge ((g.first i : Fin (L / ell)), (g.first j : Fin (L / ell)))
    (g.window_counts i long).2.1 (g.window_counts j false).2.1 p q h
  change (edgeStart e = base p ∧ edgeEnd e = base q) ∨ (edgeStart e = base q ∧ edgeEnd e = base p) at he
  cases vertical
  · exact ⟨e, he⟩
  · refine ⟨swapMacroEdge e, ?_⟩
    rw [swapMacroEdge_start, swapMacroEdge_end]
    exact he.imp (fun h => ⟨congrArg Prod.swap h.1, congrArg Prod.swap h.2⟩)
      (fun h => ⟨congrArg Prod.swap h.1, congrArg Prod.swap h.2⟩)

omit [NeZero (L / r)] in
/-- The initial junction uses exactly the first columns of the original
corridor rectangle. -/
theorem first_rectangle_alignment (vertical : Bool) (i j : Fin (L / r))
    (p : RectangleSite (g.count i false) (g.count j false)) :
    g.rectangleEmbedding vertical true i j
      (rectangleColumnEmbedding 0 (by simpa only [zero_add] using g.first_window_count_le_long i) p) =
      g.rectangleEmbedding vertical false i j p := by
  rw [rectangleEmbedding_eq, rectangleEmbedding_eq]
  apply congrArg (orientMacro vertical)
  apply Prod.ext
  · have he : ((rectangleColumnEmbedding 0 (by simpa only [zero_add] using g.first_window_count_le_long i)) p).1 =
        (⟨p.1.val, p.1.isLt.trans_le (g.first_window_count_le_long i)⟩ : Fin (g.count i true)) :=
      Fin.ext (Nat.zero_add _)
    rw [he]
    exact g.first_window_index_eq i p.1
  · rfl

/-- The terminal junction occupies an exact column subrectangle through
the periodic seam as well. -/
theorem terminal_rectangle_alignment (vertical : Bool) (i j : Fin (L / r)) :
    ∃ offset : ℕ, ∃ hfit : offset + g.count (i + 1) false ≤ g.count i true,
      ∀ p : RectangleSite (g.count (i + 1) false) (g.count j false),
        g.rectangleEmbedding vertical true i j (rectangleColumnEmbedding offset hfit p) =
          g.rectangleEmbedding vertical false (i + 1) j p := by
  obtain ⟨d, hd, he⟩ := g.terminal_window_alignment i
  refine ⟨d, hd, fun p => ?_⟩
  rw [rectangleEmbedding_eq, rectangleEmbedding_eq]
  apply congrArg (orientMacro vertical)
  exact Prod.ext (he p.1) rfl

def testEmbedding (t : CrossingTest L r) :
    RectangleSite (g.count (testPrimary t.2) t.1) (g.count (testSecondary t.2) false) ↪ CoarseVertex (L / ell) :=
  g.rectangleEmbedding (testVertical t.2) t.1 (testPrimary t.2) (testSecondary t.2)

def testCrossing (t : CrossingTest L r) (bad : Finset (CoarseVertex (L / ell) ⊕ CoarseEdge (L / ell))) : Prop :=
  macroRectangleCrossing (g.testEmbedding t) bad

omit [NeZero (L / r)] in
theorem crossingTest_card : Fintype.card (CrossingTest L r) = 4 * (L / r)^2 := by
  simp [CrossingTest, CoarseEdge, CoarseVertex, pow_two]
  ring

omit [NeZero (L / r)] in
/-- On the exact scan rectangles, a failure covered by their failed
crossings has the required uniform seam-tail bound. -/
theorem original_scan_crossing_failure_tail
    (hcutoff : Real.log 2 ≤ seamDecay ell * (r : ℝ))
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ((160 : ℝ)⁻¹)^2)
    (failure : Finset (CoarseVertex (L / ell) ⊕ CoarseEdge (L / ell)) → Prop)
    (cover : ∀ bad, failure bad → ∃ t, ¬g.testCrossing t bad) :
    eventMass (bernoulliMass δ) failure ≤ 20 * (L : ℝ)^2 * Real.exp (-(seamDecay ell * r)) := by
  let ix : Fin (4 * (L / r)^2) ≃ CrossingTest L r := Fintype.equivOfCardEq (by rw [Fintype.card_fin, crossingTest_card])
  apply macroRequiredCrossings_tail L r ell g.mesh_pos g.cell_pos hcutoff δ hδ₀ hδ
    (fun s => g.count (testPrimary (ix s).2) (ix s).1)
    (fun s => g.count (testSecondary (ix s).2) false)
    (fun s => ⟨(g.window_counts _ _).1, (g.window_counts _ _).1⟩)
    (fun s => (g.window_counts _ _).2.2.2) (fun s => (g.window_counts _ _).2.2.1)
    (fun s => g.testEmbedding (ix s)) failure
  intro bad h
  obtain ⟨t, ht⟩ := cover bad h
  obtain ⟨s, rfl⟩ := ix.surjective t
  exact ⟨s, ht⟩

end
end PaperA.NativeCellGap.MacroScanGeometry
-/
-- P1 END PaperA.SlabMacroScanTests

-- P1 SOURCE PaperA.SlabSeamPrimitiveCoupling block
/-
module

public import PaperA.BernoulliPrimitiveCoupling
public import PaperA.SlabSeamConnectorProbability

/-! The seam indicators can be thinned on the actual reserved sample. This
gives independent lower bond bits, including dummy bits on inactive seams. -/

@[expose] public section
namespace PaperA.NativeCellGap

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FiniteBadEvents PaperA.PauliSlabPotential
open PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L ell k s R h : ℕ} [NeZero L]
variable {j : SlabDirection} {B : SlabBlock L k}

variable (J : Finset (SeamKey L ell)) (f : ∀ i : ↥J, SeamConnectorFamily j B s R h i.val)

/-- At an inactive interface there is no physical connector test. -/
def seamStageOutcome (ω : Finset (Check (L := L))) (i : SeamKey L ell) : Bool :=
  if hi : i ∈ J then decide (HasOpenSeamConnector (f ⟨i, hi⟩) (restrictEdges (slabEdgeEmbedding j B) ω)) else false

def seamStageRate (ζ : ℝ) (i : SeamKey L ell) : ℝ :=
  if hi : i ∈ J then seamConnectorSuccessProb (f ⟨i, hi⟩) ζ else 0

/-- All interface outcomes have product law. Inactive interfaces have
the deterministic dummy outcome `false` before thinning. -/
theorem seamStage_outcomes_product (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (hW : 2 * connectorBandWidth s R h < ell) (ζ : ℝ) (b : SeamKey L ell → Bool) :
    eventMass (bernoulliMass ζ) (fun ω => seamStageOutcome J f ω = b) =
      ∏ i, primitiveSuccessMass (seamStageRate J f ζ i) (b i) := by
  by_cases hb : ∀ i ∉ J, b i = false
  · have he : (fun ω => seamStageOutcome J f ω = b) = fun ω =>
        (fun i : ↥J => decide (HasOpenSeamConnector (f i) (restrictEdges (slabEdgeEmbedding j B) ω))) =
          fun i : ↥J => b i.val := by
      funext ω
      apply propext
      constructor
      · intro hh
        funext i
        simpa [seamStageOutcome, i.property] using congrFun hh i.val
      · intro hh
        funext i
        by_cases hi : i ∈ J
        · simpa [seamStageOutcome, hi] using congrFun hh ⟨i, hi⟩
        · simpa [seamStageOutcome, hi] using (hb i hi).symm
    rw [he, seamConnector_indicators_product hℓ hsize hW J f ζ]
    calc
      _ = ∏ i : ↥J, primitiveSuccessMass (seamStageRate J f ζ i.val) (b i.val) := by
        apply Finset.prod_congr rfl
        intro i _
        simp [seamStageRate, i.property]
      _ = ∏ i ∈ J, primitiveSuccessMass (seamStageRate J f ζ i) (b i) := by
        change (∏ i ∈ J.attach, primitiveSuccessMass (seamStageRate J f ζ i.val) (b i.val)) = _
        exact Finset.prod_attach J (fun i => primitiveSuccessMass (seamStageRate J f ζ i) (b i))
      _ = _ := Finset.prod_subset (Finset.subset_univ J) (fun i _ hi => by
        simp [seamStageRate, hi, hb i hi, primitiveSuccessMass])
  · push Not at hb
    obtain ⟨i, hi, hy⟩ := hb
    have hnone (ω : Finset (Check (L := L))) : seamStageOutcome J f ω ≠ b := by
      intro hh
      have hbit : b i = false := by simpa [seamStageOutcome, hi] using (congrFun hh i).symm
      exact hy hbit
    have hzero : (∏ i, primitiveSuccessMass (seamStageRate J f ζ i) (b i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have htrue : b i = true := by
        cases he : b i
        · exact (hy he).elim
        · rfl
      simp [seamStageRate, hi, htrue, primitiveSuccessMass]
    rw [hzero]
    simp [eventMass, hnone]

theorem seamStageRate_ge (ζ δ : ℝ) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1)
    (hδ : seamBridgeFailure ell s R h ζ ≤ δ) {i : SeamKey L ell} (hi : i ∈ J) :
    1 - δ ≤ seamStageRate J f ζ i := by
  have hh := (seamConnector_failure_le (f ⟨i, hi⟩) ζ hζ₀ hζ₁).trans hδ
  rw [seamConnector_failure_eq] at hh
  simp only [seamStageRate, dite_eq_left hi]
  linarith

/-- Conditional finite mass on the original reserved field and the lower
bond indicators. Active seams use the actual connector outcome and inactive
seams are sampled independently with the same lower density. -/
def seamStageCoupling (ζ δ : ℝ) (x : SeamKey L ell → Bool) (ω : Finset (Check (L := L))) : ℝ :=
  realizedPrimitiveMass (1 - δ) (bernoulliMass ζ) (fun i => decide (i ∈ J)) (seamStageRate J f ζ)
    (seamStageOutcome J f) x ω

theorem seamStageCoupling_actual (ζ δ : ℝ) (ω : Finset (Check (L := L))) :
    ∑ x, seamStageCoupling J f ζ δ x ω = bernoulliMass ζ ω :=
  realizedPrimitiveMass_actual (1 - δ) (bernoulliMass ζ) (fun i => decide (i ∈ J))
    (seamStageRate J f ζ) (seamStageOutcome J f) ω

set_option maxHeartbeats 600000 in
theorem seamStageCoupling_nonneg (ζ δ : ℝ) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδ : seamBridgeFailure ell s R h ζ ≤ δ)
    (x : SeamKey L ell → Bool) (ω : Finset (Check (L := L))) : 0 ≤ seamStageCoupling J f ζ δ x ω := by
  refine realizedPrimitiveMass_nonneg (1 - δ) (bernoulliMass ζ) (fun i => decide (i ∈ J))
    (seamStageRate J f ζ) (seamStageOutcome J f) x ω (bernoulliMass_nonneg hζ₀ hζ₁ ω)
    (sub_nonneg.mpr hδ₁) (by linarith) ?_ ?_
  · intro i
    by_cases hi : i ∈ J
    · exact (sub_nonneg.mpr hδ₁).trans (seamStageRate_ge J f ζ δ hζ₀ hζ₁ hδ hi)
    · simp [seamStageRate, hi]
  · intro i hi
    exact seamStageRate_ge J f ζ δ hζ₀ hζ₁ hδ (of_decide_eq_true hi)

theorem seamStageCoupling_forbidden (ζ δ : ℝ) (x : SeamKey L ell → Bool) (ω : Finset (Check (L := L)))
    (i : ↥J) (hx : x i.val = true)
    (hy : ¬ HasOpenSeamConnector (f i) (restrictEdges (slabEdgeEmbedding j B) ω)) :
    seamStageCoupling J f ζ δ x ω = 0 :=
  realizedPrimitiveMass_forbidden _ _ _ _ _ _ _ i.val (decide_eq_true i.property) hx
    (by simp [seamStageOutcome, i.property, hy])

/-- The lower failed bonds have exactly the stage-independent Bernoulli law.
Multiplication by any first-stage point mass preserves the factorization. -/
theorem seamStageCoupling_lower (hℓ : 0 < ell) (hsize : ell ^ 2 ≤ L)
    (hW : 2 * connectorBandWidth s R h < ell)
    (ζ δ : ℝ) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hδ₁ : δ ≤ 1) (hδ : seamBridgeFailure ell s R h ζ ≤ δ)
    (bad : Finset (SeamKey L ell)) (stageMass : ℝ) :
    (∑ ω, stageMass * seamStageCoupling J f ζ δ (fun i => decide (i ∉ bad)) ω) =
      stageMass * bernoulliMass δ bad := by
  rw [← Finset.mul_sum]
  apply congrArg (stageMass * ·)
  unfold seamStageCoupling
  rw [realizedPrimitiveMass_lower _ _ _ _ _ _ (sub_nonneg.mpr hδ₁)
    (fun i hi => seamStageRate_ge J f ζ δ hζ₀ hζ₁ hδ (of_decide_eq_true hi))
    (seamStage_outcomes_product J f hℓ hsize hW ζ)]
  rw [bernoulliMass, selected]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ bad <;> simp [primitiveSuccessMass, hi]

end
end PaperA.NativeCellGap
-/
-- P1 END PaperA.SlabSeamPrimitiveCoupling
