module

public import PaperA.FKAnnularGridShell
public import PaperA.FKAnnularHalvingCounts
public import PaperA.FKAnnularHalvingCut
public import PaperA.FKAnnularHalvingHistory
public import PaperA.FKAnnularHalvingProbability
public import PaperA.FKAnnularHalvingScale
public import PaperA.FKAnnularIteration
public import PaperA.FKAnnularIterationScale
public import PaperA.FKAnnularLocalConditional
public import PaperA.FKAnnularLocalUniqueness
public import PaperA.FKAnnularPathFamily
public import PaperA.FKAnnularSeedBands
public import PaperA.FKAnnularSeedStates
public import PaperA.FKAnnularShortPaths
public import PaperA.FKAnnularSprinkleTests
public import PaperA.FKAnnularSuitableUniqueness
public import PaperA.FKBernoulliEmbedding
public import PaperA.FKFreeBoxArmCover
public import PaperA.FKFreeBoxArmScale
public import PaperA.FKFreeBoxIncidentLaw
public import PaperA.FKFreeSurfaceFromWired
public import PaperA.FKFreeSurfaceThreshold
public import PaperA.FKHalfBoxExhaustion
public import PaperA.FKHalfBoxWettingClosure
public import PaperA.FKHalfSpaceSpinLimit
public import PaperA.FKLatticeOpenCluster
public import PaperA.FKLocalArmDensity
public import PaperA.FKLocalDensityScale
public import PaperA.FKLocalSeedCount
public import PaperA.FKNetworkTail
public import PaperA.FKSlabCoarseCrossings
public import PaperA.FKSlabCoarseEndpoints
public import PaperA.FKSlabCoarseGlue
public import PaperA.FKSlabCoarseMarkContainment
public import PaperA.FKSlabCoarseRectangles
public import PaperA.FKSlabFineCharts
public import PaperA.FKSlabFineIntervals
public import PaperA.FKSlabFineJointBad
public import PaperA.FKSlabFineMarkWalks
public import PaperA.FKSlabFineMarks
public import PaperA.FKSlabFineRectangle
public import PaperA.FKSlabFineSeparation
public import PaperA.FKSlabLocalConditional
public import PaperA.FKSurfaceBulkConnection
public import PaperA.FKSurfaceBulkPlusLimit
public import PaperA.FKSurfaceFaceBonds
public import PaperA.FKSurfaceHalfBoxGap
public import PaperA.FKSurfaceIncidentIsing
public import PaperA.FKSurfaceIsingOrder
public import PaperA.FKSurfaceIsingRatio
public import PaperA.FKSurfaceLateralCount
public import PaperA.FKSurfaceMagnetizationConnection
public import PaperA.FKSurfaceResponse
public import PaperA.FKSurfaceTensionLimit
public import PaperA.FKSurfaceTransfer
public import PaperA.FKSurfaceVerticalColumns
public import PaperA.FKSurfaceWiredTransfer
public import PaperA.FKWiredBulkArmLimit
public import PaperA.FKWiredBulkWeakLimit
public import PaperA.FKWiredCubeArms
public import PaperA.FKWiredCubeCylinders
public import PaperA.FKWiredIncidentGeometry
public import PaperA.FKWiredIncidentTouching
public import PaperA.FKWiredInfiniteLaw
public import PaperA.IsingLeeYangActivity
public import PaperA.IsingLeeYangPartialField
public import PaperA.IsingTwoFaceGinibre
public import PaperA.IsingTwoFacePartition
public import PaperA.IsingTwoFaceResponse

/-!
# D.1 · Finite-slab network

Paper label: sharp:lem:network.

Checked Lean declarations:
- `PaperA.FK.SlabEnlargement.admissibleTriple_of_microscopic_planar_data`
- `PaperA.FK.LocalArmDensity.graphEvent_not_baseDense_inducedHalo_le`
- `PaperA.FK.LocalArmDensity.fourDimensional_density_error_le`
- `PaperA.FK.LocalArmDensity.boundarySeeds_card_le`
- `PaperA.FK.AnnularHalving.exists_small_test_of_eight_level_failure`
- `PaperA.FK.AnnularHalving.small_test_family_card_le_polynomial`
- `PaperA.FK.AnnularHalving.shell_opposed_neighbors`
- `PaperA.FK.AnnularHalving.fresh_cut_failure_le_on_history`
- `PaperA.FK.AnnularHalving.exists_shell_short_path`
- `PaperA.FK.AnnularHalving.exists_fresh_paths_of_separated_shells`
- `PaperA.FK.AnnularHalving.trialCount_lower`
- `PaperA.FK.AnnularHalving.halfBand_shell_coverage`
- `PaperA.FK.AnnularHalving.exists_disconnected_halfBand_of_eight_level_failure`
- `PaperA.FK.AnnularHalving.fresh_cut_failure_le_of_shell_coverage`
- `PaperA.FK.AnnularHalving.exists_disconnected_cut_in_selected_band`
- `PaperA.FK.AnnularHalving.halvingFailure_mass_le`
- `PaperA.FK.AnnularHalving.eventually_sprinkle_intensity_ge`
- `PaperA.FK.AnnularHalving.eventually_halvingFailure_on_exposed_history`
- `PaperA.FK.AnnularHalving.eventually_finalStage_count_gt_one_mass_le`
- `PaperA.FK.AnnularHalving.localUniqueness_of_finalCount_le_one`
- `PaperA.FK.AnnularHalving.eventually_annularStage_budget`
- `PaperA.FK.AnnularHalving.eventually_suitableUniqueness_inducedHalo_le`
- `PaperA.FK.AnnularHalving.tendsto_suitableUniquenessBound_zero`
- `PaperA.FK.AnnularHalving.exists_uniform_suitableUniqueness_scale`
- `PaperA.FK.bernoulliEvent_restrict_embedding`
- `PaperA.FK.AnnularHalving.haloLocalUniquenessFailure_mass_eq`
- `PaperA.FK.AnnularHalving.localUniquenessExteriorBound_of_inducedHalo`
- `PaperA.FK.AnnularHalving.localUniqueness_conditionalProbability_le`
- `PaperA.FK.SlabEnlargement.slabSamplingCube_edge_mem_iff`
- `PaperA.FK.SlabEnlargement.slabSamplingHalo_edge_mem_iff`
- `PaperA.FK.SlabEnlargement.exists_slabLocalConditional_scale_of_uniform_free_arm`
- `PaperA.FK.SlabEnlargement.slabFine_closingGap`
- `PaperA.FK.SlabEnlargement.slabFineNeighbors_card_le`
- `PaperA.FK.SlabEnlargement.slabFineSampling_ranges_disjoint`
- `PaperA.FK.SlabEnlargement.slabFine_jointBad_le`
- `PaperA.FK.SlabEnlargement.exists_slabFine_jointBad_scale_of_uniform_free_arm`
- `PaperA.FK.SlabEnlargement.slabFine_periodic_rectangle_failure_le`
- `PaperA.FK.SlabEnlargement.slabFineNearest_has_chart`
- `PaperA.FK.SlabEnlargement.slabSamplingVertex_recenter`
- `PaperA.FK.SlabEnlargement.slabLocalMark_inside`
- `PaperA.FK.SlabEnlargement.slabFineMarks_intersect_of_nearest`
- `PaperA.FK.SlabEnlargement.slabFineMarksUnion_connected_of_walk`
- `PaperA.FK.SlabEnlargement.slabFine_connected_marks_of_crossing`
- `PaperA.FK.SlabEnlargement.slabFine_junction_connected`
- `PaperA.FK.SlabEnlargement.slabFine_corridor_meets_junction`
- `PaperA.FK.SlabEnlargement.fineLift_project`
- `PaperA.FK.SlabEnlargement.fineInterval_index_iff`
- `PaperA.FK.SlabEnlargement.coarseFineRectangle`
- `PaperA.FK.SlabEnlargement.coarseFineCount_bounds`
- `PaperA.FK.SlabEnlargement.coarseFineRectangle_centers`
- `PaperA.FK.SlabEnlargement.coarseJunctionMark_inZone`
- `PaperA.FK.SlabEnlargement.coarseHorizontalMark_inTube`
- `PaperA.FK.SlabEnlargement.coarseVerticalMark_inTube`
- `PaperA.FK.SlabEnlargement.coarse_endpoint_columns`
- `PaperA.FK.SlabEnlargement.badNetworkMass_le_of_coarseCrossings`
- `PaperA.FK.SlabEnlargement.meshGoodNetwork_of_coarseCrossings`
- `PaperA.FK.SlabEnlargement.exists_admissibleTriple_of_uniform_free_arm`
- `PaperA.Ising.FreeLatticeBox.graphEvent_freeIncident_eq_box`
- `PaperA.FK.LocalArmDensity.freeArm_failure_le_of_transverse_disconnection`
- `PaperA.FK.LocalArmDensity.exists_uniform_free_arm_of_surfaceOrder`
- `PaperA.FK.LocalArmDensity.freeSurfaceOrder_iff_positive_limsup`
- `PaperA.FK.SlabEnlargement.exists_admissibleTriple_of_freeSurfaceThreshold_lt`
- `PaperA.Ising.isingTwoFacePartition_ratio_eq_wired_disconnection`
- `PaperA.Ising.hasDerivAt_log_isingTwoFacePartition_ratio`
- `PaperA.FK.hasDerivAt_log_graphEvent_marked`
- `PaperA.FK.occupationDrop_le_of_fiber`
- `PaperA.FK.integral_occupationDifference_tendsto_zero`
- `PaperA.FK.graphEvent_marked_zero_le_exp_of_wired`
- `PaperA.Ising.FreeLatticeBox.surfaceLateralRim_card_le_surfaceOrder`
- `PaperA.Ising.FreeLatticeBox.freeTransverseCrossing_iff_surfaceRectangle`
- `PaperA.Ising.FreeLatticeBox.freeTransverseFailure_le_surfaceRectangle`
- `PaperA.Ising.FreeLatticeBox.surfaceEndRimBonds_card_le`
- `PaperA.Ising.FreeLatticeBox.freeTransverseFailure_le_exp_of_wiredRectangle`
- `PaperA.Ising.FreeLatticeBox.surfaceFarFace_occupationDrop_le`
- `PaperA.FK.LocalArmDensity.freeSurfaceOrder_of_wired_and_halfBoxMixing`
- `PaperA.Ising.FreeLatticeBox.tendsto_halfBox_contact_marginals`
- `PaperA.FK.LocalArmDensity.halfSpaceContactMixing_of_analytic_limits`
- `PaperA.FK.SlabEnlargement.exists_admissibleTriple_of_wired_and_analytic_halfSpace`
- `PaperA.Ising.FreeLatticeBox.surfaceSplitIsingRatio_eq_wired_disconnection`
- `PaperA.Ising.FreeLatticeBox.surfaceWired_disconnection_le_exp_of_splitIsingRatio`
- `PaperA.FK.LocalArmDensity.wiredSurfaceOrderBelow_of_splitIsing`
- `PaperA.FK.SlabEnlargement.exists_admissibleTriple_of_splitIsing_and_analytic_halfSpace`
- `PaperA.Ising.FreeLatticeBox.surfaceBoundaryOnlyBonds_notMem_iff_incident`
- `PaperA.Ising.FreeLatticeBox.surfaceSplitIsingRatio_le_incident`
- `PaperA.FK.SlabEnlargement.exists_admissibleTriple_of_incidentIsing_and_analytic_halfSpace`
- `PaperA.Ising.isingTwoFace_ginibre`
- `PaperA.Ising.FreeLatticeBox.hasDerivAt_incidentSurfaceLogRate`
- `PaperA.Ising.FreeLatticeBox.incidentSurfaceResponse_ge_selectedBonds`
- `PaperA.Ising.FreeLatticeBox.incidentSurfaceLogRate_monotoneOn`
- `PaperA.FK.LocalArmDensity.incident_surface_exponent_of_positive_limit`
- `PaperA.FK.SlabEnlargement.exists_admissibleTriple_of_positive_incident_surfaceTension`
- `PaperA.Ising.FreeLatticeBox.sum_column_ginibre_ge`
- `PaperA.Ising.FreeLatticeBox.incidentSurfaceResponse_ge_of_magnetization`
- `PaperA.Ising.FreeLatticeBox.surfaceIncidentIsingRatio_le_exp_of_magnetization`
- `PaperA.Ising.FreeLatticeBox.incident_surface_exponent_of_uniform_magnetization`
- `PaperA.FK.SlabEnlargement.exists_admissibleTriple_of_uniform_incident_magnetization`
- `PaperA.Ising.FreeLatticeBox.incidentSurfaceMagnetization_eq_wired_connection`
- `PaperA.Ising.FreeLatticeBox.uniformIncidentMagnetization_of_wired_connection`
- `PaperA.FK.reach_wiredBoundary_of_reach_outside`
- `PaperA.FK.graphEvent_reach_outside_le_wiredBoundary`
- `PaperA.Ising.FreeLatticeBox.wiredCubeConnection_le_surfaceWiredConnection`
- `PaperA.Ising.FreeLatticeBox.wiredCubeConnection_eq_latticeBoxPlus`
- `PaperA.Ising.FreeLatticeBox.tendsto_wiredCubeConnection`
- `PaperA.Ising.FreeLatticeBox.latticePlusInf_le_surfaceWiredConnection`
- `PaperA.Ising.FreeLatticeBox.wiredCubeCriticalProbability_eq_isingBondIntens`
- `PaperA.FK.SlabEnlargement.exists_admissibleTriple_of_wiredCubeCriticalProbability_lt`
- `PaperA.Ising.FreeLatticeBox.reachSet_iff_reach_wiredBoundary`
- `PaperA.Ising.FreeLatticeBox.wiredCubeArmProbability_sandwich`
- `PaperA.Ising.FreeLatticeBox.latticeOriginPercolates_eq_unboundedCluster`
- `PaperA.Ising.FreeLatticeBox.wiredCubeArmLimit_percolation_eq_iInf`
- `PaperA.Ising.FreeLatticeBox.isWiredCubeArmLimit_of_weakLimit`
- `PaperA.Ising.FreeLatticeBox.wiredCubeWeakLimit_unboundedCluster_eq_iInf`
- `PaperA.Ising.FreeLatticeBox.wiredWeakCriticalProbability_eq_wiredCubeCriticalProbability`
- `PaperA.FK.SlabEnlargement.exists_admissibleTriple_of_wiredWeakCriticalProbability_lt`
- `PaperA.Ising.FreeLatticeBox.wiredCube_restrict_event_le`
- `PaperA.Ising.FreeLatticeBox.eventually_latticeBonds_mem_cube`
- `PaperA.Ising.FreeLatticeBox.wiredCubeMeasure_openBondCylinder_le`
- `PaperA.Ising.FreeLatticeBox.tendsto_wiredCubeMeasure_openBondCylinder`
- `PaperA.Ising.FreeLatticeBox.latticeProbability_ext_openBondCylinder`
- `PaperA.Ising.FreeLatticeBox.exists_tendsto_wiredCubeProbability`
- `PaperA.Ising.FreeLatticeBox.tendsto_wiredInfiniteLaw`
- `PaperA.Ising.FreeLatticeBox.wiredInfiniteCriticalProbability_eq_wiredCubeCriticalProbability`
- `PaperA.FK.SlabEnlargement.exists_admissibleTriple_of_wiredInfiniteCriticalProbability_lt`
- `PaperA.FK.graphEvent_restrict_eq_of_exterior_loops`
- `PaperA.Ising.FreeLatticeBox.wiredIncidentIntoCube_exterior_loops`
- `PaperA.Ising.FreeLatticeBox.graphEvent_wiredIncident_eq_cube`
- `PaperA.Ising.FreeLatticeBox.wiredIncidentProbability_openBondCylinder_eq_cube`
- `PaperA.Ising.FreeLatticeBox.tendsto_wiredIncidentProbability`
- `PaperA.Ising.FreeLatticeBox.wiredIncident_clusters_eq_touching_add`
- `PaperA.Ising.FreeLatticeBox.wiredIncidentTouchingMass_eq_normalizedWeight`
- `PaperA.Ising.FreeLatticeBox.wiredIncident_noContact_le`
- `PaperA.Ising.FreeLatticeBox.abs_wiredIncidentTouching_event_sub_le`
- `PaperA.Ising.FreeLatticeBox.tendsto_wiredIncidentTouchingProbability`
- `PaperA.Ising.FreeLatticeBox.wiredWeakCriticalProbability_eq_of_wiredIncidentTouchingLimits`
- `PaperA.Ising.FreeLatticeBox.mem_latticeCubeSites_iff`
- `PaperA.Ising.FreeLatticeBox.mem_range_cubeLatticeBond_iff`
- `PaperA.Ising.FreeLatticeBox.latticeCubeExterior_connected`
- `PaperA.Ising.FreeLatticeBox.mem_range_wiredIncidentLatticeBond_iff`
- `PaperA.Ising.FreeLatticeBox.latticeReach_iff_wiredIncidentReach`
- `PaperA.Ising.FreeLatticeBox.wiredIncidentComponentEquiv_image_touching`
- `PaperA.Ising.FreeLatticeBox.wiredIncidentTouchingWeight_eq_lattice`
- `PaperA.Ising.FreeLatticeBox.wiredIncidentTouchingMass_eq_latticeNormalized`
- `PaperA.Ising.FreeLatticeBox.wiredInfiniteLaw_originPercolates_zero`
- `PaperA.Ising.FreeLatticeBox.wiredInfiniteLaw_originPercolates_one`
- `PaperA.Ising.FreeLatticeBox.wiredCubeCriticalProbability_eq_sInf_wiredInfinitePercolation`
- `PaperA.Ising.LeeYang.activityPartition_ne_zero`
- `PaperA.Ising.LeeYang.activityPartition_field_norm_lower`
- `PaperA.FK.LocalArmDensity.freeSurfaceThreshold_le_wired`
- `PaperA.NativeCellGap.native_paper_finite_slab_network`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKAnnularGridShell block
/-
module

public import PaperA.IsingXiBoxEmbedding

/-! Nearest-neighbor connectivity on each four-dimensional grid shell used
to locate a pair of opposed labels before exposing fresh sprinkling. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Ising PaperA.Ising.FreeLatticeBox

def onFace {r : ℕ} (a : Axis) (u : BoxVertex r) : Prop :=
  (u a).val = 0 ∨ (u a).val = 2*r

def onShell {r : ℕ} (u : BoxVertex r) : Prop := ∃ a : Axis, onFace a u

def shellStep {r : ℕ} (u v : BoxVertex r) : Prop :=
  onShell u ∧ onShell v ∧ Step (boxGraph r) Finset.univ u v

private theorem shellStep_symm {r : ℕ} {u v : BoxVertex r} (h : shellStep u v) : shellStep v u :=
  ⟨h.2.1, h.1, step_symm _ _ h.2.2⟩

private theorem reach_zeroCoordinate {r : ℕ} (u : BoxVertex r) {a b : Axis}
    (hab : b ≠ a) (hu : onFace a u) :
    Relation.ReflTransGen shellStep u (Function.update u b 0) := by
  let point (n : ℕ) : BoxVertex r := Function.update u b ⟨min n (2*r), by omega⟩
  have point_zero : point 0 = Function.update u b 0 := by
    change Function.update u b (⟨min 0 (2*r), _⟩ : Fin (2*r+1)) = _
    congr
  have point_u : point (u b).val = u := by
    have hn : (u b).val ≤ 2*r := by have := (u b).isLt; omega
    have he : (⟨min (u b).val (2*r), by omega⟩ : Fin (2*r+1)) = u b := Fin.ext (min_eq_left hn)
    change Function.update u b (⟨min (u b).val (2*r), _⟩ : Fin (2*r+1)) = u
    rw [he, Function.update_eq_self]
  have boundary (n : ℕ) : onShell (point n) := by
    refine ⟨a, ?_⟩
    simpa only [onFace, point, Function.update_of_ne hab.symm] using hu
  have steps (n : ℕ) (hn : n < 2*r) : shellStep (point (n+1)) (point n) := by
    have pval (i : ℕ) (hi : i ≤ 2*r) : (point i b).val = i := by
      simp [point, min_eq_left hi]
    let e : BoxBond r := ⟨(b,point n), by
      change (point n b).val < 2*r
      rw [pval n hn.le]
      exact hn⟩
    have dst : (boxGraph r).dst e = point (n+1) := by
      funext j
      apply Fin.ext
      rw [boxGraph_dst_val]
      by_cases hj : j = b
      · subst j
        change (point n b).val + (if b = b then 1 else 0) = (point (n+1) b).val
        simp [pval n hn.le, pval (n+1) (by omega)]
      · change (point n j).val + (if j = b then 1 else 0) = (point (n+1) j).val
        simp [point, hj]
    exact ⟨boundary _, boundary _, e, Finset.mem_univ _, Or.inr ⟨rfl,dst⟩⟩
  have reach (n : ℕ) (hn : n ≤ 2*r) : Relation.ReflTransGen shellStep (point n) (point 0) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      exact (ih (by omega)).head (steps n (by omega))
  simpa only [point_u, point_zero] using reach (u b).val (by have := (u b).isLt; omega)

private def zeroOn {r : ℕ} (u : BoxVertex r) (S : Finset Axis) : BoxVertex r :=
  fun j => if j ∈ S then 0 else u j

private theorem reach_zeroOn {r : ℕ} (u : BoxVertex r) {a : Axis} (hu : onFace a u)
    (S : Finset Axis) (ha : a ∉ S) : Relation.ReflTransGen shellStep u (zeroOn u S) := by
  induction S using Finset.induction_on with
  | empty =>
    have eq : zeroOn u ∅ = u := by funext j; simp [zeroOn]
    rw [eq]
  | @insert b S hb ih =>
    have hab : b ≠ a := fun h => ha (h ▸ Finset.mem_insert_self _ _)
    have haS : a ∉ S := fun h => ha (Finset.mem_insert_of_mem h)
    have hface : onFace a (zeroOn u S) := by simpa [onFace, zeroOn, haS] using hu
    have eq : zeroOn u (insert b S) = Function.update (zeroOn u S) b 0 := by
      funext j
      by_cases hj : j = b <;> simp [zeroOn, hj]
    rw [eq]
    exact (ih haS).trans (reach_zeroCoordinate (zeroOn u S) hab hface)

private theorem shell_reaches_corner {r : ℕ} (u : BoxVertex r) (hu : onShell u) :
    Relation.ReflTransGen shellStep u (fun _ => 0) := by
  obtain ⟨a, ha⟩ := hu
  let S := (Finset.univ : Finset Axis).erase a
  have hnot : a ∉ S := Finset.notMem_erase _ _
  let w := zeroOn u S
  have hreach : Relation.ReflTransGen shellStep u w := reach_zeroOn u ha S hnot
  obtain ⟨b, hb⟩ := exists_ne a
  have hzero (c : Axis) (hc : c ≠ a) : w c = 0 := by simp [w, zeroOn, S, hc]
  have onLow : onFace b w := Or.inl (congrArg Fin.val (hzero b hb))
  have tail := reach_zeroCoordinate w (Ne.symm hb) onLow
  have eq : Function.update w a 0 = fun _ => 0 := by
    funext j
    by_cases hj : j = a <;> simp [hj, hzero]
  exact hreach.trans (eq ▸ tail)

/-- Every pair of vertices of a four-dimensional cubical shell is joined
by nearest-neighbor steps that stay on that shell. -/
theorem shell_connected {r : ℕ} (u v : BoxVertex r) (hu : onShell u) (hv : onShell v) :
    Relation.ReflTransGen shellStep u v := by
  have reverse {a b : BoxVertex r} (p : Relation.ReflTransGen shellStep a b) :
      Relation.ReflTransGen shellStep b a := by
    induction p with
    | refl => exact .refl
    | tail _ step ih => exact ih.head (shellStep_symm step)
  exact (shell_reaches_corner u hu).trans (reverse (shell_reaches_corner v hv))

/-- If both label sets meet the shell and together cover its centers,
one or two neighboring centers meet both sides of the test. -/
theorem shell_opposed_neighbors {r : ℕ} (left right : BoxVertex r → Prop)
    (cover : ∀ w, onShell w → left w ∨ right w)
    {u v : BoxVertex r} (hu : onShell u) (hv : onShell v) (hul : left u) (hvr : right v) :
    ∃ x y, onShell x ∧ onShell y ∧ left x ∧ right y ∧ (x = y ∨ shellStep x y) := by
  have along (w : BoxVertex r) (path : Relation.ReflTransGen shellStep u w) (hwr : right w) :
      ∃ x y, onShell x ∧ onShell y ∧ left x ∧ right y ∧ (x = y ∨ shellStep x y) := by
    induction path with
    | refl => exact ⟨u,u,hu,hu,hul,hwr,Or.inl rfl⟩
    | @tail a b _ step ih =>
      rcases cover a step.1 with hleft | hright
      · exact ⟨a,b,step.1,step.2.1,hleft,hwr,Or.inr step⟩
      · exact ih hright
  exact along v (shell_connected u v hu hv) hvr

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularGridShell

-- P1 SOURCE PaperA.FKAnnularHalvingCounts block
/-
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic

/-! The finite counts in the eight-step annular halving argument of
Appendix I. Labels represent classes of original base seeds. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical BigOperators

/-- In four successive two-level bands some band loses at most one
quarter of the classes counted at the initial level. -/
theorem exists_band_card_mul_four_le {A : Type*} (levels : ℕ → Finset A)
    (nest : Antitone levels) :
    ∃ j : Fin 4, 4 * (levels (2 * j.val) \ levels (2 * j.val + 2)).card ≤ (levels 0).card := by
  let band (j : Fin 4) := levels (2 * j.val) \ levels (2 * j.val + 2)
  have pair : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint band := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro c ha hb
    have aData := Finset.mem_sdiff.mp ha
    have bData := Finset.mem_sdiff.mp hb
    rcases lt_or_gt_of_ne hab with h | h
    · have h' : a.val < b.val := h
      exact aData.2 (nest (show 2 * a.val + 2 ≤ 2 * b.val by omega) bData.1)
    · have h' : b.val < a.val := h
      exact bData.2 (nest (show 2 * b.val + 2 ≤ 2 * a.val by omega) aData.1)
  have subset : Finset.univ.biUnion band ⊆ levels 0 := by
    intro c hc
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hc
    exact nest (Nat.zero_le _) (Finset.mem_sdiff.mp hj).1
  have bound : (∑ j : Fin 4, (band j).card) ≤ (levels 0).card := by
    rw [← Finset.card_biUnion pair]
    exact Finset.card_le_card subset
  change ∃ j : Fin 4, 4 * (band j).card ≤ (levels 0).card
  by_contra! h
  simp only [Fin.sum_univ_four] at bound
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  omega

/-- A failure of halving produces a surviving class made of one to three
deep labels. It contains no label lost in the selected band, and the
complement contains a label from another surviving class. -/
theorem exists_small_surviving_class {A Q : Type*} (lost deep : Finset A) (surviving : Finset Q)
    (merged : A → Q) (initial : ℕ) (hlost : 4 * lost.card ≤ initial) (hdeep : deep.card ≤ initial)
    (cover : surviving ⊆ (lost ∪ deep).image merged)
    (failure : max 1 (initial / 2) < surviving.card) :
    ∃ q ∈ surviving, q ∉ lost.image merged ∧
      1 ≤ (deep.filter (fun a => merged a = q)).card ∧
      (deep.filter (fun a => merged a = q)).card ≤ 3 ∧
      ∃ a ∈ lost ∪ deep, merged a ≠ q := by
  let rest := surviving \ lost.image merged
  let fiber (q : Q) := deep.filter (fun a => merged a = q)
  have restCover (q : Q) (hq : q ∈ rest) : (fiber q).Nonempty := by
    obtain ⟨hqs, hqLost⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp (cover hqs)
    have hd : a ∈ deep := (Finset.mem_union.mp ha).resolve_left fun h => hqLost (Finset.mem_image.mpr ⟨a,h,heq⟩)
    exact ⟨a, Finset.mem_filter.mpr ⟨hd,heq⟩⟩
  have small : ∃ q ∈ rest, (fiber q).card ≤ 3 := by
    by_contra! hn
    have pair : (↑rest : Set Q).PairwiseDisjoint fiber := by
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro c ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    have subset : rest.biUnion fiber ⊆ deep := by
      intro a ha
      obtain ⟨_, _, hi⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp hi).1
    have hsum : 4 * rest.card ≤ deep.card := calc
      _ = ∑ _ ∈ rest, 4 := by simp [Nat.mul_comm]
      _ ≤ ∑ q ∈ rest, (fiber q).card := Finset.sum_le_sum (fun q hq => hn q hq)
      _ = (rest.biUnion fiber).card := (Finset.card_biUnion pair).symm
      _ ≤ _ := Finset.card_le_card subset
    have splitCard : rest.card + (surviving ∩ lost.image merged).card = surviving.card :=
      Finset.card_sdiff_add_card_inter ..
    have removed : (surviving ∩ lost.image merged).card ≤ lost.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    have tooMany := lt_of_le_of_lt (le_max_right 1 (initial / 2)) failure
    omega
  obtain ⟨q,hq,hsmall⟩ := small
  obtain ⟨hqs, hqLost⟩ := Finset.mem_sdiff.mp hq
  refine ⟨q, hqs, hqLost, Finset.card_pos.mpr (restCover q hq), hsmall, ?_⟩
  have hmany := lt_of_le_of_lt (le_max_left 1 (initial / 2)) failure
  have other : ∃ q' ∈ surviving, q' ≠ q := by
    by_contra! hn
    have sub : surviving ⊆ ({q} : Finset Q) := by
      intro u hu
      simpa only [Finset.mem_singleton] using hn u hu
    have hcard := Finset.card_le_card sub
    simp only [Finset.card_singleton] at hcard
    omega
  obtain ⟨q', hq', hneq⟩ := other
  obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp (cover hq')
  exact ⟨a, ha, heq ▸ hneq⟩

/-- Candidate sides of the test contain one to three labels. In
particular, the count only grows cubically in the number of labels. -/
theorem small_test_family_card_le {A : Type*} (labels : Finset A) :
    (labels.powerset.filter fun S => 1 ≤ S.card ∧ S.card ≤ 3).card ≤
      labels.card.choose 1 + labels.card.choose 2 + labels.card.choose 3 := by
  let family (i : Fin 3) := labels.powersetCard (i.val + 1)
  have hsub : (labels.powerset.filter fun S => 1 ≤ S.card ∧ S.card ≤ 3) ⊆
      (Finset.univ : Finset (Fin 3)).biUnion family := by
    intro S hS
    obtain ⟨hpow, h₁, h₃⟩ := Finset.mem_filter.mp hS
    let i : Fin 3 := ⟨S.card - 1, by omega⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hpow, ?_⟩⟩
    change S.card = S.card - 1 + 1
    omega
  calc
    _ ≤ (Finset.univ.biUnion family).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin 3, (family i).card := Finset.card_biUnion_le
    _ = _ := by
      simp [Fin.sum_univ_three, family]

/-- One temporary label together with the original seeds still allows a
polynomial bound on the test family. -/
theorem small_test_family_card_le_polynomial {A : Type*} (labels : Finset A)
    {n : ℕ} (h : labels.card ≤ n + 1) :
    (labels.powerset.filter fun S => 1 ≤ S.card ∧ S.card ≤ 3).card ≤ 3 * (n + 1)^3 := by
  have each (r : ℕ) (hr : r ≤ 3) : labels.card.choose r ≤ (n + 1)^3 :=
    (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) hr))
  have b := small_test_family_card_le labels
  have h₁ := each 1 (by decide)
  have h₂ := each 2 (by decide)
  have h₃ := each 3 (by decide)
  omega

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularHalvingCounts

-- P1 SOURCE PaperA.FKAnnularHalvingCut block
/-
module

public import PaperA.FKAnnularSeedBands

/-! A failed eight-level halving yields a disconnected cut of genuine seed sides. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical
open PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity

set_option maxHeartbeats 1500000 in
/-- Select the band from the current stage, then extract a cut if
halving fails in the later stage. -/
theorem exists_disconnected_cut_in_selected_band {T b R m : ℕ}
    {base stage later : Finset (BoxBond T)} (h₁ : base ⊆ stage) (h₂ : stage ⊆ later)
    (hm : 0 < m) (hR : R ≤ T) (hb : b ≤ R) (dense : BaseDense T R m base)
    (radius : ℕ → ℕ) (nest : Antitone radius) (houter : radius 0 ≤ b)
    (j : Fin 4)
    (smallBand : 4 * (cubeSeedClasses b (radius (2*j.val)) h₁ \
      cubeSeedClasses b (radius (2*j.val+2)) h₁).card ≤ (cubeSeedClasses b (radius 0) h₁).card)
    (failure : max 1 ((cubeSeedClasses b (radius 0) h₁).card / 2) <
      (cubeSeedClasses b (radius 8) (h₁.trans h₂)).card) :
    ∃ (picked right : Finset (Component (boxGraph T) stage)) (lo hi : ℕ),
      let inner := radius (2*j.val+2)
      let mid := radius (2*j.val+1)
      let outer := radius (2*j.val)
      let deep := cubeSeedClasses b inner h₁
      let lost := cubeSeedClasses b outer h₁ \ deep
      let useOuter : Prop := ∃ q ∈ lost, q ∈ cubeSeedClasses b mid h₁
      picked ⊆ deep ∧ 1 ≤ picked.card ∧ picked.card ≤ 3 ∧ (deep \ picked).Nonempty ∧
        ((useOuter ∧ lo = mid ∧ hi = outer ∧ right = (deep \ picked) ∪ lost) ∨
          (¬useOuter ∧ lo = inner ∧ hi = mid ∧ right = deep \ picked)) ∧
        (∀ r : ℕ, (lo+3*m ≤ m*r ∧ m*r+3*m ≤ hi) →
          ShellCoverage T m r (seedSide b base picked) (seedSide b base right)) ∧
        (¬∃ x ∈ seedSide b base picked, ∃ y ∈ seedSide b base right, Reach (boxGraph T) later x y) := by
  let seeds := boundarySeeds T b base
  let regions := fun j => cubeVertices T (radius j)
  have regionsNest : Antitone regions := by
    intro i j hij u hu
    exact (mem_cubeVertices u).mpr (fineCube_widen (nest hij) ((mem_cubeVertices u).mp hu))
  let inner := radius (2*j.val+2)
  let deep := cubeSeedClasses b inner h₁
  let lost := cubeSeedClasses b (radius (2*j.val)) h₁ \ deep
  let merge := componentMerge (boxGraph T) h₂
  have hj : 2*j.val+2 ≤ 8 := by have := j.isLt; omega
  have cover : cubeSeedClasses b (radius 8) (h₁.trans h₂) ⊆ deep.image merge :=
    stageClasses_later_subset_image (boxGraph T) h₁ h₂ seeds (regionsNest hj)
  have deepCard : deep.card ≤ (cubeSeedClasses b (radius 0) h₁).card :=
    Finset.card_le_card (cubeSeedClasses_mono h₁ (nest (Nat.zero_le _)))
  obtain ⟨q, _, avoid, hpos, hsmall, _⟩ := exists_small_surviving_class lost deep
    (cubeSeedClasses b (radius 8) (h₁.trans h₂)) merge _ smallBand deepCard
    (cover.trans (Finset.image_mono merge Finset.subset_union_right)) failure
  let picked := deep.filter (fun a => merge a = q)
  have pickedDeep : picked ⊆ deep := Finset.filter_subset _ _
  have pickedNonempty : picked.Nonempty := Finset.card_pos.mp hpos
  have two : 1 < (cubeSeedClasses b (radius 8) (h₁.trans h₂)).card :=
    (le_max_left _ _).trans_lt failure
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp two
  have existsOther : ∃ w ∈ cubeSeedClasses b (radius 8) (h₁.trans h₂), w ≠ q := by
    by_cases h : u = q
    · exact ⟨v,hv,fun e => huv (h.trans e.symm)⟩
    · exact ⟨u,hu,h⟩
  obtain ⟨w, hw, hwq⟩ := existsOther
  obtain ⟨s, hs, hsw⟩ := Finset.mem_image.mp (cover hw)
  have restNonempty : (deep \ picked).Nonempty :=
    ⟨s, Finset.mem_sdiff.mpr ⟨hs, fun e => hwq (hsw.symm.trans (Finset.mem_filter.mp e).2)⟩⟩
  obtain ⟨lo, hi, right, band, shells⟩ := halfBand_shell_coverage h₁ hm hR hb
    (nest (show 2*j.val+1 ≤ 2*j.val+2 by omega)) (nest (show 2*j.val ≤ 2*j.val+1 by omega))
    ((nest (Nat.zero_le (2*j.val))).trans houter) dense picked pickedDeep pickedNonempty restNonempty
  refine ⟨picked, right, lo, hi, pickedDeep, hpos, hsmall, restNonempty, band, shells, ?_⟩
  rintro ⟨x, hx, y, hy, path⟩
  have leftEq : merge (componentOf (boxGraph T) stage x) = q :=
    (Finset.mem_filter.mp ((mem_seedSide x).mp hx).2).2
  have rightTest : componentOf (boxGraph T) stage y ∈ right := ((mem_seedSide y).mp hy).2
  have rightNe (a : Component (boxGraph T) stage) (ha : a ∈ deep \ picked) : merge a ≠ q :=
    fun eq => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, eq⟩)
  have rightNot : merge (componentOf (boxGraph T) stage y) ≠ q := by
    rcases band with ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩
    · rw [hr] at rightTest
      rcases Finset.mem_union.mp rightTest with deepTest | lostTest
      · exact rightNe _ deepTest
      · exact fun eq => avoid (Finset.mem_image.mpr ⟨_, lostTest, eq⟩)
    · rw [hr] at rightTest
      exact rightNe _ rightTest
  have same := (componentOf_eq_iff_reach (boxGraph T) later x y).mpr path
  exact rightNot (same.symm.trans leftEq)

set_option maxHeartbeats 800000 in
/-- The small cut extracted from a failure has the buffered shell coverage
required by the fixed-cut probability estimate. -/
theorem exists_disconnected_halfBand_of_eight_level_failure {T b R m : ℕ}
    {base stage later : Finset (BoxBond T)} (h₁ : base ⊆ stage) (h₂ : stage ⊆ later)
    (hm : 0 < m) (hR : R ≤ T) (hb : b ≤ R) (dense : BaseDense T R m base)
    (radius : ℕ → ℕ) (nest : Antitone radius) (houter : radius 0 ≤ b)
    (failure : max 1 ((cubeSeedClasses b (radius 0) h₁).card / 2) <
      (cubeSeedClasses b (radius 8) (h₁.trans h₂)).card) :
    ∃ (j : Fin 4) (picked right : Finset (Component (boxGraph T) stage)) (lo hi : ℕ),
      let inner := radius (2*j.val+2)
      let mid := radius (2*j.val+1)
      let outer := radius (2*j.val)
      let deep := cubeSeedClasses b inner h₁
      let lost := cubeSeedClasses b outer h₁ \ deep
      let useOuter : Prop := ∃ q ∈ lost, q ∈ cubeSeedClasses b mid h₁
      picked ⊆ deep ∧ 1 ≤ picked.card ∧ picked.card ≤ 3 ∧
        ((useOuter ∧ lo = mid ∧ hi = outer ∧ right = (deep \ picked) ∪ lost) ∨
          (¬useOuter ∧ lo = inner ∧ hi = mid ∧ right = deep \ picked)) ∧
        (∀ r : ℕ, (lo+3*m ≤ m*r ∧ m*r+3*m ≤ hi) →
          ShellCoverage T m r (seedSide b base picked) (seedSide b base right)) ∧
        (¬∃ x ∈ seedSide b base picked, ∃ y ∈ seedSide b base right, Reach (boxGraph T) later x y) := by
  have activeNest : Antitone (fun k => cubeSeedClasses b (radius k) h₁) :=
    fun _ _ h => cubeSeedClasses_mono h₁ (nest h)
  obtain ⟨j, smallBand⟩ := exists_band_card_mul_four_le _ activeNest
  obtain ⟨picked, right, lo, hi, sub, pos, small, _, band, shells, disconnected⟩ :=
    exists_disconnected_cut_in_selected_band h₁ h₂ hm hR hb dense radius nest houter j smallBand failure
  exact ⟨j, picked, right, lo, hi, sub, pos, small, band, shells, disconnected⟩

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularHalvingCut

-- P1 SOURCE PaperA.FKAnnularHalvingScale block
/-
module

public import PaperA.FKAnnularHalvingProbability
public import PaperA.FKLocalDensityScale

/-! The manuscript's logarithmic mesh and square-root annulus step. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical BigOperators
open Filter Asymptotics
open PaperA.FiniteBadEvents PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity

/-- The spacing between successive exposed annular boundaries. -/
def annularStride (T : ℕ) : ℕ := ⌈Real.sqrt (T : ℝ)⌉₊

set_option maxHeartbeats 1300000 in
/-- On the manuscript mesh, the number of disjoint trials times their
individual success lower bound eventually exceeds the quarter power. -/
theorem eventually_sprinkle_intensity_ge {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∀ᶠ T : ℕ in atTop,
      0 < densitySpacing C T ∧
      (T : ℝ) ^ (1/4 : ℝ) ≤
        (((annularStride T / (10*densitySpacing C T) : ℕ) : ℝ)) * σ^(16*densitySpacing C T) := by
  let cost := 16 * (- Real.log σ) + 1
  have hlogσ := Real.log_nonpos hσ.le hσ₁
  have hcost : 0 < cost := by dsimp [cost]; linarith
  have natTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have logTop := Real.tendsto_log_atTop.comp natTop
  have small : (fun x : ℝ => C * Real.log x ^ (1/3 : ℝ)) =o[atTop]
      fun x => x ^ (1/8 : ℝ) :=
    (isLittleO_log_rpow_rpow_atTop (1/3) (by norm_num : (0 : ℝ) < 1/8)).const_mul_left C
  have smallSpacing := natTop.eventually (small.def (by norm_num : (0 : ℝ) < 1/40))
  have largePower := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp natTop).eventually_ge_atTop 40
  have largeLog := logTop.eventually_ge_atTop (16*cost)
  have largeLogPower :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/3)).comp logTop).eventually_ge_atTop (16*cost*C)
  filter_upwards [smallSpacing, largePower, largeLog, largeLogPower, eventually_ge_atTop (2 : ℕ)]
    with T hsmall hpower hlog hlogpower hT
  let x : ℝ := T
  let m := densitySpacing C T
  let d := annularStride T
  have hx₁ : 1 < x := by
    change (1 : ℝ) < (T : ℝ)
    exact_mod_cast (show 1 < T by omega)
  have hx : 0 < x := lt_trans zero_lt_one hx₁
  have hlogx := Real.log_pos hx₁
  have hmesh : 0 < C * Real.log x ^ (1/3 : ℝ) := mul_pos hC (Real.rpow_pos_of_pos hlogx _)
  have hceil : (m : ℝ) < C * Real.log x ^ (1/3 : ℝ) + 1 := Nat.ceil_lt_add_one hmesh.le
  have hm : 0 < m := Nat.cast_pos.mp (hmesh.trans_le (Nat.le_ceil _))
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  change ‖C * Real.log x ^ (1/3 : ℝ)‖ ≤ (1/40 : ℝ) * ‖x ^ (1/8 : ℝ)‖ at hsmall
  rw [Real.norm_of_nonneg hmesh.le, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hsmall
  change 40 ≤ x ^ (1/8 : ℝ) at hpower
  change 16*cost ≤ Real.log x at hlog
  change 16*cost*C ≤ Real.log x ^ (2/3 : ℝ) at hlogpower
  have meshPower : 20 * (m : ℝ) ≤ x ^ (1/8 : ℝ) := by linarith
  have logProduct : (16*cost) * (C * Real.log x ^ (1/3 : ℝ)) ≤ Real.log x := calc
    _ = (16*cost*C) * Real.log x ^ (1/3 : ℝ) := by ring
    _ ≤ Real.log x ^ (2/3 : ℝ) * Real.log x ^ (1/3 : ℝ) :=
      mul_le_mul_of_nonneg_right hlogpower (Real.rpow_nonneg hlogx.le _)
    _ = _ := by
      rw [← Real.rpow_add hlogx, show (2/3 : ℝ)+1/3 = 1 by norm_num, Real.rpow_one]
  have logBudget : (8*cost) * (m : ℝ) ≤ Real.log x := by
    have h := mul_le_mul_of_nonneg_left hceil.le (show 0 ≤ 16*cost by positivity)
    linarith
  have logCost : (8*(16 * (-Real.log σ))) * (m : ℝ) ≤ (8*cost) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (by dsimp [cost]; linarith) hmR.le
  have success : x ^ (-(1/8) : ℝ) ≤ σ^(16*m) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hσ]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith [logCost.trans logBudget]
  have stride : x ^ (1/2 : ℝ) ≤ (d : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Nat.le_ceil _
  have width : 20*m ≤ d := by
    have h := (meshPower.trans (Real.rpow_le_rpow_of_exponent_le hx₁.le
      (by norm_num : (1/8 : ℝ) ≤ 1/2))).trans stride
    exact_mod_cast h
  have many : x ^ (3/8 : ℝ) ≤ (d : ℝ) / (20*(m : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ x ^ (3/8 : ℝ) * x ^ (1/8 : ℝ) :=
        mul_le_mul_of_nonneg_left meshPower (Real.rpow_nonneg hx.le _)
      _ = x ^ (1/2 : ℝ) := by rw [← Real.rpow_add hx, show (3/8 : ℝ)+1/8 = 1/2 by norm_num]
      _ ≤ _ := stride
  have floorBound : (d : ℝ) / (20*(m : ℝ)) ≤ (((d/(10*m) : ℕ) : ℝ)) := by
    simpa only [Nat.sub_zero] using (trialCount_lower (lo := 0) (hi := d) hm (by simpa using width))
  refine ⟨hm, ?_⟩
  calc
    x ^ (1/4 : ℝ) = x ^ (3/8 : ℝ) * x ^ (-(1/8) : ℝ) := by
      rw [← Real.rpow_add hx, show (3/8 : ℝ)+ -(1/8) = 1/4 by norm_num]
    _ ≤ (((d/(10*m) : ℕ) : ℝ)) * σ^(16*m) :=
      mul_le_mul (many.trans floorBound) success (Real.rpow_nonneg hx.le _) (Nat.cast_nonneg _)

private theorem seed_tests_le_ninth_power {T b : ℕ} (hb₀ : 0 < b) (hb : b ≤ T)
    (base : Finset (BoxBond T)) :
    let n := (boundarySeeds T b base).card
    (↑(n.choose 1 + n.choose 2 + n.choose 3) : ℝ) ≤ 3 * 80^3 * (T : ℝ)^9 := by
  let n := (boundarySeeds T b base).card
  have bCubed : b ≤ b^3 := by
    calc
      b = b^1 := (pow_one b).symm
      _ ≤ b^3 := Nat.pow_le_pow_right hb₀ (by decide)
  have seedBound : n ≤ 80*T^3 := calc
    _ ≤ 64*b^3 + 16*b := boundarySeeds_card_le hb hb₀ base
    _ ≤ 80*b^3 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 3)
  have each (r : ℕ) (hr : r ≤ 3) : n.choose r ≤ (80*T^3)^3 :=
    (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left seedBound _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.pow_pos (hb₀.trans_le hb))) hr))
  have h₁ := each 1 (by decide)
  have h₂ := each 2 (by decide)
  have h₃ := each 3 (by decide)
  have total : n.choose 1 + n.choose 2 + n.choose 3 ≤ 3*(80*T^3)^3 := by omega
  calc
    _ ≤ 3*(80*(T : ℝ)^3)^3 := by exact_mod_cast total
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
/-- The one-stage estimate on a fixed history on the manuscript scales.
The later graph retains the stage graph and adds the sprinkled bonds of
the full eight-level annulus. -/
theorem eventually_halvingFailure_mass_le {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∀ᶠ T : ℕ in atTop, ∀ {b R start : ℕ} {base stage : Finset (BoxBond T)}
      (h : base ⊆ stage) (hR : R ≤ T) (hb : b ≤ R) (hb₀ : 0 < b)
      (dense : BaseDense T R (densitySpacing C T) base)
      (hstart : start ≤ b) (hroom : 8 * annularStride T ≤ start),
      let radius (k : ℕ) := start - k * annularStride T
      let fresh := annulusBond T (radius 8) (radius 0)
      ∀ history : Finset {e // ¬fresh e} → Prop,
        letI : DecidableEq (BoxBond T) := Classical.decEq _
        let lift : {e // fresh e} ↪ BoxBond T := ⟨Subtype.val, Subtype.val_injective⟩
        let later (ω : Finset (BoxBond T)) := stage ∪ (restrictTo fresh ω).map lift
        eventMass (bernoulliMass σ) (fun ω : Finset (BoxBond T) =>
          (max 1 ((cubeSeedClasses b (radius 0) h).card / 2) <
            (cubeSeedClasses b (radius 8) (h.trans (show stage ⊆ later ω from
              Finset.subset_union_left))).card) ∧
          history (restrictTo (fun e => ¬fresh e) ω)) ≤
          (3*80^3 : ℝ) * (T : ℝ)^9 * Real.exp (-((T : ℝ) ^ (1/4 : ℝ))) *
            eventMass (bernoulliMass σ) history := by
  filter_upwards [eventually_sprinkle_intensity_ge hC hσ hσ₁] with T hscale
  intro b R start base stage h hR hb hb₀ dense hstart hroom
  dsimp only
  let d := annularStride T
  let radius (k : ℕ) := start - k*d
  let fresh := annulusBond T (radius 8) (radius 0)
  intro history
  have nest : Antitone radius := fun _ _ hle => Nat.sub_le_sub_left (Nat.mul_le_mul_right d hle) start
  have houter : radius 0 ≤ b := by simpa [radius] using hstart
  have width (k : ℕ) (hk : k < 8) : radius k - radius (k+1) = d := by
    have fit : (k+1)*d ≤ start := (Nat.mul_le_mul_right d (by omega : k+1 ≤ 8)).trans hroom
    dsimp [radius]
    rw [Nat.add_mul, Nat.one_mul] at fit ⊢
    omega
  have bound := halvingFailure_mass_le h hscale.1 hR hb dense radius nest houter width fresh
    (fun _ he => he) σ hσ.le hσ₁ history
  refine bound.trans ?_
  have expBound := Real.exp_le_exp.mpr (neg_le_neg hscale.2)
  have seedBound := seed_tests_le_ninth_power hb₀ (hb.trans hR) base
  have past_nonneg : 0 ≤ eventMass (bernoulliMass σ) history := by
    unfold eventMass
    exact Finset.sum_nonneg fun ω _ => by
      split
      · exact bernoulliMass_nonneg hσ.le hσ₁ ω
      · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ past_nonneg
  apply mul_le_mul seedBound _ (Real.exp_nonneg _) (by positivity)
  simpa only [neg_mul] using expBound

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularHalvingScale

-- P1 SOURCE PaperA.FKAnnularPathFamily block
/-
module

public import PaperA.FKAnnularShortPaths
public import PaperA.FKAnnularSprinkleTests

/-! Select shell radii with the manuscript's margins and turn the joining
paths into trials on distinct fresh annular bonds. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.NativeCellGap
open PaperA.FK.LocalArmDensity PaperA.FiniteBadEvents

structure ShellCoverage (T m r : ℕ) (left right : Finset (BoxVertex T)) : Prop where
  cover : ∀ u : BoxVertex r, onShell u →
    (∃ x ∈ left, fineCube (spacedCenter T m r u) m (CubeCoord x)) ∨
    (∃ y ∈ right, fineCube (spacedCenter T m r u) m (CubeCoord y))
  leftHit : ∃ (u : BoxVertex r) (x : BoxVertex T), onShell u ∧ x ∈ left ∧
    fineCube (spacedCenter T m r u) m (CubeCoord x)
  rightHit : ∃ (v : BoxVertex r) (y : BoxVertex T), onShell v ∧ y ∈ right ∧
    fineCube (spacedCenter T m r v) m (CubeCoord y)

/-- In units of the grid spacing, take radii separated by ten.
The first is no more than four spacings above the inner boundary. -/
def trialRadius (lo hi m : ℕ) (i : Fin ((hi-lo)/(10*m))) : ℕ :=
  lo/m + 4 + 10*i.val

private theorem trialRadius_eq (lo hi m : ℕ) (i : Fin ((hi-lo)/(10*m))) :
    m * trialRadius lo hi m i = m*(lo/m) + 4*m + i.val*(10*m) := by
  unfold trialRadius
  ring

theorem trialRadius_margin {lo hi m : ℕ} (hm : 0 < m) (i : Fin ((hi-lo)/(10*m))) :
    lo+3*m ≤ m*trialRadius lo hi m i ∧ m*trialRadius lo hi m i+3*m ≤ hi := by
  have hl := Nat.mod_add_div lo m
  have hmod := Nat.mod_lt lo hm
  have hi₀ := Nat.div_mul_le_self (hi-lo) (10*m)
  have hi₁ := Nat.mul_le_mul_right (10*m) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hi₁
  have hi₂ : 0 < ((hi-lo)/(10*m)) := (Nat.zero_le _).trans_lt i.isLt
  have hie : lo ≤ hi := by
    by_contra! h
    have hzero : hi-lo = 0 := by omega
    rw [hzero, Nat.zero_div] at hi₂
    omega
  rw [trialRadius_eq]
  omega

theorem trialRadius_separated {lo hi m : ℕ} :
    Pairwise fun (i j : Fin ((hi-lo)/(10*m))) =>
      m*trialRadius lo hi m i+10*m ≤ m*trialRadius lo hi m j ∨
      m*trialRadius lo hi m j+10*m ≤ m*trialRadius lo hi m i := by
  intro i j hne
  rw [trialRadius_eq, trialRadius_eq]
  have ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have hb := Nat.mul_le_mul_right (10*m) (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hb
    exact Or.inl (by omega)
  · have hb := Nat.mul_le_mul_right (10*m) (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hb
    exact Or.inr (by omega)

/-- On a sufficiently wide band, the floor in the number of radii
loses at most a factor of two. -/
theorem trialCount_lower {lo hi m : ℕ} (hm : 0 < m) (width : 20*m ≤ hi-lo) :
    ((hi-lo : ℕ) : ℝ) / (20*(m : ℝ)) ≤ (((hi-lo)/(10*m) : ℕ) : ℝ) := by
  let n := (hi-lo)/(10*m)
  have hn : 0 < n := Nat.div_pos (by omega) (by omega)
  have hsum := Nat.mod_add_div (hi-lo) (10*m)
  have hmod := Nat.mod_lt (hi-lo) (by omega : 0 < 10*m)
  have hprod := Nat.mul_le_mul_left (10*m) (show n+1 ≤ 2*n by omega)
  rw [Nat.mul_add, Nat.mul_one, show 10*m*(2*n) = 20*m*n by ring] at hprod
  change (hi-lo) % (10*m) + 10*m*n = hi-lo at hsum
  have hnat : hi-lo ≤ 20*m*n := by omega
  apply (div_le_iff₀ (by positivity : 0 < 20*(m : ℝ))).mpr
  rw [mul_comm]
  exact_mod_cast hnat

private theorem shell_cube_edges_are_fresh {T lo hi m r : ℕ} (hm : 0 < m)
    (margin : lo+3*m ≤ r ∧ r+3*m ≤ hi) {c : LiftedVertex}
    (hc : fineCubeBoundary (fun _ => T) r c) (e : BoxBond T)
    (hs : fineCube c (2*m) (CubeCoord ((boxGraph T).src e)))
    (hd : fineCube c (2*m) (CubeCoord ((boxGraph T).dst e))) :
    annulusBond T lo hi e := by
  refine ⟨⟨fineCube_widen (by omega : r+2*m ≤ hi) (fineCube_triangle hc.1 hs),
    fineCube_widen (by omega : r+2*m ≤ hi) (fineCube_triangle hc.1 hd)⟩, ?_⟩
  intro hinner
  have := shell_radius_le_of_near_center hc hs hinner.1
  omega

set_option maxHeartbeats 1300000 in
/-- Every chosen shell gives a short joining path. Each edge is fresh,
and paths from different radii are disjoint even at their used vertices. -/
theorem exists_fresh_paths_of_separated_shells {T lo hi m : ℕ} {I : Type*}
    (hm : 0 < m) (hhi : hi ≤ T) (r : I → ℕ)
    (margin : ∀ i, lo+3*m ≤ m*r i ∧ m*r i+3*m ≤ hi)
    (separated : Pairwise fun i j => m*r i+10*m ≤ m*r j ∨ m*r j+10*m ≤ m*r i)
    (left right : Finset (BoxVertex T)) (coverage : ∀ i, ShellCoverage T m (r i) left right)
    (fresh : BoxBond T → Prop) (hFresh : ∀ e, annulusBond T lo hi e → fresh e) :
    ∃ paths : I → Finset {e // fresh e},
      (Pairwise fun i j => Disjoint (paths i) (paths j)) ∧ (∀ i, (paths i).card ≤ 16*m) ∧
      ∀ i, ∃ x ∈ left, ∃ y ∈ right,
        Reach (boxGraph T) ((paths i).map ⟨Subtype.val, Subtype.val_injective⟩) x y := by
  have localPath (i : I) := exists_shell_short_path (by have := (margin i).2; omega : m*r i ≤ T)
    left right (coverage i).cover (coverage i).leftHit (coverage i).rightHit
  choose c bonds boundary len joins locality using localPath
  have inFresh (i : I) (e : BoxBond T) (he : e ∈ bonds i) : fresh e :=
    hFresh e (shell_cube_edges_are_fresh hm (margin i) (boundary i) e
      (locality i e he).1 (locality i e he).2)
  let paths (i : I) := (bonds i).subtype fresh
  have mapPath (i : I) : (paths i).map ⟨Subtype.val, Subtype.val_injective⟩ = bonds i :=
    Finset.subtype_map_of_mem (inFresh i)
  refine ⟨paths, ?_, ?_, ?_⟩
  · intro i j hne
    apply Finset.disjoint_left.mpr
    intro e hi hj
    have hi' : e.val ∈ bonds i := by
      rw [← mapPath i]
      exact Finset.mem_map_of_mem _ hi
    have hj' : e.val ∈ bonds j := by
      rw [← mapPath j]
      exact Finset.mem_map_of_mem _ hj
    have pi := (locality i e.val hi').1
    have pj := (locality j e.val hj').1
    have h₁ := shell_radius_le_of_near_center (boundary i) pi (fineCube_triangle (boundary j).1 pj)
    have h₂ := shell_radius_le_of_near_center (boundary j) pj (fineCube_triangle (boundary i).1 pi)
    rcases separated hne with h | h <;> omega
  · intro i
    rw [← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩), mapPath]
    exact len i
  · intro i
    rw [mapPath]
    exact joins i

set_option maxHeartbeats 1150000 in
/-- One cut test has the manuscript's conditional bound once both sides
hit every buffered shell and their union covers its grid centers. -/
theorem fresh_cut_failure_le_of_shell_coverage {T lo hi m : ℕ}
    (hm : 0 < m) (hhi : hi ≤ T) (left right : Finset (BoxVertex T))
    (coverage : ∀ i : Fin ((hi-lo)/(10*m)), ShellCoverage T m (trialRadius lo hi m i) left right)
    (fresh : BoxBond T → Prop) (hFresh : ∀ e, annulusBond T lo hi e → fresh e)
    (base : Finset (BoxBond T)) (σ : ℝ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (history : Finset {e // ¬fresh e} → Prop) :
    letI : DecidableEq (BoxBond T) := Classical.decEq _
    let lift : {e // fresh e} ↪ BoxBond T := ⟨Subtype.val, Subtype.val_injective⟩
    eventMass (bernoulliMass σ) (fun ω : Finset (BoxBond T) =>
      (¬∃ x ∈ left, ∃ y ∈ right, Reach (boxGraph T) (base ∪ (restrictTo fresh ω).map lift) x y) ∧
        history (restrictTo (fun e => ¬fresh e) ω)) ≤
      Real.exp (-(((hi-lo)/(10*m) : ℕ) : ℝ) * σ ^ (16*m)) * eventMass (bernoulliMass σ) history := by
  letI : DecidableEq (BoxBond T) := Classical.decEq _
  obtain ⟨paths, disjoint, len, joins⟩ := exists_fresh_paths_of_separated_shells hm hhi
    (trialRadius lo hi m) (trialRadius_margin hm) trialRadius_separated left right coverage fresh hFresh
  simpa only [Fintype.card_fin] using
    fresh_cut_failure_le_on_history (boxGraph T) fresh base left right σ hσ₀ hσ₁ (16*m)
      paths disjoint len joins history

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularPathFamily

-- P1 SOURCE PaperA.FKAnnularSeedBands block
/-
module

public import PaperA.FKAnnularShellHits
public import PaperA.FKAnnularSeedStates
public import PaperA.FKLocalSeedCount

/-! The two manuscript half-bands, with sides made of genuine base seed components. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.NativeCellGap
open PaperA.FK.LocalArmDensity

def cubeVertices (T r : ℕ) : Finset (BoxVertex T) :=
  Finset.univ.filter fun u => fineCube (fun _ => T) r (CubeCoord u)

@[simp] theorem mem_cubeVertices {T r : ℕ} (u : BoxVertex T) :
    u ∈ cubeVertices T r ↔ fineCube (fun _ => T) r (CubeCoord u) := by
  simp [cubeVertices]

def cubeSeedClasses {T : ℕ} (b r : ℕ) {base stage : Finset (BoxBond T)} (h : base ⊆ stage) :
    Finset (Component (boxGraph T) stage) :=
  stageClasses (boxGraph T) h (boundarySeeds T b base) (cubeVertices T r)

theorem cubeSeedClasses_mono {T b : ℕ} {base stage : Finset (BoxBond T)} (h : base ⊆ stage) :
    Monotone (fun r => cubeSeedClasses b r h) := by
  intro r s hrs
  apply stageClasses_mono_region (boxGraph T) h (boundarySeeds T b base)
  intro u hu
  exact (mem_cubeVertices u).mpr (fineCube_widen hrs ((mem_cubeVertices u).mp hu))

/-- A side is a union of original seed components selected by their stage labels. -/
def seedSide {T : ℕ} (b : ℕ) (base : Finset (BoxBond T)) {stage : Finset (BoxBond T)}
    (labels : Finset (Component (boxGraph T) stage)) : Finset (BoxVertex T) :=
  Finset.univ.filter fun u => componentOf (boxGraph T) base u ∈ boundarySeeds T b base ∧
    componentOf (boxGraph T) stage u ∈ labels

@[simp] theorem mem_seedSide {T b : ℕ} {base stage : Finset (BoxBond T)}
    {labels : Finset (Component (boxGraph T) stage)} (u : BoxVertex T) :
    u ∈ seedSide b base labels ↔ componentOf (boxGraph T) base u ∈ boundarySeeds T b base ∧
      componentOf (boxGraph T) stage u ∈ labels := by
  simp [seedSide]

private theorem base_reach_stays_in_side {T b : ℕ} {base stage : Finset (BoxBond T)}
    (h : base ⊆ stage) {labels : Finset (Component (boxGraph T) stage)} {x y : BoxVertex T}
    (hx : x ∈ seedSide b base labels) (path : Reach (boxGraph T) base x y) :
    y ∈ seedSide b base labels ∧
      Relation.ReflTransGen (fun u v => Step (boxGraph T) base u v ∧ v ∈ seedSide b base labels) x y := by
  induction path with
  | refl => exact ⟨hx, .refl⟩
  | @tail u v _ step ih =>
    obtain ⟨hu, path⟩ := ih
    obtain ⟨seed, label⟩ := (mem_seedSide u).mp hu
    have baseEq := (componentOf_eq_iff_reach (boxGraph T) base u v).mpr (.single step)
    have stageEq := (componentOf_eq_iff_reach (boxGraph T) stage u v).mpr
      (reach_mono (boxGraph T) h (.single step))
    have hv := (mem_seedSide v).mpr ⟨baseEq ▸ seed, stageEq ▸ label⟩
    exact ⟨hv, path.tail ⟨step, hv⟩⟩

/-- Any selected seed class active at the inner radius supplies a crossing
using only base edges and vertices of that side. -/
theorem seedSide_crosses_of_active {T b lo hi : ℕ} {base stage : Finset (BoxBond T)}
    (h : base ⊆ stage) (hb : hi ≤ b) {labels : Finset (Component (boxGraph T) stage)}
    {q : Component (boxGraph T) stage} (hq : q ∈ cubeSeedClasses b lo h) (hl : q ∈ labels) :
    SideCrosses T lo hi base (seedSide b base labels) := by
  obtain ⟨x, hx, seed, label⟩ :=
    (mem_stageClasses (boxGraph T) h (boundarySeeds T b base) (cubeVertices T lo) q).mp hq
  have hside := (mem_seedSide x).mpr ⟨seed, label.symm ▸ hl⟩
  obtain ⟨y, hy, eq⟩ := Finset.mem_image.mp seed
  have boundary : fineCubeBoundary (fun _ => T) b (CubeCoord y) := (Finset.mem_filter.mp hy).2
  have reach := (componentOf_eq_iff_reach (boxGraph T) base x y).mp eq.symm
  refine ⟨x, hside, y, (mem_cubeVertices x).mp hx, ?_, (base_reach_stays_in_side h hside reach).2⟩
  obtain ⟨a, edge⟩ := boundary.2
  change (y a).val = T+b ∨ T = (y a).val+b at edge
  exact ⟨a, by omega⟩

/-- An arm from inside the seed cube to the outer boundary belongs to a seed. -/
theorem boundarySeed_of_arm {T b R : ℕ} {base : Finset (BoxBond T)} (hb : b ≤ R)
    {x y : BoxVertex T} (hx : fineCube (fun _ => T) b (CubeCoord x))
    (hy : fineCubeBoundary (fun _ => T) R (CubeCoord y)) (path : Reach (boxGraph T) base x y) :
    componentOf (boxGraph T) base x ∈ boundarySeeds T b base := by
  have exit : ∃ a, T+b ≤ (y a).val ∨ (y a).val+b ≤ T := by
    obtain ⟨a, edge⟩ := hy.2
    change (y a).val = T+R ∨ T = (y a).val+R at edge
    exact ⟨a, by omega⟩
  obtain ⟨z, hz, insidePath⟩ := fineCubeReach_boundary_of_exit (coord := CubeCoord)
    (step := Step (boxGraph T) base) (v := y) (fun _ _ => boxStep_unit) hx exit path
  have reach : Reach (boxGraph T) base x z :=
    Relation.ReflTransGen.mono (fun _ _ step => step.1) _ _ insidePath
  exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩,
    (componentOf_eq_iff_reach (boxGraph T) base x z).mpr reach |>.symm⟩

set_option maxHeartbeats 850000 in
/-- The two sides of a label split cover each buffered shell when the labels
include all seed classes active in the band's outer cube. -/
theorem seedSides_cover_shell {T b R lo hi m r : ℕ} {base stage : Finset (BoxBond T)}
    (h : base ⊆ stage) (hm : 0 < m) (hR : R ≤ T) (hb : b ≤ R) (hhi : hi ≤ b)
    (dense : BaseDense T R m base) (margin : lo+3*m ≤ m*r ∧ m*r+3*m ≤ hi)
    (left right : Finset (Component (boxGraph T) stage))
    (leftActive : ∃ q ∈ cubeSeedClasses b lo h, q ∈ left)
    (rightActive : ∃ q ∈ cubeSeedClasses b lo h, q ∈ right)
    (covers : cubeSeedClasses b hi h ⊆ left ∪ right) :
    ShellCoverage T m r (seedSide b base left) (seedSide b base right) := by
  obtain ⟨q, hq, hql⟩ := leftActive
  obtain ⟨p, hp, hpr⟩ := rightActive
  refine shellCoverage_of_density_and_crossings hm hR (hhi.trans hb) margin base _ _ dense
    (seedSide_crosses_of_active h hhi hq hql) (seedSide_crosses_of_active h hhi hp hpr) ?_
  intro x y hx _ hy path
  have seed := boundarySeed_of_arm hb (fineCube_widen hhi hx) hy path
  have active : componentOf (boxGraph T) stage x ∈ cubeSeedClasses b hi h :=
    (mem_stageClasses (boxGraph T) h (boundarySeeds T b base) (cubeVertices T hi) _).mpr
      ⟨x, (mem_cubeVertices x).mpr hx, seed, rfl⟩
  exact (Finset.mem_union.mp (covers active)).imp
    (fun hx => (mem_seedSide x).mpr ⟨seed,hx⟩) (fun hx => (mem_seedSide x).mpr ⟨seed,hx⟩)

set_option maxHeartbeats 1150000 in
/-- The manuscript's choice between the two half-bands gives crossings and
shell coverage for a cut whose two sides each contain a deep seed label. -/
theorem halfBand_shell_coverage {T b R inner mid outer m : ℕ} {base stage : Finset (BoxBond T)}
    (h : base ⊆ stage) (hm : 0 < m) (hR : R ≤ T) (hb : b ≤ R)
    (him : inner ≤ mid) (hmo : mid ≤ outer) (ho : outer ≤ b) (dense : BaseDense T R m base)
    (picked : Finset (Component (boxGraph T) stage))
    (pickedDeep : picked ⊆ cubeSeedClasses b inner h) (pickedNonempty : picked.Nonempty)
    (restNonempty : (cubeSeedClasses b inner h \ picked).Nonempty) :
    let deep := cubeSeedClasses b inner h
    let lost := cubeSeedClasses b outer h \ deep
    let useOuter : Prop := ∃ q ∈ lost, q ∈ cubeSeedClasses b mid h
    ∃ (lo hi : ℕ) (right : Finset (Component (boxGraph T) stage)),
      ((useOuter ∧ lo = mid ∧ hi = outer ∧ right = (deep \ picked) ∪ lost) ∨
        (¬useOuter ∧ lo = inner ∧ hi = mid ∧ right = deep \ picked)) ∧
      (∀ r : ℕ, (lo+3*m ≤ m*r ∧ m*r+3*m ≤ hi) →
        ShellCoverage T m r (seedSide b base picked) (seedSide b base right)) := by
  dsimp only
  obtain ⟨q, hq⟩ := pickedNonempty
  obtain ⟨p, hp⟩ := restNonempty
  have hpDeep := (Finset.mem_sdiff.mp hp).1
  by_cases useOuter : ∃ a ∈ cubeSeedClasses b outer h \ cubeSeedClasses b inner h,
      a ∈ cubeSeedClasses b mid h
  · refine ⟨mid, outer, _, Or.inl ⟨useOuter, rfl, rfl, rfl⟩, ?_⟩
    intro r margin
    refine seedSides_cover_shell h hm hR hb ho dense margin _ _
      ⟨q, cubeSeedClasses_mono h him (pickedDeep hq), hq⟩
      ⟨p, cubeSeedClasses_mono h him hpDeep, Finset.mem_union_left _ hp⟩ ?_
    intro a ha
    by_cases hleft : a ∈ picked
    · exact Finset.mem_union_left _ hleft
    · apply Finset.mem_union_right
      by_cases hdeep : a ∈ cubeSeedClasses b inner h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hdeep,hleft⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,hdeep⟩)
  · refine ⟨inner, mid, _, Or.inr ⟨useOuter, rfl, rfl, rfl⟩, ?_⟩
    intro r margin
    refine seedSides_cover_shell h hm hR hb (hmo.trans ho) dense margin _ _
      ⟨q, pickedDeep hq, hq⟩ ⟨p, hpDeep, hp⟩ ?_
    intro a ha
    have hdeep : a ∈ cubeSeedClasses b inner h := by
      by_contra hn
      exact useOuter ⟨a, Finset.mem_sdiff.mpr ⟨cubeSeedClasses_mono h hmo ha,hn⟩,ha⟩
    by_cases hleft : a ∈ picked
    · exact Finset.mem_union_left _ hleft
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hdeep,hleft⟩)

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularSeedBands

-- P1 SOURCE PaperA.FKAnnularSeedStates block
/-
module

public import PaperA.FKAnnularHalvingCounts
public import PaperA.IsingSourcePaths

/-! Track original base seeds as fresh bonds merge their components and the
annulus moves inward. Only original seed vertices activate a class. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical

variable {V E : Type*} (G : Graph V E)

/-- Every component in the smaller open graph maps to one in the larger. -/
def componentMerge {ω η : Finset E} (h : ω ⊆ η) : Component G ω → Component G η :=
  Quot.lift (fun u => componentOf G η u) (by
    rintro u v ⟨e, he, rfl, rfl⟩
    exact Quot.sound ⟨e, h he, rfl, rfl⟩)

@[simp] theorem componentMerge_componentOf {ω η : Finset E} (h : ω ⊆ η) (u : V) :
    componentMerge G h (componentOf G ω u) = componentOf G η u := rfl

/-- An active class contains a seed with an original base vertex in the
region. A vertex newly attached by sprinkling cannot activate a class. -/
def stageClasses {base stage : Finset E} (h : base ⊆ stage)
    (seeds : Finset (Component G base)) (region : Finset V) : Finset (Component G stage) :=
  ((region.image (componentOf G base)) ∩ seeds).image (componentMerge G h)

theorem mem_stageClasses {base stage : Finset E} (h : base ⊆ stage)
    (seeds : Finset (Component G base)) (region : Finset V) (q : Component G stage) :
    q ∈ stageClasses G h seeds region ↔
      ∃ u ∈ region, componentOf G base u ∈ seeds ∧ componentOf G stage u = q := by
  constructor
  · intro hm
    obtain ⟨a, ha, hq⟩ := Finset.mem_image.mp hm
    obtain ⟨hr, hseed⟩ := Finset.mem_inter.mp ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨u, hu, hseed, hq⟩
  · rintro ⟨u, hu, hseed, hq⟩
    exact Finset.mem_image.mpr
      ⟨componentOf G base u, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hu, hseed⟩, hq⟩

theorem stageClasses_mono_region {base stage : Finset E} (h : base ⊆ stage)
    (seeds : Finset (Component G base)) : Monotone (stageClasses G h seeds) := by
  intro a b hab q hq
  obtain ⟨u, hu, hseed, hcomp⟩ := (mem_stageClasses G h seeds a q).mp hq
  exact (mem_stageClasses G h seeds b q).mpr ⟨u, hab hu, hseed, hcomp⟩

theorem stageClasses_later_subset_image {base first later : Finset E} (h₁ : base ⊆ first)
    (h₂ : first ⊆ later) (seeds : Finset (Component G base)) {V₁ V₂ : Finset V} (hV : V₂ ⊆ V₁) :
    stageClasses G (h₁.trans h₂) seeds V₂ ⊆ (stageClasses G h₁ seeds V₁).image (componentMerge G h₂) := by
  intro q hq
  obtain ⟨u, hu, hseed, hcomp⟩ := (mem_stageClasses G (h₁.trans h₂) seeds V₂ q).mp hq
  exact Finset.mem_image.mpr ⟨componentOf G first u,
    (mem_stageClasses G h₁ seeds V₁ _).mpr ⟨u, hV hu, hseed, rfl⟩, hcomp⟩

theorem stageClasses_card_later_le {base first later : Finset E} (h₁ : base ⊆ first)
    (h₂ : first ⊆ later) (seeds : Finset (Component G base)) {V₁ V₂ : Finset V} (hV : V₂ ⊆ V₁) :
    (stageClasses G (h₁.trans h₂) seeds V₂).card ≤ (stageClasses G h₁ seeds V₁).card :=
  (Finset.card_le_card (stageClasses_later_subset_image G h₁ h₂ seeds hV)).trans Finset.card_image_le

set_option maxHeartbeats 650000 in
/-- For the actual graph components in the two stages, a failure over
eight levels gives the small test of the selected two-level band. No
original seed label in the lost band is identified with the test class. -/
theorem exists_small_test_of_eight_level_failure {base first later : Finset E} (h₁ : base ⊆ first)
    (h₂ : first ⊆ later) (seeds : Finset (Component G base)) (regions : ℕ → Finset V)
    (nest : Antitone regions)
    (failure : max 1 ((stageClasses G h₁ seeds (regions 0)).card / 2) <
      (stageClasses G (h₁.trans h₂) seeds (regions 8)).card) :
    let active (j : ℕ) := stageClasses G h₁ seeds (regions j)
    let surviving := stageClasses G (h₁.trans h₂) seeds (regions 8)
    let merge := componentMerge G h₂
    ∃ j : Fin 4,
      let deep := active (2*j.val + 2)
      let lost := active (2*j.val) \ deep
      4 * lost.card ≤ (active 0).card ∧
      ∃ q ∈ surviving, q ∉ lost.image merge ∧
        1 ≤ (deep.filter (fun a => merge a = q)).card ∧ (deep.filter (fun a => merge a = q)).card ≤ 3 ∧
        ∃ a ∈ lost ∪ deep, merge a ≠ q := by
  let active (j : ℕ) := stageClasses G h₁ seeds (regions j)
  let merge := componentMerge G h₂
  have hactive : Antitone active := fun _ _ hab => stageClasses_mono_region G h₁ seeds (nest hab)
  obtain ⟨j, hsmall⟩ := exists_band_card_mul_four_le active hactive
  let deep := active (2 * j.val + 2)
  let lost := active (2 * j.val) \ deep
  have hdeep : deep.card ≤ (active 0).card := Finset.card_le_card (hactive (Nat.zero_le _))
  have hj : 2 * j.val + 2 ≤ 8 := by have := j.isLt; omega
  have cover : stageClasses G (h₁.trans h₂) seeds (regions 8) ⊆ (lost ∪ deep).image merge :=
    (stageClasses_later_subset_image G h₁ h₂ seeds (nest hj)).trans
      (Finset.image_mono merge Finset.subset_union_right)
  exact ⟨j, hsmall, exists_small_surviving_class lost deep _ merge _ hsmall hdeep cover failure⟩

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularSeedStates

-- P1 SOURCE PaperA.FKAnnularShellHits block
/-
module

public import PaperA.FKAnnularPathFamily

/-! Crossings hit the buffered shell grid, and the density arms cover
its centers with eligible seed labels. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.NativeCellGap
open PaperA.FK.LocalArmDensity

set_option maxHeartbeats 600000 in
/-- Round a lattice point on the shell to a grid point of that same shell.
A coordinate realizing the boundary remains fixed by rounding. -/
theorem shellPoint_hits_spacedCenter {T m r : ℕ} (hm : 0 < m) (hr : m*r ≤ T)
    {x : BoxVertex T} (hx : fineCubeBoundary (fun _ => T) (m*r) (CubeCoord x)) :
    ∃ u : BoxVertex r, onShell u ∧ fineCube (spacedCenter T m r u) m (CubeCoord x) := by
  let o := T - m*r
  have bounds (a : Axis) : o ≤ (x a).val ∧ (x a).val - o ≤ m*(2*r) := by
    obtain ⟨h₁,h₂⟩ := hx.1 a
    change (x a).val ≤ T+m*r at h₁
    change T ≤ (x a).val + m*r at h₂
    rw [show m*(2*r) = 2*(m*r) by ring]
    dsimp [o]
    omega
  have twice : m*(2*r)/m = 2*r := Nat.mul_div_cancel_left _ hm
  let u : BoxVertex r := fun a => ⟨((x a).val-o)/m, by
    have h := (Nat.div_le_div_right (bounds a).2 : ((x a).val-o)/m ≤ m*(2*r)/m)
    rw [twice] at h
    omega⟩
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hx.2
    refine ⟨a, ?_⟩
    change (x a).val = T+m*r ∨ T = (x a).val + m*r at ha
    change ((x a).val-o)/m = 0 ∨ ((x a).val-o)/m = 2*r
    rcases ha with ha | ha
    · right
      rw [show (x a).val-o = m*(2*r) by
        rw [show m*(2*r) = 2*(m*r) by ring]
        dsimp [o]
        omega, twice]
    · left
      rw [show (x a).val-o = 0 by dsimp [o]; omega, Nat.zero_div]
  · intro a
    have hsum := Nat.mod_add_div ((x a).val-o) m
    have hmod := Nat.mod_lt ((x a).val-o) hm
    have hl := (bounds a).1
    change (x a).val ≤ o + m*(((x a).val-o)/m) + m ∧
      o + m*(((x a).val-o)/m) ≤ (x a).val+m
    omega

/-- A walk within a side of the test starts inside the inner cube and
reaches a vertex of radius at least the outer radius. -/
def SideCrosses (T lo hi : ℕ) (ω : Finset (BoxBond T)) (side : Finset (BoxVertex T)) : Prop :=
  ∃ x ∈ side, ∃ y : BoxVertex T,
    fineCube (fun _ => T) lo (CubeCoord x) ∧
    (∃ a, T+hi ≤ (y a).val ∨ (y a).val+hi ≤ T) ∧
    Relation.ReflTransGen (fun u v => Step (boxGraph T) ω u v ∧ v ∈ side) x y

theorem boxStep_unit {T : ℕ} {ω : Finset (BoxBond T)} {a b : BoxVertex T}
    (h : Step (boxGraph T) ω a b) : fineCube (CubeCoord a) 1 (CubeCoord b) := by
  obtain ⟨e, _, he⟩ := h
  have move := spacedCenter_near_of_step (T := T) (m := 1)
    (show Step (boxGraph T) Finset.univ a b from ⟨e, Finset.mem_univ _, he⟩)
  have same (u : BoxVertex T) : spacedCenter T 1 T u = CubeCoord u := by
    funext j
    change T-1*T + 1*(u j).val = (u j).val
    simp
  rwa [same a, same b] at move

/-- A side crossing the band hits a grid cube at each intermediate
multiple of the grid spacing. -/
theorem side_hits_shell_of_crossing {T lo hi m r : ℕ} {ω : Finset (BoxBond T)} {side : Finset (BoxVertex T)}
    (hm : 0 < m) (hlo : lo ≤ m*r) (hhi : m*r ≤ hi) (hr : m*r ≤ T)
    (crossing : SideCrosses T lo hi ω side) :
    ∃ (u : BoxVertex r) (z : BoxVertex T), onShell u ∧ z ∈ side ∧
      fineCube (spacedCenter T m r u) m (CubeCoord z) := by
  obtain ⟨x, hx, y, hstart, hend, hpath⟩ := crossing
  have unit (a b : BoxVertex T) (h : Step (boxGraph T) ω a b ∧ b ∈ side) :
      fineCube (CubeCoord a) 1 (CubeCoord b) := boxStep_unit h.1
  have exit : ∃ a, T+m*r ≤ (y a).val ∨ (y a).val+m*r ≤ T := by
    obtain ⟨a, ha⟩ := hend
    exact ⟨a, by omega⟩
  obtain ⟨z, hz, reaches⟩ :=
    fineCubeReach_boundary_of_exit unit (fineCube_widen hlo hstart) exit hpath
  have hside : z ∈ side := by
    induction reaches with
    | refl => exact hx
    | tail _ step _ => exact step.1.2
  obtain ⟨u, hu, near⟩ := shellPoint_hits_spacedCenter hm hr hz
  exact ⟨u,z,hu,hside,near⟩

/-- Shell centers are exactly among the density tests when there is
room for their radius-`m` cubes in the density domain. -/
theorem spacedCenter_is_densityGrid {T R m r : ℕ} (hm : 0 < m) (hR : R ≤ T)
    (room : m*r+m ≤ R) (u : BoxVertex r) :
    ∃ i : Grid R m, gridCenter T R m i = spacedCenter T m r u := by
  let k := (R-m)/m
  have hk : r ≤ k := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; omega)
  have hmul : m*k ≤ T := (by rw [mul_comm]; exact Nat.div_mul_le_self (R-m) m : m*k ≤ R-m).trans (by omega)
  have hrs : m*r ≤ m*k := Nat.mul_le_mul_left m hk
  let i : Grid R m := fun a => ⟨k-r+(u a).val, by
    change k-r+(u a).val < 2*k+1
    have h := (u a).isLt
    omega⟩
  refine ⟨i, ?_⟩
  funext a
  change T-m*k + m*(k-r+(u a).val) = T-m*r + m*(u a).val
  rw [Nat.mul_add, Nat.mul_sub_left_distrib]
  omega

set_option maxHeartbeats 800000 in
/-- Density arms cover a buffered shell when every base arm starting
in the band belongs to one of the tested seed sides. -/
theorem shellCoverage_of_density_and_crossings {T R lo hi m r : ℕ} (hm : 0 < m)
    (hR : R ≤ T) (hhi : hi ≤ R)
    (margin : lo+3*m ≤ m*r ∧ m*r+3*m ≤ hi)
    (ω : Finset (BoxBond T)) (left right : Finset (BoxVertex T)) (dense : BaseDense T R m ω)
    (leftCrosses : SideCrosses T lo hi ω left) (rightCrosses : SideCrosses T lo hi ω right)
    (armLabel : ∀ x y : BoxVertex T, fineCube (fun _ => T) hi (CubeCoord x) →
      ¬ fineCube (fun _ => T) lo (CubeCoord x) →
      fineCubeBoundary (fun _ => T) R (CubeCoord y) → Reach (boxGraph T) ω x y →
      x ∈ left ∨ x ∈ right) :
    ShellCoverage T m r left right := by
  have hr : m*r ≤ T := by omega
  refine ⟨?_, side_hits_shell_of_crossing hm (by omega) (by omega) hr leftCrosses,
    side_hits_shell_of_crossing hm (by omega) (by omega) hr rightCrosses⟩
  intro u hu
  obtain ⟨i, hgrid⟩ := spacedCenter_is_densityGrid hm hR (by omega : m*r+m ≤ R) u
  have arm := dense i
  rw [hgrid] at arm
  obtain ⟨x,y,hx,hy,hreach⟩ := arm
  have center := spacedCenter_boundary hr hu
  have outer := fineCube_widen (by omega : m*r+m ≤ hi) (fineCube_triangle center.1 hx)
  have inner : ¬ fineCube (fun _ => T) lo (CubeCoord x) := by
    intro h
    have := shell_radius_le_of_near_center center hx h
    omega
  have path : Reach (boxGraph T) ω x y := Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ hreach
  exact (armLabel x y outer inner hy path).imp (fun h => ⟨x,h,hx⟩) (fun h => ⟨x,h,hx⟩)

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularShellHits

-- P1 SOURCE PaperA.FKAnnularShortPaths block
/-
module

public import PaperA.FKAnnularGridShell
public import PaperA.FKBoxShortPaths
public import PaperA.FKLocalArmDensity

/-! Short joining paths at separated shell radii of a lattice annulus. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.Ising PaperA.Ising.FreeLatticeBox PaperA.NativeCellGap PaperA.FK.LocalArmDensity

/-- Convert a grid vertex into shifted coordinates with spacing `m`.
The shell with grid radius `r` then has physical radius `m*r`. -/
def spacedCenter (T m r : ℕ) (u : BoxVertex r) : LiftedVertex :=
  fun a => T - m*r + m * (u a).val

theorem spacedCenter_boundary {T m r : ℕ} (ht : m*r ≤ T) {u : BoxVertex r} (hu : onShell u) :
    fineCubeBoundary (fun _ => T) (m*r) (spacedCenter T m r u) := by
  constructor
  · intro a
    change T - m*r + m*(u a).val ≤ T + m*r ∧ T ≤ T - m*r + m*(u a).val + m*r
    have h := Nat.mul_le_mul_left m (show (u a).val ≤ 2*r by have := (u a).isLt; omega)
    rw [show m*(2*r) = 2*(m*r) by ring] at h
    omega
  · obtain ⟨a, ha⟩ := hu
    refine ⟨a, ?_⟩
    change T - m*r + m*(u a).val = T + m*r ∨ T = T - m*r + m*(u a).val + m*r
    rcases ha with ha | ha <;> rw [ha]
    · right
      simp
      omega
    · left
      rw [show m*(2*r) = 2*(m*r) by ring]
      omega

theorem spacedCenter_near_of_step {T m r : ℕ} {u v : BoxVertex r}
    (h : Step (boxGraph r) Finset.univ u v) : fineCube (spacedCenter T m r u) m (spacedCenter T m r v) := by
  intro a
  obtain ⟨b, _, hab⟩ := h
  have unit : (u a).val ≤ (v a).val + 1 ∧ (v a).val ≤ (u a).val + 1 := by
    rcases hab with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · rw [← hs, ← hd, boxGraph_dst_val, boxGraph_src_val]
      split <;> omega
    · rw [← hs, ← hd, boxGraph_dst_val, boxGraph_src_val]
      split <;> omega
  have h₁ := Nat.mul_le_mul_left m unit.1
  have h₂ := Nat.mul_le_mul_left m unit.2
  rw [Nat.mul_add, Nat.mul_one] at h₁ h₂
  change T - m*r + m*(v a).val ≤ T - m*r + m*(u a).val + m ∧
    T - m*r + m*(u a).val ≤ T - m*r + m*(v a).val + m
  omega

theorem fineCube_triangle {c d u : LiftedVertex} {r s : ℕ}
    (h : fineCube c r d) (hu : fineCube d s u) : fineCube c (r+s) u := by
  intro a
  obtain ⟨h₁,h₂⟩ := h a
  obtain ⟨h₃,h₄⟩ := hu a
  exact ⟨by omega, by omega⟩

theorem fineCube_recenter {c d u : LiftedVertex} {r s : ℕ}
    (hc : fineCube c r u) (hd : fineCube d s u) : fineCube c (r+s) d :=
  fineCube_triangle hc (fun a => ⟨(hd a).2, (hd a).1⟩)

theorem fineCube_widen {c u : LiftedVertex} {r s : ℕ} (h : r ≤ s) (hu : fineCube c r u) :
    fineCube c s u := by
  intro a
  obtain ⟨h₁,h₂⟩ := hu a
  exact ⟨by omega, by omega⟩

/-- A vertex within distance `s` of a center of radius `r` cannot be
strictly more than `s` inside that shell. -/
theorem shell_radius_le_of_near_center {T r s t : ℕ} {c x : LiftedVertex}
    (hc : fineCubeBoundary (fun _ => T) r c) (hx : fineCube c s x)
    (hinner : fineCube (fun _ => T) t x) : r ≤ t+s := by
  obtain ⟨a, ha⟩ := hc.2
  obtain ⟨h₁,h₂⟩ := hx a
  obtain ⟨h₃,h₄⟩ := hinner a
  change c a = T + r ∨ T = c a + r at ha
  change x a ≤ T+t at h₃
  change T ≤ x a+t at h₄
  omega

/-- Internal nearest-neighbor bonds of the centered cube. -/
def cubeBond (T r : ℕ) (e : BoxBond T) : Prop :=
  fineCube (fun _ => T) r (CubeCoord ((boxGraph T).src e)) ∧
  fineCube (fun _ => T) r (CubeCoord ((boxGraph T).dst e))

/-- The fresh annulus consists of the outer cube's internal bonds after
removing all internal bonds of the inner cube. -/
def annulusBond (T lo hi : ℕ) (e : BoxBond T) : Prop :=
  cubeBond T hi e ∧ ¬ cubeBond T lo e

theorem annulusBond_mono {T lo hi lo' hi' : ℕ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    {e : BoxBond T} (he : annulusBond T lo hi e) : annulusBond T lo' hi' e := by
  exact ⟨⟨fineCube_widen hhi he.1.1, fineCube_widen hhi he.1.2⟩,
    fun h => he.2 ⟨fineCube_widen hlo h.1, fineCube_widen hlo h.2⟩⟩

private theorem hull_in_cube {T r : ℕ} {c : LiftedVertex} {u v w : BoxVertex T}
    (hu : fineCube c r (CubeCoord u)) (hv : fineCube c r (CubeCoord v)) (hw : inCoordinateHull u v w) :
    fineCube c r (CubeCoord w) := by
  intro a
  obtain ⟨h₁,h₂⟩ := hu a
  obtain ⟨h₃,h₄⟩ := hv a
  obtain ⟨h₅,h₆⟩ := hw a
  change min (CubeCoord u a) (CubeCoord v a) ≤ CubeCoord w a at h₅
  change CubeCoord w a ≤ max (CubeCoord u a) (CubeCoord v a) at h₆
  exact ⟨h₆.trans (max_le h₁ h₃), by omega⟩

set_option maxHeartbeats 850000 in
/-- On one shell, coverage by the two sides of the test and a hit by each
side give a path of at most `16*m` edges inside a radius-`2*m` cube. -/
theorem exists_shell_short_path {T r m : ℕ} (ht : m*r ≤ T) (left right : Finset (BoxVertex T))
    (cover : ∀ u : BoxVertex r, onShell u →
      (∃ x ∈ left, fineCube (spacedCenter T m r u) m (CubeCoord x)) ∨
      (∃ y ∈ right, fineCube (spacedCenter T m r u) m (CubeCoord y)))
    (leftHit : ∃ (u : BoxVertex r) (x : BoxVertex T), onShell u ∧ x ∈ left ∧
      fineCube (spacedCenter T m r u) m (CubeCoord x))
    (rightHit : ∃ (v : BoxVertex r) (y : BoxVertex T), onShell v ∧ y ∈ right ∧
      fineCube (spacedCenter T m r v) m (CubeCoord y)) :
    ∃ (c : LiftedVertex) (path : Finset (BoxBond T)),
      fineCubeBoundary (fun _ => T) (m*r) c ∧ path.card ≤ 16*m ∧
      (∃ x ∈ left, ∃ y ∈ right, Reach (boxGraph T) path x y) ∧
      ∀ e ∈ path, fineCube c (2*m) (CubeCoord ((boxGraph T).src e)) ∧
        fineCube c (2*m) (CubeCoord ((boxGraph T).dst e)) := by
  obtain ⟨a,x,ha,hx,hxc⟩ := leftHit
  obtain ⟨b,y,hb,hy,hyc⟩ := rightHit
  obtain ⟨p,q,hp,_,⟨u,hu,huc⟩,⟨v,hv,hvc⟩,adj⟩ :=
    shell_opposed_neighbors _ _ cover ha hb ⟨x,hx,hxc⟩ ⟨y,hy,hyc⟩
  let c := spacedCenter T m r p
  have hq : fineCube c m (spacedCenter T m r q) := by
    rcases adj with rfl | hs
    · exact fun a => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · exact spacedCenter_near_of_step hs.2.2
  have hun : fineCube c (2*m) (CubeCoord u) := fineCube_widen (by omega) huc
  have hvn : fineCube c (2*m) (CubeCoord v) := by simpa [two_mul] using fineCube_triangle hq hvc
  have close : fineCube (CubeCoord u) (2*m+2*m) (CubeCoord v) :=
    fineCube_triangle (fun a => ⟨(hun a).2, (hun a).1⟩) hvn
  have size : boxPathLength u v ≤ 16*m := by
    unfold boxPathLength
    calc
      _ ≤ ∑ _ : Axis, 4*m := by
        apply Finset.sum_le_sum
        intro a _
        obtain ⟨h₁,h₂⟩ := close a
        change CubeCoord v a ≤ CubeCoord u a + (2*m+2*m) at h₁
        change CubeCoord u a ≤ CubeCoord v a + (2*m+2*m) at h₂
        change (CubeCoord u a - CubeCoord v a) + (CubeCoord v a - CubeCoord u a) ≤ _
        omega
      _ = _ := by simp [Axis]; omega
  obtain ⟨path, reach, card, hull⟩ := exists_box_short_path u v
  exact ⟨c,path,spacedCenter_boundary ht hp,card.trans size,⟨u,hu,v,hv,reach⟩,
    fun e he => ⟨hull_in_cube hun hvn (hull e he).1, hull_in_cube hun hvn (hull e he).2⟩⟩

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularShortPaths

-- P1 SOURCE PaperA.FKAnnularSprinkleTests block
/-
module

public import PaperA.BernoulliConnectorPaths
public import PaperA.BernoulliHaloConditioning
public import PaperA.IsingSourcePaths

/-! Conditional Bernoulli estimates for one annular cut test after the
base bond configuration and the previously sprinkled bonds are fixed. -/

@[expose] public section
namespace PaperA.FK.AnnularHalving

noncomputable section
open scoped Classical BigOperators
open PaperA.FiniteBadEvents PaperA.Ising

variable {V E I : Type*} [Fintype E] [Fintype I] (G : Graph V E)

/-- After exposing some of the sprinkling edges, the remaining bonds
provide independent tests on edge-disjoint paths. The bound is stated
on the history fiber so it also covers histories of zero mass. -/
theorem fresh_cut_failure_le_on_history
    (fresh : E → Prop) (base : Finset E) (left right : Finset V)
    (σ : ℝ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (D : ℕ)
    (paths : I → Finset {e // fresh e})
    (disjoint : Pairwise fun i j => Disjoint (paths i) (paths j))
    (length : ∀ i, (paths i).card ≤ D)
    (joins : ∀ i, ∃ x ∈ left, ∃ y ∈ right,
      Reach G ((paths i).map ⟨Subtype.val, Subtype.val_injective⟩) x y)
    (history : Finset {e // ¬fresh e} → Prop) :
    let lift : {e // fresh e} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
    eventMass (bernoulliMass σ) (fun ω : Finset E =>
      (¬∃ x ∈ left, ∃ y ∈ right, Reach G (base ∪ (restrictTo fresh ω).map lift) x y) ∧
        history (restrictTo (fun e => ¬fresh e) ω)) ≤
      Real.exp (-(Fintype.card I : ℝ) * σ ^ D) *
        eventMass (bernoulliMass σ) history := by
  let lift : {e // fresh e} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  let failed (ω : Finset {e // fresh e}) : Prop :=
    ¬∃ x ∈ left, ∃ y ∈ right, Reach G (base ∪ ω.map lift) x y
  have compare (ω : Finset {e // fresh e}) (h : failed ω) : ∀ i, ¬ paths i ⊆ ω := by
    intro i hi
    obtain ⟨x, hx, y, hy, hxPath⟩ := joins i
    have sub : (paths i).map lift ⊆ base ∪ ω.map lift := by
      intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_union_right _ (Finset.mem_map_of_mem lift (hi hf))
    exact h ⟨x, hx, y, hy, reach_mono G sub hxPath⟩
  have bound : eventMass (bernoulliMass σ) failed ≤ Real.exp (-(Fintype.card I : ℝ) * σ ^ D) :=
    (eventMass_mono (bernoulliMass_nonneg hσ₀ hσ₁) compare).trans
      (bernoulli_connector_failure_le_exp paths disjoint σ hσ₀ hσ₁ D length)
  have history_nonneg : 0 ≤ eventMass (bernoulliMass σ) history := by
    unfold eventMass
    apply Finset.sum_nonneg
    intro x _
    split
    · exact bernoulliMass_nonneg hσ₀ hσ₁ x
    · exact le_rfl
  change eventMass (bernoulliMass σ)
    (fun ω : Finset E => failed (restrictTo fresh ω) ∧ history (restrictTo (fun e => ¬fresh e) ω)) ≤ _
  rw [bernoulli_halo_exterior_factor fresh σ failed history]
  exact mul_le_mul_of_nonneg_right bound history_nonneg

end
end PaperA.FK.AnnularHalving
-/
-- P1 END PaperA.FKAnnularSprinkleTests

-- P1 SOURCE PaperA.FKBoxShortPaths block
/-
module

public import PaperA.IsingXiBoxEmbedding

/-! Coordinate paths of actual bonds in a free lattice box. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.Ising

/-- Coordinatewise intervals spanned by the two endpoints. -/
def inCoordinateHull {T : ℕ} (u v w : BoxVertex T) : Prop :=
  ∀ a, min (u a).val (v a).val ≤ (w a).val ∧ (w a).val ≤ max (u a).val (v a).val

def boxPathLength {T : ℕ} (u v : BoxVertex T) : ℕ :=
  ∑ a, (((u a).val - (v a).val) + ((v a).val - (u a).val))

private theorem hull_shrink {T : ℕ} {u v w z : BoxVertex T}
    (hw : inCoordinateHull u v w) (hz : inCoordinateHull w v z) : inCoordinateHull u v z := by
  intro a
  obtain ⟨hl, hh⟩ := hw a
  obtain ⟨zl, zh⟩ := hz a
  exact ⟨(le_min hl (min_le_right _ _)).trans zl, zh.trans (max_le hh (le_max_right _ _))⟩

private theorem bond_of_move {T : ℕ} (u v : BoxVertex T) (a : Axis)
    (same : ∀ b, b ≠ a → u b = v b)
    (advance : (u a).val + 1 = (v a).val) :
    ∃ b : BoxBond T, (boxGraph T).src b = u ∧ (boxGraph T).dst b = v := by
  let e : BoxBond T := ⟨(a,u), by
    change (u a).val < 2*T
    have := (v a).isLt
    omega⟩
  refine ⟨e, rfl, ?_⟩
  funext b
  apply Fin.ext
  rw [boxGraph_dst_val]
  by_cases hb : b = a
  · subst b
    change (u a).val + (if a = a then 1 else 0) = (v a).val
    simpa using advance
  · change (u b).val + (if b = a then 1 else 0) = (v b).val
    simpa [hb] using congrArg Fin.val (same b hb)

private theorem move_towards {T : ℕ} (u v : BoxVertex T) (a : Axis) (hne : u a ≠ v a) :
    ∃ (w : BoxVertex T) (e : BoxBond T), inCoordinateHull u v w ∧
      ((boxGraph T).src e = u ∧ (boxGraph T).dst e = w ∨
       (boxGraph T).src e = w ∧ (boxGraph T).dst e = u) ∧
      boxPathLength w v + 1 = boxPathLength u v := by
  let p := (u a).val
  let q := (v a).val
  have hp := (u a).isLt
  have hq := (v a).isLt
  have ne : p ≠ q := fun h => hne (Fin.ext h)
  let t := if p < q then p + 1 else p - 1
  have ht : t < 2*T+1 := by dsimp [t]; split <;> omega
  let w := Function.update u a (⟨t,ht⟩ : Fin (2*T+1))
  have wa : (w a).val = t := by simp [w]
  have same (b : Axis) (hb : b ≠ a) : u b = w b := by simp [w, hb]
  have inside : inCoordinateHull u v w := by
    intro b
    by_cases hb : b = a
    · subst b
      rw [wa]
      change min p q ≤ t ∧ t ≤ max p q
      dsimp [t]
      split <;> omega
    · rw [← same b hb]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
  have edges : ∃ e : BoxBond T, (boxGraph T).src e = u ∧ (boxGraph T).dst e = w ∨
      (boxGraph T).src e = w ∧ (boxGraph T).dst e = u := by
    by_cases h : p < q
    · obtain ⟨e, he⟩ := bond_of_move u w a same (by rw [wa]; simp [t,h,p])
      exact ⟨e, Or.inl he⟩
    · obtain ⟨e, he⟩ := bond_of_move w u a (fun b hb => (same b hb).symm) (by
        rw [wa]
        change t + 1 = p
        simp only [t, if_neg h]
        omega)
      exact ⟨e, Or.inr he⟩
  obtain ⟨e, he⟩ := edges
  refine ⟨w,e,inside,he,?_⟩
  unfold boxPathLength
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have heq : (∑ b ∈ (Finset.univ : Finset Axis).erase a, (((w b).val - (v b).val) + ((v b).val - (w b).val))) =
      ∑ b ∈ (Finset.univ : Finset Axis).erase a, (((u b).val - (v b).val) + ((v b).val - (u b).val)) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [← same b (Finset.mem_erase.mp hb).1]
  rw [heq, wa]
  change _ + (t-q + (q-t)) + 1 = _ + (p-q + (q-p))
  dsimp [t]
  split <;> omega

set_option maxHeartbeats 850000 in
/-- Two free-box vertices are joined by actual lattice bonds, with at most
their Manhattan distance in edges and all endpoints in their coordinate hull. -/
theorem exists_box_short_path {T : ℕ} (u v : BoxVertex T) :
    ∃ path : Finset (BoxBond T), Reach (boxGraph T) path u v ∧ path.card ≤ boxPathLength u v ∧
      ∀ e ∈ path, inCoordinateHull u v ((boxGraph T).src e) ∧ inCoordinateHull u v ((boxGraph T).dst e) := by
  have bound (n : ℕ) (u : BoxVertex T) (hn : boxPathLength u v ≤ n) :
      ∃ path : Finset (BoxBond T), Reach (boxGraph T) path u v ∧ path.card ≤ boxPathLength u v ∧
        ∀ e ∈ path, inCoordinateHull u v ((boxGraph T).src e) ∧ inCoordinateHull u v ((boxGraph T).dst e) := by
    induction n generalizing u with
    | zero =>
      have eq : u = v := by
        funext a
        apply Fin.ext
        have h := Finset.single_le_sum (f := fun b : Axis => ((u b).val - (v b).val) + ((v b).val - (u b).val))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        change _ ≤ boxPathLength u v at h
        omega
      subst u
      exact ⟨∅, .refl, Nat.zero_le _, by simp⟩
    | succ n ih =>
      by_cases eq : u = v
      · subst u
        exact ⟨∅, .refl, Nat.zero_le _, by simp⟩
      obtain ⟨a, ha⟩ : ∃ a : Axis, u a ≠ v a := by
        by_contra! h
        exact eq (funext h)
      obtain ⟨w, e, hw, he, measure⟩ := move_towards u v a ha
      obtain ⟨path, reach, size, hull⟩ := ih w (by omega)
      have hu : inCoordinateHull u v u := fun _ => ⟨min_le_left _ _, le_max_left _ _⟩
      refine ⟨insert e path, ?_, ?_, ?_⟩
      · exact (reach_mono _ (Finset.subset_insert _ _) reach).head ⟨e, Finset.mem_insert_self _ _, he⟩
      · have hb := Finset.card_insert_le (a := e) (s := path)
        omega
      · intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf
        · rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
          · exact ⟨h₁.symm ▸ hu, h₂.symm ▸ hw⟩
          · exact ⟨h₁.symm ▸ hw, h₂.symm ▸ hu⟩
        · exact ⟨hull_shrink hw (hull f hf).1, hull_shrink hw (hull f hf).2⟩
  exact bound _ u le_rfl

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKBoxShortPaths

-- P1 SOURCE PaperA.FKLatticeOpenCluster block
/-
module

public import PaperA.FKWiredBulkArmLimit

/-! The intersection of the finite arm cylinders is the unbounded
open cluster of the origin on the integer lattice. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK PaperA.Ising.Xi

abbrev LatticeArmVertex := Axis → ℤ

/-- Each bond is oriented in its positive coordinate direction. -/
def latticeArmGraph : Graph LatticeArmVertex LatticeArmBond where
  src := Prod.snd
  dst b j := b.2 j + if j = b.1 then 1 else 0

def cubeLatticeVertex (r : ℕ) (u : BoxVertex r) : LatticeArmVertex :=
  fun j => ((u j).val : ℤ)-(r:ℤ)

def cubeLatticeEmbedding (r : ℕ) : (boxGraph r).Embedding latticeArmGraph := by
  refine ⟨⟨cubeLatticeVertex r,?_⟩,⟨cubeLatticeBond r,cubeLatticeBond_injective r⟩,fun _ => rfl,?_⟩
  · intro u v eq
    funext j
    apply Fin.ext
    have coord := congrFun eq j
    change ((u j).val : ℤ)-(r:ℤ) = ((v j).val : ℤ)-(r:ℤ) at coord
    omega
  · intro e
    funext j
    change ((e.val.2 j).val : ℤ)-(r:ℤ)+(if j = e.val.1 then 1 else 0) =
      (((boxGraph r).dst e j).val : ℤ)-(r:ℤ)
    rw [boxGraph_dst_val]
    by_cases hj : j = e.val.1 <;> simp only [hj,ite_true,ite_false] <;> omega

private theorem cubeLatticeVertex_center (r : ℕ) : cubeLatticeVertex r (center r) = 0 := by
  funext j
  change (r:ℤ)-(r:ℤ) = 0
  exact sub_self _

private theorem cubeLatticeVertex_bounds (r : ℕ) (u : BoxVertex r) (j : Axis) :
    -(r:ℤ) ≤ cubeLatticeVertex r u j ∧ cubeLatticeVertex r u j ≤ (r:ℤ) := by
  have inside := (u j).isLt
  unfold cubeLatticeVertex
  omega

private theorem latticeCube_exposed (r : ℕ) (e : LatticeArmBond)
    (out : e ∉ Set.range (cubeLatticeEmbedding r).edge)
    (x : BoxVertex r) (hx : ¬ wiredCubeBoundary r x) :
    latticeArmGraph.src e ≠ (cubeLatticeEmbedding r).vertex x ∧
      latticeArmGraph.dst e ≠ (cubeLatticeEmbedding r).vertex x := by
  have interior := (not_mem_boxOuterBoundary_iff x).mp hx
  constructor
  · intro src
    let f : BoxBond r := ⟨(e.1,x),(interior e.1).2⟩
    exact out ⟨f,Prod.ext rfl src.symm⟩
  · intro dst
    let v (j : Axis) : Fin (2*r+1) :=
      if j = e.1 then ⟨(x e.1).val-1,by have := (x e.1).isLt; omega⟩ else x j
    have step (j : Axis) :
        (v j).val = (x j).val - (if j = e.1 then 1 else 0) := by
      by_cases hj : j = e.1
      · subst j
        simp only [v,ite_true]
      · simp only [v,hj,ite_false,Nat.sub_zero]
    let f : BoxBond r := ⟨(e.1,v),by
      change (v e.1).val < 2*r
      rw [step,ite_eq_left rfl]
      have := (interior e.1).2
      omega⟩
    have anchor : cubeLatticeVertex r v = e.2 := by
      funext j
      have read := congrFun dst j
      change e.2 j + (if j = e.1 then 1 else 0) = ((x j).val : ℤ)-(r:ℤ) at read
      change ((v j).val : ℤ)-(r:ℤ) = e.2 j
      have inc := (interior j).1
      have loc := step j
      by_cases hj : j = e.1
      · subst j
        rw [ite_eq_left rfl] at read loc
        have stepNat : (v e.1).val+1 = (x e.1).val := by omega
        have stepInt : ((v e.1).val : ℤ)+1 = ((x e.1).val : ℤ) := by exact_mod_cast stepNat
        linarith only [read,stepInt]
      · simp only [hj,ite_false,Nat.sub_zero] at read loc
        rw [loc]
        omega
    exact out ⟨f,Prod.ext rfl anchor⟩

/-- A step along an actual open lattice bond, in either direction. -/
def latticeOpenStep (ω : LatticeArmConfiguration) (u v : LatticeArmVertex) : Prop :=
  ∃ e, ω e = true ∧
    ((latticeArmGraph.src e = u ∧ latticeArmGraph.dst e = v) ∨
      (latticeArmGraph.src e = v ∧ latticeArmGraph.dst e = u))

/-- The origin's open cluster contains vertices outside every finite cube. -/
def latticeOriginUnboundedCluster : Set LatticeArmConfiguration :=
  {ω | ∀ n : ℕ, ∃ v : LatticeArmVertex,
    (∃ j, (n:ℤ) < v j ∨ v j < -(n:ℤ)) ∧
      Relation.ReflTransGen (latticeOpenStep ω) 0 v}

private theorem finiteBonds_of_latticeReach {ω : LatticeArmConfiguration} {u v : LatticeArmVertex}
    (path : Relation.ReflTransGen (latticeOpenStep ω) u v) :
    ∃ η : Finset LatticeArmBond, (∀ e ∈ η, ω e = true) ∧ Reach latticeArmGraph η u v := by
  induction path with
  | refl => exact ⟨∅,by simp,.refl⟩
  | @tail a b _ step ih =>
    obtain ⟨η,openBonds,reach⟩ := ih
    obtain ⟨e,he,ends⟩ := step
    refine ⟨insert e η,?_,?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact he
      · exact openBonds f hf
    · exact (reach_mono _ (Finset.subset_insert _ _) reach).tail ⟨e,Finset.mem_insert_self _ _,ends⟩

/-- The arm cylinders describe exactly the unbounded origin cluster. -/
theorem latticeOriginPercolates_eq_unboundedCluster :
    latticeOriginPercolates = latticeOriginUnboundedCluster := by
  ext ω
  constructor
  · intro all n
    let r := n+1
    let i := cubeLatticeEmbedding r
    obtain ⟨u,hu,path⟩ := Set.mem_iInter.mp all n
    have far : ∃ j, (n:ℤ) < cubeLatticeVertex r u j ∨ cubeLatticeVertex r u j < -(n:ℤ) := by
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hu).2
      refine ⟨j,?_⟩
      unfold cubeLatticeVertex r
      omega
    refine ⟨cubeLatticeVertex r u,far,?_⟩
    have mapped : Relation.ReflTransGen (latticeOpenStep ω) (cubeLatticeVertex r (center r))
        (cubeLatticeVertex r u) := by
      apply Relation.ReflTransGen.lift (cubeLatticeVertex r) _ (center r) u path
      rintro x y ⟨e,he,ends⟩
      have opened : ω (cubeLatticeBond r e) = true := (Finset.mem_filter.mp he).2
      refine ⟨i.edge e,opened,?_⟩
      rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · exact Or.inl ⟨(i.src_eq e).trans (congrArg i.vertex hs),
          (i.dst_eq e).trans (congrArg i.vertex hd)⟩
      · exact Or.inr ⟨(i.src_eq e).trans (congrArg i.vertex hs),
          (i.dst_eq e).trans (congrArg i.vertex hd)⟩
    simpa only [cubeLatticeVertex_center] using mapped
  · intro unbounded
    apply Set.mem_iInter.mpr
    intro n
    let r := n+1
    let i := cubeLatticeEmbedding r
    obtain ⟨v,far,path⟩ := unbounded r
    obtain ⟨η,opened,reach⟩ := finiteBonds_of_latticeReach path
    have outside : v ∉ Set.range i.vertex := by
      rintro ⟨u,eq⟩
      obtain ⟨j,hj⟩ := far
      have coord := congrFun eq j
      have small := cubeLatticeVertex_bounds r u j
      change cubeLatticeVertex r u j = v j at coord
      omega
    have atCenter : i.vertex (center r) = 0 := cubeLatticeVertex_center r
    rw [← atCenter] at reach
    have stopped := reach_wiredBoundary_of_reach_outside i (wiredCubeBoundary r)
      (latticeCube_exposed r) η (center r) outside reach
    have raw := (reachSet_iff_reach_wiredBoundary _ _ _ _).mpr stopped
    have dominated : i.restrict η ⊆ latticeCubeOpenBonds r ω := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        opened (i.edge e) ((i.mem_restrict _ _).mp he)⟩
    exact reachSet_mono _ _ dominated raw

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKLatticeOpenCluster

-- P1 SOURCE PaperA.FKLocalSeedCount block
/-
module

public import PaperA.IsingXiBoxEmbedding
public import PaperA.SlabFineArmPrefixes

/-! The boundary component count for the annular construction inside a
four-dimensional lattice cube. -/

@[expose] public section
namespace PaperA.FK.LocalArmDensity

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Ising.FreeLatticeBox PaperA.NativeCellGap

def cubeBoundarySites (T b : ℕ) : Finset (BoxVertex T) :=
  Finset.univ.filter fun u => fineCubeBoundary (fun _ => T) b (fun j => (u j).val)

private theorem mem_centeredCube_iff_near {T b : ℕ} (hb : b ≤ T) (u : BoxVertex T) :
    u ∈ centeredCube hb ↔ fineCube (fun _ => T) b (fun j => (u j).val) := by
  rw [mem_centeredCube]
  change (∀ j, T - b ≤ (u j).val ∧ (u j).val ≤ T - b + 2 * b) ↔
    ∀ j, (u j).val ≤ T + b ∧ T ≤ (u j).val + b
  constructor
  · intro h j
    obtain ⟨h₁, h₂⟩ := h j
    exact ⟨by omega, by omega⟩
  · intro h j
    obtain ⟨h₁, h₂⟩ := h j
    exact ⟨by omega, by omega⟩

private theorem cubeBoundary_eq_sdiff {T b : ℕ} (hb : b ≤ T) (hb₀ : 0 < b) :
    cubeBoundarySites T b =
      centeredCube hb \ centeredCube (show b - 1 ≤ T by omega) := by
  ext u
  have mem : u ∈ cubeBoundarySites T b ↔ fineCubeBoundary (fun _ => T) b (fun j => (u j).val) := by
    unfold cubeBoundarySites
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  rw [mem, Finset.mem_sdiff, mem_centeredCube_iff_near, mem_centeredCube_iff_near, fineCubeBoundary]
  apply and_congr_right
  intro hu
  constructor
  · rintro ⟨a, ha⟩ hi
    obtain ⟨h₁, h₂⟩ := hi a
    change (u a).val ≤ T + (b-1) at h₁
    change T ≤ (u a).val + (b-1) at h₂
    exact (by omega : False)
  · intro hi
    have bad : ∃ a : Axis, ¬nearPort (b - 1) T (u a).val := not_forall.mp hi
    obtain ⟨a, ha⟩ := bad
    obtain ⟨h₁,h₂⟩ := hu a
    change (u a).val ≤ T + b at h₁
    change T ≤ (u a).val + b at h₂
    unfold nearPort at ha
    exact ⟨a, by omega⟩

/-- The boundary of the actual four-dimensional lattice cube contains
exactly `64 b^3 + 16 b` vertices. -/
theorem cubeBoundarySites_card {T b : ℕ} (hb : b ≤ T) (hb₀ : 0 < b) :
    (cubeBoundarySites T b).card = 64 * b^3 + 16 * b := by
  have sub : centeredCube (show b - 1 ≤ T by omega) ⊆ centeredCube hb := by
    intro u hu
    rw [mem_centeredCube_iff_near] at hu ⊢
    intro j
    exact ⟨(hu j).1.trans (Nat.add_le_add_left (Nat.sub_le ..) _),
      (hu j).2.trans (Nat.add_le_add_left (Nat.sub_le ..) _)⟩
  rw [cubeBoundary_eq_sdiff hb hb₀, Finset.card_sdiff_of_subset sub]
  simp only [centeredCube, Finset.card_map, Finset.card_univ, BoxVertex, Axis, Fintype.card_pi_const, Fintype.card_fin]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have eq : (2 * (a + 1) + 1)^4 =
      (2 * a + 1)^4 + (64 * (a + 1)^3 + 16 * (a + 1)) := by ring
  rw [Nat.succ_sub_one]
  change (2 * (a + 1) + 1)^4 - (2 * a + 1)^4 = _
  rw [eq]
  simp [Nat.succ_eq_add_one]

/-- Every seed is the component of a boundary vertex. The base graph may
use any subset of the larger cube's bonds, including only the internal
bonds of a selected intermediate cube. -/
def boundarySeeds (T b : ℕ) (ω : Finset (BoxBond T)) : Finset (Component (boxGraph T) ω) :=
  (cubeBoundarySites T b).image (componentOf (boxGraph T) ω)

theorem boundarySeeds_card_le {T b : ℕ} (hb : b ≤ T) (hb₀ : 0 < b) (ω : Finset (BoxBond T)) :
    (boundarySeeds T b ω).card ≤ 64 * b^3 + 16 * b :=
  Finset.card_image_le.trans (cubeBoundarySites_card hb hb₀).le

end
end PaperA.FK.LocalArmDensity
-/
-- P1 END PaperA.FKLocalSeedCount

-- P1 SOURCE PaperA.FKSlabFineSeparation block
/-
module

public import PaperA.FKSlabLocalConditional

/-! Separation of incident sampling domains on Appendix I's periodic fine grid. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical Fin.NatCast
open PaperA.Ising.FreeLatticeBox

/-- The two index arcs between cyclic grid points have lengths
`cyclicIndexGap i j` and `n - cyclicIndexGap i j`. -/
def cyclicIndexGap {n : ℕ} (i j : Fin n) : ℕ :=
  max i.val j.val - min i.val j.val

def cyclicIndexClose {n : ℕ} (J : ℕ) (i j : Fin n) : Prop :=
  cyclicIndexGap i j ≤ J ∨ n - cyclicIndexGap i j ≤ J

theorem cyclicIndexClose_comm {n J : ℕ} (i j : Fin n) :
    cyclicIndexClose J i j ↔ cyclicIndexClose J j i := by
  simp only [cyclicIndexClose, cyclicIndexGap, max_comm i.val, min_comm i.val]

def cyclicIndexNeighbors {n : ℕ} (J : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (cyclicIndexClose J i)

@[simp] theorem mem_cyclicIndexNeighbors {n J : ℕ} {i j : Fin n} :
    j ∈ cyclicIndexNeighbors J i ↔ cyclicIndexClose J i j := by
  simp [cyclicIndexNeighbors]

private theorem fin_eq_add_gap {n : ℕ} [NeZero n] {i j : Fin n} (h : i.val ≤ j.val) :
    j = i + ((j.val-i.val : ℕ) : Fin n) := by
  calc
    j = (j.val : Fin n) := (Fin.cast_val_eq_self j).symm
    _ = ((i.val+(j.val-i.val) : ℕ) : Fin n) := congrArg (fun x : ℕ => (x : Fin n)) (by omega)
    _ = _ := by rw [Nat.cast_add, Fin.cast_val_eq_self]

private theorem fin_cast_complement {n q : ℕ} [NeZero n] (hq : q ≤ n) :
    ((n-q : ℕ) : Fin n) = -(q : Fin n) := by
  have add : ((n-q : ℕ) : Fin n) + (q : Fin n) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hq, Fin.natCast_self]
  apply add_right_cancel (b := (q : Fin n))
  rw [add, neg_add_cancel]

set_option maxHeartbeats 1100000 in
/-- The cyclic index interval is the image of the integer offsets
from `-J` to `J`, so it contains at most `2J+1` distinct sites. -/
theorem cyclicIndexNeighbors_card_le {n : ℕ} (J : ℕ) (i : Fin n) :
    (cyclicIndexNeighbors J i).card ≤ 2*J+1 := by
  letI : NeZero n := i.neZero
  let shifted (k : ℕ) : Fin n := i + (k : Fin n) - (J : Fin n)
  have forward (j : Fin n) (q : ℕ) (hq : q ≤ J) (e : j = i + (q : Fin n)) :
      j ∈ (Finset.range (2*J+1)).image shifted := by
    refine Finset.mem_image.mpr ⟨J+q,Finset.mem_range.mpr (by omega),?_⟩
    rw [e]
    unfold shifted
    rw [Nat.cast_add]
    abel
  have backward (j : Fin n) (q : ℕ) (hq : q ≤ J) (e : j = i - (q : Fin n)) :
      j ∈ (Finset.range (2*J+1)).image shifted := by
    refine Finset.mem_image.mpr ⟨J-q,Finset.mem_range.mpr (by omega),?_⟩
    rw [e]
    unfold shifted
    have add : ((J-q : ℕ) : Fin n)+(q : Fin n) = (J : Fin n) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hq]
    rw [eq_sub_iff_add_eq.mpr add]
    abel
  have sub : cyclicIndexNeighbors J i ⊆ (Finset.range (2*J+1)).image shifted := by
    intro j hj
    have close := mem_cyclicIndexNeighbors.mp hj
    by_cases h : i.val ≤ j.val
    · rw [cyclicIndexClose, cyclicIndexGap, max_eq_right h, min_eq_left h] at close
      have step := fin_eq_add_gap h
      rcases close with straight | wrap
      · exact forward j _ straight step
      · apply backward j _ wrap
        rw [fin_cast_complement (by have := j.isLt; omega)]
        simpa only [sub_neg_eq_add] using step
    · have h' : j.val ≤ i.val := by omega
      rw [cyclicIndexClose, cyclicIndexGap, max_eq_left h', min_eq_right h'] at close
      have step : j = i - ((i.val-j.val : ℕ) : Fin n) :=
        (eq_sub_iff_add_eq.mpr (fin_eq_add_gap h').symm)
      rcases close with straight | wrap
      · exact backward j _ straight step
      · apply forward j _ wrap
        rw [fin_cast_complement (by have := i.isLt; omega)]
        simpa only [sub_eq_add_neg] using step
  exact (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans (by rw [Finset.card_range]))

abbrev SlabFineSite (L h : ℕ) := Fin (L/h) × Fin (L/h)

def slabFineNeighbors {L h : ℕ} (J : ℕ) (u : SlabFineSite L h) : Finset (SlabFineSite L h) :=
  (cyclicIndexNeighbors J u.1).product (cyclicIndexNeighbors J u.2)

theorem slabFineNeighbors_self {L h : ℕ} (J : ℕ) (u : SlabFineSite L h) :
    u ∈ slabFineNeighbors J u := by
  simp [slabFineNeighbors, cyclicIndexClose, cyclicIndexGap]

theorem slabFineNeighbors_symm {L h J : ℕ} {u v : SlabFineSite L h} :
    u ∈ slabFineNeighbors J v → v ∈ slabFineNeighbors J u := by
  intro hu
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hu
  exact Finset.mem_product.mpr ⟨
    mem_cyclicIndexNeighbors.mpr ((cyclicIndexClose_comm _ _).mp (mem_cyclicIndexNeighbors.mp h₁)),
    mem_cyclicIndexNeighbors.mpr ((cyclicIndexClose_comm _ _).mp (mem_cyclicIndexNeighbors.mp h₂))⟩

theorem slabFineNeighbors_card_le {L h : ℕ} (J : ℕ) (u : SlabFineSite L h) :
    (slabFineNeighbors J u).card ≤ (2*J+1)^2 := by
  calc
    _ = (cyclicIndexNeighbors J u.1).card * (cyclicIndexNeighbors J u.2).card := Finset.card_product ..
    _ ≤ _ := by
      rw [pow_two]
      exact Nat.mul_le_mul (cyclicIndexNeighbors_card_le J u.1) (cyclicIndexNeighbors_card_le J u.2)

variable {L h s : ℕ} [NeZero L]

def slabFineIndex (u : SlabFineSite L h) (i : Fin 2) : Fin (L/h) := Fin.cases u.1 (fun _ => u.2) i

/-- The fine grid starts at zero and takes steps of length `h`; all
remaining circumference is included in its closing gap. -/
def slabFineCenter (u : SlabFineSite L h) (i : Fin 2) : Fin L :=
  ((h * (slabFineIndex u i).val : ℕ) : Fin L)

theorem slabFine_closingGap {L h : ℕ} (hh : 0 < h) (hL : h ≤ L) :
    h ≤ L - (L/h-1)*h ∧ L - (L/h-1)*h < 2*h := by
  have hn : 0 < L/h := Nat.div_pos hL hh
  have hm := Nat.mod_add_div L h
  have hf := Nat.mod_lt L hh
  have e : (L/h-1)*h+h = h*(L/h) := by
    rw [Nat.mul_comm (L/h-1), ← Nat.mul_succ]
    congr 1
    omega
  omega

private theorem no_mod_offsets {p q a b B : ℕ}
    (aSmall : a ≤ B) (bSmall : b ≤ B)
    (far : B < q-p) (around : B < L-(q-p)) :
    (p : Fin L)+(a : Fin L) ≠ (q : Fin L)+(b : Fin L) := by
  intro eq
  have qp : p ≤ q := by omega
  have hcast : (a : Fin L) = ((q-p+b : ℕ) : Fin L) := by
    apply add_left_cancel (a := (p : Fin L))
    calc
      _ = (q : Fin L)+(b : Fin L) := eq
      _ = ((q+b : ℕ) : Fin L) := (Nat.cast_add ..).symm
      _ = ((p+(q-p+b) : ℕ) : Fin L) := congrArg (fun x : ℕ => (x : Fin L)) (by omega)
      _ = _ := Nat.cast_add ..
  have offset := congrArg Fin.val hcast
  rw [Fin.val_cast_of_lt (by omega : a < L),
    Fin.val_cast_of_lt (by omega : q-p+b < L)] at offset
  omega

private theorem fineCenter_no_offsets_of_far_ordered {J A B : ℕ} {i j : Fin (L/h)}
    (hs : 0 < s) (hJ : 4*s ≤ h*J) (order : i.val ≤ j.val)
    (far : ¬ cyclicIndexClose J i j) (ha : A ≤ 2*s+1) (hb : B ≤ 2*s+1) :
    (↑(h*i.val) : Fin L) + (A : Fin L) ≠ (↑(h*j.val) : Fin L) + (B : Fin L) := by
  rw [cyclicIndexClose, cyclicIndexGap, max_eq_right order, min_eq_left order] at far
  push Not at far
  have d : h*j.val-h*i.val = h*(j.val-i.val) := (Nat.mul_sub_left_distrib ..).symm
  have big₁ := hJ.trans (Nat.mul_le_mul_left h far.1.le)
  have big₂ := hJ.trans (Nat.mul_le_mul_left h far.2.le)
  have period : h*(L/h) ≤ L := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self .. 
  rw [Nat.mul_sub_left_distrib] at big₂
  apply no_mod_offsets ha hb
  · omega
  · omega

private theorem fineCenter_no_offsets_of_far {J A B : ℕ} {i j : Fin (L/h)}
    (hs : 0 < s) (hJ : 4*s ≤ h*J) (far : ¬ cyclicIndexClose J i j)
    (ha : A ≤ 2*s+1) (hb : B ≤ 2*s+1) :
    (↑(h*i.val) : Fin L) + (A : Fin L) ≠ (↑(h*j.val) : Fin L) + (B : Fin L) := by
  by_cases order : i.val ≤ j.val
  · exact fineCenter_no_offsets_of_far_ordered hs hJ order far ha hb
  · have far' : ¬ cyclicIndexClose J j i := fun hj => far ((cyclicIndexClose_comm _ _).mp hj)
    exact fun eq => fineCenter_no_offsets_of_far_ordered hs hJ (by omega) far' hb ha eq.symm

private theorem slab_tangent_endpoints {k : ℕ} (e : Edge L k) (i : Fin 2) :
    ((slabGraph L k).dst e).1 i = ((slabGraph L k).src e).1 i ∨
      ((slabGraph L k).dst e).1 i = ((slabGraph L k).src e).1 i + 1 := by
  cases e with
  | inl e =>
    rcases e with ⟨j,v⟩
    change Function.update v.1 j (v.1 j+1) i = v.1 i ∨
      Function.update v.1 j (v.1 j+1) i = v.1 i+1
    by_cases hj : i = j
    · subst j
      exact Or.inr (by rw [Function.update_self])
    · exact Or.inl (by rw [Function.update_of_ne hj])
  | inr e => exact Or.inl rfl

set_option maxHeartbeats 1300000 in
private theorem slabSamplingHit_common_tangent_offsets (fit : 2*s+1 ≤ L)
    {c d : Fin 2 → Fin L} {e : Edge L (2*s+3)}
    (hc : slabSamplingHit fit c e) (hd : slabSamplingHit fit d e) (i : Fin 2) :
    ∃ a b : ℕ, a ≤ 2*s+1 ∧ b ≤ 2*s+1 ∧ c i+(a : Fin L) = d i+(b : Fin L) := by
  have vertex (w : Fin 2 → Fin L) (hw : slabSamplingHit fit w e) :
      ∃ x : BoxVertex s, slabSamplingVertex fit w x = (slabGraph L (2*s+3)).src e ∨
        slabSamplingVertex fit w x = (slabGraph L (2*s+3)).dst e := by
    rcases hw with ⟨x,hx⟩ | ⟨x,hx⟩
    · exact ⟨x,Or.inl hx⟩
    · exact ⟨x,Or.inr hx⟩
  obtain ⟨x, hx⟩ := vertex c hc
  obtain ⟨y, hy⟩ := vertex d hd
  have close : (slabSamplingVertex fit c x).1 i = (slabSamplingVertex fit d y).1 i ∨
      (slabSamplingVertex fit c x).1 i+1 = (slabSamplingVertex fit d y).1 i ∨
      (slabSamplingVertex fit d y).1 i+1 = (slabSamplingVertex fit c x).1 i := by
    have step := slab_tangent_endpoints e i
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx,hy]
    · exact Or.inl rfl
    · exact step.elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.inl h.symm))
    · exact step.elim Or.inl (fun h => Or.inr (Or.inr h.symm))
    · exact Or.inl rfl
  have coord (w : Fin 2 → Fin L) (z : BoxVertex s) :
      (slabSamplingVertex fit w z).1 i =
        w i - (s : Fin L) + ((z (tangentCoord i)).val : Fin L) := by
    change w i - (s : Fin L) + Fin.castLE fit (z (tangentCoord i)) = _
    congr 1
    apply Fin.ext
    exact (Fin.val_cast_of_lt ((z (tangentCoord i)).isLt.trans_le fit)).symm
  simp only [coord] at close
  have unshift (a b : ℕ) (eq : c i-(s : Fin L)+(a : Fin L) = d i-(s : Fin L)+(b : Fin L)) :
      c i+(a : Fin L) = d i+(b : Fin L) := by
    calc
      _ = (c i-(s : Fin L)+(a : Fin L))+(s : Fin L) := by abel
      _ = (d i-(s : Fin L)+(b : Fin L))+(s : Fin L) := congrArg (· + (s : Fin L)) eq
      _ = _ := by abel
  let a := (x (tangentCoord i)).val
  let b := (y (tangentCoord i)).val
  have ha : a < 2*s+1 := (x (tangentCoord i)).isLt
  have hb : b < 2*s+1 := (y (tangentCoord i)).isLt
  rcases close with eq | eq | eq
  · exact ⟨a,b,ha.le,hb.le,unshift a b eq⟩
  · exact ⟨a+1,b,by omega,hb.le,unshift (a+1) b (by simpa only [a,b,Nat.cast_add,Nat.cast_one, ← add_assoc] using eq)⟩
  · exact ⟨a,b+1,ha.le,by omega,unshift a (b+1) (by simpa only [a,b,Nat.cast_add,Nat.cast_one, ← add_assoc] using eq.symm)⟩

/-- Outside the cyclic index neighborhood, fine sites have disjoint
incident edge labels, including across the closing gap. -/
theorem slabFineSampling_ranges_disjoint (fit : 2*s+1 ≤ L) {J : ℕ}
    (hs : 0 < s) (hJ : 4*s ≤ h*J) {u v : SlabFineSite L h} (far : v ∉ slabFineNeighbors J u) :
    Disjoint (Set.range (slabSamplingHaloEmbedding fit (slabFineCenter u)).edge)
      (Set.range (slabSamplingHaloEmbedding fit (slabFineCenter v)).edge) := by
  apply Set.disjoint_left.mpr
  intro e eu ev
  have hc := (slabSamplingHalo_edge_mem_iff _ _ _).mp eu
  have hd := (slabSamplingHalo_edge_mem_iff _ _ _).mp ev
  have close (i : Fin 2) : cyclicIndexClose J (slabFineIndex u i) (slabFineIndex v i) := by
    by_contra hn
    obtain ⟨a,b,ha,hb,eq⟩ := slabSamplingHit_common_tangent_offsets fit hc hd i
    exact (fineCenter_no_offsets_of_far hs hJ hn ha hb) eq
  exact far (Finset.mem_product.mpr ⟨mem_cyclicIndexNeighbors.mpr (close 0),
    mem_cyclicIndexNeighbors.mpr (close 1)⟩)

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabFineSeparation

-- P1 SOURCE PaperA.FKSlabLocalConditional block
/-
module

public import PaperA.FKAnnularLocalConditional
public import PaperA.FKSlabEnlargement

/-! Appendix I's conditional estimate on the intrinsic two-periodic slab. -/

@[expose] public section
namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical Fin.NatCast
open Filter
open PaperA.Cubical PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity
open PaperA.FK.AnnularHalving

def slabAxisCode : Axis ≃ Fin 2 ⊕ Fin 2 :=
  (finSumFinEquiv (m := 2) (n := 2)).symm

abbrev tangentCoord (i : Fin 2) : Axis := slabAxisCode.symm (.inl i)
abbrev normalCoord (i : Fin 2) : Axis := slabAxisCode.symm (.inr i)

variable {L s : ℕ} [NeZero L]

/-- In the two transverse directions the cube has one extra layer of slab
vertices on each side. The tangent origin is read modulo the slab period. -/
def slabSamplingVertex (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L) :
    BoxVertex s ↪ Vertex L (2*s+3) where
  toFun v :=
    (fun i => (center i - (s : Fin L)) + Fin.castLE fit (v (tangentCoord i)),
      fun i => ⟨(v (normalCoord i)).val + 1, by have := (v (normalCoord i)).isLt; omega⟩)
  inj' := by
    intro a b h
    funext j
    obtain ⟨q, rfl⟩ := slabAxisCode.symm.surjective j
    cases q with
    | inl i =>
      have hcoord := congrFun (congrArg Prod.fst h) i
      exact Fin.castLE_injective fit (add_left_cancel hcoord)
    | inr i =>
      have hcoord := congrArg (fun v : Vertex L (2*s+3) => (v.2 i).val) h
      change (a (normalCoord i)).val + 1 = (b (normalCoord i)).val + 1 at hcoord
      exact Fin.ext (Nat.add_right_cancel hcoord)

def slabSamplingBond (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L) (e : BoxBond s) :
    Edge L (2*s+3) :=
  let v := slabSamplingVertex fit center e.val.2
  match slabAxisCode e.val.1 with
  | .inl i => .inl (i,v)
  | .inr i => .inr ⟨(i,v), by
      change (e.val.2 (normalCoord i)).val + 1 + 1 < 2*s+3
      have := (e.val.2 (normalCoord i)).isLt
      omega⟩

theorem samplingBond_src (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L) (e : BoxBond s) :
    (slabGraph L (2*s+3)).src (slabSamplingBond fit center e) =
      slabSamplingVertex fit center ((boxGraph s).src e) := by
  unfold slabSamplingBond
  split <;> rfl

private def slabBondAxis {k : ℕ} : Edge L k → Fin 2 ⊕ Fin 2 :=
  Sum.map Prod.fst (fun a => a.val.1)

private theorem samplingBond_axis (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L) (e : BoxBond s) :
    slabBondAxis (slabSamplingBond fit center e) = slabAxisCode e.val.1 := by
  unfold slabSamplingBond
  split <;> simp_all [slabBondAxis]

private theorem samplingVertex_tangent_dst (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L)
    (e : BoxBond s) (i : Fin 2) :
    (slabSamplingVertex fit center ((boxGraph s).dst e)).1 i =
      (slabSamplingVertex fit center ((boxGraph s).src e)).1 i +
        if tangentCoord i = e.val.1 then 1 else 0 := by
  change (center i - (s : Fin L)) + Fin.castLE fit ((boxGraph s).dst e (tangentCoord i)) =
    (center i - (s : Fin L)) + Fin.castLE fit ((boxGraph s).src e (tangentCoord i)) +
      if tangentCoord i = e.val.1 then 1 else 0
  rw [add_assoc]
  congr 1
  by_cases h : tangentCoord i = e.val.1
  · rw [ite_eq_left h]
    have room : (Fin.castLE fit ((boxGraph s).src e (tangentCoord i))).val + 1 < L := by
      rw [Fin.val_castLE, boxGraph_src_val, h]
      have := e.property
      omega
    apply Fin.ext
    rw [Fin.val_add_one_of_lt' room, Fin.val_castLE, Fin.val_castLE, boxGraph_dst_val,
      boxGraph_src_val, ite_eq_left h]
  · rw [ite_eq_right h, add_zero]
    apply Fin.ext
    simp only [Fin.val_castLE, boxGraph_dst_val, boxGraph_src_val, ite_eq_right h, add_zero]

private theorem samplingVertex_normal_dst (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L)
    (e : BoxBond s) (i : Fin 2) :
    ((slabSamplingVertex fit center ((boxGraph s).dst e)).2 i).val =
      ((slabSamplingVertex fit center ((boxGraph s).src e)).2 i).val +
        if normalCoord i = e.val.1 then 1 else 0 := by
  change ((boxGraph s).dst e (normalCoord i)).val + 1 =
    ((boxGraph s).src e (normalCoord i)).val + 1 + if normalCoord i = e.val.1 then 1 else 0
  rw [boxGraph_dst_val, boxGraph_src_val]
  omega

theorem samplingBond_dst (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L) (e : BoxBond s) :
    (slabGraph L (2*s+3)).dst (slabSamplingBond fit center e) =
      slabSamplingVertex fit center ((boxGraph s).dst e) := by
  let src := slabSamplingVertex fit center ((boxGraph s).src e)
  let dst := slabSamplingVertex fit center ((boxGraph s).dst e)
  cases he : slabAxisCode e.val.1 with
  | inl i =>
    have axis : e.val.1 = tangentCoord i := slabAxisCode.injective (he.trans (slabAxisCode.apply_symm_apply _).symm)
    change (slabGraph L (2*s+3)).dst (slabSamplingBond fit center e) = dst
    unfold slabSamplingBond
    rw [he]
    change (Function.update src.1 i (src.1 i+1), src.2) = dst
    apply Prod.ext
    · funext j
      change Function.update src.1 i (src.1 i+1) j =
        (slabSamplingVertex fit center ((boxGraph s).dst e)).1 j
      rw [samplingVertex_tangent_dst fit center e j, axis]
      by_cases hj : j = i
      · subst j
        rw [Function.update_self, ite_eq_left rfl]
      · have diff : tangentCoord j ≠ tangentCoord i :=
          fun h => hj (Sum.inl.inj (slabAxisCode.symm.injective h))
        rw [Function.update_of_ne hj, ite_eq_right diff, add_zero]
    · funext j
      apply Fin.ext
      change (src.2 j).val = ((slabSamplingVertex fit center ((boxGraph s).dst e)).2 j).val
      rw [samplingVertex_normal_dst fit center e j, axis]
      have diff : normalCoord j ≠ tangentCoord i := by
        intro h
        have he' : (Sum.inr j : Fin 2 ⊕ Fin 2) = Sum.inl i := slabAxisCode.symm.injective h
        cases he'
      rw [ite_eq_right diff, add_zero]
  | inr i =>
    have axis : e.val.1 = normalCoord i := slabAxisCode.injective (he.trans (slabAxisCode.apply_symm_apply _).symm)
    change (slabGraph L (2*s+3)).dst (slabSamplingBond fit center e) = dst
    unfold slabSamplingBond
    rw [he]
    change (src.1, Function.update src.2 i ⟨(src.2 i).val+1, _⟩) = dst
    apply Prod.ext
    · funext j
      change src.1 j = (slabSamplingVertex fit center ((boxGraph s).dst e)).1 j
      rw [samplingVertex_tangent_dst fit center e j, axis]
      have diff : tangentCoord j ≠ normalCoord i := by
        intro h
        have he' : (Sum.inl j : Fin 2 ⊕ Fin 2) = Sum.inr i := slabAxisCode.symm.injective h
        cases he'
      rw [ite_eq_right diff, add_zero]
    · funext j
      apply Fin.ext
      change (Function.update src.2 i ⟨(src.2 i).val+1, _⟩ j).val =
        ((slabSamplingVertex fit center ((boxGraph s).dst e)).2 j).val
      rw [samplingVertex_normal_dst fit center e j, axis]
      by_cases hj : j = i
      · subst j
        rw [Function.update_self, ite_eq_left rfl]
      · have diff : normalCoord j ≠ normalCoord i :=
          fun h => hj (Sum.inr.inj (slabAxisCode.symm.injective h))
        rw [Function.update_of_ne hj, ite_eq_right diff, add_zero]

/-- The lattice cube inside the intrinsic slab, with its positively labelled
nearest-neighbor bonds and wraparound in the tangent directions. -/
def slabSamplingCube (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L) :
    (boxGraph s).Embedding (slabGraph L (2*s+3)) where
  vertex := slabSamplingVertex fit center
  edge :=
    ⟨slabSamplingBond fit center, by
      intro a b eq
      have dir := congrArg slabBondAxis eq
      rw [samplingBond_axis, samplingBond_axis] at dir
      have src := congrArg (slabGraph L (2*s+3)).src eq
      rw [samplingBond_src, samplingBond_src] at src
      exact Subtype.ext (Prod.ext (slabAxisCode.injective dir)
        ((slabSamplingVertex fit center).injective src))⟩
  src_eq := samplingBond_src fit center
  dst_eq := samplingBond_dst fit center

set_option maxHeartbeats 1300000 in
/-- When a tangent interval is shorter than the period, every slab bond
with both endpoints in the cube is a genuine internal lattice bond. -/
theorem slabSamplingCube_edge_mem_iff (fit : 2*s+1 < L) (center : Fin 2 → Fin L)
    (e : Edge L (2*s+3)) :
    e ∈ Set.range (slabSamplingCube fit.le center).edge ↔
      (slabGraph L (2*s+3)).src e ∈ Set.range (slabSamplingVertex fit.le center) ∧
      (slabGraph L (2*s+3)).dst e ∈ Set.range (slabSamplingVertex fit.le center) := by
  let cube := slabSamplingCube fit.le center
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨⟨(boxGraph s).src f, (cube.src_eq f).symm⟩, ⟨(boxGraph s).dst f, (cube.dst_eq f).symm⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    rcases e with ⟨i,v⟩ | ⟨⟨i,v⟩,hv⟩
    · change slabSamplingVertex fit.le center x = v at hx
      have step : (x (tangentCoord i)).val < 2*s := by
        by_contra! h
        have last : (x (tangentCoord i)).val = 2*s := by
          have := (x (tangentCoord i)).isLt
          omega
        have coord := congrArg (fun w : Vertex L (2*s+3) => w.1 i) hy
        change (center i - (s : Fin L)) + Fin.castLE fit.le (y (tangentCoord i)) =
          Function.update v.1 i (v.1 i + 1) i at coord
        rw [Function.update_self, ← hx] at coord
        change (center i - (s : Fin L)) + Fin.castLE fit.le (y (tangentCoord i)) =
          (center i - (s : Fin L)) + Fin.castLE fit.le (x (tangentCoord i)) + 1 at coord
        rw [add_assoc] at coord
        have offset := congrArg Fin.val (add_left_cancel coord)
        have room : (Fin.castLE fit.le (x (tangentCoord i))).val + 1 < L := by
          rw [Fin.val_castLE, last]
          exact fit
        rw [Fin.val_add_one_of_lt' room, Fin.val_castLE, Fin.val_castLE, last] at offset
        have := (y (tangentCoord i)).isLt
        omega
      refine ⟨⟨(tangentCoord i,x),step⟩, ?_⟩
      change slabSamplingBond fit.le center ⟨(tangentCoord i,x),step⟩ = .inl (i,v)
      simp only [slabSamplingBond, Equiv.apply_symm_apply, hx]
    · change slabSamplingVertex fit.le center x = v at hx
      have step : (x (normalCoord i)).val < 2*s := by
        have coord := congrArg (fun w : Vertex L (2*s+3) => (w.2 i).val) hy
        change (y (normalCoord i)).val+1 =
          (Function.update v.2 i ⟨(v.2 i).val+1,hv⟩ i).val at coord
        rw [Function.update_self] at coord
        change (y (normalCoord i)).val+1 = (v.2 i).val+1 at coord
        rw [← hx] at coord
        change (y (normalCoord i)).val+1 = (x (normalCoord i)).val+1+1 at coord
        have := (y (normalCoord i)).isLt
        omega
      refine ⟨⟨(normalCoord i,x),step⟩, ?_⟩
      change slabSamplingBond fit.le center ⟨(normalCoord i,x),step⟩ = .inr ⟨(i,v),hv⟩
      simp only [slabSamplingBond, Equiv.apply_symm_apply, hx]

/-- Exactly the incident edges of the radius-`s` cube in the slab. -/
def slabSamplingHit (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L) (e : Edge L (2*s+3)) : Prop :=
  (slabGraph L (2*s+3)).src e ∈ Set.range (slabSamplingVertex fit center) ∨
    (slabGraph L (2*s+3)).dst e ∈ Set.range (slabSamplingVertex fit center)

def slabSamplingHalo (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L) :
    Graph (Vertex L (2*s+3)) {e // slabSamplingHit fit center e} where
  src e := (slabGraph L (2*s+3)).src e.val
  dst e := (slabGraph L (2*s+3)).dst e.val

def slabSamplingHaloEmbedding (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L) :
    (slabSamplingHalo fit center).Embedding (slabGraph L (2*s+3)) where
  vertex := Function.Embedding.refl _
  edge := Function.Embedding.subtype (slabSamplingHit fit center)
  src_eq _ := rfl
  dst_eq _ := rfl

theorem slabSamplingCube_edge_mem_halo (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L) (e : BoxBond s) :
    (slabSamplingCube fit center).edge e ∈ Set.range (slabSamplingHaloEmbedding fit center).edge := by
  let i := slabSamplingCube fit center
  exact ⟨⟨i.edge e, Or.inl ⟨(boxGraph s).src e, i.src_eq e |>.symm⟩⟩, rfl⟩

theorem slabSamplingHalo_edge_mem_iff (fit : 2*s+1 ≤ L) (center : Fin 2 → Fin L) (e : Edge L (2*s+3)) :
    e ∈ Set.range (slabSamplingHaloEmbedding fit center).edge ↔ slabSamplingHit fit center e := by
  constructor
  · rintro ⟨f, rfl⟩
    exact f.property
  · intro hit
    exact ⟨⟨e,hit⟩, rfl⟩

set_option maxHeartbeats 1250000 in
/-- Choose the sampling radius before the slab period, center, and exterior.
This realizes the conditional local bound on the incident edges of
`X_{L,2s+3}`, with the free-cube arm estimate as input. -/
theorem exists_slabLocalConditional_scale {a C p σ ε : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hC : 0 < C) (hlarge : 6 ≤ a*C^3)
    (hp : 0 < p ∧ p < 1) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hε : 0 < ε) (minimum : ℕ)
    (suitable : ∀ t₀ : ℕ, ∃ t ≥ t₀,
      let m := densitySpacing C (2*t)
      1 - Real.exp (-(a*(m : ℝ)^3)) ≤ graphEvent (boxGraph t) (fun _ => p)
        (FreeArm t m ⌊a * (t : ℝ)⌋₊)) :
    ∃ t ≥ minimum,
      let s := 2*t
      let R := ⌊(a/8)*(s : ℝ)⌋₊
      ∀ (L : ℕ) [NeZero L] (fit : 2*s+1 < L) (center : Fin 2 → Fin L),
        LocalUniquenessExteriorBound (slabSamplingHaloEmbedding fit.le center)
          (slabSamplingCube fit.le center) R p σ ε := by
  obtain ⟨t, ht, uniform⟩ :=
    exists_uniform_localConditional_scale.{0} ha ha₁ hC hlarge hp hσ hσ₁ hε minimum suitable
  refine ⟨t,ht,?_⟩
  dsimp only
  intro L _ fit center
  exact uniform (slabSamplingHaloEmbedding fit.le center) (slabSamplingCube fit.le center)
    (slabSamplingCube_edge_mem_halo fit.le center)

set_option maxHeartbeats 1300000 in
/-- The conditional bound on the manuscript slab from its stated free-arm
input, with the density mesh constant and the sampling scale chosen here. -/
theorem exists_slabLocalConditional_scale_of_uniform_free_arm {a p σ ε : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hp : 0 < p ∧ p < 1)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hε : 0 < ε) (minimum : ℕ)
    (free : ∀ t₀ : ℕ, ∃ t ≥ t₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ a*(t : ℝ) →
      1 - Real.exp (-(a*(m : ℝ)^3)) ≤ graphEvent (boxGraph t) (fun _ => p)
        (FreeArm t m ⌊a * (t : ℝ)⌋₊)) :
    ∃ s ≥ minimum, 0 < s ∧
      let R := ⌊(a/8)*(s : ℝ)⌋₊
      ∀ (L : ℕ) [NeZero L] (fit : 2*s+1 < L) (center : Fin 2 → Fin L),
        LocalUniquenessExteriorBound (slabSamplingHaloEmbedding fit.le center)
          (slabSamplingCube fit.le center) R p σ ε := by
  let C := 1 + 6/a
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := le_add_of_nonneg_right (div_nonneg (by norm_num) ha.le)
  have cube_ge : C ≤ C^3 := by
    rw [show C^3 = C + C*(C-1)*(C+1) by ring]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hC₁)) (by positivity))
  have mulC : 6 ≤ a*C := by
    dsimp [C]
    calc
      _ ≤ a+6 := by linarith
      _ = a*(1+6/a) := by
        have h : a*(6/a) = 6 := by field_simp
        rw [mul_add,mul_one,h]
  have large : 6 ≤ a*C^3 := mulC.trans (mul_le_mul_of_nonneg_left cube_ge ha.le)
  have doubleTop : Tendsto (fun t : ℕ => 2*t) atTop atTop :=
    tendsto_atTop_mono (f := fun t : ℕ => t) (by intro t; omega) tendsto_id
  obtain ⟨threshold, mesh⟩ := eventually_atTop.mp
    (doubleTop.eventually (eventually_densitySpacing_le_eighth ha hC))
  have suitable (t₀ : ℕ) : ∃ t ≥ t₀,
      let m := densitySpacing C (2*t)
      1 - Real.exp (-(a*(m : ℝ)^3)) ≤ graphEvent (boxGraph t) (fun _ => p)
        (FreeArm t m ⌊a * (t : ℝ)⌋₊) := by
    obtain ⟨t, ht, arm⟩ := free (max t₀ threshold)
    let m := densitySpacing C (2*t)
    let R := ⌊(a/8)*((2*t : ℕ) : ℝ)⌋₊
    have hmesh : 0 < m ∧ m ≤ R/8 := mesh t ((le_max_right _ _).trans ht)
    have geometry : 3*R ≤ ⌊a*(t : ℝ)⌋₊ := (doubledCube_radius_geometry ha.le ha₁ t).2
    have hsize : m ≤ ⌊a*(t : ℝ)⌋₊ := by omega
    have hsizeR : (m : ℝ) ≤ a*(t : ℝ) :=
      (Nat.cast_le.mpr hsize).trans (Nat.floor_le (by positivity))
    exact ⟨t, (le_max_left _ _).trans ht, arm m hmesh.1 hsizeR⟩
  obtain ⟨t, ht, bound⟩ :=
    exists_slabLocalConditional_scale ha ha₁ hC large hp hσ hσ₁ hε (minimum+1) suitable
  exact ⟨2*t, by omega, by omega, bound⟩

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSlabLocalConditional

-- P1 SOURCE PaperA.FKWiredBulkArmLimit block
/-
module

public import PaperA.FKWiredCubeArms
public import PaperA.FKSurfaceBulkPlusLimit
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! Fixed arm events in the full lattice are cylinder events. Their
probabilities under a wired cylinder limit identify the percolation mass. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical Topology NNReal ENNReal
open Filter MeasureTheory PaperA.Cubical PaperA.FK PaperA.FK.LocalArmDensity
open PaperA.CompletePauliLift

/-- A nearest-neighbor bond is named by its axis and integer anchor. -/
abbrev LatticeArmBond := Axis × (Axis → ℤ)
abbrev LatticeArmConfiguration := LatticeArmBond → Bool

/-- The box coordinates are shifted so the center is the lattice origin. -/
def cubeLatticeBond (r : ℕ) (e : BoxBond r) : LatticeArmBond :=
  (e.val.1,fun j => ((e.val.2 j).val : ℤ) - (r : ℤ))

theorem cubeLatticeBond_centerEdges {r R : ℕ} (h : r ≤ R) (e : BoxBond r) :
    cubeLatticeBond R (centerEdges h e) = cubeLatticeBond r e := by
  apply Prod.ext
  · rfl
  · funext j
    change (((e.val.2 j).val + (R-r) : ℕ) : ℤ) - (R : ℤ) =
      ((e.val.2 j).val : ℤ) - (r : ℤ)
    omega

/-- The restriction of a full lattice configuration to the original box labels. -/
def latticeCubeOpenBonds (r : ℕ) (ω : LatticeArmConfiguration) : Finset (BoxBond r) :=
  Finset.univ.filter fun e => ω (cubeLatticeBond r e) = true

private theorem latticeCubeOpenBonds_restrict {r R : ℕ} (h : r ≤ R) (ω : LatticeArmConfiguration) :
    (centerEmbedding h).restrict (latticeCubeOpenBonds R ω) = latticeCubeOpenBonds r ω := by
  ext e
  rw [(centerEmbedding h).mem_restrict]
  change centerEdges h e ∈ latticeCubeOpenBonds R ω ↔ e ∈ latticeCubeOpenBonds r ω
  simp only [latticeCubeOpenBonds,Finset.mem_filter,Finset.mem_univ,true_and,cubeLatticeBond_centerEdges]

theorem cubeLatticeBond_injective (r : ℕ) : Function.Injective (cubeLatticeBond r) := by
  intro e f eq
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun x : LatticeArmBond => x.1) eq
  · funext j
    apply Fin.ext
    have h := congrArg (fun x : LatticeArmBond => x.2 j) eq
    change ((e.val.2 j).val : ℤ)-(r:ℤ) = ((f.val.2 j).val : ℤ)-(r:ℤ) at h
    omega

/-- The local origin-to-boundary event on the full configuration space. -/
def latticeCubeArmEvent (r : ℕ) : Set LatticeArmConfiguration :=
  {ω | cubeBoundaryArm r (latticeCubeOpenBonds r ω)}

theorem latticeCubeArmEvent_antitone : Antitone latticeCubeArmEvent := by
  intro r R le ω hω
  rcases le.eq_or_lt with rfl | lt
  · exact hω
  · have arm := cubeBoundaryArm_restrict lt _ hω
    rw [latticeCubeOpenBonds_restrict] at arm
    exact arm

theorem measurableSet_latticeCubeArmEvent (r : ℕ) : MeasurableSet (latticeCubeArmEvent r) := by
  let A : Set (BoxBond r → Bool) :=
    {f | cubeBoundaryArm r (Finset.univ.filter fun e => f e = true)}
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  let read (ω : LatticeArmConfiguration) (e : BoxBond r) := ω (cubeLatticeBond r e)
  have hread : Measurable read :=
    Measurable.of_eval (fun e => measurable_pi_apply (cubeLatticeBond r e))
  exact hA.preimage hread

/-- Connection from the origin to every finite cube boundary by open bonds. -/
def latticeOriginPercolates : Set LatticeArmConfiguration :=
  ⋂ r : ℕ, latticeCubeArmEvent (r+1)

/-- The cylinder convergence needed for the wired infinite-volume arm law.
The outer cube grows while the arm radius is fixed. -/
def IsWiredCubeArmLimit (p : ℝ) (μ : Measure LatticeArmConfiguration) : Prop :=
  ∀ r : ℕ, Tendsto (fun n : ℕ => wiredCubeArmProbability (r+1) (r+n+2) (by omega) p)
    atTop (𝓝 ((μ (latticeCubeArmEvent (r+1))).toReal))

private theorem tendsto_wiredCubeConnection_iInf {p : ℝ} (hp : 0 < p ∧ p < 1) :
    Tendsto (fun r : ℕ => wiredCubeConnection (r+1) p) atTop
      (𝓝 (⨅ r : ℕ, wiredCubeConnection (r+1) p)) := by
  have negLog := Real.log_neg (sub_pos.mpr hp.2) (by linarith [hp.1] : 1-p < 1)
  let K : ℝ≥0 := ⟨-Real.log (1-p)/2,by linarith⟩
  have exactParameter : isingBondIntens K = p := by
    change 1-Real.exp (-2*(-Real.log (1-p)/2)) = p
    rw [show -2*(-Real.log (1-p)/2) = Real.log (1-p) by ring,Real.exp_log (sub_pos.mpr hp.2)]
    ring
  have cubes : (fun r : ℕ => wiredCubeConnection (r+1) p) = latticeBoxPlus K := by
    funext r
    rw [← exactParameter]
    exact wiredCubeConnection_eq_latticeBoxPlus K r
  have h := tendsto_wiredCubeConnection K
  rw [exactParameter] at h
  rw [cubes]
  simpa only [cubes] using h

/-- The wired finite-volume arm limit equals the probability of connection
to every distance under the infinite-volume cylinder limit. -/
theorem wiredCubeArmLimit_percolation_eq_iInf {p : ℝ} (hp : 0 < p ∧ p < 1)
    (μ : Measure LatticeArmConfiguration) [IsFiniteMeasure μ]
    (limit : IsWiredCubeArmLimit p μ) :
    (μ latticeOriginPercolates).toReal = ⨅ r : ℕ, wiredCubeConnection (r+1) p := by
  let θ := ⨅ r : ℕ, wiredCubeConnection (r+1) p
  let A (r : ℕ) := latticeCubeArmEvent (r+1)
  let a (r : ℕ) := (μ (A r)).toReal
  have anti : Antitone A := fun _ _ h => latticeCubeArmEvent_antitone (Nat.succ_le_succ h)
  have intersections : μ latticeOriginPercolates = ⨅ r : ℕ, μ (A r) :=
    anti.measure_iInter (fun r => (measurableSet_latticeCubeArmEvent (r+1)).nullMeasurableSet)
      ⟨0,measure_ne_top μ _⟩
  rw [intersections,ENNReal.toReal_iInf (fun r => measure_ne_top μ (A r))]
  change (⨅ r : ℕ, a r) = θ
  have below : BddBelow (Set.range a) := ⟨0,by rintro _ ⟨r,rfl⟩; exact ENNReal.toReal_nonneg⟩
  have bounds (r : ℕ) : θ ≤ a r ∧ a r ≤ wiredCubeConnection (r+1) p := by
    have shift : Tendsto (fun n : ℕ => r+n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ r+n+1 by omega) tendsto_id
    have first := (tendsto_wiredCubeConnection_iInf hp).comp shift
    have cmp (n : ℕ) := wiredCubeArmProbability_sandwich
      (r:=r+1) (R:=r+n+2) (by omega) hp
    exact ⟨le_of_tendsto_of_tendsto' first (limit r) (fun n => (cmp n).1),
      le_of_tendsto' (limit r) (fun n => (cmp n).2)⟩
  apply le_antisymm
  · exact le_ciInf (fun r => (ciInf_le below r).trans (bounds r).2)
  · exact le_ciInf (fun r => (bounds r).1)

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKWiredBulkArmLimit

-- P1 SOURCE PaperA.FKWiredBulkWeakLimit block
/-
module

public import PaperA.FKLatticeOpenCluster
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Dirac.Def

/-! The finite wired laws, extended to the full lattice, yield the
cylinder-limit hypothesis by weak convergence on clopen events. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators Topology ENNReal
open Filter MeasureTheory PaperA.FK

/-- Extend a cube configuration by closing every bond outside the cube. -/
def extendWiredCubeConfiguration (R : ℕ) (η : Finset (BoxBond R)) : LatticeArmConfiguration :=
  fun e => decide (e ∈ η.map ⟨cubeLatticeBond R,cubeLatticeBond_injective R⟩)

theorem latticeCubeOpenBonds_extend {r R : ℕ} (h : r ≤ R) (η : Finset (BoxBond R)) :
    latticeCubeOpenBonds r (extendWiredCubeConfiguration R η) = (centerEmbedding h).restrict η := by
  ext e
  rw [(centerEmbedding h).mem_restrict]
  simp only [latticeCubeOpenBonds,Finset.mem_filter,Finset.mem_univ,true_and,
    extendWiredCubeConfiguration,decide_eq_true_eq]
  rw [← cubeLatticeBond_centerEdges h e]
  exact Finset.mem_map' ⟨cubeLatticeBond R,cubeLatticeBond_injective R⟩

abbrev wiredCubeGraph (R : ℕ) := (boxGraph R).collapseBoundary (wiredCubeBoundary R)

/-- The finite wired FK probability law on full lattice configurations. -/
def wiredCubeMeasure (R : ℕ) (p : ℝ) : Measure LatticeArmConfiguration :=
  Measure.sum (fun η : Finset (BoxBond R) =>
    ENNReal.ofReal (graphLaw (wiredCubeGraph R) (fun _ => p) η) •
      Measure.dirac (extendWiredCubeConfiguration R η))

theorem wiredCubeMeasure_apply (R : ℕ) (p : ℝ) {S : Set LatticeArmConfiguration}
    (hS : MeasurableSet S) :
    wiredCubeMeasure R p S = ∑ η : Finset (BoxBond R),
      if extendWiredCubeConfiguration R η ∈ S then ENNReal.ofReal (graphLaw (wiredCubeGraph R) (fun _ => p) η)
        else 0 := by
  rw [wiredCubeMeasure,Measure.sum_apply _ hS,tsum_fintype]
  apply Finset.sum_congr rfl
  intro η _
  rw [smul_apply,Measure.dirac_apply' _ hS]
  by_cases h : extendWiredCubeConfiguration R η ∈ S <;> simp [h]

def wiredCubeProbability (R : ℕ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    ProbabilityMeasure LatticeArmConfiguration :=
  ⟨wiredCubeMeasure R p, ⟨by
    rw [wiredCubeMeasure_apply R p MeasurableSet.univ]
    simp only [Set.mem_univ,ite_true]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun η _ => graphLaw_nonneg (wiredCubeGraph R) (fun _ => hp) η),
      graphLaw_sum (wiredCubeGraph R) (fun _ => hp), ENNReal.ofReal_one]⟩⟩

theorem wiredCubeMeasure_arm_toReal {r R : ℕ} (h : r ≤ R) {p : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1) :
    (wiredCubeMeasure R p (latticeCubeArmEvent r)).toReal = wiredCubeArmProbability r R h p := by
  let G := wiredCubeGraph R
  let A (η : Finset (BoxBond R)) := cubeBoundaryArm r ((centerEmbedding h).restrict η)
  have read (η : Finset (BoxBond R)) : extendWiredCubeConfiguration R η ∈ latticeCubeArmEvent r ↔ A η := by
    change cubeBoundaryArm r (latticeCubeOpenBonds r (extendWiredCubeConfiguration R η)) ↔ A η
    rw [latticeCubeOpenBonds_extend h]
  rw [wiredCubeMeasure_apply _ _ (measurableSet_latticeCubeArmEvent r)]
  have sum_eq :
      (∑ η : Finset (BoxBond R), if extendWiredCubeConfiguration R η ∈ latticeCubeArmEvent r
        then ENNReal.ofReal (graphLaw G (fun _ => p) η) else 0) =
      ∑ η : Finset (BoxBond R), ENNReal.ofReal (if A η then graphLaw G (fun _ => p) η else 0) := by
    apply Finset.sum_congr rfl
    intro η _
    by_cases hit : A η
    · rw [ite_eq_left ((read η).mpr hit),ite_eq_left hit]
    · rw [ite_eq_right (fun hs => hit ((read η).mp hs)),ite_eq_right hit,ENNReal.ofReal_zero]
  rw [sum_eq]
  have nonneg (η : Finset (BoxBond R)) :
      0 ≤ (if A η then graphLaw G (fun _ => p) η else 0) := by
    split
    · exact graphLaw_nonneg G (fun _ => hp) η
    · exact le_rfl
  rw [← ENNReal.ofReal_sum_of_nonneg (fun η _ => nonneg η),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun η _ => nonneg η)]
  rfl

theorem isClopen_latticeCubeArmEvent (r : ℕ) : IsClopen (latticeCubeArmEvent r) := by
  let A : Set (BoxBond r → Bool) :=
    {f | cubeBoundaryArm r (Finset.univ.filter fun e => f e = true)}
  let read (ω : LatticeArmConfiguration) (e : BoxBond r) := ω (cubeLatticeBond r e)
  have hread : Continuous read := continuous_pi (fun e => continuous_apply (cubeLatticeBond r e))
  exact (isClopen_discrete A).preimage hread

/-- Weak convergence of the extended finite wired laws implies the
fixed-radius arm convergence used in the percolation identification. -/
theorem isWiredCubeArmLimit_of_weakLimit {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    {μ : ProbabilityMeasure LatticeArmConfiguration}
    (weak : Tendsto (fun n : ℕ => wiredCubeProbability (n+1) p hp) atTop (𝓝 μ)) :
    IsWiredCubeArmLimit p (μ : Measure LatticeArmConfiguration) := by
  intro r
  let A := latticeCubeArmEvent (r+1)
  have zero : (μ : Measure LatticeArmConfiguration) (frontier A) = 0 := by
    rw [isClopen_iff_frontier_eq_empty.mp (isClopen_latticeCubeArmEvent (r+1)), measure_empty]
  have measureLimit := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak zero
  have realLimit := (ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure LatticeArmConfiguration) A)).tendsto.comp
    measureLimit
  have shift : Tendsto (fun n : ℕ => r+n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ r+n+1 by omega) tendsto_id
  have shifted := realLimit.comp shift
  have reads : (fun n : ℕ => wiredCubeArmProbability (r+1) (r+n+2) (by omega) p) =
      fun n => (wiredCubeMeasure (r+n+2) p A).toReal := by
    funext n
    exact (wiredCubeMeasure_arm_toReal (show r+1 ≤ r+n+2 by omega) hp).symm
  rw [reads]
  exact shifted

/-- The probability of an unbounded origin arm in any wired weak limit
equals the finite wired connectivity limit. -/
theorem wiredCubeWeakLimit_percolation_eq_iInf {p : ℝ} (hp : 0 < p ∧ p < 1)
    {μ : ProbabilityMeasure LatticeArmConfiguration}
    (weak : Tendsto (fun n : ℕ => wiredCubeProbability (n+1) p ⟨hp.1.le,hp.2.le⟩) atTop (𝓝 μ)) :
    ((μ : Measure LatticeArmConfiguration) latticeOriginPercolates).toReal =
      ⨅ r : ℕ, wiredCubeConnection (r+1) p :=
  wiredCubeArmLimit_percolation_eq_iInf hp _
    (isWiredCubeArmLimit_of_weakLimit ⟨hp.1.le,hp.2.le⟩ weak)

theorem wiredCubeWeakLimit_unboundedCluster_eq_iInf {p : ℝ} (hp : 0 < p ∧ p < 1)
    {μ : ProbabilityMeasure LatticeArmConfiguration}
    (weak : Tendsto (fun n : ℕ => wiredCubeProbability (n+1) p ⟨hp.1.le,hp.2.le⟩) atTop (𝓝 μ)) :
    ((μ : Measure LatticeArmConfiguration) latticeOriginUnboundedCluster).toReal =
      ⨅ r : ℕ, wiredCubeConnection (r+1) p := by
  rw [← latticeOriginPercolates_eq_unboundedCluster]
  exact wiredCubeWeakLimit_percolation_eq_iInf hp weak

/-- The critical probability of full-lattice origin percolation under
the wired infinite-volume laws, with the all-open endpoint included. -/
def wiredWeakCriticalProbability (laws : ℝ → ProbabilityMeasure LatticeArmConfiguration) : ℝ :=
  sInf (insert 1 {p : ℝ | p ∈ Set.Ioo 0 1 ∧
    0 < ((laws p : Measure LatticeArmConfiguration) latticeOriginPercolates).toReal})

/-- A family of wired weak limits gives the same critical probability as
the finite wired cubes. -/
theorem wiredWeakCriticalProbability_eq_wiredCubeCriticalProbability
    (laws : ℝ → ProbabilityMeasure LatticeArmConfiguration)
    (weak : ∀ p : ℝ, ∀ hp : 0 < p ∧ p < 1,
      Tendsto (fun n : ℕ => wiredCubeProbability (n+1) p ⟨hp.1.le,hp.2.le⟩) atTop (𝓝 (laws p))) :
    wiredWeakCriticalProbability laws = wiredCubeCriticalProbability := by
  have sets : {p : ℝ | p ∈ Set.Ioo 0 1 ∧
      0 < ((laws p : Measure LatticeArmConfiguration) latticeOriginPercolates).toReal} =
      positiveWiredCubeParameters := by
    ext p
    constructor
    · rintro ⟨hp,positive⟩
      have eq := wiredCubeWeakLimit_percolation_eq_iInf hp (weak p hp)
      exact ⟨⟨hp.1.le,hp.2⟩,eq ▸ positive⟩
    · rintro ⟨hp,positive⟩
      have ppos : 0 < p := by
        by_contra hn
        have eq : p = 0 := le_antisymm (le_of_not_gt hn) hp.1
        subst p
        have zero (r : ℕ) : wiredCubeConnection (r+1) 0 = 0 :=
          wiredCubeConnection_zero (Nat.succ_pos r)
        simp only [zero,ciInf_const,lt_self_iff_false] at positive
      have inside : 0 < p ∧ p < 1 := ⟨ppos,hp.2⟩
      have eq := wiredCubeWeakLimit_percolation_eq_iInf inside (weak p inside)
      exact ⟨inside,eq.symm ▸ positive⟩
  unfold wiredWeakCriticalProbability wiredCubeCriticalProbability
  rw [sets]

end
end PaperA.Ising.FreeLatticeBox

namespace PaperA.FK.SlabEnlargement

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity Set

/-- D.1 above the critical probability of the wired infinite-volume limits,
with the half-space surface input. -/
theorem exists_admissibleTriple_of_wiredWeakCriticalProbability_lt {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1)
    (laws : ℝ → ProbabilityMeasure LatticeArmConfiguration)
    (weak : ∀ p : ℝ, ∀ hp : 0 < p ∧ p < 1,
      Tendsto (fun n : ℕ => wiredCubeProbability (n+1) p ⟨hp.1.le,hp.2.le⟩) atTop (𝓝 (laws p)))
    (above : wiredWeakCriticalProbability laws < q)
    (aFree : ∀ β, 0 < β → isingBondIntens β < q →
      AnalyticOnNhd ℝ (halfBoxContactSpinLimit false β) (Ioi 0))
    (aWired : ∀ β, 0 < β → isingBondIntens β < q →
      AnalyticOnNhd ℝ (halfBoxContactSpinLimit true β) (Ioi 0))
    (high : ∀ β, 0 < β → isingBondIntens β < q →
      ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ := by
  rw [wiredWeakCriticalProbability_eq_wiredCubeCriticalProbability laws weak] at above
  exact exists_admissibleTriple_of_wiredCubeCriticalProbability_lt hq₀ hq₁ above aFree aWired high

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKWiredBulkWeakLimit

-- P1 SOURCE PaperA.FKWiredCubeArms block
/-
module

public import PaperA.FKSurfaceBulkConnection

/-! Boundary arms in a fixed cube are read using its original open bonds.
The law of a larger wired cube puts their mass between the two wired arms. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising.Xi

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
private theorem reverseReach (G : Graph V E) (ω : Finset E) {u v : V}
    (h : Reach G ω u v) : Reach G ω v u :=
  (componentOf_eq_iff_reach G ω v u).mp ((componentOf_eq_iff_reach G ω u v).mpr h).symm

omit [Fintype V] in
private theorem eq_of_boundaryVertex_eq_free {B : V → Prop} {x y : V} (hy : ¬ B y)
    (h : boundaryVertex B x = boundaryVertex B y) : x = y := by
  rw [boundaryVertex_eq_free hy] at h
  by_cases hx : B x
  · rw [boundaryVertex_eq_wired hx] at h
    cases h
  · rw [boundaryVertex_eq_free hx] at h
    exact congrArg Subtype.val (Sum.inr.inj h)

omit [Fintype V] [Fintype E] in
/-- A path to the collapsed boundary is equivalent to an original path
that meets a boundary vertex for the first time. -/
theorem reachSet_iff_reach_wiredBoundary (G : Graph V E) (B : Finset V)
    (ω : Finset E) (u : V) :
    reachSet G B ω u ↔ Reach (G.collapseBoundary (· ∈ B)) ω (boundaryVertex (· ∈ B) u) (.inl ()) := by
  let Q : V → Prop := (· ∈ B)
  let J := G.collapseBoundary Q
  let read := boundaryVertex Q
  constructor
  · rintro ⟨v,hv,path⟩
    have mapped : Reach J ω (read u) (read v) := by
      apply Relation.ReflTransGen.lift read _ u v path
      rintro x y ⟨e,he,ends⟩
      rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
      · exact ⟨e,he,Or.inl ⟨congrArg read hs,congrArg read hd⟩⟩
      · exact ⟨e,he,Or.inr ⟨congrArg read hs,congrArg read hd⟩⟩
    exact (boundaryVertex_eq_wired hv) ▸ mapped
  · intro path
    have follows (z : BoundaryVertex Q) (h : Reach J ω (read u) z) :
        reachSet G B ω u ∨ ∃ x, read x = z ∧ Reach G ω u x := by
      induction h with
      | refl => exact Or.inr ⟨u,rfl,.refl⟩
      | @tail a b _ step ih =>
        rcases ih with hit | ⟨x,xeq,xpath⟩
        · exact Or.inl hit
        by_cases hx : x ∈ B
        · exact Or.inl ⟨x,hx,xpath⟩
        · obtain ⟨e,he,ends⟩ := step
          change (read (G.src e) = a ∧ read (G.dst e) = b) ∨
            (read (G.src e) = b ∧ read (G.dst e) = a) at ends
          rw [← xeq] at ends
          rcases ends with ⟨src,dst⟩ | ⟨src,dst⟩
          · exact Or.inr ⟨G.dst e,dst,xpath.tail
              ⟨e,he,Or.inl ⟨eq_of_boundaryVertex_eq_free hx src,rfl⟩⟩⟩
          · exact Or.inr ⟨G.src e,src,xpath.tail
              ⟨e,he,Or.inr ⟨rfl,eq_of_boundaryVertex_eq_free hx dst⟩⟩⟩
    rcases follows (.inl ()) path with hit | ⟨x,eq,reach⟩
    · exact hit
    · refine ⟨x,?_,reach⟩
      by_contra hx
      change boundaryVertex Q x = .inl () at eq
      rw [boundaryVertex_eq_free hx] at eq
      cases eq

/-- The arm in a cube only uses open bonds with both ends in that cube. -/
def cubeBoundaryArm (r : ℕ) (ω : Finset (BoxBond r)) : Prop :=
  reachSet (boxGraph r) (boxOuterBoundary r) ω (center r)

theorem cubeBoundaryArm_mono (r : ℕ) :
    ∀ a b, a ⊆ b → cubeBoundaryArm r a → cubeBoundaryArm r b :=
  fun _ _ h ha => reachSet_mono _ _ h ha

private theorem centerEmbedding_inside {r R : ℕ} (h : r < R) (u : BoxVertex r) :
    ¬ wiredCubeBoundary R (centerVertices h.le u) := by
  apply (not_mem_boxOuterBoundary_iff _).mpr
  intro j
  rw [centerVertices_val]
  have := (u j).isLt
  omega

private theorem centerEmbedding_exposed {r R : ℕ} (h : r ≤ R)
    (e : BoxBond R) (outside : e ∉ Set.range (centerEmbedding h).edge)
    (x : BoxVertex r) (hx : ¬ wiredCubeBoundary r x) :
    (boxGraph R).src e ≠ centerVertices h x ∧
      (boxGraph R).dst e ≠ centerVertices h x := by
  have interior (v : BoxVertex r) (hv : v ∈ ({x} : Finset (BoxVertex r))) :
      ∀ j, 0 < (v j).val ∧ (v j).val < 2*r := by
    rw [Finset.mem_singleton.mp hv]
    exact (not_mem_boxOuterBoundary_iff x).mp hx
  have covers := centerEmbedding_covers_interior h {x} interior e
  constructor
  · intro eq
    exact outside (covers (Or.inl (Finset.mem_map.mpr ⟨x,Finset.mem_singleton_self _,eq.symm⟩)))
  · intro eq
    exact outside (covers (Or.inr (Finset.mem_map.mpr ⟨x,Finset.mem_singleton_self _,eq.symm⟩)))

/-- An original arm in an enclosing cube stops on the original boundary
of the smaller centered cube. -/
theorem cubeBoundaryArm_restrict {r R : ℕ} (h : r < R) (ω : Finset (BoxBond R))
    (outer : cubeBoundaryArm R ω) : cubeBoundaryArm r ((centerEmbedding h.le).restrict ω) := by
  obtain ⟨b,hb,path⟩ := outer
  let i := centerEmbedding h.le
  have outside : b ∉ Set.range i.vertex := by
    rintro ⟨v,eq⟩
    exact (centerEmbedding_inside h v) (eq.symm ▸ hb)
  have atCenter : i.vertex (center r) = center R := centerVertices_center h.le
  rw [← atCenter] at path
  have stopped := reach_wiredBoundary_of_reach_outside i (wiredCubeBoundary r)
    (centerEmbedding_exposed h.le) ω (center r) outside path
  exact (reachSet_iff_reach_wiredBoundary _ _ _ _).mpr stopped

private def centerIntoWiredCube {r R : ℕ} (h : r < R) :
    (boxGraph r).Embedding ((boxGraph R).collapseBoundary (wiredCubeBoundary R)) := by
  let i := centerEmbedding h.le
  let read := boundaryVertex (wiredCubeBoundary R)
  refine ⟨⟨read ∘ i.vertex,?_⟩,i.edge,?_,?_⟩
  · intro u v eq
    exact i.vertex.injective (eq_of_boundaryVertex_eq_free (centerEmbedding_inside h v) eq)
  · intro e
    exact congrArg read (i.src_eq e)
  · intro e
    exact congrArg read (i.dst_eq e)

private theorem centerIntoWiredCube_outside {r R : ℕ} (h : r < R) :
    (.inl () : BoundaryVertex (wiredCubeBoundary R)) ∉ Set.range (centerIntoWiredCube h).vertex := by
  rintro ⟨x,eq⟩
  change boundaryVertex (wiredCubeBoundary R) (centerVertices h.le x) = .inl () at eq
  rw [boundaryVertex_eq_free (centerEmbedding_inside h x)] at eq
  cases eq

private theorem centerIntoWiredCube_exposed {r R : ℕ} (h : r < R) (e : BoxBond R)
    (he : e ∉ Set.range (centerIntoWiredCube h).edge) (x : BoxVertex r)
    (hx : ¬ wiredCubeBoundary r x) :
    let H := (boxGraph R).collapseBoundary (wiredCubeBoundary R)
    H.src e ≠ (centerIntoWiredCube h).vertex x ∧ H.dst e ≠ (centerIntoWiredCube h).vertex x := by
  dsimp only
  have raw := centerEmbedding_exposed h.le e he x hx
  have free := centerEmbedding_inside h x
  exact ⟨fun eq => raw.1 (eq_of_boundaryVertex_eq_free free eq),
    fun eq => raw.2 (eq_of_boundaryVertex_eq_free free eq)⟩

/-- In a larger wired cube, a fixed increasing event on the smaller cube
is dominated by the law with the smaller boundary fully wired. -/
theorem wiredCube_restrict_event_le {r R : ℕ} (h : r < R) {p : ℝ} (hp : 0 < p ∧ p < 1)
    (A : Finset (BoxBond r) → Prop) (inc : ∀ a b, a ⊆ b → A a → A b) :
    graphEvent ((boxGraph R).collapseBoundary (wiredCubeBoundary R)) (fun _ => p)
        (A ∘ (centerEmbedding h.le).restrict) ≤
      graphEvent ((boxGraph r).collapseBoundary (wiredCubeBoundary r)) (fun _ => p) A := by
  let Q := wiredCubeBoundary r
  let D := wiredCubeBoundary R
  let H := (boxGraph R).collapseBoundary D
  let i := centerIntoWiredCube h
  let P (w : BoundaryVertex D) := ¬ ∃ x, i.vertex x = w ∧ ¬ Q x
  have compat (u : BoxVertex r) : P (i.vertex u) ↔ Q u := by
    constructor
    · intro h
      by_contra hn
      exact h ⟨u,rfl,hn⟩
    · intro h
      rintro ⟨x,eq,hn⟩
      exact hn ((i.vertex.injective eq).symm ▸ h)
  have hub : P (.inl ()) := fun ⟨x,eq,_⟩ => centerIntoWiredCube_outside h ⟨x,eq⟩
  have exterior (e : BoxBond R) (he : e ∉ Set.range i.edge) :
      P (H.src e) ∧ P (H.dst e) := by
    constructor <;> rintro ⟨x,eq,hx⟩
    · exact (centerIntoWiredCube_exposed h e he x hx).1 eq.symm
    · exact (centerIntoWiredCube_exposed h e he x hx).2 eq.symm
  exact graphEvent_restrict_le_wired i (fun _ => hp) Q P compat (.inl ()) hub exterior A inc

/-- An arm of radius `r` under the larger wired cube law with radius `R`. -/
def wiredCubeArmProbability (r R : ℕ) (h : r ≤ R) (p : ℝ) : ℝ :=
  graphEvent ((boxGraph R).collapseBoundary (wiredCubeBoundary R)) (fun _ => p)
    (cubeBoundaryArm r ∘ (centerEmbedding h).restrict)

theorem wiredCubeConnection_eq_rawArm (r : ℕ) (p : ℝ) :
    wiredCubeConnection r p = wiredCubeArmProbability r r le_rfl p := by
  let B := wiredCubeBoundary r
  let J := (boxGraph r).collapseBoundary B
  let i := centerEmbedding (le_rfl : r ≤ r)
  have id_vertex (v : BoxVertex r) : centerVertices (le_rfl : r ≤ r) v = v := by
    funext j
    apply Fin.ext
    simp [centerVertices_val]
  have id_edges (e : BoxBond r) : i.edge e = e :=
    Subtype.ext (Prod.ext rfl (id_vertex e.val.2))
  have read (ω : Finset (BoxBond r)) : i.restrict ω = ω := by
    ext e
    rw [i.mem_restrict,id_edges]
  unfold wiredCubeConnection wiredCubeArmProbability
  apply congrArg (graphEvent J (fun _ => p))
  funext ω
  apply propext
  change Reach J ω (.inl ()) (boundaryVertex B (center r)) ↔ cubeBoundaryArm r (i.restrict ω)
  rw [read]
  exact ⟨fun h => (reachSet_iff_reach_wiredBoundary _ _ _ _).mpr (reverseReach J ω h),
    fun h => reverseReach J ω ((reachSet_iff_reach_wiredBoundary _ _ _ _).mp h)⟩

/-- The ambient wired connection is below the fixed arm event, and wiring
the local boundary gives its upper bound. -/
theorem wiredCubeArmProbability_sandwich {r R : ℕ} (h : r < R)
    {p : ℝ} (hp : 0 < p ∧ p < 1) :
    wiredCubeConnection R p ≤ wiredCubeArmProbability r R h.le p ∧
      wiredCubeArmProbability r R h.le p ≤ wiredCubeConnection r p := by
  let Q := wiredCubeBoundary r
  let D := wiredCubeBoundary R
  let H := (boxGraph R).collapseBoundary D
  let J := (boxGraph r).collapseBoundary Q
  let i := centerIntoWiredCube h
  have atCenter : i.vertex (center r) = boundaryVertex D (center R) := by
    change boundaryVertex D (centerVertices h.le (center r)) = _
    rw [centerVertices_center]
  constructor
  · unfold wiredCubeConnection wiredCubeArmProbability
    apply graphEvent_mono_event H (fun _ => ⟨hp.1.le,hp.2.le⟩)
    intro ω path
    rw [← atCenter] at path
    have stopped := reach_wiredBoundary_of_reach_outside i Q (centerIntoWiredCube_exposed h) ω
      (center r) (centerIntoWiredCube_outside h) (reverseReach H ω path)
    exact (reachSet_iff_reach_wiredBoundary _ _ _ _).mpr stopped
  · have compare := wiredCube_restrict_event_le h hp (cubeBoundaryArm r) (cubeBoundaryArm_mono r)
    have raw : graphEvent J (fun _ => p) (cubeBoundaryArm r) = wiredCubeConnection r p := by
      unfold wiredCubeConnection
      apply congrArg (graphEvent J (fun _ => p))
      funext ω
      apply propext
      exact ⟨fun a => reverseReach J ω ((reachSet_iff_reach_wiredBoundary _ _ _ _).mp a),
        fun a => (reachSet_iff_reach_wiredBoundary _ _ _ _).mpr (reverseReach J ω a)⟩
    exact compare.trans_eq raw

/-- At zero intensity all bonds are closed, so a positive-radius center
has zero probability of connecting to the wired boundary. -/
theorem wiredCubeConnection_zero {r : ℕ} (hr : 0 < r) :
    wiredCubeConnection r 0 = 0 := by
  let B := wiredCubeBoundary r
  let H := (boxGraph r).collapseBoundary B
  let a := boundaryVertex B (center r)
  let g : BoundaryVertex B := .inl ()
  have different : g ≠ a := by
    change .inl () ≠ boundaryVertex B (center r)
    rw [boundaryVertex_eq_free (center_not_mem_boxOuterBoundary hr)]
    intro eq
    cases eq
  have emptyReach {x y : BoundaryVertex B} (path : Reach H ∅ x y) : x = y := by
    induction path with
    | refl => rfl
    | tail _ step _ =>
      obtain ⟨e,he,_⟩ := step
      exact (Finset.notMem_empty e he).elim
  have closed : ¬ Reach H ∅ g a := fun path => different (emptyReach path)
  change (∑ η : Finset (BoxBond r), if Reach H η g a then graphLaw H (fun _ => 0) η else 0) = 0
  apply Finset.sum_eq_zero
  intro η _
  rcases η.eq_empty_or_nonempty with nil | ⟨e,he⟩
  · rw [nil,ite_eq_right closed]
  · have zero : graphLaw H (fun _ => 0) η = 0 := by
      have prod : (∏ f : BoxBond r, bondFactor (fun _ => 0) η f) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) (by simp [bondFactor,he])
      unfold graphLaw weight
      rw [prod,mul_zero,zero_div]
    rw [zero]
    split <;> rfl

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKWiredCubeArms

-- P1 SOURCE PaperA.FKWiredCubeCylinders block
/-
module

public import PaperA.FKWiredBulkWeakLimit

/-! Increasing events on any finite set of lattice edges are eventually
dominated by the wired laws of the smaller enclosing cubes. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators Topology ENNReal
open Filter MeasureTheory PaperA.Cubical PaperA.FK

/-- All the specified lattice bonds are open. -/
def openBondCylinder (S : Finset LatticeArmBond) : Set LatticeArmConfiguration :=
  {ω | ∀ e ∈ S, ω e = true}

theorem openBondCylinder_empty : openBondCylinder ∅ = Set.univ := by
  ext ω
  simp [openBondCylinder]

theorem openBondCylinder_union (S U : Finset LatticeArmBond) :
    openBondCylinder (S ∪ U) = openBondCylinder S ∩ openBondCylinder U := by
  ext ω
  change (∀ e ∈ S ∪ U, ω e = true) ↔
    (∀ e ∈ S, ω e = true) ∧ (∀ e ∈ U, ω e = true)
  constructor
  · intro h
    exact ⟨fun e he => h e (Finset.mem_union.mpr (.inl he)),
      fun e he => h e (Finset.mem_union.mpr (.inr he))⟩
  · rintro ⟨hS,hU⟩ e he
    exact (Finset.mem_union.mp he).elim (hS e) (hU e)

theorem openBondCylinder_singleton (b : LatticeArmBond) :
    openBondCylinder {b} = (fun ω : LatticeArmConfiguration => ω b) ⁻¹' ({true} : Set Bool) := by
  ext ω
  simp [openBondCylinder]

theorem isClopen_openBondCylinder (S : Finset LatticeArmBond) : IsClopen (openBondCylinder S) := by
  induction S using Finset.induction_on with
  | empty => rw [openBondCylinder_empty]; exact isClopen_univ
  | insert e S _ ih =>
    rw [← Finset.singleton_union,openBondCylinder_union,openBondCylinder_singleton]
    exact ((isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply e)).inter ih

private theorem latticeBond_mem_cube_of_bounds (R : ℕ) (b : LatticeArmBond)
    (bounds : ∀ j, -(R:ℤ) ≤ b.2 j ∧ b.2 j < (R:ℤ)) :
    b ∈ Set.range (cubeLatticeBond R) := by
  have coord (j : Axis) : ((b.2 j+(R:ℤ)).toNat : ℤ) = b.2 j+(R:ℤ) := by
    apply Int.toNat_of_nonneg
    have := (bounds j).1
    omega
  let v : BoxVertex R := fun j => ⟨(b.2 j+(R:ℤ)).toNat, by
    have h := coord j
    have hi := (bounds j).2
    omega⟩
  let e : BoxBond R := ⟨(b.1,v),by
    change (b.2 b.1+(R:ℤ)).toNat < 2*R
    have := coord b.1
    have := (bounds b.1).2
    omega⟩
  refine ⟨e,?_⟩
  apply Prod.ext
  · rfl
  · funext j
    change ((b.2 j+(R:ℤ)).toNat : ℤ)-(R:ℤ) = b.2 j
    rw [coord]
    omega

/-- Every fixed finite set of lattice bonds eventually lies in the cubes. -/
theorem eventually_latticeBonds_mem_cube (S : Finset LatticeArmBond) :
    ∀ᶠ n : ℕ in atTop, ∀ b ∈ S, b ∈ Set.range (cubeLatticeBond (n+1)) := by
  let size (b : LatticeArmBond) := (Finset.univ : Finset Axis).sup fun j => (b.2 j).natAbs
  filter_upwards [eventually_ge_atTop (S.sup size)] with n hn b hb
  apply latticeBond_mem_cube_of_bounds
  intro j
  have absBound : (b.2 j).natAbs ≤ n :=
    (Finset.le_sup (f:=fun i => (b.2 i).natAbs) (Finset.mem_univ j)).trans
      ((Finset.le_sup (f:=size) hb).trans hn)
  have intBound : ((b.2 j).natAbs : ℤ) ≤ (n:ℤ) := by exact_mod_cast absBound
  rw [Int.natCast_natAbs] at intBound
  have both := abs_le.mp intBound
  omega

private theorem extendCube_true_iff_mem {r : ℕ} (η : Finset (BoxBond r)) (e : BoxBond r) :
    extendWiredCubeConfiguration r η (cubeLatticeBond r e) = true ↔ e ∈ η := by
  simp only [extendWiredCubeConfiguration,decide_eq_true_eq]
  exact Finset.mem_map' ⟨cubeLatticeBond r,cubeLatticeBond_injective r⟩

private def cubeOpenBondEvent (r : ℕ) (S : Finset LatticeArmBond) (η : Finset (BoxBond r)) : Prop :=
  extendWiredCubeConfiguration r η ∈ openBondCylinder S

private theorem cubeOpenBondEvent_mono (r : ℕ) (S : Finset LatticeArmBond) :
    ∀ a b, a ⊆ b → cubeOpenBondEvent r S a → cubeOpenBondEvent r S b := by
  intro a b subset event e he
  have openA := event e he
  simp only [extendWiredCubeConfiguration,decide_eq_true_eq] at openA ⊢
  exact Finset.map_subset_map.mpr subset openA

private theorem cubeOpenBondEvent_restrict {r R : ℕ} (h : r ≤ R) (S : Finset LatticeArmBond)
    (support : ∀ b ∈ S, b ∈ Set.range (cubeLatticeBond r)) :
    cubeOpenBondEvent R S = cubeOpenBondEvent r S ∘ (centerEmbedding h).restrict := by
  funext η
  apply propext
  have read (b : LatticeArmBond) (hb : b ∈ S) :
      extendWiredCubeConfiguration R η b = true ↔
        extendWiredCubeConfiguration r ((centerEmbedding h).restrict η) b = true := by
    obtain ⟨e,rfl⟩ := support b hb
    rw [extendCube_true_iff_mem,(centerEmbedding h).mem_restrict]
    change extendWiredCubeConfiguration R η (cubeLatticeBond r e) = true ↔ centerEdges h e ∈ η
    rw [← cubeLatticeBond_centerEdges h e,extendCube_true_iff_mem]
  exact ⟨fun ha b hb => (read b hb).mp (ha b hb),fun ha b hb => (read b hb).mpr (ha b hb)⟩

private theorem wiredCubeMeasure_openBondCylinder (r : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (S : Finset LatticeArmBond) : wiredCubeMeasure r p (openBondCylinder S) =
      ENNReal.ofReal (graphEvent (wiredCubeGraph r) (fun _ => p) (cubeOpenBondEvent r S)) := by
  have term_nonneg (η : Finset (BoxBond r)) :
      0 ≤ if cubeOpenBondEvent r S η then graphLaw (wiredCubeGraph r) (fun _ => p) η else 0 := by
    split
    · exact graphLaw_nonneg _ (fun _ => hp) _
    · exact le_rfl
  rw [wiredCubeMeasure_apply r p (isClopen_openBondCylinder S).2.measurableSet]
  unfold graphEvent
  rw [ENNReal.ofReal_sum_of_nonneg (fun η _ => term_nonneg η)]
  apply Finset.sum_congr rfl
  intro η _
  by_cases hit : cubeOpenBondEvent r S η
  · have member : extendWiredCubeConfiguration r η ∈ openBondCylinder S := hit
    rw [ite_eq_left hit,ite_eq_left member]
  · have member : extendWiredCubeConfiguration r η ∉ openBondCylinder S := hit
    rw [ite_eq_right hit,ite_eq_right member,ENNReal.ofReal_zero]

/-- Once a smaller cube contains the labels, enlarging the wired cube
decreases the probability that all of those labels are open. -/
theorem wiredCubeMeasure_openBondCylinder_le {r R : ℕ} (h : r < R) {p : ℝ}
    (hp : 0 < p ∧ p < 1) (S : Finset LatticeArmBond)
    (support : ∀ b ∈ S, b ∈ Set.range (cubeLatticeBond r)) :
    wiredCubeMeasure R p (openBondCylinder S) ≤ wiredCubeMeasure r p (openBondCylinder S) := by
  have valid : 0 ≤ p ∧ p ≤ 1 := ⟨hp.1.le,hp.2.le⟩
  rw [wiredCubeMeasure_openBondCylinder R valid,wiredCubeMeasure_openBondCylinder r valid,
    cubeOpenBondEvent_restrict h.le S support]
  exact ENNReal.ofReal_le_ofReal (wiredCube_restrict_event_le h hp _ (cubeOpenBondEvent_mono r S))

/-- The probability of each all-open cylinder converges along the full
sequence of expanding wired cubes. -/
theorem tendsto_wiredCubeMeasure_openBondCylinder {p : ℝ} (hp : 0 < p ∧ p < 1)
    (S : Finset LatticeArmBond) :
    ∃ c : ℝ≥0∞, Tendsto (fun n : ℕ => wiredCubeMeasure (n+1) p (openBondCylinder S)) atTop (𝓝 c) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_latticeBonds_mem_cube S)
  let f (n : ℕ) := wiredCubeMeasure (n+1) p (openBondCylinder S)
  have anti : Antitone (fun n : ℕ => f (n+M)) := by
    intro m n h
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact wiredCubeMeasure_openBondCylinder_le (show m+M+1 < n+M+1 by omega)
        hp S (hM (m+M) (by omega))
  refine ⟨⨅ n : ℕ, f (n+M),?_⟩
  exact (tendsto_add_atTop_iff_nat (f:=f) M).mp (tendsto_atTop_iInf anti)

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.FKWiredCubeCylinders

-- P1 SOURCE PaperA.FKWiredIncidentGeometry block
/-
module

public import PaperA.FKLatticeOpenCluster
public import PaperA.FKWiredIncidentTouching

section FKLatticeCubeExterior

/-! The centered cube and its nearest-neighbor bonds inside the integer lattice.
The exterior is connected by paths that stay outside the cube. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.FK

/-- The vertices of the centered cube in the integer lattice. -/
def latticeCubeSites (T : ℕ) : Set LatticeArmVertex :=
  Set.range (cubeLatticeVertex T)

theorem mem_latticeCubeSites_iff (T : ℕ) (x : LatticeArmVertex) :
    x ∈ latticeCubeSites T ↔ ∀ j, -(T:ℤ) ≤ x j ∧ x j ≤ (T:ℤ) := by
  constructor
  · rintro ⟨u,rfl⟩ j
    have := (u j).isLt
    unfold cubeLatticeVertex
    omega
  · intro h
    have read (j : Axis) : ((x j + (T:ℤ)).toNat : ℤ) = x j + (T:ℤ) := by
      apply Int.toNat_of_nonneg
      have := (h j).1
      omega
    let u : BoxVertex T := fun j => ⟨(x j + (T:ℤ)).toNat,by
      have upper := (h j).2
      have coord := read j
      omega⟩
    refine ⟨u,?_⟩
    funext j
    change ((x j + (T:ℤ)).toNat : ℤ) - (T:ℤ) = x j
    rw [read]
    omega

theorem not_mem_latticeCubeSites_iff (T : ℕ) (x : LatticeArmVertex) :
    x ∉ latticeCubeSites T ↔ ∃ j, (T:ℤ) < x j ∨ x j < -(T:ℤ) := by
  rw [mem_latticeCubeSites_iff,not_forall]
  apply exists_congr
  intro j
  simp only [not_and_or,not_le,or_comm]

/-- The lifted cube bonds are precisely the unit lattice bonds with both
endpoints in the cube. -/
theorem mem_range_cubeLatticeBond_iff (T : ℕ) (e : LatticeArmBond) :
    e ∈ Set.range (cubeLatticeBond T) ↔
      latticeArmGraph.src e ∈ latticeCubeSites T ∧ latticeArmGraph.dst e ∈ latticeCubeSites T := by
  let i := cubeLatticeEmbedding T
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨⟨(boxGraph T).src f,(i.src_eq f).symm⟩,⟨(boxGraph T).dst f,(i.dst_eq f).symm⟩⟩
  · rintro ⟨⟨u,hu⟩,hdst⟩
    have upper := ((mem_latticeCubeSites_iff T _).mp hdst e.1).2
    change e.2 e.1 + (if e.1 = e.1 then 1 else 0) ≤ (T:ℤ) at upper
    rw [ite_eq_left rfl] at upper
    have coordinate := congrFun hu e.1
    change ((u e.1).val : ℤ) - (T:ℤ) = e.2 e.1 at coordinate
    have strict : ((u e.1).val : ℤ) < 2*(T:ℤ) := by omega
    let f : BoxBond T := ⟨(e.1,u),by
      change (u e.1).val < 2*T
      exact_mod_cast strict⟩
    exact ⟨f,Prod.ext rfl hu⟩

/-- Open exactly the bonds with both endpoints outside the centered cube. -/
def latticeCubeExteriorConfiguration (T : ℕ) : LatticeArmConfiguration :=
  fun e => decide (latticeArmGraph.src e ∉ latticeCubeSites T ∧ latticeArmGraph.dst e ∉ latticeCubeSites T)

theorem latticeCubeExteriorConfiguration_open_iff (T : ℕ) (e : LatticeArmBond) :
    latticeCubeExteriorConfiguration T e = true ↔
      latticeArmGraph.src e ∉ latticeCubeSites T ∧ latticeArmGraph.dst e ∉ latticeCubeSites T := by
  simp only [latticeCubeExteriorConfiguration,decide_eq_true_eq]

theorem latticeOpenReach_symm {ω : LatticeArmConfiguration} {x y : LatticeArmVertex}
    (h : Relation.ReflTransGen (latticeOpenStep ω) x y) :
    Relation.ReflTransGen (latticeOpenStep ω) y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,he,ends⟩ := step
    exact ih.head ⟨e,he,ends.symm⟩

private theorem latticeCubeExteriorReach_update (T : ℕ) (x : LatticeArmVertex) {axis keep : Axis}
    (different : axis ≠ keep) (outside : (T:ℤ) < x keep ∨ x keep < -(T:ℤ)) (target : ℤ) :
    Relation.ReflTransGen (latticeOpenStep (latticeCubeExteriorConfiguration T)) x
      (Function.update x axis target) := by
  let point (value : ℤ) := Function.update x axis value
  have keepOutside (t : ℤ) : point t ∉ latticeCubeSites T := by
    apply (not_mem_latticeCubeSites_iff T _).mpr
    refine ⟨keep,?_⟩
    simpa [point,Function.update_of_ne different.symm] using outside
  have next (t : ℤ) : latticeOpenStep (latticeCubeExteriorConfiguration T) (point t) (point (t+1)) := by
    let e : LatticeArmBond := (axis,point t)
    have dst : latticeArmGraph.dst e = point (t+1) := by
      funext j
      by_cases hj : j = axis
      · subst j
        simp [e,point,latticeArmGraph]
      · simp [e,point,latticeArmGraph,hj]
    have opened : latticeCubeExteriorConfiguration T e = true := by
      apply (latticeCubeExteriorConfiguration_open_iff T e).mpr
      rw [dst]
      exact ⟨keepOutside t,keepOutside (t+1)⟩
    exact ⟨e,opened,.inl ⟨rfl,dst⟩⟩
  have forward (start : ℤ) (n : ℕ) :
      Relation.ReflTransGen (latticeOpenStep (latticeCubeExteriorConfiguration T))
        (point start) (point (start + (n:ℤ))) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,add_zero] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen
          (latticeOpenStep (latticeCubeExteriorConfiguration T)) (point start) (point start))
    | succ n ih =>
      simpa only [Nat.cast_succ,← add_assoc] using ih.tail (next (start+(n:ℤ)))
  have start_eq : point (x axis) = x := Function.update_eq_self axis x
  change Relation.ReflTransGen (latticeOpenStep (latticeCubeExteriorConfiguration T)) x (point target)
  rw [← start_eq]
  by_cases h : x axis ≤ target
  · have amount : (((target-x axis).toNat : ℕ) : ℤ) = target-x axis :=
      Int.toNat_of_nonneg (sub_nonneg.mpr h)
    convert forward (x axis) (target-x axis).toNat using 2
    omega
  · have amount : (((x axis-target).toNat : ℕ) : ℤ) = x axis-target :=
      Int.toNat_of_nonneg (by omega)
    apply latticeOpenReach_symm
    convert forward target (x axis-target).toNat using 2
    omega

private theorem latticeCubeExteriorReach_corner (T : ℕ) {x : LatticeArmVertex}
    (hx : x ∉ latticeCubeSites T) :
    Relation.ReflTransGen (latticeOpenStep (latticeCubeExteriorConfiguration T)) x
      (fun _ => (T:ℤ)+1) := by
  obtain ⟨j,hj⟩ := (not_mem_latticeCubeSites_iff T x).mp hx
  obtain ⟨keep,different⟩ : ∃ keep : Axis, keep ≠ j := exists_ne j
  let high := (T:ℤ)+1
  let y := Function.update x keep high
  have first : Relation.ReflTransGen (latticeOpenStep (latticeCubeExteriorConfiguration T)) x y :=
    latticeCubeExteriorReach_update T x different hj high
  let fill (S : Finset Axis) (i : Axis) := if i ∈ S then high else y i
  have locked (S : Finset Axis) : fill S keep = high := by
    by_cases h : keep ∈ S <;> simp [fill,y,h]
  have path (S : Finset Axis) :
      Relation.ReflTransGen (latticeOpenStep (latticeCubeExteriorConfiguration T)) y (fill S) := by
    induction S using Finset.induction_on with
    | empty => simpa [fill] using (Relation.ReflTransGen.refl :
        Relation.ReflTransGen (latticeOpenStep (latticeCubeExteriorConfiguration T)) y y)
    | @insert axis S _ ih =>
      have update : Function.update (fill S) axis high = fill (insert axis S) := by
        funext i
        by_cases hi : i = axis <;> simp [fill,hi]
      by_cases h : axis = keep
      · subst axis
        rw [← update,← locked S,Function.update_eq_self]
        exact ih
      · rw [← update]
        exact ih.trans (latticeCubeExteriorReach_update T _ h (.inl (by rw [locked]; dsimp [high]; omega)) high)
  exact first.trans (by simpa only [fill,Finset.mem_univ,ite_true,high] using path Finset.univ)

/-- Any two points outside the cube connect by a path of exterior bonds only. -/
theorem latticeCubeExterior_connected (T : ℕ) {x y : LatticeArmVertex}
    (hx : x ∉ latticeCubeSites T) (hy : y ∉ latticeCubeSites T) :
    Relation.ReflTransGen (latticeOpenStep (latticeCubeExteriorConfiguration T)) x y :=
  (latticeCubeExteriorReach_corner T hx).trans (latticeOpenReach_symm (latticeCubeExteriorReach_corner T hy))

end
end PaperA.Ising.FreeLatticeBox

end
end FKLatticeCubeExterior

section FKWiredIncidentGeometry

/-! In the actual lattice with its exterior bonds open, contracting the
connected exterior gives precisely the finite wired incident graph. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators ENNReal
open MeasureTheory PaperA.Cubical PaperA.FK PaperA.Ising

theorem cubeLatticeVertex_boxInner (T : ℕ) (u : BoxVertex T) :
    cubeLatticeVertex (T+1) ((boxInner T).vertex u) = cubeLatticeVertex T u := by
  funext j
  simp only [cubeLatticeVertex,boxInner_val]
  omega

private theorem mem_latticeCubeSites_lifted_iff (T : ℕ) (u : BoxVertex (T+1)) :
    cubeLatticeVertex (T+1) u ∈ latticeCubeSites T ↔ u ∈ Set.range (boxInner T).vertex := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(cubeLatticeEmbedding (T+1)).vertex.injective
      ((cubeLatticeVertex_boxInner T v).trans hv)⟩
  · rintro ⟨v,rfl⟩
    exact ⟨v,(cubeLatticeVertex_boxInner T v).symm⟩

private theorem cubeLatticeBond_incident_iff (T : ℕ) (e : BoxBond (T+1)) :
    cubeLatticeBond (T+1) e ∈ Set.range (wiredIncidentLatticeBond T) ↔
      latticeArmGraph.src (cubeLatticeBond (T+1) e) ∈ latticeCubeSites T ∨
        latticeArmGraph.dst (cubeLatticeBond (T+1) e) ∈ latticeCubeSites T := by
  let i := cubeLatticeEmbedding (T+1)
  have read : cubeLatticeBond (T+1) e ∈ Set.range (wiredIncidentLatticeBond T) ↔
      e ∈ Set.range (boxIncidentIntoNext T).edge := by
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨f,cubeLatticeBond_injective _ hf⟩
    · rintro ⟨f,rfl⟩
      exact ⟨f,rfl⟩
  change _ ↔ latticeArmGraph.src (i.edge e) ∈ latticeCubeSites T ∨
    latticeArmGraph.dst (i.edge e) ∈ latticeCubeSites T
  rw [read,i.src_eq,i.dst_eq,mem_boxIncident_range_iff]
  exact or_congr (mem_latticeCubeSites_lifted_iff T _).symm
    (mem_latticeCubeSites_lifted_iff T _).symm

private theorem latticeBond_in_nextCube_of_incident (T : ℕ) (e : LatticeArmBond)
    (hit : latticeArmGraph.src e ∈ latticeCubeSites T ∨ latticeArmGraph.dst e ∈ latticeCubeSites T) :
    e ∈ Set.range (cubeLatticeBond (T+1)) := by
  apply (mem_range_cubeLatticeBond_iff _ _).mpr
  have larger {x : LatticeArmVertex} (hx : x ∈ latticeCubeSites T) : x ∈ latticeCubeSites (T+1) := by
    apply (mem_latticeCubeSites_iff _ _).mpr
    intro j
    obtain ⟨lo,hi⟩ := (mem_latticeCubeSites_iff _ _).mp hx j
    omega
  rcases hit with hs | hd
  · refine ⟨larger hs,(mem_latticeCubeSites_iff _ _).mpr ?_⟩
    intro j
    obtain ⟨lo,hi⟩ := (mem_latticeCubeSites_iff _ _).mp hs j
    change -(T:ℤ) ≤ e.2 j at lo
    change e.2 j ≤ (T:ℤ) at hi
    change -((T+1 : ℕ):ℤ) ≤ e.2 j + (if j = e.1 then 1 else 0) ∧
      e.2 j + (if j = e.1 then 1 else 0) ≤ ((T+1 : ℕ):ℤ)
    split <;> omega
  · refine ⟨(mem_latticeCubeSites_iff _ _).mpr ?_,larger hd⟩
    intro j
    have coord := (mem_latticeCubeSites_iff _ _).mp hd j
    change -(T:ℤ) ≤ e.2 j + (if j = e.1 then 1 else 0) ∧
      e.2 j + (if j = e.1 then 1 else 0) ≤ (T:ℤ) at coord
    change -((T+1 : ℕ):ℤ) ≤ e.2 j ∧ e.2 j ≤ ((T+1 : ℕ):ℤ)
    split at coord <;> omega

/-- Every lattice bond with at least one endpoint in the cube is an
incident-graph bond, and every incident-graph bond has such an endpoint. -/
theorem mem_range_wiredIncidentLatticeBond_iff (T : ℕ) (e : LatticeArmBond) :
    e ∈ Set.range (wiredIncidentLatticeBond T) ↔
      latticeArmGraph.src e ∈ latticeCubeSites T ∨ latticeArmGraph.dst e ∈ latticeCubeSites T := by
  constructor
  · rintro ⟨f,rfl⟩
    exact (cubeLatticeBond_incident_iff T ((wiredIncidentIntoCube T).edge f)).mp ⟨f,rfl⟩
  · intro hit
    obtain ⟨f,rfl⟩ := latticeBond_in_nextCube_of_incident T e hit
    exact (cubeLatticeBond_incident_iff T f).mpr hit

/-- Keep an interior vertex, and send every exterior vertex to the wired hub. -/
def wiredIncidentLatticeProjection (T : ℕ) (x : LatticeArmVertex) : BoundaryVertex (@incidentExterior T) :=
  if h : x ∈ latticeCubeSites T then incidentInnerVertex (Classical.choose h) else .inl ()

theorem wiredIncidentLatticeProjection_inside (T : ℕ) (x : BoxVertex T) :
    wiredIncidentLatticeProjection T (cubeLatticeVertex T x) = incidentInnerVertex x := by
  have hx : cubeLatticeVertex T x ∈ latticeCubeSites T := ⟨x,rfl⟩
  rw [wiredIncidentLatticeProjection,dite_eq_left hx]
  exact congrArg incidentInnerVertex ((cubeLatticeEmbedding T).vertex.injective
    (Classical.choose_spec hx))

theorem wiredIncidentLatticeProjection_outside (T : ℕ) {x : LatticeArmVertex}
    (hx : x ∉ latticeCubeSites T) : wiredIncidentLatticeProjection T x = .inl () := by
  rw [wiredIncidentLatticeProjection,dite_eq_right hx]

private theorem wiredIncidentLatticeProjection_incidentVertex (T : ℕ) (v : BoxVertex T ⊕ IncidentLeaf T) :
    wiredIncidentLatticeProjection T (cubeLatticeVertex (T+1) ((boxIncidentIntoNext T).vertex v)) =
      boundaryVertex incidentExterior v := by
  cases v with
  | inl v =>
    change wiredIncidentLatticeProjection T (cubeLatticeVertex (T+1) ((boxInner T).vertex v)) =
      boundaryVertex incidentExterior (.inl v)
    rw [cubeLatticeVertex_boxInner,wiredIncidentLatticeProjection_inside,
      boundaryVertex_eq_free (show ¬ incidentExterior (Sum.inl v) by simp [incidentExterior])]
    rfl
  | inr s =>
    change wiredIncidentLatticeProjection T (cubeLatticeVertex (T+1) (incidentLeafVertex s)) =
      boundaryVertex incidentExterior (.inr s)
    have outside : cubeLatticeVertex (T+1) (incidentLeafVertex s) ∉ latticeCubeSites T := by
      intro member
      have normal := (mem_latticeCubeSites_iff T _).mp member s.axis
      simp only [cubeLatticeVertex,incidentLeafVertex_val] at normal
      cases h : s.lower <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at normal <;> omega
    rw [wiredIncidentLatticeProjection_outside T outside,
      boundaryVertex_eq_wired (show incidentExterior (Sum.inr s) from trivial)]

private theorem wiredIncidentLatticeProjection_src (T : ℕ) (e : BoxBond T ⊕ IncidentLeaf T) :
    wiredIncidentLatticeProjection T (latticeArmGraph.src (wiredIncidentLatticeBond T e)) =
      (wiredIncidentGraph T).src e := by
  let i := boxIncidentIntoNext T
  let j := cubeLatticeEmbedding (T+1)
  change wiredIncidentLatticeProjection T (latticeArmGraph.src (j.edge (i.edge e))) =
    boundaryVertex incidentExterior ((boxIncidentGraph T).src e)
  rw [j.src_eq,i.src_eq]
  exact wiredIncidentLatticeProjection_incidentVertex T _

private theorem wiredIncidentLatticeProjection_dst (T : ℕ) (e : BoxBond T ⊕ IncidentLeaf T) :
    wiredIncidentLatticeProjection T (latticeArmGraph.dst (wiredIncidentLatticeBond T e)) =
      (wiredIncidentGraph T).dst e := by
  let i := boxIncidentIntoNext T
  let j := cubeLatticeEmbedding (T+1)
  change wiredIncidentLatticeProjection T (latticeArmGraph.dst (j.edge (i.edge e))) =
    boundaryVertex incidentExterior ((boxIncidentGraph T).dst e)
  rw [j.dst_eq,i.dst_eq]
  exact wiredIncidentLatticeProjection_incidentVertex T _

theorem wiredIncidentLatticeProjection_surjective (T : ℕ) :
    Function.Surjective (wiredIncidentLatticeProjection T) := by
  rintro (a | ⟨v,hv⟩)
  · cases a
    let high : LatticeArmVertex := fun _ => (T:ℤ)+1
    have outside : high ∉ latticeCubeSites T := (not_mem_latticeCubeSites_iff T high).mpr
      ⟨0,.inl (by dsimp [high]; omega)⟩
    exact ⟨high,wiredIncidentLatticeProjection_outside T outside⟩
  · cases v with
    | inl v => exact ⟨cubeLatticeVertex T v,wiredIncidentLatticeProjection_inside T v⟩
    | inr s => exact (hv trivial).elim

private theorem wiredIncidentExterior_open (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T))
    (e : LatticeArmBond) (he : latticeCubeExteriorConfiguration T e = true) :
    extendWiredIncidentConfiguration T η e = true := by
  obtain ⟨hs,hd⟩ := (latticeCubeExteriorConfiguration_open_iff T e).mp he
  simp only [extendWiredIncidentConfiguration,decide_eq_true_eq]
  exact .inl (fun h => ((mem_range_wiredIncidentLatticeBond_iff T e).mp h).elim hs hd)

private theorem latticeReach_of_wiredIncidentLatticeProjection_eq (T : ℕ)
    (η : Finset (BoxBond T ⊕ IncidentLeaf T)) {x y : LatticeArmVertex}
    (eq : wiredIncidentLatticeProjection T x = wiredIncidentLatticeProjection T y) :
    Relation.ReflTransGen (latticeOpenStep (extendWiredIncidentConfiguration T η)) x y := by
  by_cases hx : x ∈ latticeCubeSites T <;> by_cases hy : y ∈ latticeCubeSites T
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    rw [wiredIncidentLatticeProjection_inside,wiredIncidentLatticeProjection_inside] at eq
    have same : a = b := Sum.inl.inj (congrArg Subtype.val (Sum.inr.inj eq))
    rw [same]
  · obtain ⟨a,rfl⟩ := hx
    rw [wiredIncidentLatticeProjection_inside,wiredIncidentLatticeProjection_outside T hy] at eq
    cases eq
  · obtain ⟨b,rfl⟩ := hy
    rw [wiredIncidentLatticeProjection_outside T hx,wiredIncidentLatticeProjection_inside] at eq
    cases eq
  · refine Relation.ReflTransGen.mono ?_ x y (latticeCubeExterior_connected T hx hy)
    rintro u v ⟨e,he,ends⟩
    exact ⟨e,wiredIncidentExterior_open T η e he,ends⟩

private theorem reach_of_wiredIncidentLatticeOpenStep (T : ℕ)
    (η : Finset (BoxBond T ⊕ IncidentLeaf T)) {x y : LatticeArmVertex}
    (step : latticeOpenStep (extendWiredIncidentConfiguration T η) x y) :
    Reach (wiredIncidentGraph T) η (wiredIncidentLatticeProjection T x)
      (wiredIncidentLatticeProjection T y) := by
  let project := wiredIncidentLatticeProjection T
  obtain ⟨e,he,ends⟩ := step
  by_cases incident : e ∈ Set.range (wiredIncidentLatticeBond T)
  · obtain ⟨f,rfl⟩ := incident
    have openEdge := (extendWiredIncidentConfiguration_read T η f).mp he
    have src := (wiredIncidentLatticeProjection_src T f).symm
    have dst := (wiredIncidentLatticeProjection_dst T f).symm
    rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · exact .single ⟨f,openEdge,.inl ⟨src.trans (congrArg project hs),dst.trans (congrArg project hd)⟩⟩
    · exact .single ⟨f,openEdge,.inr ⟨src.trans (congrArg project hs),dst.trans (congrArg project hd)⟩⟩
  · have exterior := not_or.mp (fun h => incident ((mem_range_wiredIncidentLatticeBond_iff T e).mpr h))
    have outSrc := wiredIncidentLatticeProjection_outside T exterior.1
    have outDst := wiredIncidentLatticeProjection_outside T exterior.2
    rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · rw [← hs,← hd,outSrc,outDst]
    · rw [← hs,← hd,outSrc,outDst]

private theorem latticeReach_of_wiredIncidentReach (T : ℕ)
    (η : Finset (BoxBond T ⊕ IncidentLeaf T)) {a b : BoundaryVertex (@incidentExterior T)}
    (path : Reach (wiredIncidentGraph T) η a b) :
    ∀ x y, wiredIncidentLatticeProjection T x = a → wiredIncidentLatticeProjection T y = b →
      Relation.ReflTransGen (latticeOpenStep (extendWiredIncidentConfiguration T η)) x y := by
  let project := wiredIncidentLatticeProjection T
  induction path with
  | refl =>
    intro x y hx hy
    exact latticeReach_of_wiredIncidentLatticeProjection_eq T η (hx.trans hy.symm)
  | tail _ step ih =>
    intro x y hx hy
    obtain ⟨f,hf,ends⟩ := step
    let e := wiredIncidentLatticeBond T f
    let u := latticeArmGraph.src e
    let v := latticeArmGraph.dst e
    have openEdge : extendWiredIncidentConfiguration T η e = true :=
      (extendWiredIncidentConfiguration_read T η f).mpr hf
    have forwards : latticeOpenStep (extendWiredIncidentConfiguration T η) u v :=
      ⟨e,openEdge,.inl ⟨rfl,rfl⟩⟩
    have backwards : latticeOpenStep (extendWiredIncidentConfiguration T η) v u :=
      ⟨e,openEdge,.inr ⟨rfl,rfl⟩⟩
    have src : project u = (wiredIncidentGraph T).src f := wiredIncidentLatticeProjection_src T f
    have dst : project v = (wiredIncidentGraph T).dst f := wiredIncidentLatticeProjection_dst T f
    rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · exact ((ih x u hx (src.trans hs)).tail forwards).trans
        (latticeReach_of_wiredIncidentLatticeProjection_eq T η (dst.trans (hd.trans hy.symm)))
    · exact ((ih x v hx (dst.trans hd)).tail backwards).trans
        (latticeReach_of_wiredIncidentLatticeProjection_eq T η (src.trans (hs.trans hy.symm)))

/-- In every incident-bond configuration, opening all exterior bonds and
contracting the exterior preserves and reflects connectivity. -/
theorem latticeReach_iff_wiredIncidentReach (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T))
    (x y : LatticeArmVertex) :
    Relation.ReflTransGen (latticeOpenStep (extendWiredIncidentConfiguration T η)) x y ↔
      Reach (wiredIncidentGraph T) η (wiredIncidentLatticeProjection T x)
        (wiredIncidentLatticeProjection T y) := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact ih.trans (reach_of_wiredIncidentLatticeOpenStep T η step)
  · intro path
    exact latticeReach_of_wiredIncidentReach T η path x y rfl rfl

/-- Components of an actual lattice configuration with the exterior open. -/
def wiredLatticeComponentSetoid (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    Setoid LatticeArmVertex where
  r := Relation.ReflTransGen (latticeOpenStep (extendWiredIncidentConfiguration T η))
  iseqv := ⟨fun _ => .refl,fun h => latticeOpenReach_symm h,fun h k => h.trans k⟩

/-- The lattice and the contracted graph have equivalent open components. -/
def wiredIncidentComponentEquiv (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    Quotient (wiredLatticeComponentSetoid T η) ≃ Component (wiredIncidentGraph T) η := by
  let G := wiredIncidentGraph T
  let project := wiredIncidentLatticeProjection T
  let F : Quotient (wiredLatticeComponentSetoid T η) → Component G η :=
    Quotient.lift (fun x => componentOf G η (project x)) (by
      intro x y h
      exact (componentOf_eq_iff_reach G η _ _).mpr ((latticeReach_iff_wiredIncidentReach T η x y).mp h))
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y eq
    exact Quotient.sound ((latticeReach_iff_wiredIncidentReach T η x y).mpr
      ((componentOf_eq_iff_reach G η _ _).mp eq))
  · intro c
    refine Quot.inductionOn c ?_
    intro v
    obtain ⟨x,hx⟩ := wiredIncidentLatticeProjection_surjective T v
    exact ⟨Quotient.mk _ x,congrArg (componentOf G η) hx⟩

/-- Actual lattice components intersecting the centered cube. -/
def wiredLatticeTouchingComponents (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    Set (Quotient (wiredLatticeComponentSetoid T η)) :=
  Set.range fun x : BoxVertex T => Quotient.mk _ (cubeLatticeVertex T x)

theorem wiredIncidentComponentEquiv_image_touching (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    wiredIncidentComponentEquiv T η '' wiredLatticeTouchingComponents T η =
      wiredIncidentTouchingComponents T η := by
  have read (x : BoxVertex T) :
      wiredIncidentComponentEquiv T η (Quotient.mk _ (cubeLatticeVertex T x)) =
        componentOf (wiredIncidentGraph T) η (incidentInnerVertex x) := by
    change componentOf (wiredIncidentGraph T) η (wiredIncidentLatticeProjection T (cubeLatticeVertex T x)) = _
    rw [wiredIncidentLatticeProjection_inside]
  ext c
  constructor
  · rintro ⟨_,⟨x,rfl⟩,eq⟩
    exact ⟨x,(read x).symm.trans eq⟩
  · rintro ⟨x,rfl⟩
    exact ⟨Quotient.mk _ (cubeLatticeVertex T x),⟨x,rfl⟩,read x⟩

/-- The FK weight already used for the weak limit counts exactly the
clusters of the full-lattice configuration that intersect the cube. -/
theorem wiredIncidentTouchingWeight_eq_lattice (T : ℕ) (p : ℝ)
    (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    wiredIncidentTouchingWeight T p η =
      (2 : ℝ)^(wiredLatticeTouchingComponents T η).ncard * ∏ e, bondFactor (fun _ => p) η e := by
  unfold wiredIncidentTouchingWeight
  rw [← wiredIncidentComponentEquiv_image_touching,
    Set.ncard_image_of_injective _ (wiredIncidentComponentEquiv T η).injective]

/-- The finite sampling law is the normalized FK weight computed from the
actual open lattice configuration and counting exactly the touching clusters. -/
theorem wiredIncidentTouchingMass_eq_latticeNormalized (T : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    wiredIncidentTouchingMass T p η =
      ((2 : ℝ)^(wiredLatticeTouchingComponents T η).ncard * ∏ e, bondFactor (fun _ => p) η e) /
        ∑ ω, (2 : ℝ)^(wiredLatticeTouchingComponents T ω).ncard * ∏ e, bondFactor (fun _ => p) ω e := by
  rw [wiredIncidentTouchingMass_eq_normalizedWeight T hp]
  simp only [wiredIncidentTouchingWeight_eq_lattice]

private theorem allClosed_not_mem_latticeOriginPercolates :
    (fun _ : LatticeArmBond => false) ∉ latticeOriginPercolates := by
  rw [latticeOriginPercolates_eq_unboundedCluster]
  intro percolates
  obtain ⟨v,far,path⟩ := percolates 0
  have zero : v = 0 := by
    induction path with
    | refl => rfl
    | tail _ step _ =>
      obtain ⟨_,contradiction,_⟩ := step
      cases contradiction
  obtain ⟨j,hj⟩ := far
  rw [zero] at hj
  norm_num at hj

private theorem allOpen_mem_latticeOriginPercolates :
    (fun _ : LatticeArmBond => true) ∈ latticeOriginPercolates := by
  rw [latticeOriginPercolates_eq_unboundedCluster]
  let point (n : ℕ) : LatticeArmVertex := fun j => if j = (0 : Axis) then (n:ℤ) else 0
  have reach (n : ℕ) : Relation.ReflTransGen (latticeOpenStep (fun _ => true)) 0 (point n) := by
    induction n with
    | zero =>
      have origin : point 0 = 0 := by funext j; simp [point]
      rw [origin]
    | succ n ih =>
      refine ih.tail ⟨((0:Axis),point n),rfl,.inl ⟨rfl,?_⟩⟩
      funext j
      by_cases hj : j = (0:Axis) <;> simp [latticeArmGraph,point,hj,Nat.cast_succ]
  intro n
  exact ⟨point (n+1),⟨0,.inl (by simp [point])⟩,reach (n+1)⟩

theorem wiredInfiniteLaw_originPercolates_zero :
    (wiredInfiniteLaw 0 : Measure LatticeArmConfiguration) latticeOriginPercolates = 0 := by
  have measurable : MeasurableSet latticeOriginPercolates :=
    MeasurableSet.iInter fun r => measurableSet_latticeCubeArmEvent (r+1)
  have law : wiredInfiniteLaw 0 = diracProba (fun _ : LatticeArmBond => false) := by
    rw [wiredInfiniteLaw,dite_eq_right (by norm_num : ¬ (0 < (0:ℝ) ∧ (0:ℝ) < 1))]
    congr 1
    funext _
    norm_num
  rw [law,diracProba_toMeasure_apply' _ measurable]
  simp only [Set.indicator_of_notMem allClosed_not_mem_latticeOriginPercolates]

theorem wiredInfiniteLaw_originPercolates_one :
    (wiredInfiniteLaw 1 : Measure LatticeArmConfiguration) latticeOriginPercolates = 1 := by
  have law : wiredInfiniteLaw 1 = diracProba (fun _ : LatticeArmBond => true) := by
    rw [wiredInfiniteLaw,dite_eq_right (by norm_num : ¬ (0 < (1:ℝ) ∧ (1:ℝ) < 1))]
    congr 1
    funext _
    norm_num
  rw [law]
  exact diracProba_toMeasure_apply_of_mem allOpen_mem_latticeOriginPercolates

/-- The finite-cube critical value equals the infimum of parameters on
the closed physical interval with positive infinite-volume percolation. -/
theorem wiredCubeCriticalProbability_eq_sInf_wiredInfinitePercolation :
    wiredCubeCriticalProbability = sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧
      0 < ((wiredInfiniteLaw p : Measure LatticeArmConfiguration) latticeOriginPercolates).toReal} := by
  rw [← wiredInfiniteCriticalProbability_eq_wiredCubeCriticalProbability]
  unfold wiredInfiniteCriticalProbability wiredWeakCriticalProbability
  congr 1
  ext p
  simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,Set.mem_Ioo,Set.mem_Icc]
  constructor
  · rintro (rfl | ⟨hp,positive⟩)
    · exact ⟨⟨zero_le_one,le_rfl⟩,by simp [wiredInfiniteLaw_originPercolates_one]⟩
    · exact ⟨⟨hp.1.le,hp.2.le⟩,positive⟩
  · rintro ⟨hp,positive⟩
    by_cases one : p = 1
    · exact .inl one
    have nonzero : p ≠ 0 := by
      rintro rfl
      simp [wiredInfiniteLaw_originPercolates_zero] at positive
    exact .inr ⟨⟨lt_of_le_of_ne hp.1 nonzero.symm,lt_of_le_of_ne hp.2 one⟩,positive⟩

end
end PaperA.Ising.FreeLatticeBox

end
end FKWiredIncidentGeometry
-/
-- P1 END PaperA.FKWiredIncidentGeometry

-- P1 SOURCE PaperA.FKWiredIncidentTouching block
/-
module

public import PaperA.FKWiredInfiniteLaw
public import PaperA.FKFreeBoxIncidentLaw
public import PaperA.FKPairedHaloConditioning
public import PaperA.RelayFKExteriorEvent
public import PaperA.RelayFKFiniteEnergy

section FKWiredIncidentLaw

/-! The wired cube has the same marginal on incident bonds as the graph
with only those bonds and a single wired exterior vertex. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped Classical BigOperators

variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
variable {G : Graph V E} {H : Graph W F}

/-- Marginalizing exterior loops leaves the FK law on retained edges unchanged. -/
theorem graphEvent_restrict_eq_of_exterior_loops (i : G.Embedding H) {p : F → ℝ}
    (hp : ∀ f, 0 < p f ∧ p f < 1) (loops : ∀ f ∉ Set.range i.edge, H.src f = H.dst f)
    (B : Finset E → Prop) :
    graphEvent H p (B ∘ i.restrict) = graphEvent G (p ∘ i.edge) B := by
  let exterior := (Finset.univ : Finset (Finset F)).filter
    (fun ξ => ∀ f ∈ ξ, f ∉ Set.range i.edge)
  have by_fiber (A : Finset F → Prop) : graphEvent H p A =
      ∑ ξ ∈ exterior, graphEvent H p (fun ω => i.agreesOutside ξ ω ∧ A ω) := by
    unfold graphEvent
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    have member : i.outsideMask ω ∈ exterior := by
      simp only [exterior,Finset.mem_filter,Finset.mem_univ,true_and]
      exact fun _ hf => (Finset.mem_filter.mp hf).2
    have read (ξ : Finset F) (hξ : ξ ∈ exterior) :
        i.agreesOutside ξ ω ↔ i.outsideMask ω = ξ :=
      i.agreesOutside_outsideMask_iff ξ ω (Finset.mem_filter.mp hξ).2
    calc
      _ = ∑ ξ ∈ exterior, if i.outsideMask ω = ξ ∧ A ω then graphLaw H p ω else 0 := by
        by_cases h : A ω
        · simp only [h,and_true,ite_true,Finset.sum_ite_eq,member]
        · simp [h]
      _ = _ := Finset.sum_congr rfl fun ξ hξ => by
        simp only [read ξ hξ]
  have total : ∑ ξ ∈ exterior, graphEvent H p (i.agreesOutside ξ) = 1 := by
    simpa only [and_true,graphEvent,ite_true,
      graphLaw_sum H (fun f => ⟨(hp f).1.le,(hp f).2.le⟩)] using (by_fiber (fun _ => True)).symm
  calc
    _ = ∑ ξ ∈ exterior, graphEvent H p (fun ω => i.agreesOutside ξ ω ∧ (B ∘ i.restrict) ω) :=
      by_fiber (B ∘ i.restrict)
    _ = ∑ ξ ∈ exterior, graphEvent H p (i.agreesOutside ξ) * graphEvent G (p ∘ i.edge) B := by
      apply Finset.sum_congr rfl
      intro ξ _
      rw [graphEvent_exterior_factor i hp,graphEvent_pinned_eq_of_exterior_loops i p ξ loops B]
    _ = _ := by rw [← Finset.sum_mul,total,one_mul]

end
end PaperA.FK

namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators Topology ENNReal
open Filter MeasureTheory PaperA.Cubical PaperA.FK PaperA.Ising.Xi

theorem mem_boxInner_range_iff {T : ℕ} (u : BoxVertex (T+1)) :
    u ∈ Set.range (boxInner T).vertex ↔ ¬ wiredCubeBoundary (T+1) u := by
  rw [not_mem_boxOuterBoundary_iff]
  constructor
  · rintro ⟨v,rfl⟩ j
    rw [boxInner_val]
    have := (v j).isLt
    omega
  · intro h
    let v : BoxVertex T := fun j => ⟨(u j).val-1,by have := (h j).2; omega⟩
    refine ⟨v,?_⟩
    funext j
    apply Fin.ext
    rw [boxInner_val]
    change (u j).val-1+1 = (u j).val
    have := (h j).1
    omega

/-- The exterior vertices of the incident graph are its leaves. -/
def incidentExterior {T : ℕ} : BoxVertex T ⊕ IncidentLeaf T → Prop
  | .inl _ => False
  | .inr _ => True

/-- The incident-bond graph with all exterior neighbors wired together. -/
def wiredIncidentGraph (T : ℕ) :=
  (boxIncidentGraph T).collapseBoundary incidentExterior

/-- Collapsing the two exterior vertex sets preserves the incident edge labels. -/
def wiredIncidentIntoCube (T : ℕ) : (wiredIncidentGraph T).Embedding (wiredCubeGraph (T+1)) :=
  (boxIncidentIntoNext T).collapseBoundary incidentExterior (wiredCubeBoundary (T+1)) (by
    intro v
    cases v with
    | inl v =>
      change wiredCubeBoundary (T+1) ((boxInner T).vertex v) ↔ False
      exact iff_false_intro ((mem_boxInner_range_iff _).mp ⟨v,rfl⟩)
    | inr x =>
      change wiredCubeBoundary (T+1) (incidentLeafVertex x) ↔ True
      apply iff_true_intro
      simp only [wiredCubeBoundary,boxOuterBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨x.axis,?_⟩
      rw [incidentLeafVertex_val,ite_eq_left rfl]
      cases x.lower <;> simp)

theorem wiredIncidentIntoCube_exterior_loops (T : ℕ) (e : BoxBond (T+1))
    (outside : e ∉ Set.range (wiredIncidentIntoCube T).edge) :
    (wiredCubeGraph (T+1)).src e = (wiredCubeGraph (T+1)).dst e := by
  have notIncident : e ∉ Set.range (boxIncidentIntoNext T).edge := outside
  rw [mem_boxIncident_range_iff,not_or,mem_boxInner_range_iff,mem_boxInner_range_iff,
    not_not,not_not] at notIncident
  change boundaryVertex (wiredCubeBoundary (T+1)) ((boxGraph (T+1)).src e) =
    boundaryVertex (wiredCubeBoundary (T+1)) ((boxGraph (T+1)).dst e)
  rw [boundaryVertex_eq_wired notIncident.1,boundaryVertex_eq_wired notIncident.2]

/-- The two finite wired laws assign the same probability to every
event on the edges that meet the inner cube. -/
theorem graphEvent_wiredIncident_eq_cube (T : ℕ) {p : ℝ} (hp : 0 < p ∧ p < 1)
    (B : Finset (BoxBond T ⊕ IncidentLeaf T) → Prop) :
    graphEvent (wiredIncidentGraph T) (fun _ => p) B =
      graphEvent (wiredCubeGraph (T+1)) (fun _ => p) (B ∘ (wiredIncidentIntoCube T).restrict) :=
  (graphEvent_restrict_eq_of_exterior_loops (wiredIncidentIntoCube T) (fun _ => hp)
    (wiredIncidentIntoCube_exterior_loops T) B).symm

end
end PaperA.Ising.FreeLatticeBox

end
end FKWiredIncidentLaw

section FKWiredIncidentLimit

/-! The incident-edge exhaustion with open exterior bonds converges to
the same infinite wired law as the enlarged cubes with closed exteriors. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators Topology ENNReal
open Filter MeasureTheory PaperA.Cubical PaperA.FK PaperA.FiniteBadEvents

/-- The lattice label of an edge meeting the cube of radius `T`. -/
def wiredIncidentLatticeBond (T : ℕ) (e : BoxBond T ⊕ IncidentLeaf T) : LatticeArmBond :=
  cubeLatticeBond (T+1) ((wiredIncidentIntoCube T).edge e)

theorem wiredIncidentLatticeBond_inside (T : ℕ) (e : BoxBond T) :
    wiredIncidentLatticeBond T (.inl e) = cubeLatticeBond T e := by
  apply Prod.ext
  · rfl
  · funext j
    change (((e.val.2 j).val+1 : ℕ) : ℤ)-((T+1 : ℕ) : ℤ) =
      ((e.val.2 j).val : ℤ)-(T:ℤ)
    omega

def wiredIncidentLatticeEdges (T : ℕ) : (BoxBond T ⊕ IncidentLeaf T) ↪ LatticeArmBond :=
  ⟨wiredIncidentLatticeBond T, (cubeLatticeBond_injective _).comp (wiredIncidentIntoCube T).edge.injective⟩

/-- Read the incident edges from the finite sample and set the exterior open. -/
def extendWiredIncidentConfiguration (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    LatticeArmConfiguration :=
  fun b => decide (b ∉ Set.range (wiredIncidentLatticeBond T) ∨ b ∈ η.map (wiredIncidentLatticeEdges T))

theorem extendWiredIncidentConfiguration_read (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T))
    (e : BoxBond T ⊕ IncidentLeaf T) :
    extendWiredIncidentConfiguration T η (wiredIncidentLatticeBond T e) = true ↔ e ∈ η := by
  have member : wiredIncidentLatticeBond T e ∈ Set.range (wiredIncidentLatticeBond T) := ⟨e,rfl⟩
  simp only [extendWiredIncidentConfiguration,decide_eq_true_eq,member,not_true_eq_false,false_or]
  exact Finset.mem_map' (wiredIncidentLatticeEdges T)

/-- A finite law on incident configurations, extended to the full lattice. -/
def incidentMeasureFromMass (T : ℕ) (mass : Finset (BoxBond T ⊕ IncidentLeaf T) → ℝ) :
    Measure LatticeArmConfiguration :=
  Measure.sum fun η => ENNReal.ofReal (mass η) • Measure.dirac (extendWiredIncidentConfiguration T η)

theorem incidentMeasureFromMass_apply (T : ℕ) (mass : Finset (BoxBond T ⊕ IncidentLeaf T) → ℝ)
    (nonneg : ∀ η, 0 ≤ mass η) {S : Set LatticeArmConfiguration} (hS : MeasurableSet S) :
    incidentMeasureFromMass T mass S =
      ENNReal.ofReal (eventMass mass (fun η => extendWiredIncidentConfiguration T η ∈ S)) := by
  rw [incidentMeasureFromMass,Measure.sum_apply _ hS,tsum_fintype]
  unfold eventMass
  rw [ENNReal.ofReal_sum_of_nonneg (fun η _ => ite_nonneg (nonneg η) le_rfl)]
  apply Finset.sum_congr rfl
  intro η _
  rw [smul_apply,Measure.dirac_apply' _ hS]
  by_cases h : extendWiredIncidentConfiguration T η ∈ S <;> simp [h]

def incidentProbabilityFromMass (T : ℕ) (mass : Finset (BoxBond T ⊕ IncidentLeaf T) → ℝ)
    (nonneg : ∀ η, 0 ≤ mass η) (normalized : ∑ η, mass η = 1) :
    ProbabilityMeasure LatticeArmConfiguration :=
  ⟨incidentMeasureFromMass T mass,⟨by
    rw [incidentMeasureFromMass_apply T mass nonneg MeasurableSet.univ]
    simp only [eventMass,Set.mem_univ,ite_true,normalized,ENNReal.ofReal_one]⟩⟩

/-- The wired incident law, extended by fixing all exterior bonds open. -/
def wiredIncidentProbability (T : ℕ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    ProbabilityMeasure LatticeArmConfiguration :=
  incidentProbabilityFromMass T (graphLaw (wiredIncidentGraph T) (fun _ => p))
    (graphLaw_nonneg _ (fun _ => hp)) (graphLaw_sum _ (fun _ => hp))

theorem wiredIncidentProbability_openBondCylinder_eq_cube (T : ℕ) {p : ℝ} (hp : 0 < p ∧ p < 1)
    (S : Finset LatticeArmBond) (support : ∀ b ∈ S, b ∈ Set.range (wiredIncidentLatticeBond T)) :
    (wiredIncidentProbability T p ⟨hp.1.le,hp.2.le⟩ : Measure LatticeArmConfiguration) (openBondCylinder S) =
      wiredCubeMeasure (T+1) p (openBondCylinder S) := by
  let C := openBondCylinder S
  let i := wiredIncidentIntoCube T
  let A (η : Finset (BoxBond T ⊕ IncidentLeaf T)) := extendWiredIncidentConfiguration T η ∈ C
  have measurableC : MeasurableSet C := (isClopen_openBondCylinder S).2.measurableSet
  have read (ω : Finset (BoxBond (T+1))) : A (i.restrict ω) ↔ extendWiredCubeConfiguration (T+1) ω ∈ C := by
    have same (b : LatticeArmBond) (hb : b ∈ S) :
        extendWiredIncidentConfiguration T (i.restrict ω) b = true ↔
          extendWiredCubeConfiguration (T+1) ω b = true := by
      obtain ⟨e,rfl⟩ := support b hb
      rw [extendWiredIncidentConfiguration_read,i.mem_restrict]
      change i.edge e ∈ ω ↔ decide (cubeLatticeBond (T+1) (i.edge e) ∈
        ω.map ⟨cubeLatticeBond (T+1),cubeLatticeBond_injective (T+1)⟩) = true
      rw [decide_eq_true_eq]
      exact (Finset.mem_map' ⟨cubeLatticeBond (T+1),cubeLatticeBond_injective (T+1)⟩).symm
    exact ⟨fun h b hb => (same _ hb).mp (h b hb),fun h b hb => (same _ hb).mpr (h b hb)⟩
  change incidentMeasureFromMass T _ C = wiredCubeMeasure (T+1) p C
  rw [incidentMeasureFromMass_apply T _ (graphLaw_nonneg _ (fun _ => ⟨hp.1.le,hp.2.le⟩)) measurableC]
  change ENNReal.ofReal (graphEvent (wiredIncidentGraph T) (fun _ => p) A) = _
  rw [graphEvent_wiredIncident_eq_cube T hp A,wiredCubeMeasure_apply _ _ measurableC]
  unfold graphEvent
  rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ =>
    ite_nonneg (graphLaw_nonneg _ (fun _ => ⟨hp.1.le,hp.2.le⟩) ω) le_rfl)]
  apply Finset.sum_congr rfl
  intro ω _
  change ENNReal.ofReal (if A (i.restrict ω) then _ else _) = _
  rw [show A (i.restrict ω) = (extendWiredCubeConfiguration (T+1) ω ∈ C) from propext (read ω)]
  split <;> simp

/-- The finite probability law on actual lattice configurations converges
with the exterior-open incident-edge convention. -/
theorem tendsto_wiredIncidentProbability {p : ℝ} (hp : 0 < p ∧ p < 1) :
    Tendsto (fun n : ℕ => wiredIncidentProbability (n+1) p ⟨hp.1.le,hp.2.le⟩) atTop
      (𝓝 (wiredInfiniteLaw p)) := by
  apply tendsto_probability_of_openBondCylinder
  intro S
  let C := openBondCylinder S
  have clopen : IsClopen C := isClopen_openBondCylinder S
  have frontier_zero : (wiredInfiniteLaw p : Measure LatticeArmConfiguration) (frontier C) = 0 := by
    rw [isClopen_iff_frontier_eq_empty.mp clopen,measure_empty]
  have weak := (tendsto_wiredInfiniteLaw hp).comp (tendsto_add_atTop_nat 1)
  have limit := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak frontier_zero
  refine limit.congr' ?_
  filter_upwards [eventually_latticeBonds_mem_cube S] with n hn
  have support : ∀ b ∈ S, b ∈ Set.range (wiredIncidentLatticeBond (n+1)) := by
    intro b hb
    obtain ⟨e,rfl⟩ := hn b hb
    exact ⟨.inl e,wiredIncidentLatticeBond_inside _ e⟩
  exact (wiredIncidentProbability_openBondCylinder_eq_cube (n+1) hp S support).symm

end
end PaperA.Ising.FreeLatticeBox

end
end FKWiredIncidentLimit

section FKWiredIncidentTouching

/-! Counting only clusters that meet the cube omits the wired hub exactly
when no boundary spoke is open. The mass of this exceptional event vanishes. -/

@[expose] public section
namespace PaperA.FK

noncomputable section
open scoped Classical BigOperators
open PaperA.FiniteBadEvents

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Inserting one marked edge into the all-closed event gives disjoint images,
one for each possible marked edge. -/
theorem graphEvent_allClosed_mul_card_le (G : Graph V E) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (S : Finset E) :
    (S.card : ℝ) * (p * graphEvent G (fun _ => p) (fun ω => ∀ e ∈ S, e ∉ ω)) ≤ 2-p := by
  let g := graphLaw G (fun _ => p)
  let none := (Finset.univ : Finset (Finset E)).filter (fun ω => ∀ e ∈ S, e ∉ ω)
  let one (e : E) := none.image (insert e)
  have mass : (∑ ω ∈ none, g ω) = graphEvent G (fun _ => p) (fun ω => ∀ e ∈ S, e ∉ ω) := by
    unfold graphEvent
    dsimp only [none]
    rw [Finset.sum_filter]
    all_goals
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : ∀ e ∈ S, e ∉ ω <;> simp [g,h]
  have absent (ω : Finset E) (hw : ω ∈ none) (e : E) (he : e ∈ S) : e ∉ ω :=
    (Finset.mem_filter.mp hw).2 e he
  have pair (e : E) (he : e ∈ S) : p * (∑ ω ∈ none, g ω) ≤ (2-p) * ∑ ω ∈ one e, g ω := by
    rw [show (∑ ω ∈ one e, g ω) = ∑ ω ∈ none, g (insert e ω) by
      apply Finset.sum_image
      intro a ha b hb eq
      simpa only [Finset.erase_insert (absent a ha e he),Finset.erase_insert (absent b hb e he)]
        using congrArg (fun w : Finset E => w.erase e) eq]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω hw
    have lower := graphLaw_insert_lower G (fun _ => hp) e ω (absent ω hw e he)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (graphLaw_nonneg G (fun _ => hp) _)) hp.1).trans lower
  have disjoint : Set.PairwiseDisjoint (↑S : Set E) one := by
    intro e he f hf different
    apply Finset.disjoint_left.mpr
    intro ω hw hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp hz
    have member : f ∈ insert e a := eq ▸ Finset.mem_insert_self f b
    rw [Finset.mem_insert] at member
    exact member.elim (fun h => different h.symm) (absent a ha f hf)
  have total : (∑ e ∈ S, ∑ ω ∈ one e, g ω) ≤ 1 := by
    rw [← Finset.sum_biUnion disjoint,← graphLaw_sum G (fun _ => hp)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ =>
      graphLaw_nonneg G (fun _ => hp) ω)
  have sum_pair := Finset.sum_le_sum (s:=S) pair
  simp only [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mass] at sum_pair
  rw [← mul_left_comm p (S.card : ℝ)]
  exact sum_pair.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left total (show 0 ≤ 2-p by linarith [hp.2]))

end
end PaperA.FK

namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators Topology ENNReal
open Filter MeasureTheory PaperA.Cubical PaperA.FK PaperA.FiniteBadEvents

/-- No open bond connects the inner cube to the wired exterior. -/
def wiredIncidentNoContact (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) : Prop :=
  ∀ s : IncidentLeaf T, Sum.inr s ∉ η

def incidentInnerVertex {T : ℕ} (x : BoxVertex T) :
    BoundaryVertex (@incidentExterior T) :=
  .inr ⟨.inl x,by simp [incidentExterior]⟩

/-- Components meeting at least one vertex of the inner cube. -/
def wiredIncidentTouchingComponents (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    Set (Component (wiredIncidentGraph T) η) :=
  Set.range fun x : BoxVertex T => componentOf (wiredIncidentGraph T) η (incidentInnerVertex x)

private theorem wiredIncidentHub_mem_iff (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    componentOf (wiredIncidentGraph T) η (.inl ()) ∈ wiredIncidentTouchingComponents T η ↔
      ¬ wiredIncidentNoContact T η := by
  let G := wiredIncidentGraph T
  constructor
  · rintro ⟨x,eq⟩ closed
    let isHub : BoundaryVertex (@incidentExterior T) → Bool := Sum.elim (fun _ => true) (fun _ => false)
    let read : Component G η → Bool := Quot.lift isHub (by
      rintro _ _ ⟨e,he,rfl,rfl⟩
      cases e with
      | inl e =>
        simp [isHub,G,wiredIncidentGraph,Graph.collapseBoundary,boxIncidentGraph,
          Graph.attachLeaves,boundaryVertex,incidentExterior]
      | inr s => exact (closed s he).elim)
    have bad : false = true := congrArg read eq
    cases bad
  · intro hn
    obtain ⟨s,hs⟩ : ∃ s : IncidentLeaf T, Sum.inr s ∈ η := by
      simpa only [wiredIncidentNoContact,not_forall,not_not] using hn
    refine ⟨s.inside,?_⟩
    have src : G.src (.inr s) = if s.lower then .inl () else incidentInnerVertex s.inside := by
      cases h : s.lower <;> simp [G,wiredIncidentGraph,Graph.collapseBoundary,boxIncidentGraph,
        Graph.attachLeaves,h,incidentInnerVertex,boundaryVertex,incidentExterior] <;> rfl
    have dst : G.dst (.inr s) = if s.lower then incidentInnerVertex s.inside else .inl () := by
      cases h : s.lower <;> simp [G,wiredIncidentGraph,Graph.collapseBoundary,boxIncidentGraph,
        Graph.attachLeaves,h,incidentInnerVertex,boundaryVertex,incidentExterior] <;> rfl
    have edge := componentOf_edge G hs
    rw [src,dst] at edge
    cases h : s.lower
    · simpa [h] using edge
    · simpa [h] using edge.symm

/-- The exterior contributes one extra component exactly on the no-contact event. -/
theorem wiredIncident_clusters_eq_touching_add (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    clusters (wiredIncidentGraph T) η = (wiredIncidentTouchingComponents T η).ncard +
      if wiredIncidentNoContact T η then 1 else 0 := by
  let U := wiredIncidentTouchingComponents T η
  let hub := componentOf (wiredIncidentGraph T) η (.inl ())
  have univ : (Set.univ : Set (Component (wiredIncidentGraph T) η)) = insert hub U := by
    refine Set.eq_univ_of_forall (fun c => ?_) |>.symm
    refine Quot.inductionOn c ?_
    rintro (a | ⟨v,hv⟩)
    · cases a
      exact Set.mem_insert _ _
    · cases v with
      | inl x => exact Set.mem_insert_of_mem _ ⟨x,rfl⟩
      | inr s => exact (hv trivial).elim
  rw [clusters,← Set.ncard_univ,univ]
  by_cases h : wiredIncidentNoContact T η
  · rw [Set.ncard_insert_of_notMem (fun hm => (wiredIncidentHub_mem_iff T η).mp hm h),ite_eq_left h]
  · rw [Set.ncard_insert_of_mem ((wiredIncidentHub_mem_iff T η).mpr h),ite_eq_right h,add_zero]

private def incidentFaceSpokes (T : ℕ) : Fin (2*T+1) ↪ (BoxBond T ⊕ IncidentLeaf T) where
  toFun j := .inr ⟨0,true,Function.update (fun _ => 0) 1 j,by simp⟩
  inj' := by
    intro a b eq
    have e := congrArg (fun s : IncidentLeaf T => s.inside 1) (Sum.inr.inj eq)
    simpa only [Function.update_self] using e

/-- A line of distinct boundary spokes suffices to make the probability
that the exterior misses the inner cube vanish. -/
theorem wiredIncident_noContact_le (T : ℕ) {p : ℝ} (hp : 0 < p ∧ p < 1) :
    graphEvent (wiredIncidentGraph T) (fun _ => p) (wiredIncidentNoContact T) ≤
      ((2-p)/p) / ((2*T+1 : ℕ) : ℝ) := by
  let G := wiredIncidentGraph T
  let S := (Finset.univ : Finset (Fin (2*T+1))).map (incidentFaceSpokes T)
  have card : S.card = 2*T+1 := by simp [S]
  have mono : graphEvent G (fun _ => p) (wiredIncidentNoContact T) ≤
      graphEvent G (fun _ => p) (fun ω => ∀ e ∈ S, e ∉ ω) := by
    apply graphEvent_mono_event G (fun _ => ⟨hp.1.le,hp.2.le⟩)
    intro ω hw e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp he
    exact hw _
  have bound := graphEvent_allClosed_mul_card_le G ⟨hp.1.le,hp.2.le⟩ S
  have size_pos : (0 : ℝ) < ((2*T+1 : ℕ) : ℝ) := by positivity
  rw [card] at bound
  apply (le_div_iff₀ size_pos).mpr
  apply (le_div_iff₀ hp.1).mpr
  calc
    _ = ((2*T+1 : ℕ) : ℝ) * (p * graphEvent G (fun _ => p) (wiredIncidentNoContact T)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mono hp.1.le) size_pos.le).trans bound

def wiredIncidentContactFactor (T : ℕ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) : ℝ :=
  if wiredIncidentNoContact T η then 1/2 else 1

def wiredIncidentTouchingUnnormalized (T : ℕ) (p : ℝ)
    (η : Finset (BoxBond T ⊕ IncidentLeaf T)) : ℝ :=
  graphLaw (wiredIncidentGraph T) (fun _ => p) η * wiredIncidentContactFactor T η

private theorem wiredIncidentTouchingUnnormalized_nonneg (T : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (η) :
    0 ≤ wiredIncidentTouchingUnnormalized T p η :=
  mul_nonneg (graphLaw_nonneg _ (fun _ => hp) _) (by unfold wiredIncidentContactFactor; split <;> norm_num)

private theorem wiredIncidentTouchingUnnormalized_event (T : ℕ) (p : ℝ)
    (A : Finset (BoxBond T ⊕ IncidentLeaf T) → Prop) :
    eventMass (wiredIncidentTouchingUnnormalized T p) A =
      graphEvent (wiredIncidentGraph T) (fun _ => p) A -
        graphEvent (wiredIncidentGraph T) (fun _ => p) (fun η => A η ∧ wiredIncidentNoContact T η)/2 := by
  unfold eventMass graphEvent
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro η _
  by_cases a : A η
  · by_cases closed : wiredIncidentNoContact T η
    · simp [wiredIncidentTouchingUnnormalized,wiredIncidentContactFactor,a,closed]
      ring
    · simp [wiredIncidentTouchingUnnormalized,wiredIncidentContactFactor,a,closed]
  · simp [a]

private theorem wiredIncidentTouchingUnnormalized_sum (T : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    (∑ η, wiredIncidentTouchingUnnormalized T p η) =
      1 - graphEvent (wiredIncidentGraph T) (fun _ => p) (wiredIncidentNoContact T)/2 := by
  simpa only [eventMass,true_and,ite_true,graphEvent,graphLaw_sum _ (fun _ => hp)]
    using wiredIncidentTouchingUnnormalized_event T p (fun _ => True)

private theorem wiredIncidentTouchingUnnormalized_sum_pos (T : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    0 < ∑ η, wiredIncidentTouchingUnnormalized T p η := by
  rw [wiredIncidentTouchingUnnormalized_sum T hp]
  let G := wiredIncidentGraph T
  have upper : graphEvent G (fun _ => p) (wiredIncidentNoContact T) ≤ 1 := calc
    _ ≤ graphEvent G (fun _ => p) (fun _ => True) :=
      graphEvent_mono_event G (fun _ => hp) (fun _ _ => trivial)
    _ = _ := by simp only [graphEvent,ite_true,graphLaw_sum _ (fun _ => hp)]
  linarith

/-- The incident-edge weight with the exponent counting only components
that intersect the inner cube. -/
def wiredIncidentTouchingWeight (T : ℕ) (p : ℝ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) : ℝ :=
  (2 : ℝ)^(wiredIncidentTouchingComponents T η).ncard * ∏ e, bondFactor (fun _ => p) η e

private theorem wiredIncidentTouchingUnnormalized_eq (T : ℕ) (p : ℝ)
    (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    wiredIncidentTouchingUnnormalized T p η =
      wiredIncidentTouchingWeight T p η / partition (wiredIncidentGraph T) (fun _ => p) := by
  unfold wiredIncidentTouchingUnnormalized wiredIncidentTouchingWeight graphLaw weight
  rw [wiredIncident_clusters_eq_touching_add T η]
  by_cases h : wiredIncidentNoContact T η
  · simp only [wiredIncidentContactFactor,ite_eq_left h,pow_succ]
    ring
  · simp only [wiredIncidentContactFactor,ite_eq_right h,add_zero,mul_one]

/-- The normalized law with only inner-cube components counted. -/
def wiredIncidentTouchingMass (T : ℕ) (p : ℝ) (η : Finset (BoxBond T ⊕ IncidentLeaf T)) : ℝ :=
  wiredIncidentTouchingUnnormalized T p η / ∑ ω, wiredIncidentTouchingUnnormalized T p ω

theorem wiredIncidentTouchingMass_eq_normalizedWeight (T : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (η : Finset (BoxBond T ⊕ IncidentLeaf T)) :
    wiredIncidentTouchingMass T p η =
      wiredIncidentTouchingWeight T p η / ∑ ω, wiredIncidentTouchingWeight T p ω := by
  simp_rw [wiredIncidentTouchingMass,wiredIncidentTouchingUnnormalized_eq,← Finset.sum_div]
  exact div_div_div_cancel_right₀ (partition_pos (wiredIncidentGraph T) (fun _ => hp)).ne' _ _

theorem wiredIncidentTouchingMass_nonneg (T : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (η) :
    0 ≤ wiredIncidentTouchingMass T p η :=
  div_nonneg (wiredIncidentTouchingUnnormalized_nonneg T hp η)
    (wiredIncidentTouchingUnnormalized_sum_pos T hp).le

theorem wiredIncidentTouchingMass_sum (T : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    ∑ η, wiredIncidentTouchingMass T p η = 1 := by
  simp only [wiredIncidentTouchingMass,← Finset.sum_div,
    div_self (wiredIncidentTouchingUnnormalized_sum_pos T hp).ne']

def wiredIncidentTouchingProbability (T : ℕ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    ProbabilityMeasure LatticeArmConfiguration :=
  incidentProbabilityFromMass T (wiredIncidentTouchingMass T p)
    (wiredIncidentTouchingMass_nonneg T hp) (wiredIncidentTouchingMass_sum T hp)

/-- Omitting the isolated exterior cluster changes any finite event
probability by at most the probability that the exterior is isolated. -/
theorem abs_wiredIncidentTouching_event_sub_le (T : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (A : Finset (BoxBond T ⊕ IncidentLeaf T) → Prop) :
    |eventMass (wiredIncidentTouchingMass T p) A - graphEvent (wiredIncidentGraph T) (fun _ => p) A| ≤
      graphEvent (wiredIncidentGraph T) (fun _ => p) (wiredIncidentNoContact T) := by
  let g := graphLaw (wiredIncidentGraph T) (fun _ => p)
  let B := wiredIncidentNoContact T
  let a := eventMass g A
  let b := eventMass g B
  let ab := eventMass g (fun η => A η ∧ B η)
  have nonneg (D : Finset (BoxBond T ⊕ IncidentLeaf T) → Prop) : 0 ≤ eventMass g D :=
    Finset.sum_nonneg fun η _ => ite_nonneg (graphLaw_nonneg (wiredIncidentGraph T) (fun _ => hp) η) le_rfl
  have upper (D : Finset (BoxBond T ⊕ IncidentLeaf T) → Prop) : eventMass g D ≤ 1 := by
    have := eventMass_mono (fun η => graphLaw_nonneg (wiredIncidentGraph T) (fun _ => hp) η)
      (A := D) (B := fun _ => True) (fun _ _ => trivial)
    simpa only [g,eventMass,ite_true,graphLaw_sum _ (fun _ => hp)] using this
  have ab_le : ab ≤ b :=
    eventMass_mono (fun η => graphLaw_nonneg (wiredIncidentGraph T) (fun _ => hp) η) (fun _ h => h.2)
  have prod_ge : 0 ≤ b*a := mul_nonneg (nonneg B) (nonneg A)
  have prod_le : b*a ≤ b := mul_le_of_le_one_right (nonneg B) (upper A)
  have numerator : |b*a-ab| ≤ b := by
    have := nonneg (fun η => A η ∧ B η)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have positive : 0 < 2-b := by linarith [upper B]
  have scale : 0 < 1-b/2 := by linarith
  have after : eventMass (wiredIncidentTouchingMass T p) A = (a-ab/2)/(1-b/2) := by
    let Z := ∑ η, wiredIncidentTouchingUnnormalized T p η
    have extract : eventMass (wiredIncidentTouchingMass T p) A =
        eventMass (wiredIncidentTouchingUnnormalized T p) A / Z := by
      unfold eventMass wiredIncidentTouchingMass Z
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro η _
      by_cases h : A η <;> simp [h]
    rw [extract,wiredIncidentTouchingUnnormalized_event]
    dsimp only [Z]
    rw [wiredIncidentTouchingUnnormalized_sum T hp]
    rfl
  have subtract : (a-ab/2)/(1-b/2)-a = (b*a-ab)/(2-b) := by
    field_simp [scale.ne',positive.ne']
    ring
  change |eventMass (wiredIncidentTouchingMass T p) A - a| ≤ b
  rw [after,subtract,abs_div,abs_of_pos positive]
  exact (div_le_iff₀ positive).mpr (numerator.trans
    (le_mul_of_one_le_right (nonneg B) (by linarith [upper B])))

theorem tendsto_wiredIncident_noContact {p : ℝ} (hp : 0 < p ∧ p < 1) :
    Tendsto (fun n : ℕ => graphEvent (wiredIncidentGraph (n+1)) (fun _ => p)
      (wiredIncidentNoContact (n+1))) atTop (𝓝 0) := by
  have indices : Tendsto (fun n : ℕ => 2*(n+1)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*(n+1)+1 by omega) tendsto_id
  have upper := (tendsto_const_div_atTop_nhds_zero_nat ((2-p)/p)).comp indices
  exact squeeze_zero
    (fun n => Finset.sum_nonneg fun η _ => ite_nonneg
      (graphLaw_nonneg (wiredIncidentGraph (n+1)) (fun _ => ⟨hp.1.le,hp.2.le⟩) η) le_rfl)
    (fun n => wiredIncident_noContact_le (n+1) hp) upper

/-- Counting only clusters meeting the inner cube gives the same
infinite-volume wired law. -/
theorem tendsto_wiredIncidentTouchingProbability {p : ℝ} (hp : 0 < p ∧ p < 1) :
    Tendsto (fun n : ℕ => wiredIncidentTouchingProbability (n+1) p ⟨hp.1.le,hp.2.le⟩)
      atTop (𝓝 (wiredInfiniteLaw p)) := by
  apply tendsto_probability_of_openBondCylinder
  intro S
  let valid : 0 ≤ p ∧ p ≤ 1 := ⟨hp.1.le,hp.2.le⟩
  let C := openBondCylinder S
  let μ (n : ℕ) := wiredIncidentProbability (n+1) p valid
  let ν (n : ℕ) := wiredIncidentTouchingProbability (n+1) p valid
  let base (n : ℕ) := ((μ n : Measure LatticeArmConfiguration) C).toReal
  let adjusted (n : ℕ) := ((ν n : Measure LatticeArmConfiguration) C).toReal
  let limiting := (wiredInfiniteLaw p : Measure LatticeArmConfiguration) C
  have clopen : IsClopen C := isClopen_openBondCylinder S
  have boundary : (wiredInfiniteLaw p : Measure LatticeArmConfiguration) (frontier C) = 0 := by
    rw [isClopen_iff_frontier_eq_empty.mp clopen,measure_empty]
  have weak := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (tendsto_wiredIncidentProbability hp) boundary
  have baseLim : Tendsto base atTop (𝓝 limiting.toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp weak
  have read (n : ℕ) :
      let A (η : Finset (BoxBond (n+1) ⊕ IncidentLeaf (n+1))) :=
        extendWiredIncidentConfiguration (n+1) η ∈ C
      adjusted n = eventMass (wiredIncidentTouchingMass (n+1) p) A ∧
        base n = graphEvent (wiredIncidentGraph (n+1)) (fun _ => p) A := by
    dsimp only
    constructor
    · change (incidentMeasureFromMass (n+1) (wiredIncidentTouchingMass (n+1) p) C).toReal = _
      rw [incidentMeasureFromMass_apply _ _ (wiredIncidentTouchingMass_nonneg _ valid) clopen.2.measurableSet]
      apply ENNReal.toReal_ofReal
      exact Finset.sum_nonneg fun η _ => ite_nonneg (wiredIncidentTouchingMass_nonneg _ valid η) le_rfl
    · change (incidentMeasureFromMass (n+1) (graphLaw (wiredIncidentGraph (n+1)) (fun _ => p)) C).toReal = _
      rw [incidentMeasureFromMass_apply _ _ (graphLaw_nonneg _ (fun _ => valid)) clopen.2.measurableSet]
      apply ENNReal.toReal_ofReal
      exact Finset.sum_nonneg fun η _ =>
        ite_nonneg (graphLaw_nonneg (wiredIncidentGraph (n+1)) (fun _ => valid) η) le_rfl
  have error : Tendsto (fun n => |adjusted n - base n|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) (fun n => by
      rw [(read n).1,(read n).2]
      exact abs_wiredIncidentTouching_event_sub_le (n+1) valid _) (tendsto_wiredIncident_noContact hp)
  have delta : Tendsto (fun n => adjusted n - base n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero,Real.norm_eq_abs] using error
  have realLim : Tendsto adjusted atTop (𝓝 limiting.toReal) := by
    simpa only [sub_add_cancel,zero_add] using delta.add baseLim
  have lifted := (ENNReal.continuous_ofReal.tendsto _).comp realLim
  change Tendsto (fun n => ENNReal.ofReal (adjusted n)) atTop (𝓝 (ENNReal.ofReal limiting.toReal)) at lifted
  have eval (n : ℕ) : ENNReal.ofReal (adjusted n) = (ν n : Measure LatticeArmConfiguration) C :=
    ENNReal.ofReal_toReal (measure_ne_top (ν n : Measure LatticeArmConfiguration) C)
  have eval_limit : ENNReal.ofReal limiting.toReal = limiting :=
    ENNReal.ofReal_toReal (measure_ne_top (wiredInfiniteLaw p : Measure LatticeArmConfiguration) C)
  simpa only [eval,eval_limit] using lifted

/-- Any weak limit of the incident-edge exhaustion with only touching
clusters counted has the same critical probability as the wired cubes. -/
theorem wiredWeakCriticalProbability_eq_of_wiredIncidentTouchingLimits
    (laws : ℝ → ProbabilityMeasure LatticeArmConfiguration)
    (weak : ∀ p : ℝ, ∀ hp : 0 < p ∧ p < 1,
      Tendsto (fun n : ℕ => wiredIncidentTouchingProbability (n+1) p ⟨hp.1.le,hp.2.le⟩)
        atTop (𝓝 (laws p))) :
    wiredWeakCriticalProbability laws = wiredCubeCriticalProbability := by
  apply wiredWeakCriticalProbability_eq_wiredCubeCriticalProbability
  intro p hp
  have eq := tendsto_nhds_unique (tendsto_wiredIncidentTouchingProbability hp) (weak p hp)
  rw [← eq]
  exact tendsto_wiredInfiniteLaw hp

end
end PaperA.Ising.FreeLatticeBox

end
end FKWiredIncidentTouching
-/
-- P1 END PaperA.FKWiredIncidentTouching

-- P1 SOURCE PaperA.FKWiredInfiniteLaw block
/-
module

public import PaperA.FKWiredCubeCylinders
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.Ultrafilter

/-! Compactness gives weak cluster points of the wired cube laws.
The limits of all-open cylinders determine the cluster point uniquely. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical Topology ENNReal
open Filter MeasureTheory MeasurableSpace

private theorem isPiSystem_openBondCylinder :
    IsPiSystem (Set.range openBondCylinder) := by
  rintro _ ⟨S,rfl⟩ _ ⟨U,rfl⟩ _
  exact ⟨S ∪ U,openBondCylinder_union S U⟩

private theorem measurable_eval_of_openBondCylinders (e : LatticeArmBond) :
    @Measurable LatticeArmConfiguration Bool
      (generateFrom (Set.range openBondCylinder)) inferInstance (fun ω => ω e) := by
  let m := generateFrom (Set.range openBondCylinder)
  let T : Set LatticeArmConfiguration := (fun ω : LatticeArmConfiguration => ω e) ⁻¹' {true}
  have T_meas : @MeasurableSet _ m T := by
    change @MeasurableSet _ (generateFrom (Set.range openBondCylinder))
      ((fun ω : LatticeArmConfiguration => ω e) ⁻¹' {true})
    rw [← openBondCylinder_singleton e]
    exact measurableSet_generateFrom ⟨{e},rfl⟩
  intro B _
  by_cases yes : true ∈ B <;> by_cases no : false ∈ B
  · have eq : (fun ω : LatticeArmConfiguration => ω e) ⁻¹' B = Set.univ := by
      ext ω
      cases h : ω e <;> simp [h,yes,no]
    rw [eq]
    exact MeasurableSet.univ
  · have eq : (fun ω : LatticeArmConfiguration => ω e) ⁻¹' B = T := by
      ext ω
      cases h : ω e <;> simp [T,h,yes,no]
    rw [eq]
    exact T_meas
  · have eq : (fun ω : LatticeArmConfiguration => ω e) ⁻¹' B = Tᶜ := by
      ext ω
      cases h : ω e <;> simp [T,h,yes,no]
    rw [eq]
    exact T_meas.compl
  · have eq : (fun ω : LatticeArmConfiguration => ω e) ⁻¹' B = ∅ := by
      ext ω
      cases h : ω e <;> simp [h,yes,no]
    rw [eq]
    exact MeasurableSet.empty

private theorem generateFrom_openBondCylinders :
    (inferInstance : MeasurableSpace LatticeArmConfiguration) =
      generateFrom (Set.range openBondCylinder) := by
  apply le_antisymm
  · change (⨆ e : LatticeArmBond,
        MeasurableSpace.comap (fun ω : LatticeArmConfiguration => ω e) inferInstance) ≤
      generateFrom (Set.range openBondCylinder)
    exact iSup_le fun e => measurable_iff_comap_le.mp (measurable_eval_of_openBondCylinders e)
  · apply generateFrom_le
    rintro _ ⟨S,rfl⟩
    exact (isClopen_openBondCylinder S).2.measurableSet

/-- All-open cylinders determine a probability law on lattice configurations. -/
theorem latticeProbability_ext_openBondCylinder {μ ν : ProbabilityMeasure LatticeArmConfiguration}
    (h : ∀ S : Finset LatticeArmBond,
      (μ : Measure LatticeArmConfiguration) (openBondCylinder S) =
        (ν : Measure LatticeArmConfiguration) (openBondCylinder S)) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ generateFrom_openBondCylinders isPiSystem_openBondCylinder ?_
    (by simp)
  rintro _ ⟨S,rfl⟩
  exact h S

private theorem openBondCylinder_tendsto_of_clusterPt {α : Type*} {l : Filter α}
    {f : α → ProbabilityMeasure LatticeArmConfiguration} {μ : ProbabilityMeasure LatticeArmConfiguration}
    (cluster : MapClusterPt μ l f) (S : Finset LatticeArmBond) {c : ℝ≥0∞}
    (converges : Tendsto (fun n => (f n : Measure LatticeArmConfiguration) (openBondCylinder S))
      l (𝓝 c)) : (μ : Measure LatticeArmConfiguration) (openBondCylinder S) = c := by
  obtain ⟨u,hu,limit⟩ := mapClusterPt_iff_ultrafilter.mp cluster
  have boundary : (μ : Measure LatticeArmConfiguration) (frontier (openBondCylinder S)) = 0 := by
    rw [isClopen_iff_frontier_eq_empty.mp (isClopen_openBondCylinder S),measure_empty]
  have actual := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' limit boundary
  exact tendsto_nhds_unique actual (converges.mono_left hu)

/-- In the compact lattice configuration space, convergence on all-open
cylinders implies weak convergence to the given probability law. -/
theorem tendsto_probability_of_openBondCylinder {α : Type*} {l : Filter α}
    {f : α → ProbabilityMeasure LatticeArmConfiguration} {μ : ProbabilityMeasure LatticeArmConfiguration}
    (converges : ∀ S : Finset LatticeArmBond,
      Tendsto (fun n => (f n : Measure LatticeArmConfiguration) (openBondCylinder S)) l
        (𝓝 ((μ : Measure LatticeArmConfiguration) (openBondCylinder S)))) :
    Tendsto f l (𝓝 μ) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ν hν
  exact latticeProbability_ext_openBondCylinder fun S =>
    openBondCylinder_tendsto_of_clusterPt hν S (converges S)

/-- The entire wired-cube sequence converges weakly at every interior intensity. -/
theorem exists_tendsto_wiredCubeProbability {p : ℝ} (hp : 0 < p ∧ p < 1) :
    ∃ μ : ProbabilityMeasure LatticeArmConfiguration,
      Tendsto (fun n : ℕ => wiredCubeProbability (n+1) p ⟨hp.1.le,hp.2.le⟩) atTop (𝓝 μ) := by
  let f (n : ℕ) := wiredCubeProbability (n+1) p ⟨hp.1.le,hp.2.le⟩
  obtain ⟨μ,hμ⟩ : ∃ μ, MapClusterPt μ atTop f :=
    exists_clusterPt_of_compactSpace (Filter.map f atTop)
  refine ⟨μ,tendsto_nhds_of_unique_mapClusterPt ?_⟩
  intro ν hν
  apply latticeProbability_ext_openBondCylinder
  intro S
  obtain ⟨c,hc⟩ := tendsto_wiredCubeMeasure_openBondCylinder hp S
  exact (openBondCylinder_tendsto_of_clusterPt hν S hc).trans
    (openBondCylinder_tendsto_of_clusterPt hμ S hc).symm

/-- The infinite wired law, obtained as the weak limit of the centered cubes. -/
def wiredInfiniteLaw (p : ℝ) : ProbabilityMeasure LatticeArmConfiguration :=
  if hp : 0 < p ∧ p < 1 then Classical.choose (exists_tendsto_wiredCubeProbability hp)
  else diracProba (fun _ => decide (1 ≤ p))

theorem tendsto_wiredInfiniteLaw {p : ℝ} (hp : 0 < p ∧ p < 1) :
    Tendsto (fun n : ℕ => wiredCubeProbability (n+1) p ⟨hp.1.le,hp.2.le⟩) atTop
      (𝓝 (wiredInfiniteLaw p)) := by
  rw [wiredInfiniteLaw,dite_eq_left hp]
  exact Classical.choose_spec (exists_tendsto_wiredCubeProbability hp)

/-- The critical probability of the constructed infinite wired laws. -/
def wiredInfiniteCriticalProbability : ℝ := wiredWeakCriticalProbability wiredInfiniteLaw

theorem wiredInfiniteCriticalProbability_eq_wiredCubeCriticalProbability :
    wiredInfiniteCriticalProbability = wiredCubeCriticalProbability :=
  wiredWeakCriticalProbability_eq_wiredCubeCriticalProbability wiredInfiniteLaw
    (fun _ hp => tendsto_wiredInfiniteLaw hp)

end
end PaperA.Ising.FreeLatticeBox

namespace PaperA.FK.SlabEnlargement

noncomputable section
open PaperA.Ising.FreeLatticeBox PaperA.FK.LocalArmDensity Set

/-- D.1 from the critical probability of the constructed wired law
and the analytic half-space input. -/
theorem exists_admissibleTriple_of_wiredInfiniteCriticalProbability_lt {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (above : wiredInfiniteCriticalProbability < q)
    (aFree : ∀ β, 0 < β → isingBondIntens β < q →
      AnalyticOnNhd ℝ (halfBoxContactSpinLimit false β) (Ioi 0))
    (aWired : ∀ β, 0 < β → isingBondIntens β < q →
      AnalyticOnNhd ℝ (halfBoxContactSpinLimit true β) (Ioi 0))
    (high : ∀ β, 0 < β → isingBondIntens β < q →
      ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ := by
  rw [wiredInfiniteCriticalProbability_eq_wiredCubeCriticalProbability] at above
  exact exists_admissibleTriple_of_wiredCubeCriticalProbability_lt hq₀ hq₁ above aFree aWired high

end
end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKWiredInfiniteLaw

-- P1 SOURCE PaperA.IsingLayeredWetting block
/-
module

public import PaperA.IsingTwoFacePinning
public import Mathlib.Algebra.BigOperators.Fin

/-! A finite layered cylinder with a surface field and two fixed boundary
spins. Pinning the first layer leaves a shorter cylinder at unit field. -/

@[expose] public section
namespace PaperA.Ising

noncomputable section
open scoped BigOperators Classical
open PaperA.FK

variable {X E B : Type*}

abbrev LayeredVertex (X : Type*) (m : ℕ) := Bool ⊕ (Fin (m+1) × X)

abbrev LayeredBond (X E B : Type*) (m : ℕ) :=
  (Fin (m+1) × E) ⊕ (Fin (m+1) × B) ⊕ (Fin m × X) ⊕ X ⊕ X

/-- Within each layer use the given horizontal graph and the given lateral
boundary incidences. Use a single root for the top and the lateral boundary. -/
def layeredGraph (G : Graph X E) (attach : B → X) (m : ℕ) :
    Graph (LayeredVertex X m) (LayeredBond X E B m) where
  src
    | .inl (i,e) => .inr (i,G.src e)
    | .inr (.inl _) => .inl true
    | .inr (.inr (.inl (i,x))) => .inr (i.castSucc,x)
    | .inr (.inr (.inr (.inl _))) => .inl false
    | .inr (.inr (.inr (.inr x))) => .inr (Fin.last m,x)
  dst
    | .inl (i,e) => .inr (i,G.dst e)
    | .inr (.inl (i,b)) => .inr (i,attach b)
    | .inr (.inr (.inl (i,x))) => .inr (i.succ,x)
    | .inr (.inr (.inr (.inl x))) => .inr (0,x)
    | .inr (.inr (.inr (.inr _))) => .inl true

/-- Only the contacts to the bottom root vary with the surface field. -/
def layeredField (m : ℕ) (β : ℝ) : LayeredBond X E B m → ℝ
  | .inr (.inr (.inr (.inl _))) => β
  | _ => 0

def layeredBase (m : ℕ) (β : ℝ) : LayeredBond X E B m → ℝ
  | .inr (.inr (.inr (.inl _))) => 0
  | _ => β

private def layerSuffix (m : ℕ) (s : Bits (LayeredVertex X (m+1))) :
    Bits (LayeredVertex X m)
  | .inl a => s (.inl a)
  | .inr (i,x) => s (.inr (i.succ,x))

private def layerPrepend (m : ℕ) (s : Bits (LayeredVertex X m)) :
    Bits (LayeredVertex X (m+1))
  | .inl a => s (.inl a)
  | .inr (i,x) => Fin.cases 0 (fun j => s (.inr (j,x))) i

private theorem layerSuffix_prepend (m : ℕ) (s : Bits (LayeredVertex X m)) :
    layerSuffix m (layerPrepend m s) = s := by
  funext v
  rcases v with v | ⟨i,x⟩
  · rfl
  · rfl

private theorem layerPrepend_suffix (m : ℕ) (s : Bits (LayeredVertex X (m+1)))
    (bottom : ∀ x, s (.inr (0,x)) = 0) : layerPrepend m (layerSuffix m s) = s := by
  funext v
  rcases v with v | ⟨i,x⟩
  · rfl
  · refine Fin.cases ?_ (fun _ => rfl) i
    exact (bottom x).symm

variable [Fintype X] [Fintype E] [Fintype B]

omit [Fintype X] [Fintype E] [Fintype B] in
private theorem isingAlignedOnField_layered (G : Graph X E) (attach : B → X)
    (m : ℕ) {β : ℝ} (hβ : 0 < β) (s : Bits (LayeredVertex X m))
    (base : s (.inl false) = 0) :
    isingAlignedOnField (layeredGraph G attach m) (layeredField m β) s ↔
      ∀ x, s (.inr (0,x)) = 0 := by
  constructor
  · intro aligned x
    exact ((aligned (.inr (.inr (.inr (.inl x)))) hβ).symm.trans base)
  · intro bottom e he
    rcases e with e | e
    · exact (lt_irrefl 0 he).elim
    rcases e with e | e
    · exact (lt_irrefl 0 he).elim
    rcases e with e | e
    · exact (lt_irrefl 0 he).elim
    rcases e with e | e
    · exact base.trans (bottom e).symm
    · exact (lt_irrefl 0 he).elim

private theorem layered_pinned_weight (G : Graph X E) (attach : B → X)
    (m : ℕ) (β : ℝ) (s : Bits (LayeredVertex X (m+1))) (b : Bit)
    (base : s (.inl false) = 0) (outer : s (.inl true) = b)
    (bottom : ∀ x, s (.inr (0,x)) = 0) :
    isingWeight (layeredGraph G attach (m+1)) (layeredBase (m+1) β) s =
      Real.exp (β * (Fintype.card E + Fintype.card B * spinSign b)) *
        isingWeight (layeredGraph G attach m)
          (isingAffineCouplings (layeredBase m β) (layeredField m β) 1) (layerSuffix m s) := by
  simp only [isingWeight, Fintype.sum_sum_type, Fintype.sum_prod_type, isingAffineCouplings,
    layeredBase, layeredField, layeredGraph, layerSuffix, one_mul, add_zero, zero_add]
  rw [← Real.exp_add]
  congr 1
  simp only [Fin.sum_univ_succ, bottom, base, outer, spinSign_zero, zero_add, add_zero,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fin.succ_zero_eq_one,
    Fin.castSucc_zero, Fin.succ_last]
  simp only [Fin.succ_castSucc]
  ring

private theorem layered_pinned_partition (G : Graph X E) (attach : B → X)
    (m : ℕ) {β : ℝ} (hβ : 0 < β) (b : Bit) :
    isingTwoFacePinnedPartition (layeredGraph G attach (m+1))
      (layeredBase (m+1) β) (layeredField (m+1) β) (.inl false) (.inl true) b =
      Real.exp (β * (Fintype.card E + Fintype.card B * spinSign b)) *
        isingTwoFacePartition (layeredGraph G attach m)
          (isingAffineCouplings (layeredBase m β) (layeredField m β) 1) (.inl false) (.inl true) 0 b := by
  letI : DecidableEq (LayeredVertex X m) := Classical.decEq _
  letI : DecidableEq (LayeredVertex X (m+1)) := Classical.decEq _
  let A (s : Bits (LayeredVertex X (m+1))) := (s (.inl false) = 0 ∧ s (.inl true) = b) ∧
    isingAlignedOnField (layeredGraph G attach (m+1)) (layeredField (m+1) β) s
  let C (s : Bits (LayeredVertex X m)) := s (.inl false) = 0 ∧ s (.inl true) = b
  unfold isingTwoFacePinnedPartition isingTwoFacePartition
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_bij (fun s _ => layerSuffix m s)
  · intro s hs
    have h : A s := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show C (layerSuffix m s) from h.1⟩
  · intro s hs t ht eq
    have hS : A s := (Finset.mem_filter.mp hs).2
    have hT : A t := (Finset.mem_filter.mp ht).2
    have sb := (isingAlignedOnField_layered G attach (m+1) hβ s hS.1.1).mp hS.2
    have tb := (isingAlignedOnField_layered G attach (m+1) hβ t hT.1.1).mp hT.2
    rw [← layerPrepend_suffix m s sb, ← layerPrepend_suffix m t tb, eq]
  · intro s hs
    have h : C s := (Finset.mem_filter.mp hs).2
    let t := layerPrepend m s
    have aligned := (isingAlignedOnField_layered G attach (m+1) hβ t h.1).mpr (fun _ => rfl)
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _, show A t from ⟨h,aligned⟩⟩,
      layerSuffix_prepend m s⟩
  · intro s hs
    have h : A s := (Finset.mem_filter.mp hs).2
    exact layered_pinned_weight G attach m β s b h.1.1 h.1.2
      ((isingAlignedOnField_layered G attach (m+1) hβ s h.1.1).mp h.2)

/-- The finite log ratio for a cylinder with `m+1` dynamic layers. -/
def layeredLogRatio (G : Graph X E) (attach : B → X) (m : ℕ) (β h : ℝ) : ℝ :=
  isingTwoFaceLogRatio (layeredGraph G attach m)
    (isingAffineCouplings (layeredBase m β) (layeredField m β) h) (.inl false) (.inl true)

theorem layeredLogRatio_le_remove_bottom (G : Graph X E) (attach : B → X)
    (m : ℕ) {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) :
    layeredLogRatio G attach (m+1) β h ≤
      layeredLogRatio G attach m β 1 + 2 * β * Fintype.card B := by
  have roots : (Sum.inl false : LayeredVertex X (m+1)) ≠ Sum.inl true := fun q => Bool.noConfusion (Sum.inl.inj q)
  have roots' : (Sum.inl false : LayeredVertex X m) ≠ Sum.inl true := fun q => Bool.noConfusion (Sum.inl.inj q)
  have base (e : LayeredBond X E B (m+1)) : 0 ≤ layeredBase (m+1) β e := by
    rcases e with _ | (_ | (_ | (_ | _))) <;> first | exact hβ.le | exact le_rfl
  have field (e : LayeredBond X E B (m+1)) : 0 ≤ layeredField (m+1) β e := by
    rcases e with _ | (_ | (_ | (_ | _))) <;> first | exact hβ.le | exact le_rfl
  have witness (b : Bit) : ∃ s : Bits (LayeredVertex X (m+1)),
      (s (.inl false) = 0 ∧ s (.inl true) = b) ∧
        isingAlignedOnField (layeredGraph G attach (m+1)) (layeredField (m+1) β) s := by
    let s : Bits (LayeredVertex X (m+1)) := Sum.elim (fun a => if a then b else 0) (fun _ => 0)
    exact ⟨s,⟨rfl,rfl⟩,(isingAlignedOnField_layered G attach (m+1) hβ s rfl).mpr (fun _ => rfl)⟩
  have upper := isingTwoFaceLogRatio_affine_le_pinned (layeredGraph G attach (m+1))
    (layeredBase (m+1) β) (layeredField (m+1) β) roots base field witness hh
  rw [layered_pinned_partition G attach m hβ 0, layered_pinned_partition G attach m hβ 1] at upper
  simp only [Real.log_mul (Real.exp_ne_zero _)
    (isingTwoFacePartition_pos _ _ roots' 0 _).ne', Real.log_exp,
    spinSign_zero, spinSign_one] at upper
  unfold layeredLogRatio
  unfold isingTwoFaceLogRatio at upper ⊢
  nlinarith only [upper]

theorem layeredLogRatio_monotoneOn (G : Graph X E) (attach : B → X)
    (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    MonotoneOn (layeredLogRatio G attach m β) (Set.Ici 0) := by
  have roots : (Sum.inl false : LayeredVertex X m) ≠ Sum.inl true :=
    fun h => Bool.noConfusion (Sum.inl.inj h)
  apply isingTwoFaceLogRatio_affine_monotoneOn _ _ _ roots
  · intro e
    rcases e with _ | (_ | (_ | (_ | _))) <;> first | exact hβ | exact le_rfl
  · intro e
    rcases e with _ | (_ | (_ | (_ | _))) <;> first | exact hβ | exact le_rfl

theorem layeredLogRatio_nonneg (G : Graph X E) (attach : B → X) (m : ℕ)
    {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    0 ≤ layeredLogRatio G attach m β h := by
  let J := layeredGraph G attach m
  let K : LayeredBond X E B m → ℝ := isingAffineCouplings (layeredBase m β) (layeredField m β) h
  let u : LayeredVertex X m := .inl false
  let v : LayeredVertex X m := .inl true
  have roots : u ≠ v := fun q => Bool.noConfusion (Sum.inl.inj q)
  have coupled (e : LayeredBond X E B m) : 0 ≤ K e := by
    rcases e with _ | (_ | (_ | (_ | _))) <;>
      first | simpa [K, isingAffineCouplings, layeredBase, layeredField] using hβ
            | simpa [K, isingAffineCouplings, layeredBase, layeredField] using mul_nonneg hh hβ
  let P (e : LayeredBond X E B m) := 1 - Real.exp (-2*K e)
  let H := J.addWires (fun _ : Unit => (u,v))
  let p := Sum.elim P (fun _ : Unit => (1:ℝ))
  have prob : admissible p := by
    intro e
    cases e with
    | inl e =>
      change 0 ≤ P e ∧ P e ≤ 1
      refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [coupled e])),?_⟩
      linarith [Real.exp_pos (-2*K e)]
    | inr e => exact ⟨zero_le_one,le_rfl⟩
  have rate := isingTwoFacePartition_ratio_eq_wired_disconnection J K coupled u v
  have upper : isingTwoFacePartition J K u v 0 1 / isingTwoFacePartition J K u v 0 0 ≤ 1 := by
    rw [rate]
    change graphEvent H p (fun ω => ¬ Reach J ω.toLeft u v) ≤ 1
    calc
      _ ≤ graphEvent H p (fun _ => True) := graphEvent_mono_event H prob (fun _ _ => trivial)
      _ = 1 := by simp only [graphEvent, ite_true, graphLaw_sum H prob]
  have z₀ := isingTwoFacePartition_pos J K roots 0 0
  have z₁ := isingTwoFacePartition_pos J K roots 0 1
  have smaller := (div_le_iff₀ z₀).mp upper
  change 0 ≤ Real.log (isingTwoFacePartition J K u v 0 0) - Real.log (isingTwoFacePartition J K u v 0 1)
  exact sub_nonneg.mpr (Real.log_le_log z₁ (by simpa only [one_mul] using smaller))

/-- The measured spin at the bottom of the cylinder, with the top and
lateral boundary prescribed by `b`. -/
def layeredBottomMagnetization (G : Graph X E) (attach : B → X) (m : ℕ)
    (β h : ℝ) (b : Bit) (x : X) : ℝ :=
  isingTwoFaceSiteExpectation (layeredGraph G attach m)
    (isingAffineCouplings (layeredBase m β) (layeredField m β) h)
    (.inl false) (.inl true) b (.inr (0,x))

private theorem layeredBottomEdgeExpectation (G : Graph X E) (attach : B → X)
    (m : ℕ) (β h : ℝ) (b : Bit) (x : X) :
    isingTwoFaceEdgeExpectation (layeredGraph G attach m)
      (isingAffineCouplings (layeredBase m β) (layeredField m β) h)
      (.inl false) (.inl true) 0 b (.inr (.inr (.inr (.inl x)))) =
        layeredBottomMagnetization G attach m β h b x := by
  unfold layeredBottomMagnetization isingTwoFaceEdgeExpectation isingTwoFaceSiteExpectation
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s (.inl false) = 0 ∧ s (.inl true) = b
  · simp [hs,layeredGraph]
  · simp [hs]

theorem hasDerivAt_layeredLogRatio (G : Graph X E) (attach : B → X)
    (m : ℕ) (β h : ℝ) :
    HasDerivAt (layeredLogRatio G attach m β)
      (β * ∑ x, (layeredBottomMagnetization G attach m β h 0 x -
        layeredBottomMagnetization G attach m β h 1 x)) h := by
  have roots : (Sum.inl false : LayeredVertex X m) ≠ Sum.inl true :=
    fun q => Bool.noConfusion (Sum.inl.inj q)
  have d := hasDerivAt_isingTwoFaceLogRatio_affine (layeredGraph G attach m)
    (layeredBase m β) (layeredField m β) roots h
  simp only [Fintype.sum_sum_type, layeredField, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, layeredBottomEdgeExpectation, ← Finset.mul_sum] at d
  exact d

end
end PaperA.Ising
-/
-- P1 END PaperA.IsingLayeredWetting

-- P1 SOURCE PaperA.IsingLeeYangActivity block
/-
module

public import PaperA.IsingLeeYangBidisc
public import PaperA.FKLaw

/-! The finite labelled-graph Lee–Yang theorem in activity variables.
The spin configuration is the set of vertices with negative spin. -/

@[expose] public section
namespace PaperA.Ising.LeeYang

noncomputable section
open scoped Classical BigOperators

variable {V E : Type*} [Fintype V]

/-- The activity polynomial with a coefficient for each set of negative spins. -/
def activitySum (weights : Finset V → ℂ) (z : V → ℂ) : ℂ :=
  ∑ S : Finset V, weights S * ∏ x ∈ S, z x

/-- A ferromagnetic bond contributes only when its two spins disagree.
The normalization removes the weight common to aligned spins. -/
def disagreementFactor (u v : V) (q : ℝ) (S : Finset V) : ℂ :=
  if decide (u ∈ S) = decide (v ∈ S) then 1 else (q : ℂ)

/-- The normalized activity partition function for a set of labelled bonds.
Parallel edges and loops are allowed. -/
def activityPartition (G : FK.Graph V E) (q : E → ℝ)
    (bonds : Finset E) (z : V → ℂ) : ℂ :=
  activitySum (fun S => ∏ e ∈ bonds, disagreementFactor (G.src e) (G.dst e) (q e) S) z

private def pairCoeff (weights : Finset V → ℂ) (z : V → ℂ) (u v : V) (a b : Bool) : ℂ :=
  ∑ S : Finset V, if decide (u ∈ S) = a ∧ decide (v ∈ S) = b then
    weights S * ∏ i ∈ (S.erase v).erase u, z i else 0

omit [Fintype V] in
private theorem prod_update (S : Finset V) (z : V → ℂ) (u : V) (x : ℂ) :
    (∏ i ∈ S, Function.update z u x i) = (∏ i ∈ S.erase u, z i) * (if u ∈ S then x else 1) := by
  by_cases hu : u ∈ S
  · rw [← Finset.prod_erase_mul S (Function.update z u x) hu, Function.update_self, ite_eq_left hu]
    congr 1
    exact Finset.prod_congr rfl fun _ hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) ..
  · rw [Finset.erase_eq_of_notMem hu, ite_eq_right hu, mul_one]
    apply Finset.prod_congr rfl
    intro i hi
    have ne : i ≠ u := fun h => hu (h ▸ hi)
    exact Function.update_of_ne ne ..

private theorem activitySum_update_pair (weights : Finset V → ℂ) (z : V → ℂ)
    {u v : V} (huv : u ≠ v) (x y : ℂ) :
    activitySum weights (Function.update (Function.update z u x) v y) =
      pairCoeff weights z u v false false + pairCoeff weights z u v true false*x +
        (pairCoeff weights z u v false true + pairCoeff weights z u v true true*x)*y := by
  unfold activitySum pairCoeff
  simp only [add_mul, Finset.sum_mul]
  repeat rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [prod_update, prod_update]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [Finset.mem_erase, huv, hu, hv, mul_assoc]

private theorem pairCoeff_disagreementFactor (weights : Finset V → ℂ) (z : V → ℂ)
    (u v : V) (q : ℝ) (a b : Bool) :
    pairCoeff (fun S => disagreementFactor u v q S * weights S) z u v a b =
      (if a = b then 1 else (q : ℂ)) * pairCoeff weights z u v a b := by
  unfold pairCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : decide (u ∈ S) = a ∧ decide (v ∈ S) = b
  · simp [h, disagreementFactor, mul_assoc]
  · simp [h]

private theorem activitySum_add_bond_ne_zero (weights : Finset V → ℂ) (u v : V)
    {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) {z : V → ℂ} (hz : ∀ i, ‖z i‖ < 1)
    (stable : ∀ f : V → ℂ, (∀ i, ‖f i‖ < 1) → activitySum weights f ≠ 0) :
    activitySum (fun S => disagreementFactor u v q S * weights S) z ≠ 0 := by
  by_cases huv : u = v
  · subst v
    simpa [disagreementFactor] using stable z hz
  have pair : BidiscStable
      (pairCoeff weights z u v false false) (pairCoeff weights z u v true false)
      (pairCoeff weights z u v false true) (pairCoeff weights z u v true true) := by
    intro x y hx hy
    rw [← activitySum_update_pair weights z huv x y]
    apply stable
    intro i
    by_cases vi : i = v
    · subst i; simpa only [Function.update_self] using hy
    rw [Function.update_of_ne vi]
    by_cases ui : i = u
    · subst i; simpa only [Function.update_self] using hx
    · rw [Function.update_of_ne ui]
      exact hz i
  have atten := pair.attenuate hq (z u) (z v) (hz u) (hz v)
  have read := activitySum_update_pair (fun S => disagreementFactor u v q S * weights S)
    z huv (z u) (z v)
  simp only [Function.update_eq_self, pairCoeff_disagreementFactor, Bool.false_eq_true,
    Bool.true_eq_false, ite_false, ite_true, one_mul] at read
  rwa [read]

/-- The activity partition function of any finite ferromagnetic labelled
graph has no zero when all vertex activities are in the open unit disc. -/
theorem activityPartition_ne_zero (G : FK.Graph V E) (q : E → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (bonds : Finset E) (z : V → ℂ)
    (hz : ∀ v, ‖z v‖ < 1) : activityPartition G q bonds z ≠ 0 := by
  revert z
  induction bonds using Finset.induction_on with
  | empty =>
    intro z hz
    unfold activityPartition activitySum
    simp only [Finset.prod_empty, one_mul]
    have expansion : (∏ i, (z i + 1)) = ∑ S : Finset V, ∏ i ∈ S, z i := by
      simpa only [Finset.prod_const_one, mul_one] using Fintype.prod_add z (fun _ => (1 : ℂ))
    rw [← expansion]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ zero
    have eq : z i = -1 := eq_neg_of_add_eq_zero_left zero
    simpa only [eq, norm_neg, norm_one, lt_self_iff_false] using hz i
  | @insert e bonds he ih =>
    intro z hz
    unfold activityPartition at ih ⊢
    simp only [Finset.prod_insert he]
    exact activitySum_add_bond_ne_zero _ _ _ (hq e) hz ih

end
end PaperA.Ising.LeeYang
-/
-- P1 END PaperA.IsingLeeYangActivity

-- P1 SOURCE PaperA.IsingLeeYangBidisc block
/-
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Tactic

/-! A two-variable unit-disc estimate for the activity partition function.
Multiplying the two disagreement coefficients by a ferromagnetic bond
factor preserves nonvanishing. -/

@[expose] public section
namespace PaperA.Ising.LeeYang

open Complex

/-- Nonvanishing of a biaffine polynomial on the open unit bidisc. -/
def BidiscStable (a b c d : ℂ) : Prop :=
  ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → a + b*x + (c+d*x)*y ≠ 0

private theorem norm_linear_le_of_stable {a b c d : ℂ} (stable : BidiscStable a b c d)
    {x : ℂ} (hx : ‖x‖ < 1) : ‖c+d*x‖ ≤ ‖a+b*x‖ := by
  by_contra! h
  have pos : 0 < ‖c+d*x‖ := (norm_nonneg _).trans_lt h
  have nonzero : c+d*x ≠ 0 := norm_pos_iff.mp pos
  let y := -(a+b*x)/(c+d*x)
  have hy : ‖y‖ < 1 := by
    dsimp [y]
    rw [norm_div, norm_neg, div_lt_one pos]
    exact h
  apply stable x y hx hy
  dsimp [y]
  have cancel : (c+d*x)*(-(a+b*x)/(c+d*x)) = -(a+b*x) := by
    rw [mul_comm, div_mul_cancel₀ _ nonzero]
  rw [cancel, add_neg_cancel]

private theorem norm_linear_le_of_stable_closed {a b c d : ℂ} (stable : BidiscStable a b c d)
    {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖c+d*x‖ ≤ ‖a+b*x‖ := by
  let S : Set ℂ := {x | ‖c+d*x‖ ≤ ‖a+b*x‖}
  have closed : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have inside : Metric.ball (0 : ℂ) 1 ⊆ S := by
    intro z hz
    exact norm_linear_le_of_stable stable (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have near : x ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  exact closure_minimal inside closed near

private theorem BidiscStable.swap {a b c d : ℂ} (stable : BidiscStable a b c d) :
    BidiscStable a c b d := by
  intro x y hx hy
  have eq : a+c*x+(b+d*x)*y = a+b*y+(c+d*y)*x := by ring
  rw [eq]
  exact stable y x hy hx

private theorem normSq_add_sub (z w : ℂ) :
    normSq (z+w) + normSq (z-w) = 2*(normSq z+normSq w) := by
  rw [normSq_add, normSq_sub]
  ring

private theorem normSq_le_normSq {x y : ℂ} (h : ‖x‖ ≤ ‖y‖) : normSq x ≤ normSq y := by
  simpa only [normSq_eq_norm_sq] using pow_le_pow_left₀ (norm_nonneg x) h 2

/-- The diagonal coefficient of a stable biaffine polynomial cannot
exceed its constant coefficient in modulus. -/
theorem normSq_diagonal_le_of_bidiscStable {a b c d : ℂ} (stable : BidiscStable a b c d) :
    normSq d ≤ normSq a := by
  have paired {a b c d : ℂ} (h : BidiscStable a b c d) :
      normSq c + normSq d ≤ normSq a + normSq b := by
    have pos := normSq_le_normSq (norm_linear_le_of_stable_closed h (x := 1) (by simp))
    have neg := normSq_le_normSq (norm_linear_le_of_stable_closed h (x := -1) (by simp))
    simp only [mul_one] at pos
    simp only [mul_neg, mul_one, ← sub_eq_add_neg] at neg
    linarith only [pos, neg, normSq_add_sub c d, normSq_add_sub a b]
  linarith only [paired stable, paired stable.swap]

private theorem attenuation_coeff_bound {a b c d x : ℂ} {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (stable : BidiscStable a b c d) (hx : ‖x‖ < 1) (order : normSq b ≤ normSq c) :
    normSq ((t : ℂ)*c+d*x) ≤ normSq (a+(t : ℂ)*b*x) := by
  have xsq : normSq x ≤ 1 := by
    rw [normSq_eq_norm_sq]
    simpa using pow_le_pow_left₀ (norm_nonneg x) hx.le 2
  have curvature : normSq (b*x) ≤ normSq c := by
    rw [normSq_mul]
    exact (mul_le_of_le_one_right (normSq_nonneg _) xsq).trans order
  have base : normSq (d*x) ≤ normSq a := by
    rw [normSq_mul]
    exact (mul_le_of_le_one_right (normSq_nonneg _) xsq).trans
      (normSq_diagonal_le_of_bidiscStable stable)
  have full : normSq (c+d*x) ≤ normSq (a+b*x) :=
    normSq_le_normSq (norm_linear_le_of_stable stable hx)
  have interpolation :
      normSq (a+(t : ℂ)*b*x) - normSq ((t : ℂ)*c+d*x) =
        (1-t)*(normSq a-normSq (d*x)) + t*(normSq (a+b*x)-normSq (c+d*x)) +
          t*(1-t)*(normSq c-normSq (b*x)) := by
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  rw [← sub_nonneg, interpolation]
  exact add_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr base))
      (mul_nonneg ht.1 (sub_nonneg.mpr full)))
    (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr curvature))

private theorem attenuate_of_order {a b c d : ℂ} {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (stable : BidiscStable a b c d) (order : normSq b ≤ normSq c) :
    BidiscStable a ((t : ℂ)*b) ((t : ℂ)*c) d := by
  intro x y hx hy zero
  have hx' : ‖(t : ℂ)*x‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx
  have constant : a+(t : ℂ)*b*x ≠ 0 := by
    have read := stable ((t : ℂ)*x) 0 hx' (by simp)
    rw [show a+(t : ℂ)*b*x = a+b*((t : ℂ)*x) by ring]
    simpa only [mul_zero, add_zero] using read
  have bound := attenuation_coeff_bound ht stable hx order
  have norms : ‖(t : ℂ)*c+d*x‖ ≤ ‖a+(t : ℂ)*b*x‖ := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)] at bound
    exact bound
  have eq : ‖a+(t : ℂ)*b*x‖ = ‖(t : ℂ)*c+d*x‖ * ‖y‖ := by
    have rearrange : a+(t : ℂ)*b*x = -(((t : ℂ)*c+d*x)*y) := eq_neg_of_add_eq_zero_left zero
    rw [rearrange, norm_neg, norm_mul]
  have pos : 0 < ‖a+(t : ℂ)*b*x‖ := norm_pos_iff.mpr constant
  have lt : ‖a+(t : ℂ)*b*x‖ * ‖y‖ < ‖a+(t : ℂ)*b*x‖ :=
    mul_lt_of_lt_one_right pos hy
  exact (not_lt_of_ge ((eq.trans_le (mul_le_mul_of_nonneg_right norms (norm_nonneg _))))) lt

/-- A ferromagnetic edge attenuates exactly the two coefficients in
which the endpoint spins disagree. The resulting polynomial stays
nonzero on the open unit bidisc. -/
theorem BidiscStable.attenuate {a b c d : ℂ} {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (stable : BidiscStable a b c d) :
    BidiscStable a ((t : ℂ)*b) ((t : ℂ)*c) d := by
  rcases le_total (normSq b) (normSq c) with order | order
  · exact attenuate_of_order ht stable order
  · exact (attenuate_of_order ht stable.swap order).swap

end PaperA.Ising.LeeYang
-/
-- P1 END PaperA.IsingLeeYangBidisc

-- P1 SOURCE PaperA.IsingLeeYangSurfaceResponse block
/-
module

public import PaperA.IsingLeeYangLocalResponse
public import PaperA.IsingTwoFacePartition
public import PaperA.FKSurfaceResponse

/-! A surface field is represented by bonds to a fixed boundary spin.
Freezing that spin gives one activity for each affected interior spin. -/

@[expose] public section
namespace PaperA.Ising.LeeYang

noncomputable section
open scoped Classical BigOperators
open Complex PaperA.FK

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Number of marked bonds incident on the indicated vertex. -/
def surfaceFieldMultiplicity (G : Graph V E) (M : Finset E) (v : V) : ℕ :=
  ∑ e ∈ M, if v = G.src e ∨ v = G.dst e then 1 else 0

def surfaceFieldActivities (G : Graph V E) (M : Finset E) (g : V) (z : ℂ) (v : V) : ℂ :=
  if v = g then 0 else z ^ surfaceFieldMultiplicity G M v

/-- Marked bonds are counted in vertex activities and hence contribute
unit factors to the remaining bond product. -/
def unmarkedBondFactors (M : Finset E) (β : ℝ) (e : E) : ℝ :=
  if e ∈ M then 1 else Real.exp (-2*β)

def surfaceFieldResponse (G : Graph V E) (M : Finset E) (g v : V) (β : ℝ) (z : ℂ) : ℂ :=
  activitySpinResponse G (unmarkedBondFactors M β) Finset.univ v (surfaceFieldActivities G M g z)

omit [Fintype E] in
private theorem unmarkedBondFactors_mem (M : Finset E) {β : ℝ} (hβ : 0 ≤ β) (e : E) :
    0 ≤ unmarkedBondFactors M β e ∧ unmarkedBondFactors M β e ≤ 1 := by
  unfold unmarkedBondFactors
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by linarith)⟩

omit [Fintype V] [Fintype E] in
private theorem surfaceFieldActivities_norm_le_one (G : Graph V E) (M : Finset E) (g : V)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (v : V) :
    ‖surfaceFieldActivities G M g z v‖ ≤ 1 := by
  unfold surfaceFieldActivities
  split
  · simp
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz

omit [Fintype V] [Fintype E] in
private theorem surfaceFieldActivities_norm_le (G : Graph V E) (M : Finset E) (g v : V)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hv : v = g ∨ 0 < surfaceFieldMultiplicity G M v) :
    ‖surfaceFieldActivities G M g z v‖ ≤ ‖z‖ := by
  unfold surfaceFieldActivities
  split
  · simp
  · have hpos := hv.resolve_left ‹v ≠ g›
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hpos)
    rw [norm_pow, hn, pow_add, pow_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- Uniform over all finite graphs with positive surface activity in the open disc. -/
theorem surfaceFieldResponse_norm_le (G : Graph V E) (M : Finset E) (g v : V)
    {β : ℝ} (hβ : 0 ≤ β) {z : ℂ} (hz : ‖z‖ < 1)
    (hv : v = g ∨ 0 < surfaceFieldMultiplicity G M v) :
    ‖surfaceFieldResponse G M g v β z‖ ≤ (1+‖z‖)/(1-‖z‖) := by
  let a := surfaceFieldActivities G M g z
  have bound : ‖a v‖ ≤ ‖z‖ := surfaceFieldActivities_norm_le G M g v hz.le hv
  have inside := bound.trans_lt hz
  have response := activitySpinResponse_norm_le G (unmarkedBondFactors M β) (unmarkedBondFactors_mem M hβ)
    Finset.univ v a (surfaceFieldActivities_norm_le_one G M g hz.le) inside
  refine response.trans ?_
  apply (div_le_div_iff₀ (sub_pos.mpr inside) (sub_pos.mpr hz)).2
  exact (mul_le_mul_of_nonneg_right (by linarith only [bound] : 1+‖a v‖ ≤ 1+‖z‖) (sub_nonneg.mpr hz.le)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left bound 1) (by positivity))

theorem surfaceFieldResponse_analyticAt (G : Graph V E) (M : Finset E) (g v : V)
    {β : ℝ} (hβ : 0 ≤ β) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (surfaceFieldResponse G M g v β) z := by
  let field := Finset.univ.filter (fun x => 0 < surfaceFieldMultiplicity G M x)
  apply activitySpinResponse_analyticAt
  · intro x
    unfold surfaceFieldActivities
    by_cases h : x = g
    · simp only [h, ite_true]
      exact analyticAt_const
    · simp only [h, ite_false]
      exact analyticAt_id.pow _
  · apply activityPartition_ne_zero_of_mixed_fields G _ (unmarkedBondFactors_mem M hβ) _ field _
      (surfaceFieldActivities_norm_le_one G M g hz.le)
    · intro x hx
      exact (surfaceFieldActivities_norm_le G M g x hz.le (Or.inr (Finset.mem_filter.mp hx).2)).trans_lt hz
    · intro x hx
      have count : surfaceFieldMultiplicity G M x = 0 := by
        have h : ¬ 0 < surfaceFieldMultiplicity G M x := fun hp => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
        omega
      by_cases hg : x = g
      · exact ⟨0, le_rfl, by simp [surfaceFieldActivities, hg]⟩
      · exact ⟨1, zero_le_one, by simp [surfaceFieldActivities, hg, count]⟩

omit [Fintype V] [Fintype E] in
private theorem surfaceFieldMultiplicity_sum {G : Graph V E} {M : Finset E} {g : V}
    (marked : ∀ e ∈ M, G.src e = g ∨ G.dst e = g)
    {S : Finset V} (hg : g ∉ S) :
    (∑ v ∈ S, surfaceFieldMultiplicity G M v) =
      ∑ e ∈ M, if decide (G.src e ∈ S) = decide (G.dst e ∈ S) then 0 else 1 := by
  unfold surfaceFieldMultiplicity
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rcases marked e he with hs | hd
  · rw [hs]
    have h (v : V) (hv : v ∈ S) : v ≠ g := fun eq => hg (eq ▸ hv)
    calc
      _ = ∑ v ∈ S, if v = G.dst e then 1 else 0 := by
        exact Finset.sum_congr rfl fun v hv => by simp [h v hv]
      _ = _ := by by_cases hmem : G.dst e ∈ S <;> simp [Finset.sum_ite_eq', hg, hmem]
  · rw [hd]
    have h (v : V) (hv : v ∈ S) : v ≠ g := fun eq => hg (eq ▸ hv)
    calc
      _ = ∑ v ∈ S, if v = G.src e then 1 else 0 := by
        exact Finset.sum_congr rfl fun v hv => by simp [h v hv]
      _ = _ := by by_cases hmem : G.src e ∈ S <;> simp [Finset.sum_ite_eq', hg, hmem]

omit [Fintype V] [Fintype E] in
private theorem surfaceFieldActivities_prod {G : Graph V E} {M : Finset E} {g : V}
    (marked : ∀ e ∈ M, G.src e = g ∨ G.dst e = g) {S : Finset V} (hg : g ∉ S) (z : ℂ) :
    (∏ v ∈ S, surfaceFieldActivities G M g z v) =
      ∏ e ∈ M, if decide (G.src e ∈ S) = decide (G.dst e ∈ S) then 1 else z := by
  have powprod (A : Finset V) (f : V → ℕ) : (∏ i ∈ A, z^(f i)) = z ^ (∑ i ∈ A, f i) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, pow_add]
  have markprod (A : Finset E) (f : E → ℕ) : z ^ (∑ e ∈ A, f e) = ∏ e ∈ A, z^(f e) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert e A he ih => rw [Finset.prod_insert he, Finset.sum_insert he, pow_add, ih]
  calc
    _ = ∏ v ∈ S, z ^ surfaceFieldMultiplicity G M v := by
      exact Finset.prod_congr rfl fun v hv => by
        have hv' : v ≠ g := fun he => hg (he ▸ hv)
        rw [surfaceFieldActivities, ite_eq_right hv']
    _ = _ := by
      rw [powprod, surfaceFieldMultiplicity_sum marked hg, markprod]
      exact Finset.prod_congr rfl fun e _ => by split <;> simp

private def negativeSpinEquiv : Finset V ≃ Bits V where
  toFun := edgeBits
  invFun s := Finset.univ.filter fun v => s v ≠ 0
  left_inv S := by
    ext v
    by_cases h : v ∈ S <;> simp [edgeBits,h]
  right_inv s := by
    funext v
    rcases StaticWinding.bit_eq_zero_or_one (s v) with h | h <;> simp [edgeBits,h]

private theorem normalizedIsingWeight_eq_bondProduct (G : Graph V E) (K : E → ℝ) (S : Finset V) :
    ((Real.exp (-(∑ e, K e)) * isingWeight G K (edgeBits S) : ℝ) : ℂ) =
      ∏ e, disagreementFactor (G.src e) (G.dst e) (Real.exp (-2*K e)) S := by
  rw [isingWeight, ← Finset.sum_neg_distrib, Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  push_cast
  apply Finset.prod_congr rfl
  intro e _
  rw [← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_exp, ← ofReal_mul, ← Real.exp_add]
  unfold disagreementFactor
  by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;>
    simp [hs,hd,edgeBits, show (1:Bit)+1=0 by decide] <;> ring_nf

private theorem normalizedSurfaceWeight_eq (G : Graph V E) (M : Finset E) (g : V)
    (marked : ∀ e ∈ M, G.src e = g ∨ G.dst e = g) (β h : ℝ) (S : Finset V) :
    let K := markedParameter M (fun _ => β) (β*h)
    let z := (Real.exp (-2*(β*h)) : ℂ)
    ((Real.exp (-(∑ e, K e)) * (if edgeBits S g = 0 then isingWeight G K (edgeBits S) else 0) : ℝ) : ℂ) =
      (∏ e, disagreementFactor (G.src e) (G.dst e) (unmarkedBondFactors M β e) S) *
        ∏ v ∈ S, surfaceFieldActivities G M g z v := by
  let K := markedParameter M (fun _ => β) (β*h)
  let z := (Real.exp (-2*(β*h)) : ℂ)
  dsimp only
  by_cases hS : g ∈ S
  · rw [show (∏ v ∈ S, surfaceFieldActivities G M g z v) = 0 from
      Finset.prod_eq_zero hS (by simp [surfaceFieldActivities])]
    simp [edgeBits,hS]
  · simp only [edgeBits,hS,ite_false,ite_true]
    change ((Real.exp (-(∑ e, K e)) * isingWeight G K (edgeBits S) : ℝ) : ℂ) = _
    rw [normalizedIsingWeight_eq_bondProduct G K S, surfaceFieldActivities_prod marked hS]
    rw [show (∏ e ∈ M, if decide (G.src e ∈ S) = decide (G.dst e ∈ S) then 1 else z) =
        ∏ e, if e ∈ M then (if decide (G.src e ∈ S) = decide (G.dst e ∈ S) then 1 else z) else 1 by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    by_cases hm : e ∈ M <;> simp [disagreementFactor, K, markedParameter, unmarkedBondFactors, hm, z]

omit [Fintype V] in
private theorem negate_activity_prod (S : Finset V) (a : V → ℂ) (v : V) :
    (∏ i ∈ S, Function.update a v (-(a v)) i) =
      (if v ∈ S then (-1 : ℂ) else 1) * ∏ i ∈ S, a i := by
  by_cases h : v ∈ S
  · rw [← Finset.prod_erase_mul S (Function.update a v (-(a v))) h,
      ← Finset.prod_erase_mul S a h, Function.update_self, ite_eq_left h]
    have eq : (∏ i ∈ S.erase v, Function.update a v (-(a v)) i) = ∏ i ∈ S.erase v, a i :=
      Finset.prod_congr rfl (fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) ..)
    rw [eq]
    ring
  · rw [ite_eq_right h, one_mul]
    exact Finset.prod_congr rfl fun i hi => Function.update_of_ne (show i ≠ v from fun eq => h (eq ▸ hi)) ..

/-- Exact agreement with the real two-point function when all the marked
bonds touch the fixed boundary spin. Loops and repeated labels are allowed. -/
theorem surfaceFieldResponse_eq_isingCorrelation (G : Graph V E) (M : Finset E) (g v : V)
    (marked : ∀ e ∈ M, G.src e = g ∨ G.dst e = g) (β h : ℝ) :
    surfaceFieldResponse G M g v β (Real.exp (-2*(β*h)) : ℂ) =
      (isingCorrelation G (markedParameter M (fun _ => β) (β*h)) g v : ℂ) := by
  let K := markedParameter M (fun _ => β) (β*h)
  let z := (Real.exp (-2*(β*h)) : ℂ)
  let c := Real.exp (-(∑ e, K e))
  let a := surfaceFieldActivities G M g z
  let f (s : Bits V) : ℝ := if s g = 0 then isingWeight G K s else 0
  let sign (s : Bits V) : ℝ := spinSign (s v)
  have w (S : Finset V) :
      (∏ e, disagreementFactor (G.src e) (G.dst e) (unmarkedBondFactors M β e) S) * (∏ i ∈ S, a i) =
        ((c*f (edgeBits S) : ℝ) : ℂ) := (normalizedSurfaceWeight_eq G M g marked β h S).symm
  have d : activityPartition G (unmarkedBondFactors M β) Finset.univ a =
      ((c * ∑ s, f s : ℝ) : ℂ) := by
    unfold activityPartition activitySum
    simp only [w, ← ofReal_sum, ← Finset.mul_sum]
    have changeVariable := Equiv.sum_comp negativeSpinEquiv f
    change (∑ S : Finset V, f (edgeBits S)) = _ at changeVariable
    rw [changeVariable]
  have n : activityPartition G (unmarkedBondFactors M β) Finset.univ (Function.update a v (-(a v))) =
      ((c * ∑ s, sign s * f s : ℝ) : ℂ) := by
    unfold activityPartition activitySum
    have read (S : Finset V) : (∏ e, disagreementFactor (G.src e) (G.dst e) (unmarkedBondFactors M β e) S) *
        (∏ i ∈ S, Function.update a v (-(a v)) i) = ((c*(sign (edgeBits S)*f (edgeBits S)) : ℝ) : ℂ) := by
      rw [negate_activity_prod, mul_left_comm, w]
      have hs : (if v ∈ S then (-1:ℂ) else 1) = ((sign (edgeBits S) : ℝ) : ℂ) := by
        by_cases hv : v ∈ S <;> simp [sign, edgeBits,hv]
      rw [hs]
      push_cast
      ring
    simp only [read, ← ofReal_sum, ← Finset.mul_sum]
    have changeVariable := Equiv.sum_comp negativeSpinEquiv (fun s => sign s * f s)
    change (∑ S : Finset V, sign (edgeBits S) * f (edgeBits S)) = _ at changeVariable
    rw [changeVariable]
  change activityPartition G _ _ (Function.update a v (-(a v))) / activityPartition G _ _ a = _
  rw [n,d, ← ofReal_div, mul_div_mul_left _ _ (Real.exp_pos _).ne',
    isingCorrelation_eq_fixedSpinMagnetization G K g v]
  congr 1
  unfold isingFixedSpinMagnetization
  congr 1
  exact Finset.sum_congr rfl fun s _ => by by_cases hs : s g = 0 <;> simp [sign,f,hs]

end
end PaperA.Ising.LeeYang
-/
-- P1 END PaperA.IsingLeeYangSurfaceResponse
