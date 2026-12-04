module

public import PaperA.IsingStaticCollisionUnion
public import PaperA.NativeStaticSharpFreePaths
public import PaperA.StaticRateAtLogEight
public import PaperA.StaticRateAtLogEightCold
public import PaperA.DeepColdCertificateAlgebra
public import PaperA.DeepColdTorusDetours
public import PaperA.DeepColdReturnMajorant
public import PaperA.DeepColdReferenceTilt
public import PaperA.DeepColdChargedCavity
public import PaperA.DeepColdReferenceKernel
public import PaperA.DeepColdCyclePreimages
public import PaperA.DeepColdLatticeReturns
public import PaperA.DeepColdCavityCutSize
public import PaperA.DeepColdCycleAssembly
public import PaperA.DeepColdTransverseReturns
public import PaperA.DeepColdMonotoneWords
public import PaperA.DeepColdTransverseSlicePaths
public import PaperA.DeepColdLayerCycles
public import PaperA.DeepColdLayerSeam
public import PaperA.DeepColdLayerConnectivity
public import PaperA.DeepColdLayerRecovery
public import PaperA.DeepColdNativeCycleFamily
public import PaperA.DeepColdMonotoneRateLimit
public import PaperA.DeepColdMonotoneGenerating
public import PaperA.DeepColdStaticMonotoneBound
public import PaperA.MovingColdWindingUpper
public import PaperA.MovingColdBoxWalk
public import PaperA.MovingColdPortGluing
public import PaperA.MovingColdPortMass
public import PaperA.MovingColdWindingRate
public import PaperA.MovingColdWindingLogarithm
public import PaperA.CriticalWindingRatio

/-!
# J.1 · An independent all-integer static rate

Paper label: sr:thm:rate.

Checked Lean declarations:
- `PaperA.Ising.StaticWinding.native_winding_rate_of_observations`
- `PaperA.Ising.StaticWinding.native_paper_static_rate_complete`
- `PaperA.Ising.StaticWinding.sharpWindingEta_one_eighth_decimal`
- `PaperA.Ising.StaticWinding.native_rate_log_eight_lower`
- `PaperA.Ising.StaticWinding.static_upper_certificate_at_one_eighth_decimal`
- `PaperA.Ising.StaticWinding.bare_membrane_rate_log_eight_decimal`
- `PaperA.Ising.Xi.plusCritical_activity_ge_one_seventh`
- `PaperA.Ising.Xi.plusCritical_penalty_le_log_seven`
- `PaperA.Ising.Xi.plusCritical_penalty_lt_log_eight`
- `PaperA.Ising.StaticWinding.native_rate_log_eight_lower_unconditional`
- `PaperA.Ising.StaticWinding.deepColdStaticUpperCertificate_weight_gt`
- `PaperA.Ising.StaticWinding.deepColdStaticUpperCertificate_lt_membrane`
- `PaperA.Ising.StaticWinding.deepColdStaticUpperCertificate_one_eighth_decimal`
- `PaperA.Ising.StaticWinding.torus_even_insertion_le_reference_detours`
- `PaperA.Ising.StaticWinding.planar_binomial_return_majorant`
- `PaperA.Ising.StaticWinding.deepCold_infinite_diagonal_of_return_majorant`
- `PaperA.Ising.StaticWinding.referenceTilt_positive_partial_le`
- `PaperA.Ising.StaticWinding.torus_wrapping_return_partial_le`
- `PaperA.Ising.StaticWinding.nullPartition_deletion_ratio_ge`
- `PaperA.Ising.StaticWinding.nonbacktrackingReferenceKernel_eq_discounted_simple`
- `PaperA.Ising.StaticWinding.torus_reference_diagonal_le_lattice_add_wrap`
- `PaperA.Ising.StaticWinding.torus_reference_neighbor_sub_activity`
- `PaperA.Ising.StaticWinding.torus_reference_detours_le_of_lattice_diagonal`
- `PaperA.Ising.StaticWinding.torus_axial_whole_components_card_le`
- `PaperA.Ising.StaticWinding.fourDimensionalWalk_return_eq_mixture`
- `PaperA.Ising.StaticWinding.fourDimensionalWalk_positive_even_return_le`
- `PaperA.Ising.StaticWinding.lattice_nonbacktracking_reference_diagonal_lt`
- `PaperA.Ising.StaticWinding.torus_deepCold_even_insertion`
- `PaperA.Ising.StaticWinding.torus_deepCold_null_cavity`
- `PaperA.Ising.StaticWinding.tendsto_deepColdEffectiveActivityOnTorus`
- `PaperA.Ising.StaticWinding.torus_even_cavity_cut_card_le`
- `PaperA.Ising.StaticWinding.torus_axial_family_cavity_weight_le`
- `PaperA.Ising.StaticWinding.native_axial_winding_ratio_ge_cycle_family`
- `PaperA.Ising.StaticWinding.zeroDisplacementWeight_even_card_mul_ge`
- `PaperA.Ising.StaticWinding.zeroDisplacementWeight_ge_box`
- `PaperA.Ising.StaticWinding.monotoneTransverse_return_weight_ge`
- `PaperA.Ising.StaticWinding.transversePrefixPosition_injective`
- `PaperA.Ising.StaticWinding.monotoneTransversePartial_mono_cutoff`
- `PaperA.Ising.StaticWinding.continuous_monotoneTransversePartial`
- `PaperA.Ising.StaticWinding.transverseSlice_simplePath_of_monotone_word`
- `PaperA.Ising.StaticWinding.layerWordPath_end`
- `PaperA.Ising.StaticWinding.layerWordChain_even`
- `PaperA.Ising.StaticWinding.layerWordSupport_card`
- `PaperA.Ising.StaticWinding.layerWordChain_homology`
- `PaperA.Ising.StaticWinding.layerWordSupport_whole`
- `PaperA.Ising.StaticWinding.transverseSlicePathBond_support_injective`
- `PaperA.Ising.StaticWinding.layerWordSupport_injective`
- `PaperA.Ising.StaticWinding.native_deepCold_winding_ratio_ge_monotone`
- `PaperA.Ising.StaticWinding.native_deepCold_winding_ratio_finite_lower`
- `PaperA.Ising.StaticWinding.native_deepCold_winding_ratio_large_lower`
- `PaperA.Ising.StaticWinding.native_deepCold_rate_le_partial`
- `PaperA.Ising.StaticWinding.monotoneTransversePartial_eq_sum`
- `PaperA.Ising.StaticWinding.tendsto_monotoneTransversePartial`
- `PaperA.Ising.StaticWinding.native_deepCold_static_monotone_upper`
- `PaperA.Ising.StaticWinding.native_rate_log_eight_interval`
- `PaperA.Ising.StaticWinding.class_partition_ratio_le_one`
- `PaperA.Ising.StaticWinding.native_winding_ratio_le_one`
- `PaperA.Ising.StaticWinding.native_moving_cold_winding_upper`
- `PaperA.Ising.StaticWinding.shiftedBox_reach_integerWalk`
- `PaperA.Ising.StaticWinding.admissibleClass_of_axial_integerWalk`
- `PaperA.Ising.StaticWinding.twoPortWindingEvent_admissible`
- `PaperA.Ising.StaticWinding.twoPortWindingEvent_fk_ge`
- `PaperA.Ising.StaticWinding.native_axial_fk_winding_ge_portFloor`
- `PaperA.Ising.StaticWinding.movingColdWindingConstant_pos`
- `PaperA.Ising.StaticWinding.native_moving_cold_winding_bounds`
- `PaperA.Ising.StaticWinding.native_moving_cold_winding_log_error`
- `PaperA.Ising.StaticWinding.native_moving_cold_winding_relative_limit`
- `PaperA.Ising.StaticWinding.criticalWindingAxisConstant_pos`
- `PaperA.Ising.StaticWinding.native_critical_axis_fk_winding_lower`
- `PaperA.Ising.StaticWinding.native_critical_winding_ratio_bounds`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKSurfaceTensionLimit block
/-
module

public import PaperA.FKSurfaceIncidentIsing
public import PaperA.IsingTwoFaceGinibre
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The finite incident-edge surface free energy, its temperature
derivative, and the large-scale estimate from a common positive limit. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox

noncomputable section
open scoped Classical BigOperators
open PaperA.FK PaperA.Ising

theorem surfaceIncidentIsingRatio_pos (T L d : ℕ) (β : ℝ) :
    0 < surfaceIncidentIsingRatio T L d β := by
  let G := surfaceSplitBoundaryGraph T L d
  let K := removeIsingCouplings (fun _ => β) (surfaceBoundaryOnlyBonds T L d)
  have different : (Sum.inl false : SplitBoundaryVertex (surfaceFullBoundary T L d)) ≠ .inl true := by
    intro eq
    cases eq
  unfold surfaceIncidentIsingRatio
  dsimp only
  exact div_pos (isingTwoFacePartition_pos G K different 0 1)
    (isingTwoFacePartition_pos G K different 0 0)

/-- Minus the normalized log of the opposite-to-aligned partition ratio. -/
def incidentSurfaceLogRate (T L d : ℕ) (β : ℝ) : ℝ :=
  -Real.log (surfaceIncidentIsingRatio T L d β) / (L : ℝ)^3

/-- Only bonds incident to the interior contribute to the derivative. -/
def incidentSurfaceResponse (T L d : ℕ) (β : ℝ) : ℝ :=
  let G := surfaceSplitBoundaryGraph T L d
  let S := surfaceBoundaryOnlyBonds T L d
  let K := removeIsingCouplings (fun _ => β) S
  (∑ e, removeIsingCouplings (fun _ => 1) S e *
    (isingTwoFaceEdgeExpectation G K (.inl false) (.inl true) 0 0 e -
      isingTwoFaceEdgeExpectation G K (.inl false) (.inl true) 0 1 e)) / (L : ℝ)^3

private theorem scale_incidentCouplings {E : Type*} (S : Finset E) (β : ℝ) :
    (fun e => β * removeIsingCouplings (fun _ => 1) S e) = removeIsingCouplings (fun _ => β) S := by
  funext e
  by_cases he : e ∈ S <;> simp only [removeIsingCouplings,he,ite_true,ite_false,mul_zero,mul_one]

set_option maxHeartbeats 850000 in
theorem hasDerivAt_incidentSurfaceLogRate (T L d : ℕ) (β : ℝ) :
    HasDerivAt (incidentSurfaceLogRate T L d) (incidentSurfaceResponse T L d β) β := by
  let G := surfaceSplitBoundaryGraph T L d
  let S := surfaceBoundaryOnlyBonds T L d
  let J := removeIsingCouplings (fun _ => 1) S
  have different : (Sum.inl false : SplitBoundaryVertex (surfaceFullBoundary T L d)) ≠ .inl true := by
    intro eq
    cases eq
  have dβ := (hasDerivAt_log_isingTwoFacePartition_ratio G J different β).div_const ((L : ℝ)^3)
  have log_eq : (fun t => Real.log (isingTwoFacePartition G (fun e => t*J e)
        (.inl false) (.inl true) 0 0 / isingTwoFacePartition G (fun e => t*J e)
        (.inl false) (.inl true) 0 1) / (L : ℝ)^3) = incidentSurfaceLogRate T L d := by
    funext t
    change Real.log (isingTwoFacePartition G (fun e => t*removeIsingCouplings (fun _ => 1) S e)
        (.inl false) (.inl true) 0 0 / isingTwoFacePartition G
        (fun e => t*removeIsingCouplings (fun _ => 1) S e) (.inl false) (.inl true) 0 1) /
      (L : ℝ)^3 = _
    rw [scale_incidentCouplings S t]
    let K := removeIsingCouplings (fun _ => t) S
    have H₀ := (isingTwoFacePartition_pos G K different 0 0).ne'
    have H₁ := (isingTwoFacePartition_pos G K different 0 1).ne'
    unfold incidentSurfaceLogRate surfaceIncidentIsingRatio
    dsimp only
    rw [Real.log_div H₀ H₁, Real.log_div H₁ H₀]
    ring
  rw [log_eq] at dβ
  unfold incidentSurfaceResponse
  dsimp only
  rw [← scale_incidentCouplings S β]
  exact dβ

/-- Ginibre's lower bound permits the derivative sum to retain just a selected set
of bonds, such as the bonds normal to the interface. -/
theorem incidentSurfaceResponse_ge_selectedBonds (T L d : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (A : Finset (SurfaceBond T L d)) :
    let G := surfaceSplitBoundaryGraph T L d
    let S := surfaceBoundaryOnlyBonds T L d
    let K := removeIsingCouplings (fun _ => β) S
    let m (b : Bit) := isingTwoFaceSiteExpectation G K (.inl false) (.inl true) b
    (∑ e ∈ A, removeIsingCouplings (fun _ => 1) S e *
      |m 0 (G.src e)*m 1 (G.dst e) - m 1 (G.src e)*m 0 (G.dst e)|) / (L : ℝ)^3 ≤
      incidentSurfaceResponse T L d β := by
  let G := surfaceSplitBoundaryGraph T L d
  let S := surfaceBoundaryOnlyBonds T L d
  let w := removeIsingCouplings (fun _ => 1) S
  let K := removeIsingCouplings (fun _ => β) S
  let m (b : Bit) := isingTwoFaceSiteExpectation G K (.inl false) (.inl true) b
  have different : (Sum.inl false : SplitBoundaryVertex (surfaceFullBoundary T L d)) ≠ .inl true := by
    intro eq
    cases eq
  have K_nonneg (e) : 0 ≤ K e := by
    unfold K removeIsingCouplings
    split
    · exact le_rfl
    · exact hβ
  have w_nonneg (e) : 0 ≤ w e := by
    unfold w removeIsingCouplings
    split <;> norm_num
  let diff (e) := isingTwoFaceEdgeExpectation G K (.inl false) (.inl true) 0 0 e -
    isingTwoFaceEdgeExpectation G K (.inl false) (.inl true) 0 1 e
  let determinant (e) := m 0 (G.src e)*m 1 (G.dst e) - m 1 (G.src e)*m 0 (G.dst e)
  have compare (e) : |determinant e| ≤ diff e :=
    isingTwoFace_ginibre G K K_nonneg different (G.src e) (G.dst e)
  change (∑ e ∈ A, w e * |determinant e|) / (L : ℝ)^3 ≤
    (∑ e, w e * diff e) / (L : ℝ)^3
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (compare e) (w_nonneg e))).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
    (fun e _ _ => mul_nonneg (w_nonneg e) ((abs_nonneg _).trans (compare e)))

theorem incidentSurfaceResponse_nonneg (T L d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ incidentSurfaceResponse T L d β := by
  simpa only [Finset.sum_empty, zero_div] using
    incidentSurfaceResponse_ge_selectedBonds T L d hβ ∅

/-- The normalized log partition ratio is increasing in the coupling. -/
theorem incidentSurfaceLogRate_monotoneOn (T L d : ℕ) :
    MonotoneOn (incidentSurfaceLogRate T L d) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun β _ => (hasDerivAt_incidentSurfaceLogRate T L d β).continuousAt.continuousWithinAt
  · exact fun β _ => (hasDerivAt_incidentSurfaceLogRate T L d β).differentiableAt.differentiableWithinAt
  · intro β hβ
    rw [(hasDerivAt_incidentSurfaceLogRate T L d β).deriv]
    exact incidentSurfaceResponse_nonneg T L d (interior_subset hβ)

end
end PaperA.Ising.FreeLatticeBox

namespace PaperA.FK.LocalArmDensity

open PaperA.Ising.FreeLatticeBox Filter Set
open scoped Topology

/-- The same thermodynamic limit along each fixed positive aspect ratio. -/
def IncidentSurfaceTensionLimit (β τ : ℝ) : Prop :=
  ∀ δ ∈ Ioc (0:ℝ) 1,
    Tendsto (fun L : ℕ => incidentSurfaceLogRate L L ⌊δ*(L : ℝ)⌋₊ β) atTop (𝓝 τ)

/-- A positive common limit gives a single exponential coefficient,
independent of the aspect ratio. -/
theorem incident_surface_exponent_of_positive_limit {β τ b : ℝ} (hbτ : b < τ)
    (limit : IncidentSurfaceTensionLimit β τ) :
    ∀ δ ∈ Ioc (0:ℝ) 1, ∀ L₀ : ℕ, ∃ L ≥ L₀,
      surfaceIncidentIsingRatio L L ⌊δ*(L : ℝ)⌋₊ β ≤ Real.exp (-(b*(L : ℝ)^3)) := by
  intro δ hδ L₀
  have eventually := (tendsto_order.1 (limit δ hδ)).1 b hbτ
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually
  let L := max (max L₀ N) 1
  have above : L₀ ≤ L := (le_max_left L₀ N).trans (le_max_left _ _)
  have cutoff : N ≤ L := (le_max_right L₀ N).trans (le_max_left _ _)
  have one : 1 ≤ L := le_max_right _ _
  have pos : 0 < (L : ℝ)^3 := pow_pos (by exact_mod_cast (show 0 < L by omega)) 3
  have estimate := hN L cutoff
  let R := surfaceIncidentIsingRatio L L ⌊δ*(L : ℝ)⌋₊ β
  change b < -Real.log R / (L : ℝ)^3 at estimate
  refine ⟨L,above,?_⟩
  apply (Real.log_le_iff_le_exp (surfaceIncidentIsingRatio_pos _ _ _ _)).mp
  have h := (lt_div_iff₀ pos).mp estimate
  linarith only [h]

end PaperA.FK.LocalArmDensity

namespace PaperA.FK.SlabEnlargement

open PaperA.FK.LocalArmDensity Set

/-- D.1 when the incident-edge surface tension is a common positive
thermodynamic limit and the half-space input holds. -/
theorem exists_admissibleTriple_of_positive_incident_surfaceTension {β q τ : ℝ} (hβ : 0 < β)
    (below : isingBondIntens β < q) (hq : q < 1) (hτ : 0 < τ)
    (limit : IncidentSurfaceTensionLimit β τ)
    (aFree : AnalyticOnNhd ℝ (halfBoxContactSpinLimit false β) (Ioi 0))
    (aWired : AnalyticOnNhd ℝ (halfBoxContactSpinLimit true β) (Ioi 0))
    (high : ∀ h ≥ 1, halfBoxContactSpinLimit true β h = halfBoxContactSpinLimit false β h) :
    ∃ k c r₀, AdmissibleTriple q k c r₀ :=
  exists_admissibleTriple_of_incidentIsing_and_analytic_halfSpace hβ below hq
    (by positivity : 0 < τ/2) (incident_surface_exponent_of_positive_limit (by linarith) limit)
    aFree aWired high

end PaperA.FK.SlabEnlargement
-/
-- P1 END PaperA.FKSurfaceTensionLimit

-- P1 SOURCE PaperA.IsingFreeRectangles block
/-
module

public import PaperA.IsingFiniteGraphGKS
public import PaperA.IsingXiBoxEmbedding

/-! Free rectangular nearest-neighbour graphs, their shifted inclusions,
and straight-axis path lower bounds. -/

@[expose] public section
namespace PaperA.Ising.FreeLatticeBox
noncomputable section
open scoped Classical
open PaperA.FK PaperA.Cubical

abbrev RectVertex (top : Axis → ℕ) := (j : Axis) → Fin (top j + 1)

abbrev RectBond (top : Axis → ℕ) := {e : Axis × RectVertex top // (e.2 e.1).val < top e.1}

instance (top : Axis → ℕ) : Fintype (RectBond top) := Fintype.ofFinite _

def rectGraph (top : Axis → ℕ) : Graph (RectVertex top) (RectBond top) where
  src e := e.val.2
  dst e := Function.update e.val.2 e.val.1 ⟨(e.val.2 e.val.1).val + 1, by have := e.property; omega⟩

theorem rectGraph_cube (r : ℕ) : rectGraph (fun _ => 2*r) = boxGraph r := rfl

theorem rectGraph_dst_val {top : Axis → ℕ} (e : RectBond top) (j : Axis) :
    ((rectGraph top).dst e j).val = (e.val.2 j).val + if j = e.val.1 then 1 else 0 := by
  by_cases hj : j = e.val.1
  · subst j
    simp [rectGraph]
  · simp [rectGraph, hj]

variable {top big : Axis → ℕ}

def rectShiftVertex (off : Axis → ℕ) (h : ∀ j, off j + top j ≤ big j) :
    RectVertex top ↪ RectVertex big where
  toFun u j := ⟨(u j).val + off j, by have := (u j).isLt; have := h j; omega⟩
  inj' := by
    intro u v huv
    funext j
    apply Fin.ext
    have he := congrArg (fun w : RectVertex big => (w j).val) huv
    change (u j).val + off j = (v j).val + off j at he
    omega

@[simp] theorem rectShiftVertex_val (off : Axis → ℕ) (h : ∀ j, off j + top j ≤ big j)
    (u : RectVertex top) (j : Axis) : (rectShiftVertex off h u j).val = (u j).val + off j := rfl

def rectShiftEdge (off : Axis → ℕ) (h : ∀ j, off j + top j ≤ big j) :
    RectBond top ↪ RectBond big where
  toFun e := ⟨(e.val.1, rectShiftVertex off h e.val.2), by
    change (e.val.2 e.val.1).val + off e.val.1 < big e.val.1
    have := e.property
    have := h e.val.1
    omega⟩
  inj' := by
    intro u v huv
    exact Subtype.ext (Prod.ext (congrArg (fun e : RectBond big => e.val.1) huv)
      ((rectShiftVertex off h).injective (congrArg (fun e : RectBond big => e.val.2) huv)))

def rectEmbedding (off : Axis → ℕ) (h : ∀ j, off j + top j ≤ big j) :
    (rectGraph top).Embedding (rectGraph big) where
  vertex := rectShiftVertex off h
  edge := rectShiftEdge off h
  src_eq _ := rfl
  dst_eq e := by
    funext j
    apply Fin.ext
    simp only [rectGraph_dst_val, rectShiftVertex_val]
    change (e.val.2 j).val + off j + (if j = e.val.1 then 1 else 0) = _
    omega

def rectCorrelation (top : Axis → ℕ) (x : ℝ) (u v : RectVertex top) : ℝ :=
  sourceCorrelation (rectGraph top) (fun _ => x) u v

theorem rectCorrelation_le_shift {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (off : Axis → ℕ) (h : ∀ j, off j + top j ≤ big j) (u v : RectVertex top) :
    rectCorrelation top x u v ≤ rectCorrelation big x (rectShiftVertex off h u) (rectShiftVertex off h v) :=
  sourceCorrelation_le_embedding (rectEmbedding off h) (fun _ => x) (fun _ => ⟨hx,hx1⟩) u v

def axisLane (d : Axis) (u : RectVertex top) (a : Fin (top d+1)) : RectVertex top :=
  Function.update u d a

/-- In a free rectangle, the retained straight-axis path supplies its
product activity between the two displayed points. -/
theorem rectCorrelation_axisLane_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (d : Axis) (u : RectVertex top) (a : Fin (top d+1)) (k : ℕ) (hk : a.val + k ≤ top d) :
    x^k ≤ rectCorrelation top x (axisLane d u a) (axisLane d u ⟨a.val+k, by omega⟩) := by
  induction k with
  | zero =>
    have h : (⟨a.val+0, by omega⟩ : Fin (top d+1)) = a := Fin.ext rfl
    simp only [h, pow_zero]
    exact (sourceCorrelation_self (rectGraph top) (fun _ => x) (fun _ => hx) _).ge
  | succ k ih =>
    let b : Fin (top d+1) := ⟨a.val+k, by omega⟩
    let e : RectBond top := ⟨(d,axisLane d u b), by
      change (axisLane d u b d).val < top d
      simp [axisLane, b]
      omega⟩
    have he : (rectGraph top).dst e = axisLane d u ⟨a.val+(k+1), by omega⟩ := by
      funext j
      apply Fin.ext
      rw [rectGraph_dst_val]
      by_cases hj : j = d
      · subst j
        simp [axisLane, b, e, Nat.add_assoc]
      · simp [axisLane, b, e, hj]
    have hOne := sourceCorrelation_ge_edge (rectGraph top) (fun _ => x) (fun _ => ⟨hx,hx1⟩) e
    rw [he] at hOne
    have hAssoc := sourceCorrelation_ge_mul (rectGraph top) (fun _ => x) (fun _ => ⟨hx,hx1⟩)
      (axisLane d u a) (axisLane d u b) (axisLane d u ⟨a.val+(k+1), by omega⟩)
    rw [pow_succ]
    exact (mul_le_mul (ih (by omega)) hOne hx
      (sourceCorrelation_nonneg _ _ (fun _ => hx) _ _)).trans hAssoc

end
end PaperA.Ising.FreeLatticeBox
-/
-- P1 END PaperA.IsingFreeRectangles

-- P1 SOURCE PaperA.IsingStaticCollisionUnion block
/-
module

public import PaperA.IsingStaticNativeRate
public import PaperA.IsingStaticCollisionPathMass

/-! Sum the winding collision estimates over the actual torus roots and
ordered pairs of free-box vertices. The exploration must supply the event
cover, separation and the summed mass estimate for each ordered pair. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators ENNReal NNReal
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi PaperA.Relay.Current

abbrev CollisionIndex (L : ℕ) :=
  Vertex L × (BoxVertex (L^4) × BoxVertex (L^4))

def CollisionSeparated (L : ℕ) (u v : BoxVertex (L^4)) : Prop :=
  ∃ i : Axis, L ≤ (cubeLatticePoint (L^4) v i - cubeLatticePoint (L^4) u i).natAbs

/-- Distinct integer lifts of one torus vertex are at least one period apart
in some coordinate. -/
theorem collisionSeparated_of_distinct_congruent (L : ℕ) {u v : BoxVertex (L^4)}
    (hne : u ≠ v)
    (hmod : ∀ i, (L : ℤ) ∣ cubeLatticePoint (L^4) v i - cubeLatticePoint (L^4) u i) :
    CollisionSeparated L u v := by
  have hpoint : cubeLatticePoint (L^4) v ≠ cubeLatticePoint (L^4) u :=
    fun h => hne ((cubeLatticePoint_injective _ h).symm)
  obtain ⟨i,hi⟩ : ∃ i, cubeLatticePoint (L^4) v i ≠ cubeLatticePoint (L^4) u i := by
    by_contra! h
    exact hpoint (funext h)
  obtain ⟨k,hk⟩ := hmod i
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact hi (sub_eq_zero.mp hk)
  refine ⟨i, ?_⟩
  rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  simpa using Nat.mul_le_mul_left L (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk0))


theorem cubeCorrelation_le_collision_envelope {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hDecay : FreeLimitSubcriticalDecay x) (L : ℕ) {u v : BoxVertex (L^4)}
    (hSep : CollisionSeparated L u v) :
    cubeCorrelation x (L^4) u v ≤ Real.exp (-(nativeAxialMass hx hx1 * (L : ℝ))) := by
  let C := canonicalFreeIsingLimit hx hx1 hDecay
  let a := cubeLatticePoint (L^4) u
  let b := cubeLatticePoint (L^4) v
  obtain ⟨i,hi⟩ := hSep
  have htrans : freeLimitPair x a b = freeLimitPair x 0 (b - a) := by
    simpa [sub_eq_add_neg] using (freeLimitPair_translate hx.le hx1 a b (-a)).symm
  have hmass : nativeAxialMass hx hx1 = C.mass := by
    simpa only [FreeIsingLimitInput.correlationLength, inv_inv] using
      nativeAxialMass_eq_free_inverse_length hx hx1 hDecay
  calc
    _ ≤ freeLimitPair x a b := cubeCorrelation_le_freeLimitPair hx.le hx1 _ _ _
    _ = C.correlation (b-a) := htrans
    _ ≤ Real.exp (-(C.mass * (((b-a) i).natAbs : ℝ))) := C.correlation_le_coordinate_exp _ _
    _ ≤ _ := by
      rw [hmass, Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left (show (L : ℝ) ≤ (((b-a) i).natAbs : ℝ) by
        exact_mod_cast hi) C.mass_pos.le
      linarith

theorem collisionIndex_card (L : ℕ) :
    Fintype.card (CollisionIndex L) = L^4 * (2*L^4+1)^8 := by
  simp [CollisionIndex, Vertex, BoxVertex, Fintype.card_pi, ← pow_add]

private theorem tsum_covered_event_le {A I : Type*} [Fintype I] (weight : A → ℝ≥0∞)
    (event : A → Prop) (observed : I → A → Prop)
    (hCover : ∀ a, event a → ∃ i, observed i a) :
    (∑' a, if event a then weight a else 0) ≤
      ∑ i, ∑' a, if observed i a then weight a else 0 := by
  let f (i : I) (a : A) := if observed i a then weight a else 0
  have hswap : (∑' a, ∑ i, f i a) = ∑ i, ∑' a, f i a :=
    Summable.tsum_finsetSum (fun i _ => CompleteLattice.summable)
  rw [← hswap]
  apply tsum_le_tsum
  intro a
  by_cases ha : event a
  · obtain ⟨i,hi⟩ := hCover a ha
    simpa [f, hi, ha] using
      (Finset.single_le_sum (f := fun j => f j a) (fun _ _ => zero_le) (Finset.mem_univ i))
  · simp [ha]

abbrev CollisionFreeCurrent (L : ℕ) :=
  CurrentOn (boxGraph (L^4)) Finset.univ 0

abbrev CollisionTorusCurrent (L : ℕ) [NeZero L] :=
  CurrentOn (graph L) Finset.univ 0

def collisionFreePartition (L : ℕ) (w : ℝ) : ℝ≥0∞ :=
  currentPartition (boxGraph (L^4)) Finset.univ (fun _ => isingCoupling w) 0

def collisionTorusPartition (L : ℕ) [NeZero L] (w : ℝ) : ℝ≥0∞ :=
  currentPartition (graph L) Finset.univ (fun _ => isingCoupling w) 0

def collisionPairWeight {L : ℕ} [NeZero L] (w : ℝ)
    (p : CollisionFreeCurrent L × CollisionTorusCurrent L) : ℝ≥0∞ :=
  currentWeight (fun _ => isingCoupling w) p.1.val *
    currentWeight (fun _ => isingCoupling w) p.2.val

def CollisionEventInput (L : ℕ) [NeZero L] (w : ℝ) (event : (Bond L → ℕ) → Prop) : Prop :=
  ∃ observed : CollisionIndex L → CollisionFreeCurrent L × CollisionTorusCurrent L → Prop,
    (∀ p : CollisionFreeCurrent L × CollisionTorusCurrent L,
      event p.2.val → ∃ i, observed i p) ∧
    (∀ i p, observed i p → CollisionSeparated L i.2.1 i.2.2) ∧
    (∀ i, (∑' p, if observed i p then collisionPairWeight w p else 0) ≤
      ENNReal.ofReal (cubeCorrelation (Real.exp (-w)) (L^4) i.2.1 i.2.2) *
        (collisionFreePartition L w * collisionTorusPartition L w))

def CollisionObservationInput (L : ℕ) [NeZero L] (w : ℝ) (axis : Axis) : Prop :=
  CollisionEventInput L w (hasAxialWindingSupport axis)

theorem current_collision_mass_of_observations {L : ℕ} [NeZero L] {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (event : (Bond L → ℕ) → Prop)
    (hObs : CollisionEventInput L w event) :
    (∑' n : CollisionTorusCurrent L, if event n.val then currentWeight (fun _ => isingCoupling w) n.val else 0) ≤
      ENNReal.ofReal (currentCollisionPrefactor L * Real.exp
        (-(nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) * (L : ℝ)))) *
        collisionTorusPartition L w := by
  let hx := Real.exp_pos (-w)
  let hx1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  let m := nativeAxialMass hx hx1
  let e := Real.exp (-(m * (L : ℝ)))
  let Zf := collisionFreePartition L w
  let Zt := collisionTorusPartition L w
  let A (p : CollisionFreeCurrent L × CollisionTorusCurrent L) := event p.2.val
  let B (n : CollisionTorusCurrent L) := if event n.val then
    currentWeight (fun _ => isingCoupling w) n.val else 0
  obtain ⟨observed,hCover,hSep,hPair⟩ := hObs
  have hbound (i : CollisionIndex L) :
      (∑' p, if observed i p then collisionPairWeight w p else 0) ≤
        ENNReal.ofReal e * (Zf * Zt) := by
    by_cases h : ∃ p, observed i p
    · obtain ⟨p,hp⟩ := h
      refine (hPair i).trans ?_
      gcongr
      exact cubeCorrelation_le_collision_envelope hx hx1 hDecay L (hSep i p hp)
    · simp [not_exists.mp h]
  have hprod :
      (∑' p, if A p then collisionPairWeight w p else 0) = Zf * (∑' n, B n) := by
    rw [tsum_prod']
    unfold Zf collisionFreePartition currentPartition
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro f
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    by_cases hn : event n.val <;> simp [A,B,collisionPairWeight,hn]
  have hs := (tsum_covered_event_le (collisionPairWeight w) A observed hCover).trans
    (Finset.sum_le_sum (fun i _ => hbound i))
  rw [hprod, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, collisionIndex_card] at hs
  have hC : ENNReal.ofReal (currentCollisionPrefactor L * e) =
      (↑(L^4 * (2*L^4+1)^8 : ℕ) : ℝ≥0∞) * ENNReal.ofReal e := by
    rw [ENNReal.ofReal_mul (by unfold currentCollisionPrefactor windingPrefactor; positivity)]
    congr 1
    have hc : currentCollisionPrefactor L = ((L^4 * (2*L^4+1)^8 : ℕ) : ℝ) := by
      push_cast
      unfold currentCollisionPrefactor windingPrefactor
      ring
    rw [hc, ENNReal.ofReal_natCast]
  change (∑' n, B n) ≤ ENNReal.ofReal (currentCollisionPrefactor L * e) * Zt
  have hZf0 : Zf ≠ 0 := by
    unfold Zf collisionFreePartition
    rw [currentPartition_eq_cosh_sourceSum]
    exact mul_ne_zero (coshFactor_ne_zero _ _) (ENNReal.ofReal_ne_zero_iff.mpr
      (sourceSum_zero_pos _ _ (maskedTanh_nonneg _ _)))
  have hZft : Zf ≠ ⊤ := by
    unfold Zf collisionFreePartition
    rw [currentPartition_eq_cosh_sourceSum]
    exact ENNReal.mul_ne_top (coshFactor_ne_top _ _) ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_left hZf0 hZft).mp
  rw [hC]
  convert hs using 1 <;> ac_rfl

theorem current_collision_input_of_observations {w : ℝ} (hw : 0 < w) (axis : Axis)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hObs : ∀ L : ℕ, ∀ hL : 5 ≤ L, letI : NeZero L := ⟨by omega⟩
      CollisionObservationInput L w axis) :
    CurrentCollisionInput w
      (nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) axis := by
  intro L hL
  letI : NeZero L := ⟨by omega⟩
  exact current_collision_mass_of_observations hw hDecay _ (hObs L hL)

theorem native_winding_rate_of_observations {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hObs : ∀ L : ℕ, ∀ hL : 5 ≤ L, letI : NeZero L := ⟨by omega⟩
      CollisionObservationInput L w (0 : Axis)) :
    Filter.Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L) / (L : ℝ))
        Filter.atTop (nhds (sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)))) ∧
      0 < sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)) :=
  native_winding_rate_of_collision hw hDecay
    (current_collision_input_of_observations hw 0 hDecay hObs)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticCollisionUnion

-- P1 SOURCE PaperA.IsingStaticFreeAxisBoxes block
/-
module

public import PaperA.IsingFreeRectangles
public import PaperA.IsingXiCanonicalFreeLimit
public import PaperA.IsingStaticRateLimits

/-! The free boxes `B_(n,m)` used in the static-rate characterization.
Their FK connectivities converge to the same axial free limit. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.Ising.FreeLatticeBox PaperA.Ising.Xi

def axisBoxTop (d : Axis) (n m : ℕ) (j : Axis) : ℕ := 2*m + if j = d then n else 0

def axisBoxStart (d : Axis) (n m : ℕ) : RectVertex (axisBoxTop d n m) :=
  fun j => ⟨m, by unfold axisBoxTop; omega⟩

def axisBoxFinish (d : Axis) (n m : ℕ) : RectVertex (axisBoxTop d n m) :=
  fun j => ⟨m + (if j = d then n else 0), by unfold axisBoxTop; omega⟩

def axisBoxConnection (x : ℝ) (d : Axis) (n m : ℕ) : ℝ :=
  rectCorrelation (axisBoxTop d n m) x (axisBoxStart d n m) (axisBoxFinish d n m)

theorem axisBoxConnection_eq_fk {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (d : Axis) (n m : ℕ) :
    axisBoxConnection x d n m =
      graphEvent (rectGraph (axisBoxTop d n m)) (bondFromActivity (fun _ => x))
        (fun A => Reach (rectGraph (axisBoxTop d n m)) A (axisBoxStart d n m) (axisBoxFinish d n m)) :=
  sourceCorrelation_eq_fk_connected _ _ (fun _ => ⟨hx,hx1⟩) _ _

theorem axisBoxConnection_ge_power {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (d : Axis) (n m : ℕ) :
    x^n ≤ axisBoxConnection x d n m := by
  let u := axisBoxStart d n m
  have hr : axisLane d u (u d) = u := Function.update_eq_self d u
  have hl : (u d).val + n ≤ axisBoxTop d n m d := by
    change m + n ≤ axisBoxTop d n m d
    simp [axisBoxTop]
    omega
  have he : axisLane d u ⟨(u d).val+n, by omega⟩ = axisBoxFinish d n m := by
    funext j
    apply Fin.ext
    by_cases hj : j = d
    · subst j
      simp [axisLane, axisBoxFinish, u, axisBoxStart]
    · simp [axisLane, axisBoxFinish, u, axisBoxStart, hj]
  have h := rectCorrelation_axisLane_lower hx hx1 d u (u d) n hl
  rwa [hr, he] at h

theorem axisBoxConnection_mono_margin {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (d : Axis) (n : ℕ) : Monotone (axisBoxConnection x d n) := by
  intro m M h
  let off (_ : Axis) := M-m
  have hfit (j : Axis) : off j + axisBoxTop d n m j ≤ axisBoxTop d n M j := by
    unfold off axisBoxTop
    omega
  have h0 : rectShiftVertex off hfit (axisBoxStart d n m) = axisBoxStart d n M := by
    funext j
    apply Fin.ext
    change m+(M-m)=M
    omega
  have h1 : rectShiftVertex off hfit (axisBoxFinish d n m) = axisBoxFinish d n M := by
    funext j
    apply Fin.ext
    change m + (if j=d then n else 0) + (M-m) = M + (if j=d then n else 0)
    omega
  unfold axisBoxConnection
  have hh := rectCorrelation_le_shift hx hx1 off hfit (axisBoxStart d n m) (axisBoxFinish d n m)
  rwa [h0,h1] at hh

theorem axisBoxConnection_le_freeLimit {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (d : Axis) (n m : ℕ) : axisBoxConnection x d n m ≤ freeLimitCorrelation x (latticeAxisPoint d n) := by
  let r := n+m
  let off (_ : Axis) := n
  have hfit (j : Axis) : off j + axisBoxTop d n m j ≤ 2*r := by
    unfold off axisBoxTop r
    split <;> omega
  let u : BoxVertex r := rectShiftVertex off hfit (axisBoxStart d n m)
  let v : BoxVertex r := rectShiftVertex off hfit (axisBoxFinish d n m)
  have hu : cubeLatticePoint r u = 0 := by
    funext j
    change (((m+n : ℕ) : ℤ) - r) = 0
    simp [r, Int.natCast_add] <;> omega
  have hv : cubeLatticePoint r v = latticeAxisPoint d (n : ℤ) := by
    funext j
    change (((m+(if j=d then n else 0)+n : ℕ) : ℤ) - r) = latticeAxisPoint d (n : ℤ) j
    by_cases hj : j=d <;> simp [hj, latticeAxisPoint, r, Int.natCast_add] <;> omega
  have hmono : axisBoxConnection x d n m ≤ cubeCorrelation x r u v :=
    rectCorrelation_le_shift hx hx1 off hfit (axisBoxStart d n m) (axisBoxFinish d n m)
  exact hmono.trans (by
    have h := cubeCorrelation_le_freeLimitPair hx hx1 r u v
    rw [hu,hv] at h
    exact h)

theorem freeVolumePair_le_axisBoxConnection {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (d : Axis) (n r m : ℕ) (hr : r ≤ m) :
    freeVolumePair x r 0 (latticeAxisPoint d (n : ℤ)) ≤ axisBoxConnection x d n m := by
  have h0 : InFreeCube r (0 : LatticeVertex) := by intro j; simp
  by_cases hn : InFreeCube r (latticeAxisPoint d (n : ℤ))
  · rw [freeVolumePair_eq h0 hn]
    let off (_ : Axis) := m-r
    have hfit (j : Axis) : off j + 2*r ≤ axisBoxTop d n m j := by
      unfold off axisBoxTop
      omega
    have h0' : rectShiftVertex off hfit (vertexOfLatticePoint h0) = axisBoxStart d n m := by
      funext j
      apply Fin.ext
      have h := congrFun (cubeLatticePoint_vertexOfLatticePoint h0) j
      change ((vertexOfLatticePoint h0 j).val : ℤ) - r = 0 at h
      change (vertexOfLatticePoint h0 j).val + (m-r) = m
      omega
    have h1' : rectShiftVertex off hfit (vertexOfLatticePoint hn) = axisBoxFinish d n m := by
      let y : BoxVertex r := vertexOfLatticePoint hn
      funext j
      apply Fin.ext
      have h := congrFun (cubeLatticePoint_vertexOfLatticePoint hn) j
      change ((y j).val : ℤ) - r = latticeAxisPoint d (n : ℤ) j at h
      change (y j).val + (m-r) = m+(if j=d then n else 0)
      by_cases hj : j = d
      · subst j
        have he : latticeAxisPoint d (n : ℤ) d = n := by simp [latticeAxisPoint]
        have hval : ((y d).val : ℤ) - r = (n : ℤ) := h.trans he
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right hj]
        have he : latticeAxisPoint d (n : ℤ) j = 0 := by simp [latticeAxisPoint, hj]
        rw [he] at h
        omega
    have h := rectCorrelation_le_shift hx hx1 off hfit (vertexOfLatticePoint h0) (vertexOfLatticePoint hn)
    rwa [h0',h1'] at h
  · unfold freeVolumePair
    rw [dite_eq_right (fun h => hn h.2)]
    exact sourceCorrelation_nonneg _ _ (fun _ => hx) _ _

theorem axisBoxConnection_tendsto_freeLimit {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (d : Axis) (n : ℕ) :
    Tendsto (axisBoxConnection x d n) atTop (𝓝 (freeLimitCorrelation x (latticeAxisPoint d n))) := by
  have hb : BddAbove (Set.range (axisBoxConnection x d n)) :=
    ⟨_, by rintro _ ⟨m,rfl⟩; exact axisBoxConnection_le_freeLimit hx hx1 d n m⟩
  have h := tendsto_atTop_ciSup (axisBoxConnection_mono_margin hx hx1 d n) hb
  have he : (⨆ m, axisBoxConnection x d n m) = freeLimitCorrelation x (latticeAxisPoint d n) := by
    apply le_antisymm (ciSup_le fun m => axisBoxConnection_le_freeLimit hx hx1 d n m)
    unfold freeLimitCorrelation freeLimitPair
    apply ciSup_le
    intro r
    exact le_ciSup_of_le hb r (freeVolumePair_le_axisBoxConnection hx hx1 d n r r le_rfl)
  rwa [he] at h

def nativeFreeAxialData {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : FreeAxialData where
  g n := freeLimitCorrelation x (latticeAxisPoint 0 n)
  t := axisBoxConnection x 0
  g_pos n := (pow_pos hx n).trans_le (freeLimitCorrelation_axis_path_lower hx.le hx1 0 n)
  g_le_one n := freeLimitPair_le_one hx.le hx1 _ _
  association n m := by
    rw [Int.natCast_add, latticeAxisPoint_add]
    exact freeLimitCorrelation_association hx.le hx1 _ _
  t_pos n m _ _ := (pow_pos hx n).trans_le (axisBoxConnection_ge_power hx.le hx1 0 n m)
  t_le_g n m _ _ := axisBoxConnection_le_freeLimit hx.le hx1 0 n m
  t_limit n _ := axisBoxConnection_tendsto_freeLimit hx.le hx1 0 n

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticFreeAxisBoxes

-- P1 SOURCE PaperA.IsingStaticMarkedPairSwitch block
/-
module

public import PaperA.IsingStaticMarkedPair
public import PaperA.RelayCavityNullLaw

/-! The two zero-class replicas with an occupied charged subchain have
exactly the total augmented weight of two charged replicas. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical symmDiff BigOperators
open PaperA.FK PaperA.Relay.Current

variable {V E : Type*} [Fintype E]

def retagMarkedPair (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    {a b a' b' : Bits (Fin 4)} (ha : a = a') (hb : b = b')
    (p : MarkedEvenPair G H a b) : MarkedEvenPair G H a' b' :=
  ⟨((⟨p.val.1.1.val,p.val.1.1.property.1,p.val.1.1.property.2.trans ha⟩,
      ⟨p.val.1.2.val,p.val.1.2.property.1,p.val.1.2.property.2.trans hb⟩),p.val.2), p.property⟩

private theorem symmDiff_twice (S C : Finset E) : (S ∆ C) ∆ C = S := by
  ext e
  simp only [Finset.mem_symmDiff]
  tauto

theorem chargedSubchain_of_markedPair (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    {b : Bits (Fin 4)} (q : MarkedEvenPair G H b b) :
    chargedSubchain G H b q.val.2 :=
  ⟨q.val.1.1,fun e he => q.property (Finset.mem_union_left _ he)⟩

def markedReplicaSwitch (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) :
    {p : MarkedEvenPair G H 0 0 // chargedSubchain G H b p.val.2} ≃ MarkedEvenPair G H b b where
  toFun p := retagMarkedPair G H (zero_add b) (zero_add b)
    (toggleMarkedPair G H p.val p.property.choose p.property.choose_spec)
  invFun q :=
    let h := chargedSubchain_of_markedPair G H q
    ⟨retagMarkedPair G H (ZModModule.add_self b) (ZModModule.add_self b)
        (toggleMarkedPair G H q h.choose h.choose_spec),h⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) rfl
    · exact symmDiff_twice p.val.val.1.1.val p.property.choose.val
    · exact symmDiff_twice p.val.val.1.2.val p.property.choose.val
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) rfl
    · exact symmDiff_twice q.val.1.1.val (chargedSubchain_of_markedPair G H q).choose.val
    · exact symmDiff_twice q.val.1.2.val (chargedSubchain_of_markedPair G H q).choose.val

theorem markedReplicaSwitch_preserves_weight (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    {b : Bits (Fin 4)} {x : ℝ} (hx : 0 < x)
    (p : {p : MarkedEvenPair G H 0 0 // chargedSubchain G H b p.val.2}) :
    markedEvenPairWeight G H x (markedReplicaSwitch G H b p) = markedEvenPairWeight G H x p.val :=
  toggleMarkedPair_preserves_weight G H hx p.val p.property.choose p.property.choose_spec

private theorem sum_union_mass_covering {x : ℝ} (hx : 0 < x) (A : Finset E) :
    ∑ U : {U : Finset E // A ⊆ U}, bernoulliUnionMass x A U.val = 1 := by
  let S := (Finset.univ : Finset (Finset E)).filter fun U => A ⊆ U
  rw [← Finset.sum_subtype (p := fun U => A ⊆ U) S (fun _ => by simp [S])]
  rw [Finset.sum_filter]
  convert bernoulliUnionMass_sum x hx A using 1
  apply Finset.sum_congr rfl
  intro U _
  by_cases hu : A ⊆ U
  · simp [hu]
  · have hh := coveringWeight_eq_pow_mul_unionMass x A U
    rw [coveringWeight,ite_eq_right hu] at hh
    have hz := (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hx.ne')
    simp [hu,hz]

def markedPairSigmaEquiv (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    (a b : Bits (Fin 4)) :
    (Σ p : EvenHomologyClass G H a × EvenHomologyClass G H b,
      {U : Finset E // p.1.val ∪ p.2.val ⊆ U}) ≃ MarkedEvenPair G H a b where
  toFun p := ⟨(p.1,p.2.val),p.2.property⟩
  invFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem classPartition_eq_evenHomologyClass_sum (G : Graph V E) (w : ℝ)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (a : Bits (Fin 4)) :
    classPartition G (fun _ => w) H a =
      ∑ S : EvenHomologyClass G H a, Real.exp (-w)^S.val.card := by
  unfold classPartition
  rw [← Equiv.sum_comp edgeBitsEquiv]
  have hw (S : Finset E) : gibbsWeight (fun _ => w) (edgeBits S) = Real.exp (-w)^S.card := by
    rw [gibbsWeight_const_pow]
    change Real.exp (-w) ^ (edgeSupport (edgeBits S)).card = _
    rw [edgeSupport_edgeBits]
  simp only [show ∀ S : Finset E, edgeBitsEquiv S = edgeBits S from fun _ => rfl, hw]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (p := fun S => even G (edgeBits S) ∧ H (edgeBits S) = a)
    ((Finset.univ : Finset (Finset E)).filter fun S => even G (edgeBits S) ∧ H (edgeBits S) = a)
    (fun _ => by simp) (fun S => Real.exp (-w)^S.card)

theorem sum_markedEvenPairWeight (G : Graph V E) (w : ℝ)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (a b : Bits (Fin 4)) :
    ∑ p : MarkedEvenPair G H a b, markedEvenPairWeight G H (Real.exp (-w)) p =
      classPartition G (fun _ => w) H a * classPartition G (fun _ => w) H b := by
  let x := Real.exp (-w)
  have hx : 0 < x := Real.exp_pos _
  rw [classPartition_eq_evenHomologyClass_sum, classPartition_eq_evenHomologyClass_sum]
  rw [← Equiv.sum_comp (markedPairSigmaEquiv G H a b), Fintype.sum_sigma, Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  change (∑ U : {U : Finset E // S.val ∪ T.val ⊆ U},
    (x^S.val.card * x^T.val.card) * bernoulliUnionMass (x^2) (S.val ∪ T.val) U.val) = _
  rw [← Finset.mul_sum,sum_union_mass_covering (pow_pos hx _),mul_one]

/-- The unnormalized marked-union switch in Appendix N, in the coordinates
used for the near-component input of Appendix T. -/
theorem marked_zero_pair_charged_mass_eq_partition_sq (G : Graph V E) (w : ℝ)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) :
    ∑ p : {p : MarkedEvenPair G H 0 0 // chargedSubchain G H b p.val.2},
      markedEvenPairWeight G H (Real.exp (-w)) p.val =
      (classPartition G (fun _ => w) H b)^2 := by
  rw [pow_two, ← sum_markedEvenPairWeight G w H b b,
    ← Equiv.sum_comp (markedReplicaSwitch G H b)]
  apply Finset.sum_congr rfl
  intro p _
  exact (markedReplicaSwitch_preserves_weight G H (Real.exp_pos _) p).symm

theorem marked_zero_pair_charged_probability_eq_ratio_sq (G : Graph V E) (w : ℝ)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) :
    (∑ p : {p : MarkedEvenPair G H 0 0 // chargedSubchain G H b p.val.2},
      markedEvenPairWeight G H (Real.exp (-w)) p.val) /
      (classPartition G (fun _ => w) H 0)^2 =
      (classPartition G (fun _ => w) H b / classPartition G (fun _ => w) H 0)^2 := by
  rw [marked_zero_pair_charged_mass_eq_partition_sq,div_pow]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticMarkedPairSwitch

-- P1 SOURCE PaperA.IsingStaticMatchedCurrents block
/-
module

public import PaperA.RelayCurrentFactor

/-! Fixed-history switching on two different graphs. A common index
labels the matched bonds, while exclusive indices keep their colour.
The source shift is computed in each graph separately. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical BigOperators symmDiff ENNReal NNReal
open PaperA.FK PaperA.Relay.Current

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]

abbrev MatchedFibre (G : Graph V E) (J : Graph W E) (q : E → ℕ)
    (H₁ H₂ : Finset E) (a : Bits V) (b : Bits W) :=
  {R : Finset (Copies q) // Allowed H₁ H₂ R ∧
    colourBoundary G R = a ∧ colourBoundary J (Finset.univ \ R) = b}

def matchedSwitchEquiv (G : Graph V E) (J : Graph W E) {q : E → ℕ} {H₁ H₂ : Finset E}
    {a : Bits V} {b : Bits W} (P : Finset (Copies q)) (hP : ∀ i ∈ P, i.1 ∈ H₁ ∩ H₂) :
    MatchedFibre G J q H₁ H₂ a b ≃
      MatchedFibre G J q H₁ H₂ (a + colourBoundary G P) (b + colourBoundary J P) where
  toFun R := ⟨R.val ∆ P, allowed_switch R.property.1 hP,
    by rw [colourBoundary_switch, R.property.2.1],
    by rw [complement_switch, colourBoundary_switch, R.property.2.2]⟩
  invFun R := ⟨R.val ∆ P, allowed_switch R.property.1 hP,
    by rw [colourBoundary_switch, R.property.2.1, add_assoc, ZModModule.add_self, add_zero],
    by rw [complement_switch, colourBoundary_switch, R.property.2.2, add_assoc, ZModModule.add_self, add_zero]⟩
  left_inv R := by
    apply Subtype.ext
    change (R.val ∆ P) ∆ P = R.val
    ext i
    simp only [Finset.mem_symmDiff]
    tauto
  right_inv R := by
    apply Subtype.ext
    change (R.val ∆ P) ∆ P = R.val
    ext i
    simp only [Finset.mem_symmDiff]
    tauto

abbrev MatchedSplit (G : Graph V E) (J : Graph W E) (q : E → ℕ)
    (H₁ H₂ : Finset E) (a : Bits V) (b : Bits W) :=
  {r : Splits q // (Supported H₁ (redCount r) ∧ Supported H₂ (blueCount r)) ∧
    multiplicityBoundary G (redCount r) = a ∧ multiplicityBoundary J (blueCount r) = b}

theorem matchedFibre_iff_split (G : Graph V E) (J : Graph W E) {q : E → ℕ}
    (H₁ H₂ : Finset E) (a : Bits V) (b : Bits W) (R : Finset (Copies q)) :
    (Allowed H₁ H₂ R ∧ colourBoundary G R = a ∧ colourBoundary J (Finset.univ \ R) = b) ↔
      (Supported H₁ (redCount (splitOf R)) ∧ Supported H₂ (blueCount (splitOf R))) ∧
      multiplicityBoundary G (redCount (splitOf R)) = a ∧
      multiplicityBoundary J (blueCount (splitOf R)) = b := by
  rw [allowed_counts, colourBoundary_counts, colourBoundary_counts, counts_compl]
  rfl

def matchedFibre_split_equiv (G : Graph V E) (J : Graph W E) (q : E → ℕ)
    (H₁ H₂ : Finset E) (a : Bits V) (b : Bits W) :
    MatchedFibre G J q H₁ H₂ a b ≃
      (Σ r : MatchedSplit G J q H₁ H₂ a b, SplitFibre r.val) where
  toFun R := ⟨⟨splitOf R.val,
    (matchedFibre_iff_split G J H₁ H₂ a b R.val).mp R.property⟩, ⟨R.val, rfl⟩⟩
  invFun p := ⟨p.2.val, (matchedFibre_iff_split G J H₁ H₂ a b p.2.val).mpr
    (p.2.property.symm ▸ p.1.property)⟩
  left_inv R := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨⟨r, hr⟩, ⟨R,hR⟩⟩
    change splitOf R = r at hR
    subst r
    rfl

abbrev TwoGraphCurrent (G : Graph V E) (J : Graph W E)
    (H₁ H₂ : Finset E) (a : Bits V) (b : Bits W) :=
  CurrentOn G H₁ a × CurrentOn J H₂ b

def twoGraphTotal {G : Graph V E} {J : Graph W E} {H₁ H₂ : Finset E} {a : Bits V} {b : Bits W}
    (p : TwoGraphCurrent G J H₁ H₂ a b) : E → ℕ := fun e => p.1.val e + p.2.val e

def matchedSplit_pair_equiv (G : Graph V E) (J : Graph W E) (q : E → ℕ)
    (H₁ H₂ : Finset E) (a : Bits V) (b : Bits W) :
    MatchedSplit G J q H₁ H₂ a b ≃
      {p : TwoGraphCurrent G J H₁ H₂ a b // twoGraphTotal p = q} where
  toFun r := ⟨(⟨redCount r.val, r.property.1.1, r.property.2.1⟩,
    ⟨blueCount r.val, r.property.1.2, r.property.2.2⟩), funext (split_sum r.val)⟩
  invFun p := by
    let r : Splits q := fun e => ⟨p.val.1.val e, by
      have h := congrFun p.property e
      change p.val.1.val e + p.val.2.val e = q e at h
      omega⟩
    have hb : blueCount r = p.val.2.val := by
      funext e
      have h := congrFun p.property e
      change p.val.1.val e + p.val.2.val e = q e at h
      change q e - p.val.1.val e = p.val.2.val e
      omega
    refine ⟨r, ?_⟩
    change (Supported H₁ p.val.1.val ∧ Supported H₂ (blueCount r)) ∧
      multiplicityBoundary G p.val.1.val = a ∧ multiplicityBoundary J (blueCount r) = b
    rw [hb]
    exact ⟨⟨p.val.1.property.1, p.val.2.property.1⟩, p.val.1.property.2, p.val.2.property.2⟩
  left_inv r := Subtype.ext (funext fun e => Fin.ext rfl)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext rfl
    · apply Subtype.ext
      funext e
      have h := congrFun p.property e
      change p.val.1.val e + p.val.2.val e = q e at h
      change q e - p.val.1.val e = p.val.2.val e
      omega

theorem matched_mass_eq_total_sum (G : Graph V E) (J : Graph W E)
    (H₁ H₂ : Finset E) (K : E → ℝ≥0) (a : Bits V) (b : Bits W) (observed : (E → ℕ) → Prop) :
    (∑' p : TwoGraphCurrent G J H₁ H₂ a b,
      if observed (twoGraphTotal p) then currentWeight K p.1.val * currentWeight K p.2.val else 0) =
    ∑' q, if observed q then currentWeight K q * Nat.card (MatchedFibre G J q H₁ H₂ a b) else 0 := by
  let f (p : TwoGraphCurrent G J H₁ H₂ a b) :=
    if observed (twoGraphTotal p) then currentWeight K p.1.val * currentWeight K p.2.val else 0
  change (∑' p, f p) = _
  rw [← tsum_fiberwise f twoGraphTotal]
  apply tsum_congr
  intro q
  change (∑' p : {p : TwoGraphCurrent G J H₁ H₂ a b // twoGraphTotal p = q}, f p.val) = _
  rw [← (matchedSplit_pair_equiv G J q H₁ H₂ a b).tsum_eq (fun p => f p.val), tsum_fintype]
  simp only [f, fun r => ((matchedSplit_pair_equiv G J q H₁ H₂ a b) r).property]
  by_cases h : observed q
  · rw [Nat.card_congr (matchedFibre_split_equiv G J q H₁ H₂ a b), Nat.card_sigma]
    simp only [h, ite_true, card_splitFibre, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact (split_weight K r.val).symm
  · simp [h]

/-- On a fixed observation of the total current, switching selected
common units moves the left sources and leaves the right sources fixed. -/
theorem matched_observed_mass_switch (G : Graph V E) (J : Graph W E)
    (H₁ H₂ : Finset E) (K : E → ℝ≥0) (a shift : Bits V) (b : Bits W)
    (observed : (E → ℕ) → Prop)
    (hPath : ∀ q, observed q → ∃ P : Finset (Copies q), (∀ i ∈ P, i.1 ∈ H₁ ∩ H₂) ∧
      colourBoundary G P = shift ∧ colourBoundary J P = 0) :
    (∑' p : TwoGraphCurrent G J H₁ H₂ a b,
      if observed (twoGraphTotal p) then currentWeight K p.1.val * currentWeight K p.2.val else 0) =
    ∑' p : TwoGraphCurrent G J H₁ H₂ (a+shift) b,
      if observed (twoGraphTotal p) then currentWeight K p.1.val * currentWeight K p.2.val else 0 := by
  rw [matched_mass_eq_total_sum, matched_mass_eq_total_sum]
  apply tsum_congr
  intro q
  by_cases h : observed q
  · obtain ⟨P,hP,hG,hJ⟩ := hPath q h
    have hc := Nat.card_congr (matchedSwitchEquiv G J (a := a) (b := b) P hP)
    rw [hG,hJ,add_zero] at hc
    simp only [h, ite_true, hc]
  · simp [h]

theorem matched_observed_mass_le_partition (G : Graph V E) (J : Graph W E)
    (H₁ H₂ : Finset E) (K : E → ℝ≥0) (a shift : Bits V) (b : Bits W)
    (observed : (E → ℕ) → Prop)
    (hPath : ∀ q, observed q → ∃ P : Finset (Copies q), (∀ i ∈ P, i.1 ∈ H₁ ∩ H₂) ∧
      colourBoundary G P = shift ∧ colourBoundary J P = 0) :
    (∑' p : TwoGraphCurrent G J H₁ H₂ a b,
      if observed (twoGraphTotal p) then currentWeight K p.1.val * currentWeight K p.2.val else 0) ≤
      currentPartition G H₁ K (a+shift) * currentPartition J H₂ K b := by
  rw [matched_observed_mass_switch G J H₁ H₂ K a shift b observed hPath,
    currentPartition, currentPartition, ← tsum_pair_mul]
  apply tsum_le_tsum
  intro p
  by_cases h : observed (twoGraphTotal p) <;> simp [h]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticMatchedCurrents

-- P1 SOURCE PaperA.IsingStaticNativeRate block
/-
module

public import PaperA.IsingStaticCylinderStitching
public import PaperA.IsingXiExplicitDecay

/-! The all-integer winding rate with the actual lattice boxes and
native free cylinder. The remaining reverse comparison is the current
collision estimate. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.Ising.Xi

def nativeAxialMass {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : ℝ :=
  axialMass (nativeFreeAxialData hx hx1).g

theorem nativeAxialMass_eq_free_inverse_length {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hDecay : FreeLimitSubcriticalDecay x) :
    nativeAxialMass hx hx1 = (canonicalFreeIsingLimit hx hx1 hDecay).correlationLength⁻¹ := by
  have h := axial_cost_per_step_tendsto_mass (nativeFreeAxialData hx hx1)
  have h' := (canonicalFreeIsingLimit hx hx1 hDecay).axisCost_div_tendsto
  exact tendsto_nhds_unique h h'

theorem native_winding_rate_of_collision {w : ℝ} (hw : 0 < w)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w)))
    (hCollision : CurrentCollisionInput w
      (nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) 0) :
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L) / (L : ℝ))
        atTop (𝓝 (sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)))) ∧
      0 < sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)) := by
  let x := Real.exp (-w)
  have hx : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  let D := nativeFreeAxialData hx hx1
  let C := canonicalFreeIsingLimit hx hx1 hDecay
  have hAxial : ∃ ρ > 0, ∀ n : ℕ, D.g n ≤ Real.exp (-(ρ * n)) :=
    ⟨C.mass, C.mass_pos, C.axis_correlation_le_exp⟩
  have hUpper : ∀ᶠ L in atTop, cylinderConnectionAtSize w (0 : Axis) L ≤ D.g (L-1) := by
    filter_upwards [eventually_ge_atTop (5 : ℕ)] with L hL
    have hne : L ≠ 0 := by omega
    letI : NeZero L := ⟨hne⟩
    rw [cylinderConnectionAtSize, dite_eq_right hne]
    exact cylinder_connection_le_freeLimit hL w hw.le (0 : Axis)
  have hStitch : ∀ n m : ℕ, 0 < n → 0 < m → ∀ᶠ L in atTop,
      x^(2*m + (L-1-2*m)%n) * (D.t n m)^((L-1-2*m)/n) ≤
        cylinderConnectionAtSize w (0 : Axis) L := by
    intro n m hn hm
    filter_upwards [eventually_ge_atTop (max 5 (2*m+n+1))] with L hL
    have h5 : 5 ≤ L := (le_max_left _ _).trans hL
    have hf : 2*m+n+1 ≤ L := (le_max_right _ _).trans hL
    have hne : L ≠ 0 := by omega
    letI : NeZero L := ⟨hne⟩
    rw [cylinderConnectionAtSize, dite_eq_right hne]
    exact cylinder_connection_stitch h5 w hw.le (0 : Axis) n m hn hf
  exact native_winding_rate_of_lattice_and_collision D hw (0 : Axis) hAxial hUpper hStitch hCollision

theorem native_winding_rate_of_collision_deep_cold {w : ℝ} (hw : 0 < w)
    (hsmall : 7 * Real.exp (-w) < 1)
    (hCollision : CurrentCollisionInput w
      (nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) 0) :
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L) / (L : ℝ))
        atTop (𝓝 (sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)))) ∧
      0 < sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)) :=
  native_winding_rate_of_collision hw
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos _) hsmall) hCollision

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.IsingStaticNativeRate

-- P1 SOURCE PaperA.NativeProtectionCanonicalFamily block
/-
module

public import PaperA.NativeProtectionComponentGauge

/-! The canonical R1-B protection statement for given code embeddings
and allowed Lamb shifts. Component offsets can be supplied explicitly
and must satisfy the local filling compatibility on the actual torus. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical ENNReal Matrix Topology
open Filter Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.NativePauli
open PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.LogicalFiber
open PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.Targets PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

structure NativeR1BComponentInput (hL : 5 ≤ L) where
  basis : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ
  basis_isometry : basisᴴ * basis = 1
  basis_code : nativeSyndromeProjector hL zeroSyndrome * basis = basis
  lambShift : NativeOperator L
  lambShift_allowed : lambShift ∈ nativeStabilizerAlgebra hL
  lambShift_selfAdjoint : lambShiftᴴ = lambShift
  zOffset : Finset (Edge (Fin L)) → logicalKernel hL
  xOffset : Finset (Edge (Fin L)) → logicalKernel hL

abbrev NativeR1BComponentInputFamily :=
  ∀ (L : ℕ) [NeZero L] (hL : 5 ≤ L), NativeR1BComponentInput hL

def canonicalR1BComponentFamily (input : NativeR1BComponentInputFamily) : NativeProtectionFamily := by
  intro L _ hL
  let F := input L hL
  exact {
    correction := canonicalR1BFullData hL
    basis := F.basis
    basis_isometry := F.basis_isometry
    basis_code := F.basis_code
    lambShift := F.lambShift
    lambShift_allowed := F.lambShift_allowed
    lambShift_selfAdjoint := F.lambShift_selfAdjoint
    filling := r1bLargeLiftableGauge hL F.zOffset F.xOffset
  }


theorem canonical_r1b_physical_protection_of_local_compatibility (input : NativeR1BComponentInputFamily)
    {w γ ε : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hε : 0 < ε)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (hGHS : NonnegativeFieldMagnetizationConcavity)
    (compat : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L),
      NativeFillingCompatibility hL (r1bLargeLiftableGauge hL (input L hL).zOffset (input L hL).xOffset))
    (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤
      liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
        nativeReferenceLife (canonicalR1BComponentFamily input) w hγ ε X L)) atTop := by
  apply canonical_r1b_referenceLife_liminf_of_component_gauge (canonicalR1BComponentFamily input)
    hw hγ hε hDecay hGHS
  · intro L _ hL
    rfl
  · exact Eventually.of_forall fun L _ hL => ⟨(input L hL).zOffset,(input L hL).xOffset,rfl⟩
  · exact compat


/-- In the explicit deep-cold interval the free-limit decay premise is
supplied by the already verified path estimate. -/
theorem canonical_r1b_physical_protection_deepCold (input : NativeR1BComponentInputFamily)
    {w γ ε : ℝ} (hSmall : 7*Real.exp (-w) < 1) (hγ : 0 < γ) (hε : 0 < ε)
    (hGHS : NonnegativeFieldMagnetizationConcavity)
    (compat : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L),
      NativeFillingCompatibility hL (r1bLargeLiftableGauge hL (input L hL).zOffset (input L hL).xOffset))
    (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w)) (by linarith [Real.exp_pos (-w)])) : EReal) ≤
      liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
        nativeReferenceLife (canonicalR1BComponentFamily input) w hγ ε X L)) atTop := by
  have hx : Real.exp (-w) < 1 := by linarith [Real.exp_pos (-w)]
  have hw : 0 < w := neg_lt_zero.mp (Real.exp_lt_one_iff.mp hx)
  exact canonical_r1b_physical_protection_of_local_compatibility input hw hγ hε
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos _) hSmall) hGHS compat X
end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionCanonicalFamily

-- P1 SOURCE PaperA.NativeProtectionIncidentWholeFace block
/-
module

public import PaperA.NativeProtectionIncidentRestriction
public import PaperA.NativeProtectionIntegerWholeFace

/-! The no-odd-vertex comparison under liftability of the incident parts
alone, allowing nonliftable components elsewhere in the selected sector. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical
open PaperA.Cubical PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.FK PaperA.FK.Torus PaperA.Ising.StaticWinding PaperA.Relay PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

theorem nativeIntegerFilling_increment_zero_of_incident_face_boundary_empty (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s))
    (empty : Disjoint (selectedRawSyndrome a.kind s).support
      (boundaryFace (selectedPhysicalFace hL a).val).support) :
    sectionIncrement hL (nativeIntegerFilling hL) s a = 0 := by
  let r := restrictSyndromeToFace hL a s old
  have before : selectedRawSyndrome a.kind r =
      faceIncidentRawChain (selectedRawSyndrome a.kind s) (selectedPhysicalFace hL a).val :=
    selectedRawSyndrome_restrictSyndromeToFace hL a s old
  have after : selectedRawSyndrome a.kind (updateSyndrome hL a r) =
      faceIncidentRawChain (selectedRawSyndrome a.kind (updateSyndrome hL a s))
        (selectedPhysicalFace hL a).val := selectedRawSyndrome_restricted_update hL a s old
  have hEmpty : Disjoint (selectedRawSyndrome a.kind r).support
      (boundaryFace (selectedPhysicalFace hL a).val).support := by
    rw [before]
    exact empty.mono_left (faceIncidentRawChain_support_subset _ _)
  have part (C : Finset (Edge (Fin L)))
      (hC : C ∈ allParts meet (selectedRawSyndrome a.kind (updateSyndrome hL a r)).support) :
      RawComponentLiftable C := by
    rw [after,faceIncidentRawChain_parts] at hC
    exact new C hC
  obtain ⟨sheets,lift⟩ := consistentBondLift_of_all_raw_parts hL _
    (selectedRawSyndrome_fillable a.kind (updateSyndrome hL a r)) part
  rw [nativeIntegerFilling_increment_eq_restricted hL s a old new]
  exact nativeIntegerFilling_increment_zero_of_face_boundary_empty hL r a hEmpty lift

theorem nativeIntegerFilling_increment_zero_of_incident_face_boundary_full (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (old : NativeIncidentLiftable hL a s) (new : NativeIncidentLiftable hL a (updateSyndrome hL a s))
    (full : (boundaryFace (selectedPhysicalFace hL a).val).support ⊆
      (selectedRawSyndrome a.kind s).support) :
    sectionIncrement hL (nativeIntegerFilling hL) s a = 0 := by
  let r := restrictSyndromeToFace hL a s old
  have before : selectedRawSyndrome a.kind r =
      faceIncidentRawChain (selectedRawSyndrome a.kind s) (selectedPhysicalFace hL a).val :=
    selectedRawSyndrome_restrictSyndromeToFace hL a s old
  have hFull : (boundaryFace (selectedPhysicalFace hL a).val).support ⊆ (selectedRawSyndrome a.kind r).support := by
    rw [before]
    exact boundaryFace_subset_incidentChain _ _ full
  have part (C : Finset (Edge (Fin L))) (hC : C ∈ allParts meet (selectedRawSyndrome a.kind r).support) :
      RawComponentLiftable C := by
    rw [before,faceIncidentRawChain_parts] at hC
    exact old C hC
  obtain ⟨sheets,lift⟩ := consistentBondLift_of_all_raw_parts hL _
    (selectedRawSyndrome_fillable a.kind r) part
  rw [nativeIntegerFilling_increment_eq_restricted hL s a old new]
  exact nativeIntegerFilling_increment_zero_of_face_boundary_full hL r a hFull lift

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIncidentWholeFace

-- P1 SOURCE PaperA.NativeProtectionIntegerFamily block
/-
module

public import PaperA.NativeProtectionIntegerGaugeFormula
public import PaperA.NativeProtectionCanonicalFamily

/-! Appendix T with the prescribed auxiliary integer filling. The physical
code basis and allowed Lamb shift are the only family data supplied by the
caller. The face-flip condition is stated on the constructed section. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical ENNReal Matrix Topology
open Filter Matrix PaperA.Cubical PaperA.ThermalFrame PaperA.NativePauli
open PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.LogicalFiber
open PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.Targets PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

structure NativeR1BPhysicalInput (hL : 5 ≤ L) where
  basis : Matrix (PhysicalConfig (L := L)) (Fin 64) ℂ
  basis_isometry : basisᴴ * basis = 1
  basis_code : nativeSyndromeProjector hL zeroSyndrome * basis = basis
  lambShift : NativeOperator L
  lambShift_allowed : lambShift ∈ nativeStabilizerAlgebra hL
  lambShift_selfAdjoint : lambShiftᴴ = lambShift

abbrev NativeR1BPhysicalInputFamily :=
  ∀ (L : ℕ) [NeZero L] (hL : 5 ≤ L), NativeR1BPhysicalInput hL

def canonicalR1BIntegerFamily (input : NativeR1BPhysicalInputFamily) : NativeProtectionFamily := by
  intro L _ hL
  let F := input L hL
  exact {
    correction := canonicalR1BFullData hL
    basis := F.basis
    basis_isometry := F.basis_isometry
    basis_code := F.basis_code
    lambShift := F.lambShift
    lambShift_allowed := F.lambShift_allowed
    lambShift_selfAdjoint := F.lambShift_selfAdjoint
    filling := nativeIntegerFilling hL
  }

theorem canonical_r1b_integer_physical_protection (input : NativeR1BPhysicalInputFamily)
    {w γ ε : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hε : 0 < ε)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (hGHS : NonnegativeFieldMagnetizationConcavity)
    (compat : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L),
      NativeFillingCompatibility hL (nativeIntegerFilling hL)) (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤
      liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
        nativeReferenceLife (canonicalR1BIntegerFamily input) w hγ ε X L)) atTop := by
  apply native_referenceLife_liminf_of_filling_geometry (canonicalR1BIntegerFamily input)
    hw hγ hε hDecay hGHS
  filter_upwards [compat] with L hL'
  intro _ hL
  exact ⟨hL' hL,nativeIntegerFilling_mismatch_support hL⟩

theorem canonical_r1b_integer_physical_protection_deepCold (input : NativeR1BPhysicalInputFamily)
    {w γ ε : ℝ} (hSmall : 7*Real.exp (-w) < 1) (hγ : 0 < γ) (hε : 0 < ε)
    (hGHS : NonnegativeFieldMagnetizationConcavity)
    (compat : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L),
      NativeFillingCompatibility hL (nativeIntegerFilling hL)) (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w)) (by linarith [Real.exp_pos (-w)])) : EReal) ≤
      liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
        nativeReferenceLife (canonicalR1BIntegerFamily input) w hγ ε X L)) atTop := by
  have hx : Real.exp (-w) < 1 := by linarith [Real.exp_pos (-w)]
  have hw : 0 < w := neg_lt_zero.mp (Real.exp_lt_one_iff.mp hx)
  exact canonical_r1b_integer_physical_protection input hw hγ hε
    (freeLimitSubcriticalDecay_of_seven_activity_lt_one (Real.exp_pos _) hSmall) hGHS compat X

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIntegerFamily

-- P1 SOURCE PaperA.NativeProtectionIntegerMixedFace block
/-
module

public import PaperA.NativeProtectionIncidentZeroOdd
public import PaperA.NativeProtectionIntegerFamily
public import PaperA.RelayIntegerFillingInTorusBox

/-! Only the two- and four-odd-vertex comparisons remain as geometric
input. The zero-odd-vertex branch uses the one-face box. -/
@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical ENNReal Topology
open Filter PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK PaperA.FK.Torus
open PaperA.NativePauli PaperA.PauliQuotient PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay PaperA.Relay.Scan PaperA.LogicalFiber
open PaperA.Ising.StaticWinding PaperA.Ising.Xi PaperA.Targets

variable {L : ℕ} [NeZero L]

/-- For the remaining branches the incident filling classes and the
flipped face must sum to zero in the physical cubical quotient. -/
def NativeOddTrailComparison (hL : 5 ≤ L) : Prop :=
  ∀ (s : Syndrome (L := L)) (a : SingleFaceLabel L),
    NativeIncidentLiftable hL a s →
    NativeIncidentLiftable hL a (updateSyndrome hL a s) →
    ((faceRemainderOddVertices hL a s).card = 2 ∨ (faceRemainderOddVertices hL a s).card = 4) →
    nativeIncidentClass hL a s + nativeIncidentClass hL a (updateSyndrome hL a s) +
      sectorClass (faceChain hL (selectedPhysicalFace hL a)) = 0

theorem nativeIntegerFilling_local_compatibility_of_oddTrails (hL : 5 ≤ L)
    (mixed : NativeOddTrailComparison hL) (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (old : NativeIncidentLiftable hL a s)
    (new : NativeIncidentLiftable hL a (updateSyndrome hL a s)) :
    sectionIncrement hL (nativeIntegerFilling hL) s a = 0 := by
  rcases faceRemainderOddVertices_card_cases hL a s old with hZero | hOdd
  · exact nativeIntegerFilling_increment_zero_of_no_odd hL s a old new hZero
  exact nativeIntegerFilling_increment_zero_of_incident_class_sum hL s a old new (mixed s a old new hOdd)
theorem nativeIntegerFilling_activity_indicator_of_oddTrails (hL : 5 ≤ L)
    (mixed : NativeOddTrailComparison hL) (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    (if sectionIncrement hL (nativeIntegerFilling hL) s a ≠ 0 then 1 else 0 : ℕ) ≤
      (if selectedNonliftable a s then 1 else 0) +
        (if selectedNonliftable a (updateSyndrome hL a s) then 1 else 0) := by
  by_cases noIncrement : sectionIncrement hL (nativeIntegerFilling hL) s a = 0
  · simp [noIncrement]
  by_cases before : selectedNonliftable a s
  · simp [before,noIncrement]
  by_cases after : selectedNonliftable a (updateSyndrome hL a s)
  · simp [before,after,noIncrement]
  exact (noIncrement (nativeIntegerFilling_local_compatibility_of_oddTrails hL mixed s a
    (nativeIncidentLiftable_of_selected_liftable hL a s before)
    (nativeIncidentLiftable_of_selected_liftable hL a (updateSyndrome hL a s) after))).elim

/-- The algebraic witness used in the protection estimates can be
obtained directly from zero increment, using a local box for the face.
This witness needs no information about the occupied component lifts. -/
theorem localFillingLift_nonempty_iff_increment_zero (hL : 5 ≤ L) (K : SyndromeSection hL)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L) :
    Nonempty (LocalFillingLift hL K s a) ↔ sectionIncrement hL K s a = 0 := by
  refine ⟨fun h => sectionIncrement_eq_zero_of_localFillingLift hL K s a h.some,?_⟩
  intro zero
  let f := selectedPhysicalFace hL a
  let F := faceChain hL f
  let w := faceKey f.val
  let B : Axis → Arc L := fun i => ⟨baseOf w i,1,by omega⟩
  have insideNative : insideWord B (native (dirs w) (baseOf w)) := by
    apply (insideWord_fin4_iff_tiles _ _).mpr
    intro i
    by_cases hi : i ∈ dirs w
    · simp [native,hi,B,insideTile]
    · simp [native,hi,B,insideTile,Arc.contains]
  have hw : w ∈ F.val.support := by simp [F,faceChain,w,atom]
  have localF : F.val ∈ localChains B 2 := by
    change atom w ∈ localChains B 2
    have hInside :=  atom_mem (native_word w ▸ insideNative)
    rwa [F.property hw] at hInside
  refine ⟨⟨L,by omega,dvd_refl L,B,0,F,F,(K s).val,Submodule.zero_mem _,
    localF,localF,?_,?_,?_,?_⟩⟩
  · change d 4 (0+F.val+F.val) = 0
    rw [zero_add,ZModModule.add_self,map_zero]
  · rw [map_zero]
    simp [sectorClass]
  · rw [reduceTwoChain_same]
    exact selectedPhysicalFace_labelClass hL a
  · rw [reduceTwoChain_same,← selectedPhysicalFace_labelClass hL a]
    have h := congrArg Subtype.val zero
    change (K s).val + labelClass hL a - (K (updateSyndrome hL a s)).val = 0 at h
    exact (sub_eq_zero.mp h).symm

theorem nativeIntegerFilling_compatibility_of_oddTrails (hL : 5 ≤ L)
    (mixed : NativeOddTrailComparison hL) :
    NativeFillingCompatibility hL (nativeIntegerFilling hL) := by
  intro s a before after
  apply (localFillingLift_nonempty_iff_increment_zero hL _ s a).mpr
  exact nativeIntegerFilling_local_compatibility_of_oddTrails hL mixed s a
    (nativeIncidentLiftable_of_selected_liftable hL a s before)
    (nativeIncidentLiftable_of_selected_liftable hL a (updateSyndrome hL a s) after)

theorem canonical_r1b_integer_physical_protection_of_oddTrails (input : NativeR1BPhysicalInputFamily)
    {w γ ε : ℝ} (hw : 0 < w) (hγ : 0 < γ) (hε : 0 < ε)
    (hDecay : FreeLimitSubcriticalDecay (Real.exp (-w))) (hGHS : NonnegativeFieldMagnetizationConcavity)
    (mixed : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L), NativeOddTrailComparison hL)
    (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))) : EReal) ≤
      liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
        nativeReferenceLife (canonicalR1BIntegerFamily input) w hγ ε X L)) atTop := by
  apply canonical_r1b_integer_physical_protection input hw hγ hε hDecay hGHS
  filter_upwards [mixed] with L hMixed
  intro _ hL
  exact nativeIntegerFilling_compatibility_of_oddTrails hL (hMixed hL)

theorem canonical_r1b_integer_physical_protection_deepCold_of_oddTrails (input : NativeR1BPhysicalInputFamily)
    {w γ ε : ℝ} (hSmall : 7*Real.exp (-w) < 1) (hγ : 0 < γ) (hε : 0 < ε)
    (hGHS : NonnegativeFieldMagnetizationConcavity)
    (mixed : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (hL : 5 ≤ L), NativeOddTrailComparison hL)
    (X : Readout) :
    (↑(2*nativeAxialMass (Real.exp_pos (-w)) (by linarith [Real.exp_pos (-w)])) : EReal) ≤
      liminf (protectionLogRate (fun L => ENNReal.ofReal γ *
        nativeReferenceLife (canonicalR1BIntegerFamily input) w hγ ε X L)) atTop := by
  apply canonical_r1b_integer_physical_protection_deepCold input hSmall hγ hε hGHS
  filter_upwards [mixed] with L hMixed
  intro _ hL
  exact nativeIntegerFilling_compatibility_of_oddTrails hL (hMixed hL)

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIntegerMixedFace

-- P1 SOURCE PaperA.NativeProtectionIntegerWholeFace block
/-
module

public import PaperA.NativeProtectionIntegerFaceChart
public import PaperA.LocalAgreement
public import PaperA.Incidence

/-! The zero-odd-vertex comparison when the selected support is liftable
at the endpoint containing the full face boundary. -/

@[expose] public section
namespace PaperA.CompletePauliLift
noncomputable section
open scoped Classical symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.StaticWinding PaperA.Incidence PaperA.LocalAgreement
open PaperA.NativePauli PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.Relay PaperA.LogicalFiber

variable {L : ℕ} [NeZero L]

theorem positiveFaceStepBonds_mem_boundary (hL : 5 ≤ L) (f : PhysicalFace (L := L))
    (e : Bond L) (he : e ∈ positiveFaceStepBonds hL f) :
    e.val ∈ (boundaryFace f.val).support := by
  let I : Finset Axis := {f.val.first,f.val.second}
  have legalShape : legal (· ∈ I) f.val.shape := by
    simpa [I,legal,legalFace] using f.property
  obtain ⟨v,hv,_⟩ := (legal_iff_unique_anchor hL (· ∈ I) f.val.shape).mp legalShape
  have eqWord : faceKey f.val = native I v := by
    change word I f.val.shape = _
    rw [← hv,word_realize hL]
  have eqBase : (faceCoordinatesOf f.val).2 = v := by
    have pred : (fun i => i = f.val.first ∨ i = f.val.second) = (· ∈ I) := by
      funext i
      exact propext (by simp [I])
    change readAnchor (fun i => i = f.val.first ∨ i = f.val.second) f.val.shape = v
    rw [pred,← hv,read_cell hL]
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  rw [eqWord,dirs_native] at hi
  rw [eqWord,base_native,← faceBoundary_map_edgeEmbedding hL f.val f.property]
  refine Finset.mem_map.mpr ⟨(i,v),?_,rfl⟩
  apply (mem_faceBoundary_iff _ _).mpr
  rcases Finset.mem_insert.mp hi with eq | second
  · subst i
    exact ⟨f.val.second,f.val.ordered.ne.symm,rfl,by simp [anchors,eqBase]⟩
  · have eq := Finset.mem_singleton.mp second
    subst i
    exact ⟨f.val.first,f.val.ordered.ne,Finset.pair_comm _ _,by simp [anchors,eqBase]⟩

private theorem faceBoundary_subset_after_of_disjoint (u : EC L) (f : Face (Fin L))
    (empty : Disjoint u.support (boundaryFace f).support) :
    u.support ⊆ (u+boundaryFace f).support ∧
      (boundaryFace f).support ⊆ (u+boundaryFace f).support := by
  have absent := Finset.disjoint_left.mp empty
  rw [support_add_symmDiff]
  constructor
  · intro e he
    exact Finset.mem_symmDiff.mpr (.inl ⟨he,absent he⟩)
  · intro e he
    exact Finset.mem_symmDiff.mpr (.inr ⟨he,fun hu => absent hu he⟩)

private theorem selectedRaw_subset_before_of_full (u : EC L) (f : Face (Fin L))
    (full : (boundaryFace f).support ⊆ u.support) :
    (u+boundaryFace f).support ⊆ u.support := by
  rw [support_add_symmDiff]
  intro e he
  rcases Finset.mem_symmDiff.mp he with h | h
  · exact h.1
  · exact full h.1

theorem nativeIntegerFilling_increment_zero_of_face_boundary_empty (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (empty : Disjoint (selectedRawSyndrome a.kind s).support
      (boundaryFace (selectedPhysicalFace hL a).val).support)
    {sheets : Vertex L → Axis → ℤ}
    (liftNew : ConsistentBondLift
      (readBondSupport (selectedRawSyndrome a.kind (updateSyndrome hL a s)).support) sheets) :
    sectionIncrement hL (nativeIntegerFilling hL) s a = 0 := by
  apply nativeIntegerFilling_increment_zero_of_common_support hL
  refine ⟨sheets,?_⟩
  obtain ⟨old,face⟩ := faceBoundary_subset_after_of_disjoint _ _ empty
  rw [← selectedRawSyndrome_update hL s a] at old face
  intro e he
  apply liftNew e
  rcases Finset.mem_union.mp he with either | hFace
  · rcases Finset.mem_union.mp either with hOld | hNew
    · exact (mem_readBondSupport _ _).mpr (old ((mem_readBondSupport _ _).mp hOld))
    · exact hNew
  · exact (mem_readBondSupport _ _).mpr (face (positiveFaceStepBonds_mem_boundary hL _ e hFace))

theorem nativeIntegerFilling_increment_zero_of_face_boundary_full (hL : 5 ≤ L)
    (s : Syndrome (L := L)) (a : SingleFaceLabel L)
    (full : (boundaryFace (selectedPhysicalFace hL a).val).support ⊆
      (selectedRawSyndrome a.kind s).support)
    {sheets : Vertex L → Axis → ℤ}
    (liftOld : ConsistentBondLift (readBondSupport (selectedRawSyndrome a.kind s).support) sheets) :
    sectionIncrement hL (nativeIntegerFilling hL) s a = 0 := by
  apply nativeIntegerFilling_increment_zero_of_common_support hL
  refine ⟨sheets,?_⟩
  have new := selectedRaw_subset_before_of_full _ _ full
  rw [← selectedRawSyndrome_update hL s a] at new
  intro e he
  apply liftOld e
  rcases Finset.mem_union.mp he with either | hFace
  · rcases Finset.mem_union.mp either with hOld | hNew
    · exact hOld
    · exact (mem_readBondSupport _ _).mpr (new ((mem_readBondSupport _ _).mp hNew))
  · exact (mem_readBondSupport _ _).mpr (full (positiveFaceStepBonds_mem_boundary hL _ e hFace))

end
end PaperA.CompletePauliLift
-/
-- P1 END PaperA.NativeProtectionIntegerWholeFace

-- P1 SOURCE PaperA.NativeStaticSharpFreePaths block
/-
module

public import PaperA.IsingStaticMarkedPairSwitch
public import PaperA.NativeStaticRateOrdered
public import PaperA.NativeOrderedPaper
public import PaperA.WindingWordCount
public import PaperA.IsingStaticCollisionBoxSteps
public import Mathlib.Analysis.SpecificLimits.Basic

section NativeStaticSimpleCircuits

/-! A nonzero winding sector contains a vertex-simple circuit. Deleting
a chosen circuit stays within a single homology sector and its weight
is charged against the zero-sector normalizer. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped BigOperators Classical
open PaperA.FK PaperA.Ising PaperA.FiniteBadEvents

variable {V E : Type*} [Fintype V] [Fintype E]

/-- A circuit described by one closing edge and a vertex-simple path
between its endpoints that omits that edge. -/
def SimpleCircuit (G : Graph V E) (C : Finset E) : Prop :=
  ∃ e ∈ C, ∃ S, SimplePath G (G.src e) (G.dst e) (C.erase e) S

omit [Fintype V] [Fintype E] in
private theorem edge_bits_sdiff_add {A B : Finset E} (h : B ⊆ A) :
    edgeBits (A \ B) + edgeBits B = edgeBits A := by
  funext e
  by_cases he : e ∈ B
  · simp [edgeBits,he,h he]
  · simp [edgeBits,he]

omit [Fintype V] in
theorem simple_circuit_even (G : Graph V E) {C : Finset E}
    (circuit : SimpleCircuit G C) : even G (edgeBits C) := by
  obtain ⟨e,he,S,path⟩ := circuit
  have split := edge_bits_sdiff_add (Finset.singleton_subset_iff.mpr he :
    ({e} : Finset E) ⊆ C)
  have erased : C \ {e} = C.erase e := by ext f; simp [and_comm]
  rw [erased] at split
  unfold even
  rw [← split, map_add, path.boundary, boundary_singleton, ZModModule.add_self]

/-- A closed chain in a nonzero class contains a simple circuit with
nonzero class for the same finite homology map. -/
theorem exists_nonzero_simple_circuit (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    {A : Finset E} (closed : even G (edgeBits A)) (nonzero : H (edgeBits A) ≠ 0) :
    ∃ C ⊆ A, SimpleCircuit G C ∧ H (edgeBits C) ≠ 0 := by
  have find (n : ℕ) : ∀ (A : Finset E), A.card = n → even G (edgeBits A) →
      H (edgeBits A) ≠ 0 → ∃ C ⊆ A, SimpleCircuit G C ∧ H (edgeBits C) ≠ 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A card closed nonzero
      have ne : A.Nonempty := by
        by_contra h
        have empty := Finset.not_nonempty_iff_eq_empty.mp h
        subst A
        exact nonzero (by rw [show edgeBits (∅ : Finset E) = 0 from by funext e; simp [edgeBits],map_zero])
      obtain ⟨e,he⟩ := ne
      have erased : A \ {e} = A.erase e := by ext f; simp [and_comm]
      have split := edge_bits_sdiff_add (Finset.singleton_subset_iff.mpr he :
        ({e} : Finset E) ⊆ A)
      rw [erased] at split
      have boundary : (incident G).mulVecLin (edgeBits (A.erase e)) =
          twoSource (G.src e) (G.dst e) := by
        have hb := congrArg (incident G).mulVecLin split
        change (incident G).mulVecLin (edgeBits A) = 0 at closed
        rw [map_add, boundary_singleton, closed] at hb
        exact add_right_cancel (hb.trans (ZModModule.add_self _).symm)
      obtain ⟨P,S,hP,path⟩ := (reach_of_boundary boundary).exists_simplePath
      have eP : e ∉ P := fun h => Finset.notMem_erase e A (hP h)
      let C := insert e P
      have sub : C ⊆ A := Finset.insert_subset he (hP.trans (Finset.erase_subset _ _))
      have circuit : SimpleCircuit G C :=
        ⟨e,Finset.mem_insert_self _ _,S,by simpa [C,eP] using path⟩
      by_cases hC : H (edgeBits C) = 0
      · have rest := edge_bits_sdiff_add sub
        have remEven : even G (edgeBits (A \ C)) := by
          have hr := congrArg (incident G).mulVecLin rest
          rw [map_add, show (incident G).mulVecLin (edgeBits C) = 0 from simple_circuit_even G circuit,
            add_zero] at hr
          exact hr.trans closed
        have remNonzero : H (edgeBits (A \ C)) ≠ 0 := by
          have hr := congrArg H rest
          rw [map_add,hC,add_zero] at hr
          exact fun h => nonzero (hr.symm.trans h)
        have smaller : (A \ C).card < n := by
          rw [← card]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h.symm ▸ he)).2
              (Finset.mem_insert_self _ _)⟩)
        obtain ⟨D,hD,dc,dh⟩ := ih _ smaller _ rfl remEven remNonzero
        exact ⟨D,hD.trans Finset.sdiff_subset,dc,dh⟩
      · exact ⟨C,sub,circuit,hC⟩
  exact find A.card A rfl closed nonzero

private theorem class_partition_le_zero_circuit (G : Graph V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) :
    classPartition G w H b ≤ classPartition G w H 0 := by
  apply (mul_le_mul_iff_right₀ (prefactor_pos G (parameter_mem hw))).mp
  rw [← class_partition_eq_joint G w H b, ← class_partition_eq_joint G w H 0]
  apply Finset.sum_le_sum
  intro η _
  apply mul_le_mul_of_nonneg_left _ (graphLaw_nonneg G (parameter_mem hw) η)
  rw [uniform_class_eq, uniform_class_eq]
  have zero : admissibleClass G H 0 η := ⟨0,map_zero _⟩
  rw [ite_eq_left zero]
  split <;> first | exact le_rfl | positivity

def nonzeroSimpleCircuits (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) : Finset (Finset E) :=
  Finset.univ.filter fun C => SimpleCircuit G C ∧ H (edgeBits C) ≠ 0

set_option maxHeartbeats 1300000 in
/-- Removing the charged simple circuit leaves a single homology class.
The resulting ratio costs the circuit activity without a factor for
summing over the other sectors. -/
theorem class_partition_ratio_le_nonzero_circuits (G : Graph V E) {w : ℝ} (hw : 0 ≤ w)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) {b : Bits (Fin 4)} (hb : b ≠ 0) :
    classPartition G (fun _ => w) H b / classPartition G (fun _ => w) H 0 ≤
      ∑ C ∈ nonzeroSimpleCircuits G H, Real.exp (-w)^C.card := by
  let x := Real.exp (-w)
  let Z (h : Bits (Fin 4)) := classPartition G (fun _ => w) H h
  let B := EvenHomologyClass G H b
  let μ (A : B) : ℝ := x^A.val.card
  let cycles := nonzeroSimpleCircuits G H
  have zpos : 0 < Z 0 := by
    rw [show Z 0 = classPartition G (fun _ => w) H 0 from rfl, classPartition_eq_evenHomologyClass_sum]
    apply Finset.sum_pos'
    · intro A _
      positivity
    · have hEmpty : edgeBits (∅ : Finset E) = 0 := by funext e; simp [edgeBits]
      let A : EvenHomologyClass G H 0 := ⟨∅,by simp [hEmpty,even]⟩
      exact ⟨A,Finset.mem_univ _,by dsimp [A]; positivity⟩
  apply (div_le_iff₀ zpos).mpr
  have cover (A : B) (_ : True) : ∃ C ∈ cycles, C ⊆ A.val := by
    have nonzero : H (edgeBits A.val) ≠ 0 := fun h => hb (A.property.2.symm.trans h)
    obtain ⟨C,sub,simple,charged⟩ := exists_nonzero_simple_circuit G H A.property.1 nonzero
    exact ⟨C,Finset.mem_filter.mpr ⟨Finset.mem_univ _,simple,charged⟩,sub⟩
  have core (C : Finset E) (hC : C ∈ cycles) :
      eventMass μ (fun A => C ⊆ A.val) ≤ x^C.card * Z 0 := by
    let Dom := {A : B // C ⊆ A.val}
    let h := b - H (edgeBits C)
    let Cod := EvenHomologyClass G H h
    have closed := simple_circuit_even G (Finset.mem_filter.mp hC).2.1
    let rem (A : Dom) : Cod := ⟨A.val.val \ C, by
      have split := edge_bits_sdiff_add A.property
      have hB := congrArg (incident G).mulVecLin split
      have hH := congrArg H split
      change (incident G).mulVecLin (edgeBits C) = 0 at closed
      rw [map_add,closed,add_zero] at hB
      exact ⟨hB.trans A.val.property.1, eq_sub_of_add_eq ((map_add H _ _).symm.trans
        (hH.trans A.val.property.2))⟩⟩
    have hinj : Function.Injective rem := by
      intro A D eq
      apply Subtype.ext
      apply Subtype.ext
      have same := congrArg Subtype.val eq
      change A.val.val \ C = D.val.val \ C at same
      rw [← Finset.union_sdiff_of_subset A.property, ← Finset.union_sdiff_of_subset D.property, same]
    have wSplit (A : Dom) : μ A.val = x^C.card * x^(rem A).val.card := by
      unfold μ
      change x^A.val.val.card = x^C.card * x^(A.val.val \ C).card
      rw [← pow_add, Finset.card_sdiff_of_subset A.property]
      congr 1
      have := Finset.card_le_card A.property
      omega
    calc
      _ = ∑ A : Dom, μ A.val := by
        let set := (Finset.univ : Finset B).filter (fun A => C ⊆ A.val)
        rw [← Finset.sum_subtype (p := fun A : B => C ⊆ A.val) set (fun A => by simp [set]) μ]
        simp only [eventMass,set,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro A _
        by_cases h : C ⊆ A.val
        · simp only [ite_eq_left h]
        · simp only [ite_eq_right h]
      _ = x^C.card * ∑ A : Dom, x^(rem A).val.card := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => wSplit A
      _ ≤ x^C.card * Z h := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show Z h = classPartition G (fun _ => w) H h from rfl, classPartition_eq_evenHomologyClass_sum]
        apply Finset.sum_le_sum_of_injOn rem
        · intro A _ D _ h
          exact hinj h
        · intro q _
          exact Finset.mem_univ _
        · intro A _
          exact le_rfl
        · intro q _ _
          positivity
      _ ≤ x^C.card * Z 0 :=
        mul_le_mul_of_nonneg_left (class_partition_le_zero_circuit G _ (fun _ => hw) H h) (by positivity)
  have total := eventMass_le_sum (fun A : B => show 0 ≤ μ A by dsimp [μ,x]; positivity)
    cycles (fun _ => True) (fun C A => C ⊆ A.val) cover
  change Z b ≤ (∑ C ∈ cycles, x^C.card) * Z 0
  rw [show Z b = classPartition G (fun _ => w) H b from rfl, classPartition_eq_evenHomologyClass_sum]
  simp only [eventMass,ite_true] at total
  refine total.trans ((Finset.sum_le_sum core).trans_eq ?_)
  rw [Finset.sum_mul]

end
end PaperA.Ising.StaticWinding

end
end NativeStaticSimpleCircuits

section NativeStaticRatePaper

/-! The static partition-ratio limit at the paper's penalty threshold.
Only the sharp tilted circuit count is needed for the final deep-cold comparison. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped BigOperators Classical Topology
open Filter PaperA.FK PaperA.FK.Torus PaperA.Cubical PaperA.Ising.Xi
open PaperA.Relay.Marked PaperA.Ising

theorem native_paper_static_winding_rate {w : ℝ} (cold : plusCriticalPenalty < w) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L)/(L : ℝ)) atTop (𝓝 m) ∧
      0 < m ∧ m = ξ⁻¹ ∧ m = sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)) :=
  native_static_winding_rate_ordered (paper_ordered_coupling cold).1 (paper_ordered_coupling cold).2

theorem native_paper_winding_ratio_le_nonzero_circuits {L : ℕ} [NeZero L] {w : ℝ}
    (hw : 0 ≤ w) (d : Axis) :
    nativeWindingRatio (L := L) w d ≤
      ∑ C ∈ nonzeroSimpleCircuits (graph L) h, Real.exp (-w)^C.card := by
  apply class_partition_ratio_le_nonzero_circuits (graph L) hw h
  intro eq
  have contra := congrFun eq d
  simp at contra

/-- The nonzero winding circuit is at least one full torus period long. -/
theorem native_nonzero_simple_circuit_card_ge_period {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    {C : Finset (Bond L)} (hC : C ∈ nonzeroSimpleCircuits (graph L) h) : L ≤ C.card := by
  obtain ⟨simple,nonzero⟩ := (Finset.mem_filter.mp hC).2
  obtain ⟨d,hd⟩ : ∃ d : Axis, h (edgeBits C) d ≠ 0 := by
    by_contra! same
    exact nonzero (funext same)
  exact winding_support_ge_period hL d (simple_circuit_even (graph L) simple) hd

/-- The combinatorial sum in the remaining tilted estimate, grouped by the
actual number of physical bonds in a circuit. -/
theorem native_circuit_activity_eq_length_sum {L : ℕ} [NeZero L] (hL : 5 ≤ L) (x : ℝ) :
    let C := nonzeroSimpleCircuits (graph L) h
    (∑ A ∈ C, x^A.card) =
      ∑ n ∈ Finset.Icc L (Fintype.card (Bond L)), ((C.filter fun A => A.card = n).card : ℝ) * x^n := by
  intro C
  have range (A : Finset (Bond L)) (hA : A ∈ C) :
      A.card ∈ Finset.Icc L (Fintype.card (Bond L)) :=
    Finset.mem_Icc.mpr ⟨native_nonzero_simple_circuit_card_ge_period hL hA,Finset.card_le_univ A⟩
  rw [← Finset.sum_fiberwise_of_maps_to range]
  apply Finset.sum_congr rfl
  intro n _
  calc
    _ = ∑ _A ∈ C.filter (fun A => A.card = n), x^n := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [(Finset.mem_filter.mp hA).2]
    _ = _ := by simp

theorem native_paper_static_winding_sharp_of_circuit_tail {w : ℝ}
    (cold : plusCriticalPenalty < w) (activity : Real.exp (-w) ≤ 1/8)
    (tail : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      (∑ C ∈ nonzeroSimpleCircuits (graph L) h, Real.exp (-w)^C.card) ≤
        allHomologyWindingCap (Real.exp (-w)) L) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    sharpWindingEta (Real.exp (-w)) ≤ 2*(nativeCorrelationLength hw decay)⁻¹ := by
  intro hw decay
  rw [← (native_static_winding_rate_ordered hw (paper_ordered_coupling cold).2).2.2.1]
  apply native_static_winding_sharp_constant_of_finite_cap hw activity
  filter_upwards [tail, eventually_ge_atTop (5 : ℕ)] with L htail hL
  have nonzero : L ≠ 0 := by omega
  let _ : NeZero L := ⟨nonzero⟩
  rw [windingRatioAtSize,dite_eq_right nonzero]
  exact (native_paper_winding_ratio_le_nonzero_circuits hw.le 0).trans htail

end
end PaperA.Ising.StaticWinding

end
end NativeStaticRatePaper

section WindingBoxWordGeometry

/-! A vertex-simple source path in an actual free cube is encoded by its
signed nearest-neighbor word. Its initial site and word recover the
original bond support, and its axial displacement is the word's signed sum. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.FK PaperA.Ising PaperA.Ising.Xi PaperA.Ising.FreeLatticeBox

def windingDirectionVector (a : WindingDirection) : LatticeVertex := fun i =>
  if i = a.1 then if a.2 then 1 else -1 else 0

@[simp] theorem windingDirectionVector_reverse (a : WindingDirection) :
    windingDirectionVector (reverseDirection a) = -windingDirectionVector a := by
  obtain ⟨j,b⟩ := a
  funext i
  cases b <;> by_cases hj : i = j <;> simp [windingDirectionVector,reverseDirection,hj]

theorem windingDirectionVector_axis_zero (a : WindingDirection) :
    windingDirectionVector a (0 : Axis) = windingDirectionProjection a := by
  unfold windingDirectionVector windingDirectionProjection
  by_cases h : a.1 = (0 : Axis)
  · rw [ite_eq_left h.symm,ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h),ite_eq_right h]

def windingWordDisplacement (as : List WindingDirection) (i : Axis) : ℤ :=
  (as.map (fun d => windingDirectionVector d i)).sum

theorem windingWordDisplacement_le_length (as : List WindingDirection) (i : Axis) :
    windingWordDisplacement as i ≤ as.length := by
  induction as with
  | nil => simp [windingWordDisplacement]
  | cons a as ih =>
    have step : windingDirectionVector a i ≤ 1 := by unfold windingDirectionVector; split_ifs <;> norm_num
    change windingDirectionVector a i + windingWordDisplacement as i ≤ ((as.length + 1 : ℕ) : ℤ)
    omega

def windingVertexTrace (u : LatticeVertex) : List WindingDirection → List LatticeVertex
  | [] => [u]
  | a::as => u :: windingVertexTrace (u+windingDirectionVector a) as

def windingWordEnd (u : LatticeVertex) : List WindingDirection → LatticeVertex
  | [] => u
  | a::as => windingWordEnd (u+windingDirectionVector a) as

theorem windingVertexTrace_head_mem (u : LatticeVertex) (as : List WindingDirection) :
    u ∈ windingVertexTrace u as := by
  cases as <;> simp [windingVertexTrace]

private theorem windingTrace_suffix (u : LatticeVertex) (pre post : List WindingDirection) :
    List.Sublist (windingVertexTrace (windingWordEnd u pre) post) (windingVertexTrace u (pre++post)) := by
  induction pre generalizing u with
  | nil => exact List.Sublist.refl _
  | cons a pre ih => exact List.Sublist.cons _ (ih _)

/-- Returning to a vertex after two or four steps would repeat a vertex
of the source path, so its ordered direction word passes both tests. -/
theorem windingWordGood_of_trace_nodup (u : LatticeVertex) (as : List WindingDirection)
    (simple : (windingVertexTrace u as).Nodup) : WindingWordGood as := by
  constructor
  · intro pre a b post eq hb
    subst b
    rw [eq, List.append_assoc] at simple
    let z := windingWordEnd u pre
    have nd := (windingTrace_suffix u pre ([a,reverseDirection a]++post)).nodup simple
    change (z :: (z+windingDirectionVector a) ::
      windingVertexTrace (z+windingDirectionVector a+windingDirectionVector (reverseDirection a)) post).Nodup at nd
    rw [windingDirectionVector_reverse,add_neg_cancel_right] at nd
    exact (List.nodup_cons.mp nd).1
      (List.mem_cons_of_mem _ (windingVertexTrace_head_mem z post))
  · intro pre a b c d post eq sq
    change a.1 ≠ b.1 ∧ c = reverseDirection a ∧ d = reverseDirection b at sq
    obtain ⟨_,rfl,rfl⟩ := sq
    rw [eq, List.append_assoc] at simple
    let z := windingWordEnd u pre
    let p := z+windingDirectionVector a
    let q := p+windingDirectionVector b
    let r := q+windingDirectionVector (reverseDirection a)
    let s := r+windingDirectionVector (reverseDirection b)
    have nd := (windingTrace_suffix u pre ([a,b,reverseDirection a,reverseDirection b]++post)).nodup simple
    change (z::p::q::r::windingVertexTrace s post).Nodup at nd
    have close : s = z := by dsimp [s,r,q,p]; simp only [windingDirectionVector_reverse]; abel
    rw [close] at nd
    exact (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (windingVertexTrace_head_mem z post))))

def boxBondHasIntegerEnds (R : ℕ) (u v : LatticeVertex) (e : BoxBond R) : Prop :=
  (cubeLatticePoint R ((boxGraph R).src e) = u ∧ cubeLatticePoint R ((boxGraph R).dst e) = v) ∨
    (cubeLatticePoint R ((boxGraph R).src e) = v ∧ cubeLatticePoint R ((boxGraph R).dst e) = u)

private theorem boxBond_eq_of_integer_ends {R : ℕ} {u v : LatticeVertex} {e f : BoxBond R}
    (he : boxBondHasIntegerEnds R u v e) (hf : boxBondHasIntegerEnds R u v f) : e = f := by
  have directed (hs : cubeLatticePoint R ((boxGraph R).src e) = cubeLatticePoint R ((boxGraph R).src f))
      (hd : cubeLatticePoint R ((boxGraph R).dst e) = cubeLatticePoint R ((boxGraph R).dst f)) : e = f := by
    have src : e.val.2 = f.val.2 := cubeLatticePoint_injective R hs
    have left := boxBond_coordinate_step e e.val.1
    have right := boxBond_coordinate_step f e.val.1
    rw [hs,hd,ite_eq_left rfl,right] at left
    have axes : e.val.1 = f.val.1 := by
      by_contra ne
      simp [ne] at left
    exact Subtype.ext (Prod.ext axes src)
  have impossible (hs : cubeLatticePoint R ((boxGraph R).src e) = cubeLatticePoint R ((boxGraph R).dst f))
      (hd : cubeLatticePoint R ((boxGraph R).dst e) = cubeLatticePoint R ((boxGraph R).src f)) : False := by
    have left := boxBond_coordinate_step e e.val.1
    have right := boxBond_coordinate_step f e.val.1
    rw [hs,hd,ite_eq_left rfl] at left
    by_cases same : e.val.1 = f.val.1
    · rw [ite_eq_left same] at right
      linarith only [left,right]
    · rw [ite_eq_right same] at right
      linarith only [left,right]
  rcases he with ⟨s,t⟩ | ⟨s,t⟩ <;> rcases hf with ⟨s',t'⟩ | ⟨s',t'⟩
  · exact directed (s.trans s'.symm) (t.trans t'.symm)
  · exact (impossible (s.trans t'.symm) (t.trans s'.symm)).elim
  · exact (impossible (s.trans t'.symm) (t.trans s'.symm)).elim
  · exact directed (s.trans s'.symm) (t.trans t'.symm)

def windingChosenBoxBond (R : ℕ) (u v : LatticeVertex) : Option (BoxBond R) :=
  if h : ∃ e, boxBondHasIntegerEnds R u v e then some (Classical.choose h) else none

private theorem windingChosenBoxBond_eq {R : ℕ} {u v : LatticeVertex} {e : BoxBond R}
    (h : boxBondHasIntegerEnds R u v e) : windingChosenBoxBond R u v = some e := by
  let existsEdge : ∃ e, boxBondHasIntegerEnds R u v e := ⟨e,h⟩
  rw [windingChosenBoxBond,dite_eq_left existsEdge]
  exact congrArg some (boxBond_eq_of_integer_ends (Classical.choose_spec existsEdge) h)

def windingReadBoxEdges (R : ℕ) (u : LatticeVertex) : List WindingDirection → Finset (BoxBond R)
  | [] => ∅
  | a::as =>
    let v := u+windingDirectionVector a
    match windingChosenBoxBond R u v with
    | none => windingReadBoxEdges R v as
    | some e =>
      letI : DecidableEq (BoxBond R) := Classical.decEq _
      insert e (windingReadBoxEdges R v as)

private theorem winding_box_step {R : ℕ} {u v : BoxVertex R} {e : BoxBond R}
    (ends : (boxGraph R).src e = u ∧ (boxGraph R).dst e = v ∨
      (boxGraph R).src e = v ∧ (boxGraph R).dst e = u) :
    ∃ a : WindingDirection, cubeLatticePoint R u + windingDirectionVector a = cubeLatticePoint R v ∧
      boxBondHasIntegerEnds R (cubeLatticePoint R u) (cubeLatticePoint R v) e := by
  rcases ends with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · refine ⟨(e.val.1,true), ?_, Or.inl ⟨congrArg _ hs,congrArg _ hd⟩⟩
    funext j
    have step := boxBond_coordinate_step e j
    rw [hs,hd] at step
    change cubeLatticePoint R u j + (if j = e.val.1 then 1 else 0) = cubeLatticePoint R v j
    omega
  · refine ⟨(e.val.1,false), ?_, Or.inr ⟨congrArg _ hs,congrArg _ hd⟩⟩
    funext j
    have step := boxBond_coordinate_step e j
    rw [hs,hd] at step
    change cubeLatticePoint R u j + (if j = e.val.1 then -1 else 0) = cubeLatticePoint R v j
    split_ifs at step ⊢ <;> omega

set_option maxHeartbeats 1300000 in
/-- Encode a free nearest-neighbor simple path. The reconstructed support
is the exact finset of bonds in the path. -/
theorem box_simple_path_has_winding_word {R : ℕ} {u v : BoxVertex R}
    {P : Finset (BoxBond R)} {S : Finset (BoxVertex R)}
    (p : SimplePath (boxGraph R) u v P S) :
    ∃ as : List WindingDirection,
      as.length = P.card ∧ windingReadBoxEdges R (cubeLatticePoint R u) as = P ∧
      (windingVertexTrace (cubeLatticePoint R u) as).Nodup ∧
      (∀ z ∈ windingVertexTrace (cubeLatticePoint R u) as,
        ∃ w ∈ S, cubeLatticePoint R w = z) ∧
      ∀ i, windingWordDisplacement as i = cubeLatticePoint R v i - cubeLatticePoint R u i := by
  let : DecidableEq (BoxBond R) := Classical.decEq _
  let : DecidableEq (BoxVertex R) := Classical.decEq _
  induction p with
  | nil u =>
    exact ⟨[],by simp,by simp [windingReadBoxEdges],by simp [windingVertexTrace],
      by simp [windingVertexTrace],fun _ => by simp [windingWordDisplacement]⟩
  | @cons u w v e P S ends freshV freshE tail ih =>
    obtain ⟨as,hlen,read,nd,cover,delta⟩ := ih
    obtain ⟨a,step,ends'⟩ := winding_box_step ends
    refine ⟨a::as,?_,?_,?_,?_,?_⟩
    · rw [List.length_cons,hlen,Finset.card_insert_of_notMem freshE]
    · simp only [windingReadBoxEdges,step,windingChosenBoxBond_eq ends',read]
    · rw [windingVertexTrace,step,List.nodup_cons]
      refine ⟨?_,nd⟩
      intro mem
      obtain ⟨z,hz,eq⟩ := cover _ mem
      have same := cubeLatticePoint_injective R eq
      subst z
      exact freshV hz
    · intro z hz
      rw [windingVertexTrace,step] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨u,Finset.mem_insert_self _ _,rfl⟩
      · obtain ⟨q,hq,eq⟩ := cover _ hz
        exact ⟨q,Finset.mem_insert_of_mem hq,eq⟩
    · intro i
      have move := congrFun step i
      change cubeLatticePoint R u i + windingDirectionVector a i = cubeLatticePoint R w i at move
      change windingDirectionVector a i + windingWordDisplacement as i = _
      rw [delta]
      omega

end
end PaperA.Ising.StaticWinding

end
end WindingBoxWordGeometry

section WindingWordTail

/-! Sum the normalized transfer weights up to any finite length bound.
The cutoff keeps the original floor (m-1)/4. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped BigOperators Classical

def windingWordsAtLength (n : ℕ) : Finset (List WindingDirection) :=
  windingBlockWords ((n-1)/4) ((n-1)%4)

theorem windingWordsAtLength_mem_of_good {n : ℕ} (hn : 1 ≤ n) {as : List WindingDirection}
    (len : as.length = n) (good : WindingWordGood as) : as ∈ windingWordsAtLength n := by
  have div := Nat.mod_add_div (n-1) 4
  exact windingBlockWords_mem_of_good _ _ _ (by omega) good

private theorem normalized_block_mass_le (j r : ℕ) (hr : r < 4) :
    (1/8 : ℝ)^(1+4*j+r) * (∑ as ∈ windingBlockWords j r, windingWordWeight as) ≤
      (16/5 : ℝ) * windingTiltFactor^j := by
  have residue : ((513/64 : ℝ)*(1/8))^r ≤ 2 := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ (513/64)*(1/8) by norm_num) (show r ≤ 3 by omega)
    exact h.trans (by norm_num)
  calc
    _ ≤ (1/8 : ℝ)^(1+4*j+r) * ((64/5 : ℝ) * (4093 : ℝ)^j * (513/64 : ℝ)^r) :=
      mul_le_mul_of_nonneg_left (windingBlockWords_sum_le j r) (by positivity)
    _ = (8/5 : ℝ) * windingTiltFactor^j * ((513/64 : ℝ)*(1/8))^r := by
      rw [pow_add, pow_add, pow_one, pow_mul, mul_pow]
      have h : (4093 : ℝ)^j * ((1/8)^4)^j = windingTiltFactor^j := by
        rw [← mul_pow]
        norm_num [windingTiltFactor]
      rw [← h]
      ring
    _ ≤ (8/5 : ℝ) * windingTiltFactor^j * 2 :=
      mul_le_mul_of_nonneg_left residue (by unfold windingTiltFactor; positivity)
    _ = _ := by ring

private theorem normalized_word_mass_le (n : ℕ) (hn : 1 ≤ n) :
    (1/8 : ℝ)^n * (∑ as ∈ windingWordsAtLength n, windingWordWeight as) ≤
      (16/5 : ℝ) * windingTiltFactor^((n-1)/4) := by
  have h := normalized_block_mass_le ((n-1)/4) ((n-1)%4) (by omega)
  have length : 1+4*((n-1)/4)+(n-1)%4 = n := by omega
  rw [length] at h
  exact h

private theorem winding_geometric_interval (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (k N : ℕ) :
    (∑ j ∈ Finset.Icc k N, q^j) ≤ q^k/(1-q) := by
  have upper := (summable_geometric_of_lt_one hq hq').sum_le_tsum (Finset.range (N+1-k))
    (fun j _ => pow_nonneg hq j)
  rw [tsum_geometric_of_lt_one hq hq'] at upper
  have eq : Finset.Icc k N = Finset.Ico k (N+1) := by
    ext j
    simp
  rw [eq, Finset.sum_Ico_eq_sum_range]
  calc
    _ = q^k * ∑ j ∈ Finset.range (N+1-k), q^j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_add, mul_comm]
    _ ≤ q^k/(1-q) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left upper (pow_nonneg hq k)

theorem winding_normalized_word_tail_le (m N : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Finset.Icc m N, (1/8 : ℝ)^n * (∑ as ∈ windingWordsAtLength n, windingWordWeight as)) ≤
      (2^16 : ℝ) * windingTiltFactor^((m-1)/4) := by
  let k := (m-1)/4
  let z : ℕ → ℕ × Fin 4 := fun n => ((n-1)/4,⟨(n-1)%4,by omega⟩)
  let W (p : ℕ × Fin 4) := (16/5 : ℝ) * windingTiltFactor^p.1
  let I := Finset.Icc m N
  let J := (Finset.Icc k N) ×ˢ (Finset.univ : Finset (Fin 4))
  have maps (n : ℕ) (hn : n ∈ I) : z n ∈ J := by
    refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    apply Finset.mem_Icc.mpr
    dsimp [z,k]
    constructor <;> omega
  have inj (n : ℕ) (hn : n ∈ I) (l : ℕ) (hl : l ∈ I) (eq : z n = z l) : n = l := by
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg (fun p : ℕ × Fin 4 => p.2.val) eq
    change (n-1)/4 = (l-1)/4 at h₁
    change (n-1)%4 = (l-1)%4 at h₂
    have := (Finset.mem_Icc.mp hn).1
    have := (Finset.mem_Icc.mp hl).1
    omega
  have q0 : 0 ≤ windingTiltFactor := by norm_num [windingTiltFactor]
  have q1 : windingTiltFactor < 1 := by norm_num [windingTiltFactor]
  calc
    _ ≤ ∑ p ∈ J, W p := by
      apply Finset.sum_le_sum_of_injOn z inj
      · intro p hp
        obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hp
        exact maps n hn
      · intro n hn
        exact normalized_word_mass_le n (hm.trans (Finset.mem_Icc.mp hn).1)
      · intro p _ _
        exact mul_nonneg (by norm_num) (pow_nonneg q0 _)
    _ = (64/5 : ℝ) * ∑ j ∈ Finset.Icc k N, windingTiltFactor^j := by
      dsimp only [J,W]
      rw [Finset.sum_product,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [nsmul_eq_mul]
      ring
    _ ≤ (64/5 : ℝ) * (windingTiltFactor^k/(1-windingTiltFactor)) :=
      mul_le_mul_of_nonneg_left (winding_geometric_interval _ q0 q1 k N) (by norm_num)
    _ ≤ _ := by
      calc
        _ = ((64/5 : ℝ)/(1-windingTiltFactor)) * windingTiltFactor^k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [windingTiltFactor]) (pow_nonneg q0 _)

end
end PaperA.Ising.StaticWinding

end
end WindingWordTail

section NativeStaticSharpFreePaths

/-! The sharp comparison in Appendix T from the finite free-volume source
expansion. The resulting bound is uniform in the box enclosing the two sources. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped BigOperators Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Xi
open PaperA.Ising.FreeLatticeBox

private theorem sharp_word_weight_of_displacement (as : List WindingDirection) (m : ℕ)
    (delta : windingWordDisplacement as 0 = (m : ℤ)) :
    Real.exp (windingTilt * (m : ℝ)) ≤ windingWordWeight as := by
  have axes : (as.map windingDirectionProjection).sum = (m : ℤ) := by
    simpa only [windingWordDisplacement,windingDirectionVector_axis_zero] using delta
  rw [windingWordWeight_eq_exp,axes,Int.cast_natCast]
  have tilt := Real.log_le_log (Real.exp_pos _) windingRationalTilt_ge_exp
  rw [Real.log_exp] at tilt
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right tilt (Nat.cast_nonneg _))

private theorem sharp_path_activity_le {x : ℝ} (hx : 0 < x) (small : x ≤ 1/8)
    {m n : ℕ} (hmn : m ≤ n) {as : List WindingDirection}
    (delta : windingWordDisplacement as 0 = (m : ℤ)) :
    x^n ≤ ((8*x)^m * Real.exp (-(windingTilt * (m : ℝ)))) *
      ((1/8 : ℝ)^n * windingWordWeight as) := by
  have h8 : 0 ≤ 8*x := by positivity
  have h81 : 8*x ≤ 1 := by linarith
  have hpow : (8*x)^n ≤ (8*x)^m := pow_le_pow_of_le_one h8 h81 hmn
  have he : 1 ≤ Real.exp (-(windingTilt * (m : ℝ))) * windingWordWeight as := by
    calc
      1 = Real.exp (-(windingTilt * (m : ℝ))) * Real.exp (windingTilt * (m : ℝ)) := by
        rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sharp_word_weight_of_displacement as m delta)
        (Real.exp_pos _).le
  calc
    x^n = (8*x)^n * (1/8 : ℝ)^n := by rw [← mul_pow]; congr 1; ring
    _ ≤ (8*x)^m * (1/8 : ℝ)^n := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = ((8*x)^m * (1/8 : ℝ)^n) * 1 := by rw [mul_one]
    _ ≤ ((8*x)^m * (1/8 : ℝ)^n) *
        (Real.exp (-(windingTilt * (m : ℝ))) * windingWordWeight as) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

/-- Two sources in an actual free cube with signed axial displacement at least
one lattice edge. All open-cube paths are counted with their actual weights. -/
theorem cubeCorrelation_le_sharp_word_tail {x : ℝ} (hx : 0 < x) (small : x ≤ 1/8)
    {R m : ℕ} (hm : 1 ≤ m) (u v : BoxVertex R)
    (sep : cubeLatticePoint R v (0 : Axis) - cubeLatticePoint R u (0 : Axis) = (m : ℤ)) :
    cubeCorrelation x R u v ≤ (2^16 : ℝ) * (8*x)^m * Real.exp (-(windingTilt * (m : ℝ))) *
      windingTiltFactor^((m-1)/4) := by
  let P := (Finset.univ : Finset (Finset (BoxBond R))).filter (fun A => ∃ S, SimplePath (boxGraph R) u v A S)
  let N := Fintype.card (BoxBond R)
  let c := (8*x)^m * Real.exp (-(windingTilt * (m : ℝ)))
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  have hasWord (A : Finset (BoxBond R)) (hA : A ∈ P) :
      ∃ as : List WindingDirection, as.length = A.card ∧
        windingReadBoxEdges R (cubeLatticePoint R u) as = A ∧ WindingWordGood as ∧
        windingWordDisplacement as 0 = (m : ℤ) := by
    obtain ⟨S,hS⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨as,len,edges,nd,_,delta⟩ := box_simple_path_has_winding_word hS
    exact ⟨as,len,edges,windingWordGood_of_trace_nodup _ _ nd,(delta 0).trans sep⟩
  have range (A : Finset (BoxBond R)) (hA : A ∈ P) : A.card ∈ Finset.Icc m N := by
    obtain ⟨as,len,_,_,delta⟩ := hasWord A hA
    have lengthBound := windingWordDisplacement_le_length as 0
    rw [delta,len] at lengthBound
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast lengthBound,Finset.card_le_univ A⟩
  have sumPaths :
      cubeCorrelation x R u v ≤ ∑ A ∈ P, x^A.card := by
    unfold cubeCorrelation
    simpa only [P,Finset.sum_filter,sourceWeight,Finset.prod_const] using
      sourceCorrelation_le_simplePaths (boxGraph R) (fun _ => x) (fun _ => hx.le) u v
  have fibers :
      (∑ A ∈ P, x^A.card) =
        ∑ n ∈ Finset.Icc m N, ∑ A ∈ P.filter (fun A => A.card = n), x^A.card :=
    (Finset.sum_fiberwise_of_maps_to range _).symm
  have fiber_bound (n : ℕ) (hn : n ∈ Finset.Icc m N) :
      (∑ A ∈ P.filter (fun A => A.card = n), x^A.card) ≤
        c * ((1/8 : ℝ)^n * ∑ as ∈ windingWordsAtLength n, windingWordWeight as) := by
    let Pn := P.filter (fun A => A.card = n)
    let f (A : Pn) := Classical.choose (hasWord A.val (Finset.mem_filter.mp A.property).1)
    have spec (A : Pn) :
        (f A).length = n ∧ windingReadBoxEdges R (cubeLatticePoint R u) (f A) = A.val ∧
          WindingWordGood (f A) ∧ windingWordDisplacement (f A) 0 = (m : ℤ) := by
      obtain ⟨len,edges,good,delta⟩ :=
        Classical.choose_spec (hasWord A.val (Finset.mem_filter.mp A.property).1)
      exact ⟨len.trans (Finset.mem_filter.mp A.property).2,edges,good,delta⟩
    have injective : Function.Injective f := by
      intro A B eq
      apply Subtype.ext
      rw [← (spec A).2.1, ← (spec B).2.1, eq]
    have hmn := (Finset.mem_Icc.mp hn).1
    change (∑ A ∈ Pn, x^A.card) ≤ _
    rw [← Finset.sum_attach Pn (fun A => x^A.card), Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum_of_injOn f (fun _ _ _ _ h => injective h)
    · intro as has
      obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp has
      exact windingWordsAtLength_mem_of_good (hm.trans hmn) (spec A).1 (spec A).2.2.1
    · intro A _
      rw [(Finset.mem_filter.mp A.property).2]
      exact sharp_path_activity_le hx small hmn (spec A).2.2.2
    · intro as _ _
      exact mul_nonneg c0 (mul_nonneg (by positivity) (windingWordWeight_nonneg as))
  calc
    _ ≤ ∑ A ∈ P, x^A.card := sumPaths
    _ = _ := fibers
    _ ≤ ∑ n ∈ Finset.Icc m N,
        c * ((1/8 : ℝ)^n * ∑ as ∈ windingWordsAtLength n, windingWordWeight as) :=
      Finset.sum_le_sum fiber_bound
    _ = c * (∑ n ∈ Finset.Icc m N, (1/8 : ℝ)^n *
        ∑ as ∈ windingWordsAtLength n, windingWordWeight as) := (Finset.mul_sum ..).symm
    _ ≤ c * ((2^16 : ℝ) * windingTiltFactor^((m-1)/4)) :=
      mul_le_mul_of_nonneg_left (winding_normalized_word_tail_le m N hm) c0
    _ = _ := by dsimp [c]; ring

theorem freeLimit_axis_le_sharp_word_tail {x : ℝ} (hx : 0 < x) (small : x ≤ 1/8)
    (m : ℕ) (hm : 1 ≤ m) :
    freeLimitCorrelation x (latticeAxisPoint 0 (m : ℤ)) ≤
      (2^16 : ℝ) * (8*x)^m * Real.exp (-(windingTilt * (m : ℝ))) *
        windingTiltFactor^((m-1)/4) := by
  unfold freeLimitCorrelation freeLimitPair
  apply ciSup_le
  intro R
  have h0 : InFreeCube R (0 : LatticeVertex) := by intro i; simp
  by_cases h : InFreeCube R (latticeAxisPoint 0 (m : ℤ))
  · rw [freeVolumePair_eq h0 h]
    apply cubeCorrelation_le_sharp_word_tail hx small hm
    rw [cubeLatticePoint_vertexOfLatticePoint,cubeLatticePoint_vertexOfLatticePoint]
    simp [latticeAxisPoint]
  · unfold freeVolumePair
    rw [dite_eq_right (fun hs => h hs.2)]
    have hq : 0 ≤ windingTiltFactor := by norm_num [windingTiltFactor]
    positivity

/-- Appendix T's explicit deep-cold comparison with the native axial rate. -/
theorem native_paper_static_sharp_winding_eta {w : ℝ} (cold : plusCriticalPenalty < w)
    (small : Real.exp (-w) ≤ 1/8) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    sharpWindingEta (Real.exp (-w)) ≤ 2*(nativeCorrelationLength hw decay)⁻¹ := by
  intro hw decay
  let x := Real.exp (-w)
  have hx : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
  let D := canonicalFreeIsingLimit hx hx1 decay
  change sharpWindingEta x ≤ 2*D.correlationLength⁻¹
  apply sharp_winding_eta_le_twice_rate_of_all_homologies
    (fun n => freeLimitCorrelation x (latticeAxisPoint 0 (n : ℤ))) x D.correlationLength⁻¹ hx
  · exact Filter.Eventually.of_forall D.axial_positive
  · exact D.axisCost_div_tendsto
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    apply (freeLimit_axis_le_sharp_word_tail hx small n hn).trans
    unfold allHomologyWindingCap
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : 1 ≤ (n : ℝ)^4 := one_le_pow₀ hn'
    have hq : 0 ≤ windingTiltFactor := by norm_num [windingTiltFactor]
    gcongr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (2 : ℝ)^16 by positivity)

/-- The all-integer partition-ratio limit and the explicit sharp lower bound
on twice its rate under the deep-cold activity bound in the paper. -/
theorem native_paper_static_rate_complete {w : ℝ} (cold : plusCriticalPenalty < w) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    let m := nativeAxialMass (Real.exp_pos (-w)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le))
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize w 0 L)/(L : ℝ)) atTop (𝓝 m) ∧
      0 < m ∧ m = ξ⁻¹ ∧ m = sInf (finiteBoxCosts (axisBoxConnection (Real.exp (-w)) 0)) ∧
      (Real.exp (-w) ≤ 1/8 → sharpWindingEta (Real.exp (-w)) ≤ 2*m) := by
  intro hw decay ξ m
  obtain ⟨limit,pos,length,boxes⟩ := native_paper_static_winding_rate cold
  refine ⟨limit,pos,length,boxes,?_⟩
  intro small
  change m = ξ⁻¹ at length
  rw [length]
  exact native_paper_static_sharp_winding_eta cold small

end
end PaperA.Ising.StaticWinding

end
end NativeStaticSharpFreePaths
-/
-- P1 END PaperA.NativeStaticSharpFreePaths

-- P1 SOURCE PaperA.RectangleWalkFlow block
/-
module

public import PaperA.RectangleSiteSeparation

/-! A nearest-neighbor walk in the nonnegative grid yields an edge field
modulo two with boundary given by the two endpoints. -/

@[expose] public section
namespace PaperA.FiniteBadEvents.RectangleContour

noncomputable section
open scoped BigOperators Classical

abbrev Flow := Edge → ZMod 2

def pointBit (p q : GridPoint) : ZMod 2 := if p = q then 1 else 0

def edgeBit (e : Edge) : Flow := fun f => if f = e then 1 else 0

/-- Incoming and outgoing flow weights add, since the coefficient field
has characteristic two. The two outside edges at a zero coordinate are absent. -/
def divergence (F : Flow) (p : GridPoint) : ZMod 2 :=
  (F (horizontal p.1 p.2) + (if p.1 = 0 then 0 else F (horizontal (p.1 - 1) p.2))) +
  (F (vertical p.1 p.2) + (if p.2 = 0 then 0 else F (vertical p.1 (p.2 - 1))))

theorem sum_horizontal_incidence (f : ℕ → ZMod 2) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i + if i = 0 then 0 else f (i - 1))) =
      if n = 0 then 0 else f (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      calc
        _ = (f k + f k) + f (k + 1) := by ac_rfl
        _ = _ := by rw [bit_add_self, zero_add]

theorem divergence_add (F G : Flow) (p : GridPoint) :
    divergence (fun e => F e + G e) p = divergence F p + divergence G p := by
  unfold divergence
  by_cases hx : p.1 = 0 <;> by_cases hy : p.2 = 0 <;> simp only [hx, hy, ite_true, ite_false, add_zero] <;> ac_rfl

private theorem divergence_single_horiz (x y i j : ℕ) :
    divergence (edgeBit (horizontal x y)) (i, j) =
      pointBit (x, y) (i, j) + pointBit (x + 1, y) (i, j) := by
  have ha : edgeBit (horizontal x y) (horizontal i j) = pointBit (x, y) (i, j) := by
    simp [edgeBit, horizontal, pointBit, eq_comm]
  have hb : (if i = 0 then 0 else edgeBit (horizontal x y) (horizontal (i - 1) j)) =
      pointBit (x + 1, y) (i, j) := by
    cases i with
    | zero => simp [pointBit]
    | succ i => simp [pointBit, edgeBit, horizontal, eq_comm]
  simpa only [divergence, edgeBit, horizontal, vertical, Prod.mk.injEq, Bool.true_eq_false, false_and,
    ite_false, Prod.fst, Prod.snd, ite_self, add_zero] using congrArg₂ (· + ·) ha hb

private theorem divergence_single_vert (x y i j : ℕ) :
    divergence (edgeBit (vertical x y)) (i, j) =
      pointBit (x, y) (i, j) + pointBit (x, y + 1) (i, j) := by
  have ha : edgeBit (vertical x y) (vertical i j) = pointBit (x, y) (i, j) := by
    simp [edgeBit, vertical, pointBit, eq_comm]
  have hb : (if j = 0 then 0 else edgeBit (vertical x y) (vertical i (j - 1))) =
      pointBit (x, y + 1) (i, j) := by
    cases j with
    | zero => simp [pointBit]
    | succ j => simp [pointBit, edgeBit, vertical, eq_comm]
  simpa only [divergence, edgeBit, horizontal, vertical, Prod.mk.injEq, Bool.false_eq_true, false_and,
    ite_false, Prod.fst, Prod.snd, ite_self, add_zero, zero_add] using congrArg₂ (· + ·) ha hb

theorem divergence_single (e : Edge) (p : GridPoint) :
    divergence (edgeBit e) p = pointBit e.2 p + pointBit (upper e) p := by
  obtain ⟨d,x,y⟩ := e
  obtain ⟨i,j⟩ := p
  cases d
  · exact divergence_single_horiz _ _ _ _
  · exact divergence_single_vert _ _ _ _

theorem gridNearest_has_edge {p q : GridPoint} (h : gridNearest p q) :
    ∃ e : Edge, (e.2 = p ∧ upper e = q) ∨ (e.2 = q ∧ upper e = p) := by
  rcases h with ⟨hx, h | h⟩ | ⟨hy, h | h⟩
  · exact ⟨vertical p.1 p.2, Or.inl ⟨rfl, Prod.ext hx h⟩⟩
  · exact ⟨vertical q.1 q.2, Or.inr ⟨rfl, Prod.ext hx.symm h⟩⟩
  · exact ⟨horizontal p.1 p.2, Or.inl ⟨rfl, Prod.ext h hy⟩⟩
  · exact ⟨horizontal q.1 q.2, Or.inr ⟨rfl, Prod.ext h hy.symm⟩⟩

/-- Every nonzero edge of the walk's flow lies between two vertices in
the allowed walk support. Repeated traversals cancel modulo two. -/
theorem exists_flow_of_walk {S : GridPoint → Prop} {p q : GridPoint}
    (walk : Relation.ReflTransGen (fun a b => gridNearest a b ∧ S a ∧ S b) p q) :
    ∃ F : Flow, (∀ v, divergence F v = pointBit p v + pointBit q v) ∧
      ∀ e, F e ≠ 0 → S e.2 ∧ S (upper e) := by
  induction walk with
  | refl =>
    refine ⟨fun _ => 0, fun v => ?_, fun _ h => (h rfl).elim⟩
    simp [divergence, bit_add_self]
  | @tail a b _ hab ih =>
    obtain ⟨F, hF, hsupp⟩ := ih
    obtain ⟨e, he⟩ := gridNearest_has_edge hab.1
    have hdiv (v : GridPoint) : divergence (edgeBit e) v = pointBit a v + pointBit b v := by
      rw [divergence_single]
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂, add_comm]
    have hse : S e.2 ∧ S (upper e) := by
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨h₁ ▸ hab.2.1, h₂ ▸ hab.2.2⟩
      · exact ⟨h₁ ▸ hab.2.2, h₂ ▸ hab.2.1⟩
    refine ⟨fun f => F f + edgeBit e f, ?_, ?_⟩
    · intro v
      rw [divergence_add, hF, hdiv]
      rw [add_assoc, ← add_assoc (pointBit a v), bit_add_self, zero_add]
    · intro f hf
      by_cases h : f = e
      · subst f
        exact hse
      · have hF' : F f ≠ 0 := by
          intro h'
          exact hf (by simp [edgeBit, h, h'])
        exact hsupp f hF'

end
end PaperA.FiniteBadEvents.RectangleContour
-/
-- P1 END PaperA.RectangleWalkFlow

-- P1 SOURCE PaperA.RelayFillingOddTrails block
/-
module

public import PaperA.IsingFirstExit
public import PaperA.FKClusterCharge

/-! The two- and four-odd-vertex cases in the R1-B filling comparison.
Extract edge-disjoint trails and retain a closed residual using the
actual incidence map over the binary field. -/

@[expose] public section
namespace PaperA.Relay
noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.Ising

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem boundary_clusterCharge_zero (G : Graph V E) (H : Finset E) :
    clusterCharge G H ((incident G).mulVecLin (edgeBits H)) = 0 := by
  let ζ : ↥H → Bit := fun _ => 1
  have he : extendBits H ζ = edgeBits H := by
    funext e
    by_cases h : e ∈ H <;> simp [extendBits,edgeBits,ζ,h]
  have hc : (incident G).mulVecLin (edgeBits H) ∈ LinearMap.range (columns G H).mulVecLin :=
    ⟨ζ,by rw [← extend_boundary,he]⟩
  rwa [range_columns_eq_ker_clusterCharge,LinearMap.mem_ker] at hc

private theorem edgeBits_sdiff_of_subset {H P : Finset E} (hP : P ⊆ H) :
    edgeBits (H \ P) = edgeBits H + edgeBits P := by
  funext e
  by_cases hp : e ∈ P
  · simp [edgeBits,hp,hP hp,show (1 : Bit)+1=0 by decide]
  · simp [edgeBits,hp]

theorem two_odd_vertices_trail_and_closed_residual (G : Graph V E) (H : Finset E)
    (u v : V) (hb : (incident G).mulVecLin (edgeBits H) = twoSource u v) :
    ∃ (P : Finset E) (verts : Finset V), P ⊆ H ∧ SimplePath G u v P verts ∧
      even G (edgeBits (H \ P)) := by
  have hC := boundary_clusterCharge_zero G H
  rw [hb] at hC
  obtain ⟨P,S,hP,path⟩ := ((clusterCharge_twoSource G H u v).mp hC).exists_simplePath
  refine ⟨P,S,hP,path,?_⟩
  change (incident G).mulVecLin (edgeBits (H \ P)) = 0
  rw [edgeBits_sdiff_of_subset hP,map_add,hb,path.boundary,ZModModule.add_self]

def twoDisjointTrailsAndClosedResidual (G : Graph V E) (H : Finset E) (u v w z : V) : Prop :=
  ∃ (P Q : Finset E) (vertsP vertsQ : Finset V),
    P ⊆ H ∧ Q ⊆ H \ P ∧ SimplePath G u v P vertsP ∧ SimplePath G w z Q vertsQ ∧
      even G (edgeBits ((H \ P) \ Q))

private theorem twoDisjointTrails_of_first_connected (G : Graph V E) (H : Finset E)
    (u v w z : V) (hb : (incident G).mulVecLin (edgeBits H) = twoSource u v + twoSource w z)
    (hReach : Reach G H u v) :
    twoDisjointTrailsAndClosedResidual G H u v w z := by
  obtain ⟨P,S,hP,path⟩ := hReach.exists_simplePath
  have rem : (incident G).mulVecLin (edgeBits (H \ P)) = twoSource w z := by
    rw [edgeBits_sdiff_of_subset hP,map_add,hb,path.boundary,add_comm (twoSource u v) (twoSource w z),
      add_assoc,ZModModule.add_self,add_zero]
  obtain ⟨Q,T,hQ,q,heven⟩ := two_odd_vertices_trail_and_closed_residual G (H \ P) w z rem
  exact ⟨P,Q,S,T,hP,hQ,path,q,heven⟩

/-- All three pairings of four distinct odd vertices are covered. Two
simple paths can share vertices, while the second one uses remaining edges. -/
theorem four_odd_vertices_two_trails_and_closed_residual (G : Graph V E) (H : Finset E)
    (u v w z : V) (hb : (incident G).mulVecLin (edgeBits H) = twoSource u v + twoSource w z) :
    twoDisjointTrailsAndClosedResidual G H u v w z ∨
      twoDisjointTrailsAndClosedResidual G H u w v z ∨
      twoDisjointTrailsAndClosedResidual G H u z v w := by
  have hC := boundary_clusterCharge_zero G H
  rw [hb] at hC
  let c := componentOf G H u
  have hone (x : V) : clusterCharge G H (Pi.single x 1) c =
      if componentOf G H x = c then (1 : Bit) else 0 := by
    simp [clusterCharge,Pi.single,Function.update]
  by_cases hv : componentOf G H v = c
  · exact .inl (twoDisjointTrails_of_first_connected G H u v w z hb
      ((componentOf_eq_iff_reach G H u v).mp hv.symm))
  by_cases hw : componentOf G H w = c
  · have hb' : (incident G).mulVecLin (edgeBits H) = twoSource u w + twoSource v z := by
      rw [hb]; unfold twoSource; abel
    exact .inr (.inl (twoDisjointTrails_of_first_connected G H u w v z hb'
      ((componentOf_eq_iff_reach G H u w).mp hw.symm)))
  have hz : componentOf G H z = c := by
    by_contra hn
    have hh := congrFun hC c
    simp only [twoSource,map_add,Pi.add_apply,hone,hv,hw,hn,ite_false,show componentOf G H u = c from rfl,
      ite_true,add_zero,Pi.zero_apply] at hh
    exact one_ne_zero hh
  have hb' : (incident G).mulVecLin (edgeBits H) = twoSource u z + twoSource v w := by
    rw [hb]; unfold twoSource; abel
  exact .inr (.inr (twoDisjointTrails_of_first_connected G H u z v w hb'
    ((componentOf_eq_iff_reach G H u z).mp hz.symm)))

end
end PaperA.Relay
-/
-- P1 END PaperA.RelayFillingOddTrails

-- P1 SOURCE PaperA.WindingWordCount block
/-
module

public import PaperA.IsingStaticSharpRate

section WindingWordTransfer

/-! Positive transfers of signed lattice words. A disjoint block of four
steps excludes a square. A rational tilt above the manuscript's tilt
allows the transfer inequalities to be checked by ordinary Lean arithmetic. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical

abbrev WindingDirection := Axis × Bool
abbrev WindingBlock := WindingDirection × WindingDirection × WindingDirection × WindingDirection

def reverseDirection (a : WindingDirection) : WindingDirection := (a.1, !a.2)

@[simp] theorem reverseDirection_axis (a : WindingDirection) :
    (reverseDirection a).1 = a.1 := rfl

@[simp] theorem reverseDirection_reverse (a : WindingDirection) :
    reverseDirection (reverseDirection a) = a := by
  obtain ⟨i,b⟩ := a
  cases b <;> rfl

theorem reverseDirection_ne (a : WindingDirection) : reverseDirection a ≠ a := by
  obtain ⟨i,b⟩ := a
  cases b <;> simp [reverseDirection]

def windingRationalTilt : ℝ := 248676 / 100000

def windingLetterWeight (a : WindingDirection) : ℝ :=
  if a.1 = 0 then if a.2 then windingRationalTilt else windingRationalTilt⁻¹ else 1

def windingDirectionProjection (a : WindingDirection) : ℤ :=
  if a.1 = 0 then if a.2 then 1 else -1 else 0

def windingWordWeight (word : List WindingDirection) : ℝ :=
  (word.map windingLetterWeight).prod

theorem windingLetterWeight_pos (a : WindingDirection) : 0 < windingLetterWeight a := by
  unfold windingLetterWeight
  split_ifs <;> norm_num [windingRationalTilt]

theorem windingRationalTilt_ge_exp : Real.exp windingTilt ≤ windingRationalTilt := by
  rw [windingTilt, Real.exp_arcosh (by norm_num : (1 : ℝ) ≤ 13/9)]
  have hg : 0 ≤ (13/9 : ℝ)^2 - 1 := by norm_num
  have sq := Real.sq_sqrt hg
  have pos := Real.sqrt_nonneg ((13/9 : ℝ)^2-1)
  unfold windingRationalTilt
  by_contra! h
  have bound : 0 ≤ (248676/100000 : ℝ) - 13/9 := by norm_num
  have lt : (248676/100000 : ℝ)-13/9 < √((13/9 : ℝ)^2-1) := by linarith
  have impossible := (sq_lt_sq₀ bound pos).mpr lt
  nlinarith only [sq, impossible]

theorem windingWordWeight_eq_exp (as : List WindingDirection) :
    windingWordWeight as =
      Real.exp (Real.log windingRationalTilt * (((as.map windingDirectionProjection).sum : ℤ) : ℝ)) := by
  have letter (a : WindingDirection) :
      windingLetterWeight a = Real.exp (Real.log windingRationalTilt * (windingDirectionProjection a : ℝ)) := by
    have pos : 0 < windingRationalTilt := by norm_num [windingRationalTilt]
    obtain ⟨i,b⟩ := a
    by_cases hi : i = 0
    · cases b <;> simp [windingLetterWeight,windingDirectionProjection,hi,Real.exp_neg,Real.exp_log pos]
    · simp [windingLetterWeight,windingDirectionProjection,hi]
  induction as with
  | nil => simp [windingWordWeight]
  | cons a as ih =>
    change windingLetterWeight a * windingWordWeight as = _
    rw [letter,ih,List.map_cons,List.sum_cons,Int.cast_add,mul_add,Real.exp_add]

theorem windingLetterWeight_mul_reverse (a : WindingDirection) :
    windingLetterWeight a * windingLetterWeight (reverseDirection a) = 1 := by
  obtain ⟨i,b⟩ := a
  by_cases hi : i = 0 <;> cases b <;>
    norm_num [windingLetterWeight,reverseDirection,hi,windingRationalTilt]

def windingSquare (p : WindingBlock) : Prop :=
  p.1.1 ≠ p.2.1.1 ∧ p.2.2.1 = reverseDirection p.1 ∧
    p.2.2.2 = reverseDirection p.2.1

def windingTurn (a b : WindingDirection) : ℝ :=
  if b ≠ reverseDirection a then windingLetterWeight b else 0

def windingRawBlock (a : WindingDirection) (p : WindingBlock) : ℝ :=
  windingTurn a p.1 * windingTurn p.1 p.2.1 * windingTurn p.2.1 p.2.2.1 *
    windingTurn p.2.2.1 p.2.2.2

def windingOneTransfer (f : WindingDirection → ℝ) (a : WindingDirection) : ℝ :=
  ∑ b, windingTurn a b * f b

def windingBlockTransfer (f : WindingDirection → ℝ) (a : WindingDirection) : ℝ :=
  ∑ p : WindingBlock, if windingSquare p then 0 else windingRawBlock a p * f p.2.2.2

theorem windingTurn_nonneg (a b : WindingDirection) : 0 ≤ windingTurn a b := by
  unfold windingTurn
  split
  · exact (windingLetterWeight_pos b).le
  · exact le_rfl

theorem windingRawBlock_nonneg (a : WindingDirection) (p : WindingBlock) : 0 ≤ windingRawBlock a p :=
  mul_nonneg (mul_nonneg (mul_nonneg (windingTurn_nonneg _ _) (windingTurn_nonneg _ _))
    (windingTurn_nonneg _ _)) (windingTurn_nonneg _ _)

theorem windingOneTransfer_mono {f g : WindingDirection → ℝ} (h : ∀ a, f a ≤ g a)
    (a : WindingDirection) : windingOneTransfer f a ≤ windingOneTransfer g a :=
  Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (h b) (windingTurn_nonneg _ _))

theorem windingBlockTransfer_mono {f g : WindingDirection → ℝ} (h : ∀ a, f a ≤ g a)
    (a : WindingDirection) : windingBlockTransfer f a ≤ windingBlockTransfer g a := by
  apply Finset.sum_le_sum
  intro p _
  split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (h _) (windingRawBlock_nonneg _ _)

theorem windingOneTransfer_scale (f : WindingDirection → ℝ) (c : ℝ) (a : WindingDirection) :
    windingOneTransfer (fun b => c * f b) a = c * windingOneTransfer f a := by
  unfold windingOneTransfer
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem windingBlockTransfer_scale (f : WindingDirection → ℝ) (c : ℝ) (a : WindingDirection) :
    windingBlockTransfer (fun b => c * f b) a = c * windingBlockTransfer f a := by
  unfold windingBlockTransfer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split <;> ring

def windingWordHeight (a : WindingDirection) : ℝ := 513/64 - windingLetterWeight (reverseDirection a)

private theorem windingLetterWeight_lt_two_half (a : WindingDirection) :
    windingLetterWeight a < (5/2 : ℝ) := by
  unfold windingLetterWeight
  split_ifs <;> norm_num [windingRationalTilt]

theorem windingWordHeight_ge_five (a : WindingDirection) : 5 ≤ windingWordHeight a := by
  unfold windingWordHeight
  linarith [windingLetterWeight_lt_two_half (reverseDirection a)]

theorem windingWordHeight_le (a : WindingDirection) : windingWordHeight a ≤ 513/64 :=
  sub_le_self _ (windingLetterWeight_pos _).le

private theorem windingLetterWeight_sum :
    ∑ a, windingLetterWeight a = 6 + windingRationalTilt + windingRationalTilt⁻¹ := by
  rw [Fintype.sum_prod_type]
  simp [Axis, Fin.sum_univ_succ, windingLetterWeight]
  ring

private theorem windingWordHeight_pair_bound (a : WindingDirection) :
    2*(513/64 : ℝ) - (windingRationalTilt+windingRationalTilt⁻¹) ≤
      windingWordHeight a + windingWordHeight (reverseDirection a) := by
  have bound : windingLetterWeight a + windingLetterWeight (reverseDirection a) ≤
      windingRationalTilt + windingRationalTilt⁻¹ := by
    obtain ⟨i,b⟩ := a
    by_cases hi : i = 0 <;> cases b <;>
      norm_num [windingLetterWeight,reverseDirection,hi,windingRationalTilt]
  simp only [windingWordHeight, reverseDirection_reverse]
  linarith

private theorem windingWordHeight_sum :
    (∑ a, windingWordHeight a) = 8*(513/64 : ℝ) -
      (6 + windingRationalTilt + windingRationalTilt⁻¹) := by
  let e : WindingDirection ≃ WindingDirection :=
    (show Function.Involutive reverseDirection from reverseDirection_reverse).toPerm _
  unfold windingWordHeight
  rw [Finset.sum_sub_distrib]
  have changeVars := Equiv.sum_comp e windingLetterWeight
  change (∑ a, windingLetterWeight (reverseDirection a)) = _ at changeVars
  rw [changeVars, windingLetterWeight_sum]
  norm_num [Axis]

private theorem weighted_height_sum :
    (∑ a, windingLetterWeight a * windingWordHeight a) =
      (513/64 : ℝ) * (6 + windingRationalTilt + windingRationalTilt⁻¹) - 8 := by
  simp only [windingWordHeight,mul_sub,windingLetterWeight_mul_reverse,Finset.sum_sub_distrib]
  rw [show (∑ a, windingLetterWeight a * (513/64 : ℝ)) =
    (∑ a, windingLetterWeight a) * (513/64 : ℝ) from (Finset.sum_mul ..).symm]
  rw [windingLetterWeight_sum]
  norm_num [Axis]
  ring

theorem weighted_height_sum_le :
    (∑ a, windingLetterWeight a * windingWordHeight a) ≤ 64 := by
  rw [weighted_height_sum]
  norm_num [windingRationalTilt]

theorem windingOneTransfer_height (a : WindingDirection) :
    windingOneTransfer windingWordHeight a ≤ (513/64 : ℝ) * windingWordHeight a := by
  have ratio := windingLetterWeight_mul_reverse (reverseDirection a)
  rw [reverseDirection_reverse] at ratio
  unfold windingOneTransfer windingTurn
  simp only [ite_mul,zero_mul]
  rw [← Finset.sum_filter, show Finset.univ.filter (fun b : WindingDirection => b ≠ reverseDirection a) =
      Finset.univ.erase (reverseDirection a) by ext b; simp]
  have erase := Finset.sum_erase_add (s := (Finset.univ : Finset WindingDirection))
    (f := fun b => windingLetterWeight b * windingWordHeight b) (Finset.mem_univ (reverseDirection a))
  rw [weighted_height_sum] at erase
  have bound : (513/64 : ℝ) * (6 + windingRationalTilt + windingRationalTilt⁻¹) - 7 ≤
      (513/64 : ℝ)^2 := by norm_num [windingRationalTilt]
  simp only [windingWordHeight,reverseDirection_reverse,mul_sub] at erase ⊢
  nlinarith only [erase, bound, ratio]
private def windingSquareTransfer (f : WindingDirection → ℝ) (a : WindingDirection) : ℝ :=
  ∑ p : WindingBlock, if windingSquare p then windingRawBlock a p * f p.2.2.2 else 0

private theorem block_plus_square (f : WindingDirection → ℝ) (a : WindingDirection) :
    windingBlockTransfer f a + windingSquareTransfer f a =
      windingOneTransfer (windingOneTransfer (windingOneTransfer (windingOneTransfer f))) a := by
  unfold windingBlockTransfer windingSquareTransfer
  rw [← Finset.sum_add_distrib]
  have split : (∑ p : WindingBlock, ((if windingSquare p then 0 else windingRawBlock a p * f p.2.2.2) +
      (if windingSquare p then windingRawBlock a p * f p.2.2.2 else 0))) =
      (∑ p : WindingBlock, windingRawBlock a p * f p.2.2.2) := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases square : windingSquare p
    · simp only [ite_eq_left square,zero_add]
    · simp only [ite_eq_right square,add_zero]
  rw [split]
  simp only [windingOneTransfer,Fintype.sum_prod_type,windingRawBlock,Finset.mul_sum,mul_assoc]

private theorem windingSquareTransfer_formula (f : WindingDirection → ℝ) (a : WindingDirection) :
    windingSquareTransfer f a =
      ∑ e, (((Finset.univ.filter fun b : WindingDirection => b.1 ≠ e.1 ∧ b ≠ reverseDirection a).card : ℕ) : ℝ) *
        f e := by
  unfold windingSquareTransfer
  have decomp :
      (∑ p : WindingBlock, if windingSquare p then windingRawBlock a p * f p.2.2.2 else 0) =
      (∑ b : WindingDirection, ∑ c : WindingDirection, ∑ d : WindingDirection,
        ∑ e : WindingDirection,
          if windingSquare (b,c,d,e) then windingRawBlock a (b,c,d,e) * f e else 0) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    rw [Fintype.sum_prod_type]
  rw [decomp]
  have entry (b c : WindingDirection) :
      (∑ d : WindingDirection, ∑ e : WindingDirection,
        if windingSquare (b,c,d,e) then windingRawBlock a (b,c,d,e) * f e else 0) =
      if b.1 ≠ c.1 ∧ b ≠ reverseDirection a then f (reverseDirection c) else 0 := by
    rw [Finset.sum_eq_single (reverseDirection b)]
    · rw [Finset.sum_eq_single (reverseDirection c)]
      · by_cases hi : b.1 = c.1
        · simp [windingSquare,hi]
        · by_cases hn : b = reverseDirection a
          · simp [windingSquare,windingRawBlock,windingTurn,hn]
          · have hbc : c ≠ reverseDirection b := by
              intro e
              exact hi (by simp [e])
            have hde : reverseDirection c ≠ reverseDirection (reverseDirection b) := by
              intro eq
              exact hi (by simpa using (congrArg Prod.fst eq).symm)
            have hcb : reverseDirection b ≠ reverseDirection c := by
              intro eq
              exact hi (by simpa using congrArg Prod.fst eq)
            have sq : windingSquare (b,c,reverseDirection b,reverseDirection c) := ⟨hi,rfl,rfl⟩
            rw [ite_eq_left sq, ite_eq_left ⟨hi,hn⟩]
            dsimp only [windingRawBlock]
            simp only [windingTurn,ite_eq_left hn,ite_eq_left hbc,ite_eq_left hde,ite_eq_left hcb]
            have pb := windingLetterWeight_mul_reverse b
            have pc := windingLetterWeight_mul_reverse c
            calc
              _ = (windingLetterWeight b * windingLetterWeight (reverseDirection b)) *
                  (windingLetterWeight c * windingLetterWeight (reverseDirection c)) *
                  f (reverseDirection c) := by ring
              _ = _ := by rw [pb,pc,one_mul,one_mul]
      · intro e _ he
        simp [windingSquare,he]
      · simp
    · intro d _ hd
      simp [windingSquare,hd]
    · simp
  have regrouped : (∑ b : WindingDirection, ∑ c : WindingDirection,
      ∑ d : WindingDirection, ∑ e : WindingDirection,
        if windingSquare (b,c,d,e) then windingRawBlock a (b,c,d,e) * f e else 0) =
      ∑ b : WindingDirection, ∑ c : WindingDirection,
        if b.1 ≠ c.1 ∧ b ≠ reverseDirection a then f (reverseDirection c) else 0 :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => entry b c
  rw [regrouped]
  rw [Finset.sum_comm]
  let e : WindingDirection ≃ WindingDirection :=
    (show Function.Involutive reverseDirection from reverseDirection_reverse).toPerm _
  rw [← Equiv.sum_comp e (fun c => ∑ b : WindingDirection,
    if b.1 ≠ c.1 ∧ b ≠ reverseDirection a then f (reverseDirection c) else 0)]
  apply Finset.sum_congr rfl
  intro d _
  simp only [show ∀ d, e d = reverseDirection d from fun _ => rfl,
    reverseDirection_axis, reverseDirection_reverse]
  rw [← Finset.sum_filter]
  simp

private theorem other_axis_filter (d : WindingDirection) :
    Finset.univ.filter (fun b : WindingDirection => b.1 ≠ d.1) =
      (Finset.univ.erase (d.1,true)).erase (d.1,false) := by
  ext b
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,ne_eq]
  obtain ⟨i,t⟩ := b
  cases t <;> simp

private theorem allowed_square_count (a d : WindingDirection) :
    ((Finset.univ.filter fun b : WindingDirection => b.1 ≠ d.1 ∧ b ≠ reverseDirection a).card) =
      if d.1 = a.1 then 6 else 5 := by
  let U := Finset.univ.filter (fun b : WindingDirection => b.1 ≠ d.1)
  have size : U.card = 6 := by
    rw [show U = _ from other_axis_filter d, Finset.card_erase_of_mem (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Fintype.card_prod,Axis]
  have erase : Finset.univ.filter (fun b : WindingDirection => b.1 ≠ d.1 ∧ b ≠ reverseDirection a) =
      U.erase (reverseDirection a) := by ext b; simp [U,and_comm]
  rw [erase]
  by_cases h : d.1 = a.1
  · rw [ite_eq_left h, Finset.erase_eq_of_notMem]
    · exact size
    · simp [U,h]
  · have mem : reverseDirection a ∈ U := by simp [U,Ne.symm h]
    rw [ite_eq_right h, Finset.card_erase_of_mem mem,size]

private theorem square_transfer_height (a : WindingDirection) :
    36 * windingWordHeight a ≤ windingSquareTransfer windingWordHeight a := by
  rw [windingSquareTransfer_formula]
  simp_rw [allowed_square_count]
  have split :
      (∑ e : WindingDirection, ((if e.1 = a.1 then 6 else 5 : ℕ) : ℝ) * windingWordHeight e) =
        5 * (∑ e, windingWordHeight e) +
          ∑ e : WindingDirection, if e.1 = a.1 then windingWordHeight e else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : e.1 = a.1
    · simp [h]
      ring
    · simp [h]
  rw [split,windingWordHeight_sum]
  have pair : windingWordHeight a + windingWordHeight (reverseDirection a) ≤
      ∑ e : WindingDirection, if e.1 = a.1 then windingWordHeight e else 0 := by
    have le := Finset.sum_le_sum_of_subset_of_nonneg
      (s := {a,reverseDirection a}) (t := (Finset.univ : Finset WindingDirection)) (Finset.subset_univ _)
      (fun e _ _ => show 0 ≤ (if e.1 = a.1 then windingWordHeight e else 0) by
        split
        · exact le_trans (by norm_num) (windingWordHeight_ge_five e)
        · exact le_rfl)
    rw [Finset.sum_insert (by simpa using (reverseDirection_ne a).symm), Finset.sum_singleton] at le
    simpa only [reverseDirection_axis,ite_true] using le
  have R : 36 * (513/64 : ℝ) ≤
      5*(8*(513/64 : ℝ)-(6+windingRationalTilt+windingRationalTilt⁻¹)) +
        (2*(513/64 : ℝ)-(windingRationalTilt+windingRationalTilt⁻¹)) := by
    norm_num [windingRationalTilt]
  have wide := windingWordHeight_pair_bound a
  have high := windingWordHeight_le a
  linarith only [pair,R,wide,high]

private theorem iter_one_height (n : ℕ) (a : WindingDirection) :
    ((windingOneTransfer^[n]) windingWordHeight) a ≤ (513/64 : ℝ)^n * windingWordHeight a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    refine (windingOneTransfer_mono ih a).trans ?_
    rw [windingOneTransfer_scale]
    exact (mul_le_mul_of_nonneg_left (windingOneTransfer_height a) (by positivity)).trans_eq (by ring)

theorem windingBlockTransfer_height (a : WindingDirection) :
    windingBlockTransfer windingWordHeight a ≤ 4093 * windingWordHeight a := by
  have h := iter_one_height 4 a
  change windingOneTransfer (windingOneTransfer (windingOneTransfer (windingOneTransfer windingWordHeight))) a ≤
    (513/64 : ℝ)^4 * windingWordHeight a at h
  rw [← block_plus_square] at h
  have sq := square_transfer_height a
  have bound := mul_le_mul_of_nonneg_right (show (513/64 : ℝ)^4 ≤ 4129 by norm_num)
    ((by norm_num : (0:ℝ) ≤ 5).trans (windingWordHeight_ge_five a))
  linarith only [h,sq,bound]

end
end PaperA.Ising.StaticWinding

end
end WindingWordTransfer

section WindingWordCount

/-! Finite sets of direction words with the square test in disjoint
four-letter blocks. Every simple path word is admitted by these tests. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding
noncomputable section

open scoped BigOperators Classical

/-- A direction sequence that has neither an immediate reversal nor a
consecutive square. The block count imposes only a subset of its tests. -/
def WindingWordGood (word : List WindingDirection) : Prop :=
  (∀ pre a b post, word = pre ++ [a,b] ++ post → b ≠ reverseDirection a) ∧
  (∀ pre a b c d post, word = pre ++ [a,b,c,d] ++ post → ¬ windingSquare (a,b,c,d))

theorem windingWordGood_of_suffix (pre word : List WindingDirection)
    (h : WindingWordGood (pre ++ word)) : WindingWordGood word := by
  constructor
  · intro p a b post eq
    exact h.1 (pre ++ p) a b post (by rw [eq]; simp only [List.append_assoc])
  · intro p a b c d post eq
    exact h.2 (pre ++ p) a b c d post (by rw [eq]; simp only [List.append_assoc])

def dirConsEmbedding (a : WindingDirection) : List WindingDirection ↪ List WindingDirection :=
  ⟨List.cons a, fun _ _ h => (List.cons.inj h).2⟩

def windingBlockLetters (p : WindingBlock) : List WindingDirection :=
  [p.1, p.2.1, p.2.2.1, p.2.2.2]

def blockPrefixEmbedding (p : WindingBlock) : List WindingDirection ↪ List WindingDirection :=
  ⟨List.append (windingBlockLetters p), fun _ _ h => by
    simpa [windingBlockLetters] using congrArg (List.drop 4) h⟩

def windingAllowedBlock (a : WindingDirection) (p : WindingBlock) : Prop :=
  p.1 ≠ reverseDirection a ∧ p.2.1 ≠ reverseDirection p.1 ∧
    p.2.2.1 ≠ reverseDirection p.2.1 ∧ p.2.2.2 ≠ reverseDirection p.2.2.1 ∧
    ¬ windingSquare p

def windingShortWords (a : WindingDirection) : ℕ → Finset (List WindingDirection)
  | 0 => {[]}
  | r+1 => (Finset.univ.filter (fun b => b ≠ reverseDirection a)).biUnion
      (fun b => (windingShortWords b r).map (dirConsEmbedding b))

def windingTailWords (a : WindingDirection) : ℕ → ℕ → Finset (List WindingDirection)
  | 0, r => windingShortWords a r
  | k+1, r => (Finset.univ.filter (windingAllowedBlock a)).biUnion
      (fun p => (windingTailWords p.2.2.2 k r).map (blockPrefixEmbedding p))

def windingBlockWords (k r : ℕ) : Finset (List WindingDirection) :=
  Finset.univ.biUnion (fun a => (windingTailWords a k r).map (dirConsEmbedding a))

private theorem word_tail_good {a : WindingDirection} {as : List WindingDirection}
    (good : WindingWordGood (a :: as)) : WindingWordGood as :=
  windingWordGood_of_suffix [a] as good

private theorem windingShortWords_mem_of_good (r : ℕ) (a : WindingDirection) (as : List WindingDirection)
    (len : as.length = r) (good : WindingWordGood (a :: as)) : as ∈ windingShortWords a r := by
  induction r generalizing a as with
  | zero =>
    have empty : as = [] := List.length_eq_zero_iff.mp len
    simp [windingShortWords,empty]
  | succ r ih =>
    cases as with
    | nil => simp at len
    | cons b tail =>
      have next := good.1 [] a b tail rfl
      have n : tail.length = r := by simpa using len
      rw [windingShortWords]
      refine Finset.mem_biUnion.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,next⟩,?_⟩
      exact Finset.mem_map.mpr ⟨tail,ih b tail n (word_tail_good good),rfl⟩

private theorem windingTailWords_mem_of_good (k r : ℕ) (a : WindingDirection) (as : List WindingDirection)
    (len : as.length = 4*k+r) (good : WindingWordGood (a :: as)) :
    as ∈ windingTailWords a k r := by
  induction k generalizing a as with
  | zero => exact windingShortWords_mem_of_good r a as (by simpa using len) good
  | succ k ih =>
    obtain _ | ⟨b,as⟩ := as
    · simp at len; omega
    obtain _ | ⟨c,as⟩ := as
    · simp at len; omega
    obtain _ | ⟨d,as⟩ := as
    · simp at len; omega
    obtain _ | ⟨e,tail⟩ := as
    · simp at len; omega
    have allow : windingAllowedBlock a (b,c,d,e) := by
      exact ⟨good.1 [] a b (c::d::e::tail) rfl, good.1 [a] b c (d::e::tail) rfl,
        good.1 [a,b] c d (e::tail) rfl,good.1 [a,b,c] d e tail rfl,
        good.2 [a] b c d e tail rfl⟩
    have len' : tail.length = 4*k+r := by simp at len; omega
    have good' : WindingWordGood (e::tail) :=
      windingWordGood_of_suffix [a,b,c,d] (e::tail) good
    rw [windingTailWords]
    exact Finset.mem_biUnion.mpr ⟨(b,c,d,e),Finset.mem_filter.mpr ⟨Finset.mem_univ _,allow⟩,
      Finset.mem_map.mpr ⟨tail,ih e tail len' good',rfl⟩⟩

theorem windingBlockWords_mem_of_good (k r : ℕ) (as : List WindingDirection)
    (len : as.length = 1+4*k+r) (good : WindingWordGood as) : as ∈ windingBlockWords k r := by
  cases as with
  | nil => simp at len; omega
  | cons a tail =>
    have len' : tail.length = 4*k+r := by simp at len; omega
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_map.mpr
      ⟨tail,windingTailWords_mem_of_good k r a tail len' good,rfl⟩⟩

theorem windingWordWeight_nonneg (as : List WindingDirection) : 0 ≤ windingWordWeight as := by
  induction as with
  | nil => simp [windingWordWeight]
  | cons a as ih => exact mul_nonneg (windingLetterWeight_pos a).le ih

private theorem windingWordWeight_append (u v : List WindingDirection) :
    windingWordWeight (u++v) = windingWordWeight u * windingWordWeight v := by
  simp only [windingWordWeight,List.map_append,List.prod_append]

private theorem weighted_biUnion_of_cons (U : Finset WindingDirection)
    (words : WindingDirection → Finset (List WindingDirection)) :
    ∑ as ∈ U.biUnion (fun a => (words a).map (dirConsEmbedding a)), windingWordWeight as =
      ∑ a ∈ U, windingLetterWeight a * ∑ as ∈ words a, windingWordWeight as := by
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_map, Finset.mul_sum]
    rfl
  · intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro as ha hb
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v,_,eq⟩ := Finset.mem_map.mp hb
    exact ne (List.cons.inj eq).1.symm

private theorem weighted_biUnion_of_block (U : Finset WindingBlock)
    (words : WindingBlock → Finset (List WindingDirection)) :
    ∑ as ∈ U.biUnion (fun p => (words p).map (blockPrefixEmbedding p)), windingWordWeight as =
      ∑ p ∈ U, windingWordWeight (windingBlockLetters p) * ∑ as ∈ words p, windingWordWeight as := by
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_map, Finset.mul_sum]
    exact Finset.sum_congr rfl fun as _ => windingWordWeight_append _ _
  · intro p _ q _ ne
    apply Finset.disjoint_left.mpr
    intro as hp hq
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨v,_,eq⟩ := Finset.mem_map.mp hq
    rcases p with ⟨a,b,c,d⟩
    rcases q with ⟨a',b',c',d'⟩
    change a'::b'::c'::d'::v = a::b::c::d::u at eq
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl,_⟩ := eq
    exact ne rfl

private theorem block_weighted_filter (a : WindingDirection) (f : WindingDirection → ℝ) :
    (∑ p ∈ Finset.univ.filter (windingAllowedBlock a),
      windingWordWeight (windingBlockLetters p) * f p.2.2.2) = windingBlockTransfer f a := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases sq : windingSquare p
  · have notAllowed : ¬ windingAllowedBlock a p := fun h => h.2.2.2.2 sq
    simp only [ite_eq_left sq,ite_eq_right notAllowed]
  · rw [ite_eq_right sq]
    by_cases h : windingAllowedBlock a p
    · rw [ite_eq_left h]
      obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h
      simp only [windingRawBlock,windingTurn,ite_eq_left h₁,ite_eq_left h₂,ite_eq_left h₃,ite_eq_left h₄,
        windingWordWeight,windingBlockLetters,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      ring
    · rw [ite_eq_right h]
      by_cases h₁ : p.1 ≠ reverseDirection a
      · by_cases h₂ : p.2.1 ≠ reverseDirection p.1
        · by_cases h₃ : p.2.2.1 ≠ reverseDirection p.2.1
          · have h₄ : ¬ p.2.2.2 ≠ reverseDirection p.2.2.1 := fun hd => h ⟨h₁,h₂,h₃,hd,sq⟩
            simp [windingRawBlock,windingTurn,h₄]
          · simp [windingRawBlock,windingTurn,h₃]
        · simp [windingRawBlock,windingTurn,h₂]
      · simp [windingRawBlock,windingTurn,h₁]

private theorem windingShortWords_sum (r : ℕ) (a : WindingDirection) :
    ∑ as ∈ windingShortWords a r, windingWordWeight as =
      ((windingOneTransfer^[r]) (fun _ => 1)) a := by
  induction r generalizing a with
  | zero => simp [windingShortWords,windingWordWeight]
  | succ r ih =>
    rw [windingShortWords,weighted_biUnion_of_cons,Function.iterate_succ_apply']
    simp_rw [ih]
    simp only [windingOneTransfer,windingTurn,ite_mul,zero_mul,Finset.sum_filter]

private theorem windingTailWords_sum (k r : ℕ) (a : WindingDirection) :
    ∑ as ∈ windingTailWords a k r, windingWordWeight as =
      ((windingBlockTransfer^[k]) ((windingOneTransfer^[r]) (fun _ => 1))) a := by
  induction k generalizing a with
  | zero => simpa [windingTailWords] using windingShortWords_sum r a
  | succ k ih =>
    rw [windingTailWords,weighted_biUnion_of_block,Function.iterate_succ_apply']
    simp_rw [ih]
    exact block_weighted_filter a _

private theorem windingTailWords_sum_le (k r : ℕ) (a : WindingDirection) :
    ∑ as ∈ windingTailWords a k r, windingWordWeight as ≤
      ((4093 : ℝ)^k * (513/64 : ℝ)^r / 5) * windingWordHeight a := by
  rw [windingTailWords_sum]
  have short (r : ℕ) (a : WindingDirection) :
      ((windingOneTransfer^[r]) (fun _ => (1 : ℝ))) a ≤
        ((513/64 : ℝ)^r / 5) * windingWordHeight a := by
    induction r generalizing a with
    | zero =>
      simp only [Function.iterate_zero_apply,pow_zero]
      linarith only [windingWordHeight_ge_five a]
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      refine (windingOneTransfer_mono ih a).trans ?_
      rw [windingOneTransfer_scale]
      exact (mul_le_mul_of_nonneg_left (windingOneTransfer_height a) (by positivity)).trans_eq (by
        rw [pow_succ]; ring)
  induction k generalizing a with
  | zero => simpa using short r a
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (windingBlockTransfer_mono ih a).trans ?_
    rw [windingBlockTransfer_scale]
    exact (mul_le_mul_of_nonneg_left (windingBlockTransfer_height a) (by positivity)).trans_eq (by
      rw [pow_succ]; ring)

/-- Upper bound on the weighted words of length 1+4k+r. -/
theorem windingBlockWords_sum_le (k r : ℕ) :
    ∑ as ∈ windingBlockWords k r, windingWordWeight as ≤
      (64 / 5 : ℝ) * (4093 : ℝ)^k * (513/64 : ℝ)^r := by
  unfold windingBlockWords
  rw [weighted_biUnion_of_cons]
  calc
    _ ≤ ∑ a : WindingDirection, windingLetterWeight a *
        (((4093 : ℝ)^k * (513/64 : ℝ)^r / 5) * windingWordHeight a) := by
      exact Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (windingTailWords_sum_le k r a) (windingLetterWeight_pos a).le
    _ = ((4093 : ℝ)^k * (513/64 : ℝ)^r / 5) *
          ∑ a, windingLetterWeight a * windingWordHeight a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ((4093 : ℝ)^k * (513/64 : ℝ)^r / 5) * 64 :=
      mul_le_mul_of_nonneg_left weighted_height_sum_le (by positivity)
    _ = _ := by ring

end
end PaperA.Ising.StaticWinding

end
end WindingWordCount
-/
-- P1 END PaperA.WindingWordCount

-- P1 SOURCE PaperA.StaticRateAtLogEight block
/-
module

public import PaperA.NativeStaticSharpFreePaths
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational Taylor bounds for the numerical comparisons at activity 1/8. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open PaperA.Ising.Xi

private def expPartial (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 18, x ^ k / k.factorial

private def expRemainder (x : ℝ) : ℝ :=
  x ^ 18 * (19 / ((18 : ℕ).factorial * 18) : ℝ)

private theorem exp_le_rational {x b : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1)
    (hb : expPartial x + expRemainder x ≤ b) : Real.exp x ≤ b := by
  have h := Real.exp_bound (x := x) (n := 18) (by rwa [abs_of_nonneg hx]) (by decide)
  rw [abs_of_nonneg hx] at h
  change |Real.exp x - expPartial x| ≤ expRemainder x at h
  linarith [(abs_le.mp h).2]

private theorem rational_le_exp {x b : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1)
    (hb : b ≤ expPartial x - expRemainder x) : b ≤ Real.exp x := by
  have h := Real.exp_bound (x := x) (n := 18) (by rwa [abs_of_nonneg hx]) (by decide)
  rw [abs_of_nonneg hx] at h
  change |Real.exp x - expPartial x| ≤ expRemainder x at h
  linarith [(abs_le.mp h).1]

private theorem exp_windingTilt_bounds :
    2.486759057738539 ≤ Real.exp windingTilt ∧
      Real.exp windingTilt ≤ 2.486759057738541 := by
  rw [windingTilt, Real.exp_arcosh (by norm_num : (1 : ℝ) ≤ 13/9)]
  have arg : 0 ≤ (13/9 : ℝ)^2 - 1 := by norm_num
  have sq := Real.sq_sqrt arg
  have s0 := Real.sqrt_nonneg ((13/9 : ℝ)^2 - 1)
  constructor
  · have cmp : (2.486759057738539 - 13/9 : ℝ)^2 ≤ (13/9 : ℝ)^2 - 1 := by norm_num
    rw [← sq] at cmp
    have h := (sq_le_sq₀ (by norm_num : 0 ≤ (2.486759057738539 - 13/9 : ℝ)) s0).mp cmp
    linarith
  · have cmp : (13/9 : ℝ)^2 - 1 ≤ (2.486759057738541 - 13/9 : ℝ)^2 := by norm_num
    rw [← sq] at cmp
    have h := (sq_le_sq₀ s0 (by norm_num : 0 ≤ (2.486759057738541 - 13/9 : ℝ))).mp cmp
    linarith

private theorem exp_sharp_eta_at_one_eighth :
    Real.exp (sharpWindingEta (1/8) / 2) ^ 4 * windingTiltFactor =
      Real.exp windingTilt ^ 4 := by
  have qpos : 0 < windingTiltFactor := by norm_num [windingTiltFactor]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have eq : ((4 : ℕ) : ℝ) * (sharpWindingEta (1/8) / 2) =
      (4 : ℝ) * windingTilt - Real.log windingTiltFactor := by
    unfold sharpWindingEta
    norm_num
    ring
  rw [eq, Real.exp_sub, Real.exp_log qpos, div_mul_cancel₀ _ (ne_of_gt qpos)]
  rfl

/-- The two rational endpoints enclose the lower certificate itself. -/
theorem sharpWindingEta_one_eighth_decimal :
    1.822326904 ≤ sharpWindingEta (1/8) ∧ sharpWindingEta (1/8) < 1.822326905 := by
  have qpos : 0 < windingTiltFactor := by norm_num [windingTiltFactor]
  have expLo : Real.exp (1.822326904 / 2) ≤ 2.487214605472225 := by
    apply exp_le_rational (by norm_num) (by norm_num)
    norm_num [expPartial, expRemainder, Finset.sum_range_succ, Nat.factorial_succ]
  have expHi : 2.487214606715831 ≤ Real.exp (1.822326905 / 2) := by
    apply rational_le_exp (by norm_num) (by norm_num)
    norm_num [expPartial, expRemainder, Finset.sum_range_succ, Nat.factorial_succ]
  have lower :
      Real.exp (1.822326904 / 2) ^ 4 * windingTiltFactor <
        Real.exp (sharpWindingEta (1/8) / 2) ^ 4 * windingTiltFactor := by
    rw [exp_sharp_eta_at_one_eighth]
    calc
      _ ≤ (2.487214605472225 : ℝ) ^ 4 * windingTiltFactor :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le expLo 4) qpos.le
      _ < (2.486759057738539 : ℝ) ^ 4 := by norm_num [windingTiltFactor]
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) exp_windingTilt_bounds.1 4
  have upper :
      Real.exp (sharpWindingEta (1/8) / 2) ^ 4 * windingTiltFactor <
        Real.exp (1.822326905 / 2) ^ 4 * windingTiltFactor := by
    rw [exp_sharp_eta_at_one_eighth]
    calc
      _ ≤ (2.486759057738541 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_windingTilt_bounds.2 4
      _ < (2.487214606715831 : ℝ) ^ 4 * windingTiltFactor := by norm_num [windingTiltFactor]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) expHi 4) qpos.le
  constructor
  · by_contra! h
    have he := Real.exp_le_exp.mpr (show sharpWindingEta (1/8)/2 ≤ 1.822326904/2 by linarith)
    exact (not_le_of_gt lower)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he 4) qpos.le)
  · by_contra! h
    have he := Real.exp_le_exp.mpr (show 1.822326905/2 ≤ sharpWindingEta (1/8)/2 by linarith)
    exact (not_le_of_gt upper)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he 4) qpos.le)

/-- The lower endpoint for the physical inverse correlation length. -/
theorem native_rate_log_eight_lower (cold : plusCriticalPenalty < Real.log 8) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    1.822 ≤ 2 * ξ⁻¹ := by
  intro hw decay ξ
  have activity : Real.exp (-Real.log 8) = 1/8 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    norm_num
  have bound := native_paper_static_sharp_winding_eta cold (le_of_eq activity)
  calc
    1.822 ≤ 1.822326904 := by norm_num
    _ ≤ sharpWindingEta (1/8) := sharpWindingEta_one_eighth_decimal.1
    _ = sharpWindingEta (Real.exp (-Real.log 8)) := congrArg sharpWindingEta activity.symm
    _ ≤ 2 * ξ⁻¹ := bound

private def upperCertificateWeightAtOneEighth : ℝ :=
  let y : ℝ := (1/8) / (1 + 3/512)^7
  y * (8/(1-3*y) - 12/(1-2*y) + 6/(1-y) - 1)

/-- The value of the proposed static upper certificate, independently of
the proof that it bounds the inverse correlation length. -/
theorem static_upper_certificate_at_one_eighth_decimal :
    let y : ℝ := (1/8) / (1 + 3/512)^7
    let g : ℝ := 8/(1-3*y) - 12/(1-2*y) + 6/(1-y) - 1
    2.385431784 ≤ -2 * Real.log (y*g) ∧ -2 * Real.log (y*g) < 2.385431785 := by
  let z := upperCertificateWeightAtOneEighth
  change 2.385431784 ≤ -2 * Real.log z ∧ -2 * Real.log z < 2.385431785
  have zpos : 0 < z := by norm_num [z, upperCertificateWeightAtOneEighth]
  have expLo : Real.exp (2.385431784 / 4) ≤ 1.815494615466909 := by
    apply exp_le_rational (by norm_num) (by norm_num)
    norm_num [expPartial, expRemainder, Finset.sum_range_succ, Nat.factorial_succ]
  have expHi : 1.815494615920782 ≤ Real.exp (2.385431785 / 4) := by
    apply rational_le_exp (by norm_num) (by norm_num)
    norm_num [expPartial, expRemainder, Finset.sum_range_succ, Nat.factorial_succ]
  have identity : Real.exp (-Real.log z) * z = 1 := by
    rw [Real.exp_neg, Real.exp_log zpos, inv_mul_cancel₀ (ne_of_gt zpos)]
  have lo : Real.exp (2.385431784 / 4) ^ 2 * z < 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le expLo 2) zpos.le).trans_lt
      (by norm_num [z, upperCertificateWeightAtOneEighth])
  have hi : 1 < Real.exp (2.385431785 / 4) ^ 2 * z :=
    (by norm_num [z, upperCertificateWeightAtOneEighth] : (1 : ℝ) < 1.815494615920782^2 * z).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) expHi 2) zpos.le)
  rw [← Real.exp_nat_mul, ← identity] at lo hi
  have cancel {a b : ℝ} (h : a * z < b * z) : a < b :=
    lt_of_not_ge fun hb => (not_lt_of_ge (mul_le_mul_of_nonneg_right hb zpos.le)) h
  have hlo := Real.exp_lt_exp.mp (cancel lo)
  have hhi := Real.exp_lt_exp.mp (cancel hi)
  norm_num at hlo hhi
  exact ⟨by linarith, by linarith⟩

theorem bare_membrane_rate_log_eight_decimal :
    4.158 < 2 * Real.log 8 ∧ 2 * Real.log 8 < 4.159 := by
  have eq : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  rw [eq]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.StaticRateAtLogEight

-- P1 SOURCE PaperA.StaticRateAtLogEightCold block
/-
module

public import PaperA.StaticRateAtLogEight
public import PaperA.IsingXiExplicitDecay
public import PaperA.RelayChamberCriticalMass

/-! Every activity strictly below 1/7 has free-limit decay by the
non-backtracking path count. The critical free-cube coefficients are
bounded below by one, so the critical activity is at least 1/7. -/

@[expose] public section
namespace PaperA.Ising.Xi

noncomputable section
open Filter

theorem plusCritical_activity_ge_one_seventh : (1 / 7 : ℝ) ≤ Real.tanh plusCriticalCoupling := by
  by_contra! h
  have pos := native_xi_positive_tanh plusCriticalCoupling_pos
  have decay := freeLimitSubcriticalDecay_of_seven_activity_lt_one pos (by linarith)
  have limit := cubeCoefficient_tendsto_zero_of_freeLimitDecay pos
    (Real.tanh_lt_one _).le decay
  have impossible : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds limit cubeCoefficient_at_plusCritical_ge_one
  norm_num at impossible

theorem plusCritical_penalty_le_log_seven : plusCriticalPenalty ≤ Real.log 7 := by
  have bound := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 7)
    plusCritical_activity_ge_one_seventh
  rw [one_div, Real.log_inv] at bound
  exact neg_le_of_neg_le bound

theorem plusCritical_penalty_lt_log_eight : plusCriticalPenalty < Real.log 8 :=
  plusCritical_penalty_le_log_seven.trans_lt
    (Real.log_lt_log (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) < 8))

end
end PaperA.Ising.Xi

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open PaperA.Ising.Xi

/-- The physical lower endpoint at the stated penalty, with the
strict-cold condition discharged for the canonical critical penalty. -/
theorem native_rate_log_eight_lower_unconditional :
    let cold := plusCritical_penalty_lt_log_eight
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    1.822 ≤ 2 * ξ⁻¹ :=
  native_rate_log_eight_lower plusCritical_penalty_lt_log_eight

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.StaticRateAtLogEightCold

-- P1 SOURCE PaperA.DeepColdCertificateAlgebra block
/-
module

public import PaperA.StaticRateAtLogEight

/-! The exact algebraic comparison for the deep-cold static certificate
of Appendix J. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section

def deepColdInsertionLimit (x : ℝ) : ℝ := 1 + (3/512) * (8*x)^4

def deepColdEffectiveActivity (x : ℝ) : ℝ := x / (deepColdInsertionLimit x)^7

def transverseMonotoneGenerating (y : ℝ) : ℝ :=
  8/(1-3*y) - 12/(1-2*y) + 6/(1-y) - 1

def deepColdStaticUpperCertificate (x : ℝ) : ℝ :=
  -2 * Real.log (deepColdEffectiveActivity x * transverseMonotoneGenerating (deepColdEffectiveActivity x))

private theorem insertion_limit_power_lt {a : ℝ} (ha : 0 < a) (a1 : a ≤ 1) :
    (1 + (3/512 : ℝ)*a^4)^7 < 1 + a/8 := by
  let r := 1 + (3/512 : ℝ)*a^4
  have δ : (3/512 : ℝ)*a^4 ≤ (3/512)*a := by
    have powBound : a^4 ≤ a := by
      calc
        a^4 = a*a^3 := by ring
        _ ≤ a*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha.le a1) ha.le
        _ = a := mul_one _
    exact mul_le_mul_of_nonneg_left powBound (by norm_num)
  have r1 : 0 ≤ r := by dsimp [r]; positivity
  have rmax : r ≤ (515/512 : ℝ) := by
    dsimp [r]
    have h : a^4 ≤ 1 := pow_le_one₀ ha.le a1
    linarith
  let s := r^6 + r^5 + r^4 + r^3 + r^2 + r + 1
  have smax : s ≤ 7 * (515/512 : ℝ)^6 := by
    have bound (n : ℕ) (hn : n ≤ 6) : r^n ≤ (515/512 : ℝ)^6 :=
      (pow_le_pow_left₀ r1 rmax n).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 515/512) hn)
    dsimp only [s]
    linarith only [bound 6 (by decide), bound 5 (by decide), bound 4 (by decide),
      bound 3 (by decide), bound 2 (by decide), bound 1 (by decide), bound 0 (by decide),
      show (515/512 : ℝ)^6 ≥ 1 from one_le_pow₀ (by norm_num)]
  have factored : r^7 - 1 = ((3/512 : ℝ)*a^4)*s := by dsimp [r,s]; ring
  calc
    r^7 = 1 + ((3/512 : ℝ)*a^4)*s := by linarith only [factored]
    _ ≤ 1 + ((3/512 : ℝ)*a)*(7*(515/512 : ℝ)^6) :=
      add_le_add le_rfl (mul_le_mul δ smax (by dsimp [s]; positivity) (by positivity))
    _ < 1 + a/8 := by
      have h := mul_lt_mul_of_pos_right
        (show (3/512 : ℝ)*(7*(515/512)^6) < 1/8 by norm_num) ha
      linarith only [h, show (3/512 : ℝ)*a*(7*(515/512)^6) =
        ((3/512)*(7*(515/512)^6))*a by ring]

private theorem transverseMonotoneGenerating_lower {y : ℝ} (hy8 : y ≤ 1/8) :
    1 + 6*y ≤ transverseMonotoneGenerating y := by
  have h3 : 0 < 1-3*y := by linarith
  have h2 : 0 < 1-2*y := by linarith
  have h1 : 0 < 1-y := by linarith
  have h2' : 1-y*2 ≠ 0 := by linarith
  have factored : transverseMonotoneGenerating y - (1+6*y) =
      (6*y^2*(5-9*y+6*y^2)) / ((1-3*y)*(1-2*y)*(1-y)) := by
    unfold transverseMonotoneGenerating
    field_simp [h3.ne', h2.ne', h1.ne', h2']
    ring
  have numerator : 0 ≤ 5-9*y+6*y^2 := by nlinarith only [hy8, sq_nonneg y]
  exact sub_nonneg.mp (factored ▸ div_nonneg
    (mul_nonneg (by positivity) numerator) (by positivity))

/-- The activity inside the logarithm in (J21) exceeds the bare edge
activity throughout the deep-cold interval. -/
theorem deepColdStaticUpperCertificate_weight_gt {x : ℝ} (hx : 0 < x) (hx8 : x ≤ 1/8) :
    x < deepColdEffectiveActivity x * transverseMonotoneGenerating (deepColdEffectiveActivity x) := by
  let a := 8*x
  let r := deepColdInsertionLimit x
  let y := deepColdEffectiveActivity x
  have apos : 0 < a := by dsimp [a]; positivity
  have amax : a ≤ 1 := by dsimp [a]; linarith
  have rmin : 1 ≤ r := by
    dsimp [r, deepColdInsertionLimit]
    exact le_add_of_nonneg_right (by positivity)
  have rpos : 0 < r^7 := pow_pos (zero_lt_one.trans_le rmin) _
  have ydef : y = x / r^7 := rfl
  have ypos : 0 < y := div_pos hx rpos
  have ymax : y ≤ 1/8 := by
    rw [ydef]
    exact (div_le_self hx.le (one_le_pow₀ rmin)).trans hx8
  have rsmall : r^7 < 1 + a/8 := insertion_limit_power_lt apos amax
  have yl : a/9 ≤ y := by
    rw [ydef]
    apply (le_div_iff₀ rpos).mpr
    calc
      _ ≤ (a/9)*(9/8) :=
        mul_le_mul_of_nonneg_left (by linarith only [rsmall, amax]) (by positivity)
      _ = x := by dsimp [a]; ring
  have better : r^7 < transverseMonotoneGenerating y :=
    rsmall.trans_le (le_trans (by linarith only [apos, yl]) (transverseMonotoneGenerating_lower ymax))
  calc
    x = y*r^7 := by rw [ydef, div_mul_cancel₀ _ rpos.ne']
    _ < _ := mul_lt_mul_of_pos_left better ypos

/-- The strict, bare-membrane comparison on the right of (J21). -/
theorem deepColdStaticUpperCertificate_lt_membrane {w : ℝ} (hx : Real.exp (-w) ≤ 1/8) :
    deepColdStaticUpperCertificate (Real.exp (-w)) < 2*w := by
  have h := Real.log_lt_log (Real.exp_pos (-w))
    (deepColdStaticUpperCertificate_weight_gt (Real.exp_pos (-w)) hx)
  rw [Real.log_exp] at h
  unfold deepColdStaticUpperCertificate
  linarith only [h]

/-- Link the shared certificate with the certified numerical interval
from the previous audit. -/
theorem deepColdStaticUpperCertificate_one_eighth_decimal :
    2.385431784 ≤ deepColdStaticUpperCertificate (1/8) ∧
      deepColdStaticUpperCertificate (1/8) < 2.385431785 := by
  simpa [deepColdStaticUpperCertificate, deepColdEffectiveActivity, deepColdInsertionLimit,
    transverseMonotoneGenerating] using static_upper_certificate_at_one_eighth_decimal

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdCertificateAlgebra

-- P1 SOURCE PaperA.DeepColdTorusDetours block
/-
module

public import PaperA.IsingStaticTorusWalkDistance
public import PaperA.WindingWordCount
public import PaperA.RelayDeletionLocalBound
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn

/-! Reduce a finite-torus insertion to a sum of signed non-backtracking
detours at the reference activity. The bound is uniform over the allowed
edge set and retains the fourth power of the activity ratio. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus
open PaperA.FK.Torus.IsingGeometry PaperA.Ising PaperA.Ising.Torus PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

def signedUnit (positive : Bool) : Fin L := if positive then 1 else -1

def torusWindingStep (a : WindingDirection) : Vertex L :=
  fun i => if i = a.1 then signedUnit a.2 else 0

@[simp] theorem torusWindingStep_reverse (a : WindingDirection) :
    torusWindingStep (L := L) (reverseDirection a) = -torusWindingStep a := by
  obtain ⟨i, b⟩ := a
  funext j
  cases b <;> by_cases hj : j = i <;> simp [torusWindingStep, reverseDirection, signedUnit, hj]

private theorem small_ne_zero {n : ℕ} (hn : 0 < n) (room : n < L) :
    (n : Fin L) ≠ 0 := by
  intro h
  have val := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt room] at val
  exact (Nat.ne_of_gt hn) val

private theorem signedUnit_ne_zero (hL : 5 ≤ L) (b : Bool) : signedUnit (L := L) b ≠ 0 := by
  have h : (1 : Fin L) ≠ 0 := small_ne_zero (by decide : 0 < 1) (by omega : 1 < L)
  cases b <;> simp [signedUnit, h]

private theorem one_ne_neg_one (hL : 5 ≤ L) : (1 : Fin L) ≠ -1 := by
  intro h
  have contradiction : (2 : Fin L) = 0 := by
    simpa only [show (1 : Fin L) + 1 = 2 by norm_num, neg_add_cancel] using
      congrArg (fun d : Fin L => d + 1) h
  exact small_ne_zero (by decide : 0 < 2) (by omega : 2 < L) contradiction

private theorem torusWindingStep_injective (hL : 5 ≤ L) :
    Function.Injective (torusWindingStep (L := L)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have coord := congrFun h i
  have ij : i = j := by
    by_contra ne
    exact signedUnit_ne_zero hL b (by simpa [torusWindingStep, ne] using coord)
  subst j
  have sign : signedUnit (L := L) b = signedUnit c := by
    simpa [torusWindingStep] using coord
  cases b <;> cases c
  · rfl
  · exact (one_ne_neg_one hL sign.symm).elim
  · exact (one_ne_neg_one hL sign).elim
  · rfl

private theorem signedUnit_add_ne (hL : 5 ≤ L) (a b c : Bool) :
    signedUnit (L := L) a + signedUnit b ≠ signedUnit c := by
  have pos : (1 : Fin L) ≠ 0 := signedUnit_ne_zero hL true
  have neg : (-1 : Fin L) ≠ 0 := signedUnit_ne_zero hL false
  have ppn : (1 : Fin L) + 1 ≠ -1 := by
    intro eq
    have bad : (3 : Fin L) = 0 := by
      simpa only [show (1 : Fin L) + 1 + 1 = 3 by norm_num, neg_add_cancel] using
        congrArg (fun d : Fin L => d + 1) eq
    exact small_ne_zero (by decide : 0 < 3) (by omega : 3 < L) bad
  intro eq
  cases a <;> cases b <;> cases c <;> simp only [signedUnit, Bool.false_eq_true, ite_false, ite_true] at eq
  · exact neg (add_right_cancel (eq.trans (zero_add _).symm))
  · exact ppn (by simpa only [neg_add, neg_neg] using congrArg Neg.neg eq)
  · exact neg (by simpa only [neg_add_cancel] using eq.symm)
  · exact pos (by simpa only [neg_add_cancel] using eq.symm)
  · exact neg (by simpa only [add_neg_cancel] using eq.symm)
  · exact pos (by simpa only [add_neg_cancel] using eq.symm)
  · exact ppn eq
  · exact pos (add_right_cancel (eq.trans (zero_add _).symm))

private theorem two_steps_ne_step (hL : 5 ≤ L) (a b c : WindingDirection) :
    torusWindingStep (L := L) a + torusWindingStep b ≠ torusWindingStep c := by
  intro eq
  have point (i : Axis) := congrFun eq i
  have same : a.1 = b.1 := by
    by_contra different
    have reverse : b.1 ≠ a.1 := fun h => different h.symm
    have ac : a.1 = c.1 := by
      by_contra h
      exact signedUnit_ne_zero hL a.2 (by simpa [torusWindingStep, different, h] using point a.1)
    have bc : b.1 = c.1 := by
      by_contra h
      exact signedUnit_ne_zero hL b.2 (by
        simpa [torusWindingStep, reverse, h] using point b.1)
    exact different (ac.trans bc.symm)
  have ca : c.1 = a.1 := by
    by_contra ne
    have cb : c.1 ≠ b.1 := fun h => ne (h.trans same.symm)
    exact signedUnit_ne_zero hL c.2 (by
      simpa [torusWindingStep, ne, cb] using (point c.1).symm)
  exact signedUnit_add_ne hL a.2 b.2 c.2 (by
    simpa [torusWindingStep, same, ca] using point a.1)

private theorem forward_windingStep (i : Axis) (u : Vertex L) :
    forwardVertex i u = u + torusWindingStep (i, true) := by
  funext j
  by_cases h : j = i <;> simp [forwardVertex, torusWindingStep, signedUnit, h]

private def bondAtWindingStep (hL : 5 ≤ L) (u : Vertex L) (a : WindingDirection) : Bond L :=
  bondOfAnchor hL a.1 (if a.2 then u else u + torusWindingStep a)

private theorem orientedBond_has_step (hL : 5 ≤ L) {e : Bond L} {u v : Vertex L}
    (ends : OrientedEnds (graph L) e u v) :
    ∃ a : WindingDirection, u + torusWindingStep a = v ∧ bondAtWindingStep hL u a = e := by
  let i := e.val.axis
  let a := (bondAnchor e).2
  have bond : bondOfAnchor hL i a = e := bondOfAnchor_bondAnchor hL e
  have native := anchoredBond_ends hL i a
  rw [bond, forward_windingStep] at native
  let b := a + torusWindingStep (i, true)
  have oriented : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    rcases ends with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases native with ⟨hs', hd'⟩ | ⟨hs', hd'⟩
    · exact Or.inl ⟨hs.symm.trans hs', hd.symm.trans hd'⟩
    · exact Or.inr ⟨hs.symm.trans hs', hd.symm.trans hd'⟩
    · exact Or.inr ⟨hd.symm.trans hd', hs.symm.trans hs'⟩
    · exact Or.inl ⟨hd.symm.trans hd', hs.symm.trans hs'⟩
  rcases oriented with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(i, true), rfl, bond⟩
  · have step : b + torusWindingStep (i, false) = a := by
      dsimp [b]
      rw [show (i, false) = reverseDirection (i, true) from rfl, torusWindingStep_reverse,
        add_neg_cancel_right]
    exact ⟨(i, false), step, by simpa [bondAtWindingStep, step] using bond⟩

private def torusWordTrace (u : Vertex L) : List WindingDirection → List (Vertex L)
  | [] => [u]
  | a::as => u :: torusWordTrace (u + torusWindingStep a) as

def torusWordEnd (u : Vertex L) : List WindingDirection → Vertex L
  | [] => u
  | a::as => torusWordEnd (u + torusWindingStep a) as

private def torusReadWordBonds (hL : 5 ≤ L) (u : Vertex L) : List WindingDirection → Finset (Bond L)
  | [] => ∅
  | a::as => insert (bondAtWindingStep hL u a) (torusReadWordBonds hL (u + torusWindingStep a) as)

private theorem head_mem_trace (u : Vertex L) (as : List WindingDirection) :
    u ∈ torusWordTrace u as := by
  cases as <;> simp [torusWordTrace]

set_option maxHeartbeats 1300000 in
private theorem simple_path_torus_word (hL : 5 ≤ L) {u v : Vertex L}
    {P : Finset (Bond L)} {S : Finset (Vertex L)} (p : SimplePath (graph L) u v P S) :
    ∃ as : List WindingDirection,
      as.length = P.card ∧ torusReadWordBonds hL u as = P ∧ torusWordEnd u as = v ∧
      as.IsChain (fun a b => b ≠ reverseDirection a) ∧
      ∀ z ∈ torusWordTrace u as, z ∈ S := by
  let _ : DecidableEq (Bond L) := Classical.decEq _
  let _ : DecidableEq (Vertex L) := Classical.decEq _
  induction p with
  | nil u => exact ⟨[], by simp, rfl, rfl, List.isChain_nil, by simp [torusWordTrace]⟩
  | @cons u w v e P S ends freshV freshE tail ih =>
    obtain ⟨as, len, read, last, chain, trace⟩ := ih
    obtain ⟨a, step, bond⟩ := orientedBond_has_step hL ends
    refine ⟨a::as, ?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (· + 1) len).trans (Finset.card_insert_of_notMem freshE).symm
    · rw [torusReadWordBonds, step, bond, read]
      ext f
      simp only [Finset.mem_insert]
    · simpa only [torusWordEnd, step] using last
    · refine chain.cons ?_
      intro b head hreverse
      cases as with
      | nil => simp at head
      | cons c rest =>
        have cb : c = b := by simpa using head
        subst c
        have back : w + torusWindingStep b = u := by
          rw [hreverse, ← step, torusWindingStep_reverse, add_neg_cancel_right]
        apply freshV (trace u ?_)
        rw [torusWordTrace, back]
        exact List.mem_cons_of_mem _ (head_mem_trace _ _)
    · intro z hz
      rw [torusWordTrace, step] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (trace z hz)

private theorem detour_word_length (hL : 5 ≤ L) (e : Bond L) {P : Finset (Bond L)}
    {as : List WindingDirection} (absent : e ∉ P)
    (read : torusReadWordBonds hL ((graph L).src e) as = P)
    (last : torusWordEnd ((graph L).src e) as = (graph L).dst e) : 3 ≤ as.length := by
  let u := (graph L).src e
  let v := (graph L).dst e
  obtain ⟨d, move, lift⟩ := orientedBond_has_step hL
    (show OrientedEnds (graph L) e u v from Or.inl ⟨rfl,rfl⟩)
  by_contra! short
  cases as with
  | nil =>
    change u = v at last
    have zero : torusWindingStep (L := L) d = 0 :=
      add_left_cancel (move.trans (last.symm.trans (add_zero u).symm))
    exact signedUnit_ne_zero hL d.2 (by simpa [torusWindingStep] using congrFun zero d.1)
  | cons a as =>
    cases as with
    | nil =>
      change u + torusWindingStep a = v at last
      have da : a = d := torusWindingStep_injective hL (add_left_cancel (last.trans move.symm))
      subst a
      apply absent
      rw [← read]
      simpa [torusReadWordBonds] using lift.symm
    | cons b rest =>
      have short' : rest.length = 0 := by simp only [List.length_cons] at short; omega
      rw [List.length_eq_zero_iff.mp short'] at last
      change (u + torusWindingStep a) + torusWindingStep b = v at last
      rw [add_assoc] at last
      exact two_steps_ne_step hL a b d (add_left_cancel (last.trans move.symm))

def directionWordsOfLength (n : ℕ) : Finset (List WindingDirection) :=
  (Finset.univ : Finset (Fin n → WindingDirection)).image List.ofFn

private theorem word_mem_directionWordsOfLength {as : List WindingDirection} :
    as ∈ directionWordsOfLength as.length :=
  Finset.mem_image.mpr ⟨as.get, Finset.mem_univ _, List.ofFn_get as⟩

/-- Non-backtracking words between the endpoints of the missing bond.
The finite length cutoff is enough to cover every simple path. -/
def torusReferenceDetours (e : Bond L) : Finset (List WindingDirection) :=
  ((Finset.Icc 3 (Fintype.card (Bond L))).biUnion directionWordsOfLength).filter fun as =>
    as.IsChain (fun a b => b ≠ reverseDirection a) ∧
      torusWordEnd ((graph L).src e) as = (graph L).dst e

def torusReferenceDetourWeight (e : Bond L) : ℝ :=
  ∑ as ∈ torusReferenceDetours e, (1/8 : ℝ)^(as.length+1)

private theorem detour_mem_reference {e : Bond L} {as : List WindingDirection}
    (lower : 3 ≤ as.length) (upper : as.length ≤ Fintype.card (Bond L))
    (nr : as.IsChain (fun a b => b ≠ reverseDirection a))
    (last : torusWordEnd ((graph L).src e) as = (graph L).dst e) :
    as ∈ torusReferenceDetours e :=
  Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
    ⟨as.length, Finset.mem_Icc.mpr ⟨lower, upper⟩, word_mem_directionWordsOfLength⟩, nr, last⟩

private def allowedSimplePathSupports {V E : Type*} [Fintype E]
    (G : Graph V E) (A : Finset E) (u v : V) : Finset (Finset E) :=
  Finset.univ.filter fun P : Finset E => P ⊆ A ∧ ∃ S, SimplePath G u v P S

private theorem mem_allowedSimplePathSupports {V E : Type*} [Fintype E]
    {G : Graph V E} {A : Finset E} {u v : V} {P : Finset E}
    (h : P ∈ allowedSimplePathSupports G A u v) :
    P ⊆ A ∧ ∃ S, SimplePath G u v P S :=
  (Finset.mem_filter.mp h).2

private theorem sourceCorrelationOn_le_allowed_simplePaths {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (x : ℝ) (hx : 0 ≤ x) (A : Finset E) (u v : V) :
    sourceCorrelationOn G (fun _ => x) A u v ≤
      ∑ P ∈ allowedSimplePathSupports G A u v, x^P.card := by
  let rates (e : E) := if e ∈ A then x else 0
  have nonneg (e : E) : 0 ≤ rates e := by dsimp [rates]; split <;> first | exact hx | rfl
  unfold sourceCorrelationOn
  simp only [sourceSumOn_eq_zero_extension]
  change sourceCorrelation G rates u v ≤ _
  apply (sourceCorrelation_le_simplePaths G rates nonneg u v).trans_eq
  rw [allowedSimplePathSupports, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P _
  by_cases path : ∃ S, SimplePath G u v P S
  · by_cases included : P ⊆ A
    · simp only [path, included, and_self, ite_true]
      unfold sourceWeight
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun e he => ite_eq_left (included he)
    · obtain ⟨e, he, missing⟩ : ∃ e ∈ P, e ∉ A := by simpa [Finset.subset_iff] using included
      have zero : sourceWeight rates P = 0 := Finset.prod_eq_zero he (ite_eq_right missing)
      simp [path, included, zero]
  · simp [path]

private theorem scale_detour_activity {x : ℝ} (hx : 0 ≤ x) (hx8 : x ≤ 1/8)
    {n : ℕ} (hn : 3 ≤ n) : x * x^n ≤ (8*x)^4 * (1/8 : ℝ)^(n+1) := by
  have nonneg : 0 ≤ 8*x := by positivity
  have upper : 8*x ≤ 1 := by linarith
  calc
    x * x^n = (8*x)^(n+1) * (1/8 : ℝ)^(n+1) := by
      rw [← mul_pow, show (8*x)*(1/8) = x by ring, pow_succ']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show n+1 = 4+(n-3) by omega, pow_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ nonneg upper) (by positivity)

set_option maxHeartbeats 1300000 in
/-- The insertion ratio is bounded by the fixed-reference detour sum,
uniformly over every spanning subgraph that lacks the inserted bond. -/
theorem torus_even_insertion_le_reference_detours (hL : 5 ≤ L)
    (A : Finset (Bond L)) (e : Bond L) (absent : e ∉ A) {x : ℝ}
    (hx : 0 ≤ x) (hx8 : x ≤ 1/8) :
    sourceSumOn (graph L) (fun _ => x) (insert e A) 0 /
        sourceSumOn (graph L) (fun _ => x) A 0 ≤
      1 + (8*x)^4 * torusReferenceDetourWeight e := by
  have insertion : insert e A = (let _ : DecidableEq (Bond L) := Classical.decEq _; insert e A) := by
    ext f
    simp only [Finset.mem_insert]
  rw [insertion, source_partition_ratio_insert (graph L) (fun _ => x) (fun _ => hx) absent]
  let u := (graph L).src e
  let v := (graph L).dst e
  let paths := allowedSimplePathSupports (graph L) A u v
  change 1 + x * sourceCorrelationOn (graph L) (fun _ => x) A u v ≤ _
  apply add_le_add_right
  calc
    _ ≤ x * ∑ P ∈ paths, x^P.card :=
      mul_le_mul_of_nonneg_left (sourceCorrelationOn_le_allowed_simplePaths (graph L) x hx A u v) hx
    _ ≤ _ := by
      rw [torusReferenceDetourWeight, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach]
      have encode (P : ↥paths) : ∃ as ∈ torusReferenceDetours e,
          torusReadWordBonds hL u as = P.val ∧ as.length = P.val.card ∧ 3 ≤ as.length := by
        obtain ⟨included, S, path⟩ := mem_allowedSimplePathSupports P.property
        obtain ⟨as, len, read, last, chain, _⟩ := simple_path_torus_word hL path
        have lower := detour_word_length hL e (fun h => absent (included h)) read last
        exact ⟨as, detour_mem_reference lower (len.trans_le (Finset.card_le_univ _)) chain last,
          read, len, lower⟩
      choose word hit recovery length lower using encode
      apply Finset.sum_le_sum_of_injOn word
      · intro P _ Q _ eq
        apply Subtype.ext
        rw [← recovery P, ← recovery Q, eq]
      · intro as has
        obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp has
        exact hit P
      · intro P _
        rw [← length P]
        exact scale_detour_activity hx hx8 (lower P)
      · intro as _ _
        positivity

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdTorusDetours

-- P1 SOURCE PaperA.DeepColdReturnMajorant block
/-
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! Rational evaluation of the return-probability majorant in the deep-cold
edge-insertion estimate. The positive even returns are indexed from zero. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators

def planarBinomialReturn (n : ℕ) : ℝ := ((Nat.centralBinom n : ℕ) : ℝ)^2 / 16^n

private theorem planarBinomialReturn_succ (n : ℕ) :
    planarBinomialReturn (n+1) =
      planarBinomialReturn n * ((2*(n : ℝ)+1)/(2*(n : ℝ)+2))^2 := by
  have recurrence : ((n : ℝ)+1) * (Nat.centralBinom (n+1) : ℝ) =
      2*(2*(n : ℝ)+1)*(Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have div : (Nat.centralBinom (n+1) : ℝ) =
      (2*(2*(n : ℝ)+1)*(Nat.centralBinom n : ℝ))/((n : ℝ)+1) :=
    (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact recurrence)
  unfold planarBinomialReturn
  rw [div, pow_succ (16 : ℝ)]
  have n1 : (n : ℝ)+1 ≠ 0 := by positivity
  have n2 : 2*(n : ℝ)+2 ≠ 0 := by positivity
  have pow16 : (16 : ℝ)^n ≠ 0 := by positivity
  field_simp [n1, n2, pow16]
  ring

/-- The two bounds on the planar binomial expression used to estimate
positive even return probabilities in four dimensions. -/
theorem planar_binomial_return_majorant (n : ℕ) :
    planarBinomialReturn n ≤ 1/(3*(n : ℝ)+1) ∧
      planarBinomialReturn n ≤ 3/(4*(2*(n : ℝ)+1)) + (if n = 0 then 1/4 else 0) := by
  have main (n : ℕ) : planarBinomialReturn n ≤ 1/(3*(n : ℝ)+1) := by
    induction n with
    | zero => norm_num [planarBinomialReturn]
    | succ n ih =>
      rw [planarBinomialReturn_succ, Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans ?_
      have h1 : 0 < 3*(n : ℝ)+1 := by positivity
      have h2 : 0 < 2*(n : ℝ)+2 := by positivity
      have h4 : 0 < 3*((n : ℝ)+1)+1 := by positivity
      apply (le_div_iff₀ h4).mpr
      have h : (2*(n : ℝ)+1)^2 * (3*((n : ℝ)+1)+1) ≤
          (3*(n : ℝ)+1) * (2*(n : ℝ)+2)^2 := by
        have diff : (3*(n : ℝ)+1)*(2*(n : ℝ)+2)^2 -
            (2*(n : ℝ)+1)^2*(3*((n : ℝ)+1)+1) = n := by ring
        exact sub_nonneg.mp (diff.symm ▸ Nat.cast_nonneg n)
      calc
        _ = ((2*(n : ℝ)+1)^2 * (3*((n : ℝ)+1)+1)) /
            ((3*(n : ℝ)+1) * (2*(n : ℝ)+2)^2) := by
          rw [div_pow]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ 1 := (div_le_one (mul_pos h1 (pow_pos h2 2))).mpr h
  refine ⟨main n, (main n).trans ?_⟩
  cases n with
  | zero => norm_num
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.cast_succ, add_zero]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]

private def mainTerm (n : ℕ) : ℝ :=
  (5/6 : ℝ)^(n+1) / (((n : ℝ)+2)*(2*(n : ℝ)+3))

private def crossTerm (n : ℕ) : ℝ := (5/24 : ℝ)^(n+1)/(2*(n : ℝ)+3)

private theorem summable_geometric_mul {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (c : ℝ) :
    Summable (fun n : ℕ => c*q^n) :=
  (summable_geometric_of_lt_one q0 q1).mul_left c

private theorem mainTerm_summable : Summable mainTerm := by
  apply Summable.of_nonneg_of_le (fun n => by unfold mainTerm; positivity) _
    (summable_geometric_mul (q := 5/6) (by norm_num) (by norm_num) (5/6))
  intro n
  unfold mainTerm
  rw [← pow_succ']
  apply div_le_self (by positivity)
  have zero : 0 ≤ (n : ℝ) := by positivity
  nlinarith only [zero, sq_nonneg (n : ℝ)]

private theorem main_tail : (∑' n : ℕ, mainTerm (n+5)) ≤ (5/6 : ℝ)^6 / (1-5/6) / 91 := by
  let g (n : ℕ) := ((5/6 : ℝ)^6 / 91) * (5/6 : ℝ)^n
  have hg : Summable g := summable_geometric_mul (by norm_num) (by norm_num) _
  have upper (n : ℕ) : mainTerm (n+5) ≤ g n := by
    unfold mainTerm g
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [show n+5+1 = 6+n by omega, pow_add, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    have nonneg : 0 ≤ (n : ℝ) := by positivity
    nlinarith only [nonneg, sq_nonneg (n : ℝ)]
  have comparison := (Summable.of_nonneg_of_le
    (fun n => by unfold mainTerm; positivity) upper hg).tsum_le_tsum upper hg
  calc
    _ ≤ ∑' n, g n := comparison
    _ = _ := by
      unfold g
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5/6) (by norm_num)]
      ring

private theorem mainTerm_sum_lt : (∑' n, mainTerm n) < (1/4 : ℝ) := by
  rw [← mainTerm_summable.sum_add_tsum_nat_add 5]
  refine (add_le_add le_rfl main_tail).trans_lt ?_
  norm_num [Finset.sum_range_succ, mainTerm]

private theorem crossTerm_summable_bound :
    Summable crossTerm ∧ (∑' n, crossTerm n) ≤ (5/57 : ℝ) := by
  let g (n : ℕ) := (5/72 : ℝ)*(5/24 : ℝ)^n
  have hg : Summable g := summable_geometric_mul (by norm_num) (by norm_num) _
  have upper (n : ℕ) : crossTerm n ≤ g n := by
    unfold crossTerm g
    rw [pow_succ']
    have cmp : (3 : ℝ) ≤ 2*(n : ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ ((5/24 : ℝ)*(5/24)^n)/3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) cmp
      _ = _ := by ring
  have sum := Summable.of_nonneg_of_le (fun n => by unfold crossTerm; positivity) upper hg
  refine ⟨sum, (sum.tsum_le_tsum upper hg).trans_eq ?_⟩
  unfold g
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5/24) (by norm_num)]
  norm_num

/-- The diagonal bound follows from the per-length four-dimensional
return majorant. Here `p n` stands for the probability at length `2(n+1)`. -/
theorem deepCold_infinite_diagonal_of_return_majorant
    (p : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ p n)
    (majorant : ∀ n, p n ≤
      (9/16 : ℝ) / (((n : ℝ)+2)*(2*(n : ℝ)+3)) +
      (3/8 : ℝ) / ((2*(n : ℝ)+3)*4^(n+1))) :
    (63/71 : ℝ) * (1 + ∑' n : ℕ, (64/71 : ℝ)^(2*(n+1)) * p n) < 74/71 := by
  let a (n : ℕ) := (9/16 : ℝ)*mainTerm n
  let b (n : ℕ) := (3/8 : ℝ)*crossTerm n
  have sumA : Summable a := mainTerm_summable.mul_left _
  have sumB : Summable b := crossTerm_summable_bound.1.mul_left _
  have upper (n : ℕ) : (64/71 : ℝ)^(2*(n+1))*p n ≤ a n+b n := by
    have power : (64/71 : ℝ)^(2*(n+1)) ≤ (5/6 : ℝ)^(n+1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc
      _ ≤ (5/6 : ℝ)^(n+1) *
          ((9/16 : ℝ) / (((n : ℝ)+2)*(2*(n : ℝ)+3)) +
            (3/8 : ℝ) / ((2*(n : ℝ)+3)*4^(n+1))) :=
        mul_le_mul power (majorant n) (nonneg n) (by positivity)
      _ = _ := by
        have ratio : (5/6 : ℝ)^(n+1) / (4 : ℝ)^(n+1) = (5/24 : ℝ)^(n+1) := by
          rw [← div_pow]
          norm_num
        have component :
            (5/6 : ℝ)^(n+1) * ((3/8 : ℝ) / ((2*(n : ℝ)+3)*4^(n+1))) =
              (3/8 : ℝ) * (((5/6 : ℝ)^(n+1) / (4 : ℝ)^(n+1)) / (2*(n : ℝ)+3)) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        rw [mul_add, component, ratio]
        unfold a b mainTerm crossTerm
        ring
  have sumP := Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (nonneg n))
    upper (sumA.add sumB)
  have comparison := sumP.tsum_le_tsum upper (sumA.add sumB)
  rw [sumA.tsum_add sumB] at comparison
  change _ ≤ (∑' n, (9/16 : ℝ)*mainTerm n) + (∑' n, (3/8 : ℝ)*crossTerm n) at comparison
  rw [tsum_mul_left, tsum_mul_left] at comparison
  linarith only [comparison, mainTerm_sum_lt, crossTerm_summable_bound.2]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdReturnMajorant

-- P1 SOURCE PaperA.DeepColdReferenceTilt block
/-
module

public import PaperA.DeepColdTorusDetours
public import PaperA.NativeStaticSharpFreePaths

/-! A rational tilt at the deep-cold reference activity. The transfer
counts all signed words without an immediate reversal. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical

def nonbacktrackingRelation (a b : WindingDirection) : Prop :=
  b ≠ reverseDirection a

def nonbacktrackingWordsOfLength : ℕ → Finset (List WindingDirection)
  | 0 => {[]}
  | n+1 => Finset.univ.biUnion (fun a =>
      (windingShortWords a n).map (dirConsEmbedding a))

private theorem mem_windingShortWords (a : WindingDirection) (n : ℕ)
    (w : List WindingDirection) :
    w ∈ windingShortWords a n ↔ w.length = n ∧ (a :: w).IsChain nonbacktrackingRelation := by
  induction n generalizing a w with
  | zero =>
    cases w <;> simp [windingShortWords]
  | succ n ih =>
    cases w with
    | nil =>
      simp [windingShortWords, Finset.mem_biUnion, Finset.mem_map, dirConsEmbedding]
    | cons b w =>
      constructor
      · intro h
        obtain ⟨d, allowed, hd⟩ := Finset.mem_biUnion.mp h
        obtain ⟨v, hv, eq⟩ := Finset.mem_map.mp hd
        obtain ⟨axisEq, tailEq⟩ := List.cons.inj (show d :: v = b :: w from eq)
        subst d
        subst v
        have next := (Finset.mem_filter.mp allowed).2
        obtain ⟨len, chain⟩ := (ih b w).mp hv
        exact ⟨by simp [len], List.isChain_cons_cons.mpr ⟨next, chain⟩⟩
      · rintro ⟨len, chain⟩
        obtain ⟨next, tail⟩ := List.isChain_cons_cons.mp chain
        apply Finset.mem_biUnion.mpr
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, next⟩,
          Finset.mem_map.mpr ⟨w, (ih b w).mpr ⟨by simpa using len, tail⟩, rfl⟩⟩

theorem mem_nonbacktrackingWordsOfLength (n : ℕ) (w : List WindingDirection) :
    w ∈ nonbacktrackingWordsOfLength n ↔ w.length = n ∧ w.IsChain nonbacktrackingRelation := by
  cases n with
  | zero => cases w <;> simp [nonbacktrackingWordsOfLength]
  | succ n =>
    cases w with
    | nil => simp [nonbacktrackingWordsOfLength, Finset.mem_biUnion, Finset.mem_map, dirConsEmbedding]
    | cons a w =>
      constructor
      · intro h
        obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp h
        obtain ⟨v, hv, eq⟩ := Finset.mem_map.mp hd
        obtain ⟨axisEq, tailEq⟩ := List.cons.inj (show d :: v = a :: w from eq)
        subst d
        subst v
        obtain ⟨len, chain⟩ := (mem_windingShortWords a n w).mp hv
        exact ⟨by simp [len], chain⟩
      · rintro ⟨len, chain⟩
        apply Finset.mem_biUnion.mpr
        exact ⟨a, Finset.mem_univ _, Finset.mem_map.mpr
          ⟨w, (mem_windingShortWords a n w).mpr ⟨by simpa using len, chain⟩, rfl⟩⟩

def referenceTiltLetter (d a : WindingDirection) : ℝ :=
  if a = d then 1/6 else if a = reverseDirection d then 3/32 else 1/8

def referenceTiltWeight (d : WindingDirection) (w : List WindingDirection) : ℝ :=
  (w.map (referenceTiltLetter d)).prod

private theorem referenceTiltLetter_nonneg (d a : WindingDirection) :
    0 ≤ referenceTiltLetter d a := by
  unfold referenceTiltLetter
  by_cases h : a = d
  · norm_num [h]
  by_cases h2 : a = reverseDirection d <;> norm_num [h, h2, reverseDirection_ne]

theorem referenceTiltWeight_nonneg (d : WindingDirection) (w : List WindingDirection) :
    0 ≤ referenceTiltWeight d w := by
  induction w with
  | nil => simp [referenceTiltWeight]
  | cons a w ih => exact mul_nonneg (referenceTiltLetter_nonneg d a) ih

private theorem sum_prefix_weights (d : WindingDirection) (U : Finset WindingDirection)
    (words : WindingDirection → Finset (List WindingDirection)) :
    ∑ w ∈ U.biUnion (fun a => (words a).map (dirConsEmbedding a)), referenceTiltWeight d w =
      ∑ a ∈ U, referenceTiltLetter d a * ∑ w ∈ words a, referenceTiltWeight d w := by
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_map, Finset.mul_sum]
    rfl
  · intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro w ha hb
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, _, h⟩ := Finset.mem_map.mp hb
    exact ne (List.cons.inj (show b :: v = a :: u from h)).1.symm

private def tiltedTailBound (d a : WindingDirection) : ℝ :=
  (192/19) * (1 - referenceTiltLetter d (reverseDirection a))

private theorem tiltedTailBound_pos (d a : WindingDirection) : 0 < tiltedTailBound d a := by
  unfold tiltedTailBound referenceTiltLetter
  by_cases h : reverseDirection a = d
  · norm_num [h]
  by_cases h2 : reverseDirection a = reverseDirection d <;> norm_num [h, h2, reverseDirection_ne]

private theorem reverse_pair_product (d a : WindingDirection) :
    referenceTiltLetter d a * referenceTiltLetter d (reverseDirection a) = 1/64 := by
  by_cases same : a = d
  · subst a
    norm_num [referenceTiltLetter, reverseDirection_ne]
  by_cases opp : a = reverseDirection d
  · subst a
    norm_num [referenceTiltLetter, same]
  have inv₁ : reverseDirection a ≠ d := by
    intro eq
    exact opp (by simpa using congrArg reverseDirection eq)
  have inv₂ : reverseDirection a ≠ reverseDirection d := by
    intro eq
    exact same (by simpa using congrArg reverseDirection eq)
  norm_num [referenceTiltLetter, same, opp, inv₁, inv₂]

private theorem referenceTiltLetter_total (d : WindingDirection) :
    ∑ a, referenceTiltLetter d a = 97/96 := by
  have distinct := reverseDirection_ne d
  have first : d ∈ (Finset.univ : Finset WindingDirection) := Finset.mem_univ _
  have second : reverseDirection d ∈ (Finset.univ.erase d : Finset WindingDirection) :=
    Finset.mem_erase.mpr ⟨distinct, Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ _ first, ← Finset.sum_erase_add _ _ second]
  have count : ((Finset.univ.erase d).erase (reverseDirection d)).card = 6 := by
    rw [Finset.card_erase_of_mem second, Finset.card_erase_of_mem first, Finset.card_univ]
    decide
  have rest : ∑ a ∈ (Finset.univ.erase d).erase (reverseDirection d), referenceTiltLetter d a =
      ∑ _a ∈ (Finset.univ.erase d).erase (reverseDirection d), (1/8 : ℝ) := by
    apply Finset.sum_congr rfl
    intro a ha
    simp [referenceTiltLetter, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha),
      Finset.ne_of_mem_erase ha]
  rw [rest, Finset.sum_const, nsmul_eq_mul, count]
  norm_num [referenceTiltLetter, distinct]

private theorem tiltedTailBound_total (d : WindingDirection) :
    ∑ a, referenceTiltLetter d a * tiltedTailBound d a = 170/19 := by
  calc
    _ = (192/19) * ∑ a, (referenceTiltLetter d a - 1/64) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have h := reverse_pair_product d a
      unfold tiltedTailBound
      linear_combination -(192/19 : ℝ) * h
    _ = _ := by
      rw [Finset.sum_sub_distrib, referenceTiltLetter_total, Finset.sum_const, Finset.card_univ]
      have card : Fintype.card WindingDirection = 8 := by decide
      rw [card]
      norm_num

private theorem tiltedTailBound_fixed (d a : WindingDirection) :
    1 + ∑ b ∈ Finset.univ.filter (fun b => b ≠ reverseDirection a),
        referenceTiltLetter d b * tiltedTailBound d b = tiltedTailBound d a := by
  have erase : (Finset.univ.filter (fun b : WindingDirection => b ≠ reverseDirection a)) =
      Finset.univ.erase (reverseDirection a) := by
    ext b
    simp
  rw [erase, Finset.sum_erase_eq_sub (Finset.mem_univ _), tiltedTailBound_total]
  unfold tiltedTailBound
  rw [reverseDirection_reverse]
  have h := reverse_pair_product d (reverseDirection a)
  rw [reverseDirection_reverse] at h
  linear_combination (192/19 : ℝ) * h

private theorem tilt_tail_partial (d : WindingDirection) (N : ℕ) (a : WindingDirection) :
    (∑ n ∈ Finset.range (N+1), ∑ w ∈ windingShortWords a n, referenceTiltWeight d w) ≤
      tiltedTailBound d a := by
  induction N generalizing a with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, windingShortWords,
      referenceTiltWeight, List.map_nil, List.prod_nil]
    rw [← tiltedTailBound_fixed d a]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ =>
      mul_nonneg (referenceTiltLetter_nonneg d b) (tiltedTailBound_pos d b).le)
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have empty : referenceTiltWeight d [] = 1 := rfl
    simp only [windingShortWords, Finset.sum_singleton, empty]
    simp_rw [sum_prefix_weights d]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [add_comm, ← tiltedTailBound_fixed d a]
    exact add_le_add le_rfl (Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (ih b) (referenceTiltLetter_nonneg d b))

/-- All positive-length nonbacktracking words up to any cutoff have
tilted reference weight at most the constant used for wrapping returns. -/
theorem referenceTilt_positive_partial_le (d : WindingDirection) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), ∑ w ∈ nonbacktrackingWordsOfLength (n+1),
      referenceTiltWeight d w) ≤ 170/19 := by
  simp_rw [nonbacktrackingWordsOfLength, sum_prefix_weights d]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [← tiltedTailBound_total d]
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (tilt_tail_partial d N a) (referenceTiltLetter_nonneg d a)

private def signedWordDisplacement (d : WindingDirection) (w : List WindingDirection) : ℤ :=
  if d.2 then windingWordDisplacement w d.1 else -windingWordDisplacement w d.1

private def signedStepExponent (d a : WindingDirection) : ℤ :=
  if a = d then 1 else if a = reverseDirection d then -1 else 0

private theorem signedStepExponent_eq (d a : WindingDirection) :
    signedStepExponent d a =
      if d.2 then windingDirectionVector a d.1 else -windingDirectionVector a d.1 := by
  obtain ⟨i, p⟩ := d
  obtain ⟨j, q⟩ := a
  by_cases same : i = j
  · subst j
    cases p <;> cases q <;> simp [signedStepExponent, windingDirectionVector, reverseDirection]
  · simp [signedStepExponent, windingDirectionVector, reverseDirection, same, Ne.symm same]

private theorem signedWordDisplacement_cons (d a : WindingDirection) (w : List WindingDirection) :
    signedWordDisplacement d (a :: w) =
      signedStepExponent d a + signedWordDisplacement d w := by
  rw [signedStepExponent_eq]
  cases h : d.2 <;>
    simp [signedWordDisplacement, windingWordDisplacement, h, add_comm]

private theorem referenceTiltLetter_eq_zpow (d a : WindingDirection) :
    referenceTiltLetter d a = (1/8 : ℝ) * (4/3 : ℝ)^signedStepExponent d a := by
  by_cases same : a = d
  · norm_num [referenceTiltLetter, signedStepExponent, same]
  by_cases opp : a = reverseDirection d <;>
    norm_num [referenceTiltLetter, signedStepExponent, same, opp, reverseDirection_ne]

private theorem referenceTiltWeight_eq_zpow (d : WindingDirection) (w : List WindingDirection) :
    referenceTiltWeight d w =
      (1/8 : ℝ)^w.length * (4/3 : ℝ)^signedWordDisplacement d w := by
  induction w with
  | nil => simp [referenceTiltWeight, signedWordDisplacement, windingWordDisplacement]
  | cons a w ih =>
    change referenceTiltLetter d a * referenceTiltWeight d w = _
    rw [referenceTiltLetter_eq_zpow, ih, signedWordDisplacement_cons, zpow_add₀ (by norm_num),
      List.length_cons, pow_succ]
    ring

open scoped Fin.NatCast
open PaperA.Cubical.Grid PaperA.FK.Torus.IsingGeometry

private theorem torusStep_eq_cast (L : ℕ) [NeZero L] (a : WindingDirection) (i : Axis) :
    ZMod.finEquiv L (torusWindingStep (L := L) a i) = (windingDirectionVector a i : ZMod L) := by
  by_cases h : i = a.1
  · cases b : a.2 <;> simp [torusWindingStep, windingDirectionVector, signedUnit, h, b]
  · simp [torusWindingStep, windingDirectionVector, h]

theorem torusWordEnd_eq_lift (L : ℕ) [NeZero L] (w : List WindingDirection)
    (u : Vertex L) (i : Axis) :
    ZMod.finEquiv L (torusWordEnd u w i) =
      ZMod.finEquiv L (u i) + (windingWordDisplacement w i : ZMod L) := by
  induction w generalizing u with
  | nil => simp [torusWordEnd, windingWordDisplacement]
  | cons a w ih =>
    rw [torusWordEnd, ih]
    simp only [Pi.add_apply, map_add, torusStep_eq_cast, windingWordDisplacement,
      List.map_cons, List.sum_cons, Int.cast_add, add_assoc]

private theorem large_signed_displacement_of_wrap (L : ℕ) [NeZero L]
    (w : List WindingDirection) (u : Vertex L)
    (returning : torusWordEnd u w = u) (wrap : windingWordDisplacement w ≠ 0) :
    ∃ d : WindingDirection, (L : ℤ) ≤ signedWordDisplacement d w := by
  obtain ⟨i, nonzero⟩ : ∃ i, windingWordDisplacement w i ≠ 0 := by
    by_contra! h
    exact wrap (funext h)
  have reduced : (windingWordDisplacement w i : ZMod L) = 0 := by
    have eq := torusWordEnd_eq_lift L w u i
    rw [returning] at eq
    exact add_left_cancel ((add_zero _).trans eq).symm
  have multiple := (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp reduced
  obtain ⟨k, hk⟩ := multiple
  have hk0 : k ≠ 0 := by
    intro zero
    exact nonzero (by simp [hk, zero])
  have Lpos : 0 < (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  by_cases sign : 0 < k
  · refine ⟨(i, true), ?_⟩
    simp only [signedWordDisplacement, ite_true, hk]
    exact le_mul_of_one_le_right Lpos.le (by omega)
  · refine ⟨(i, false), ?_⟩
    simp only [signedWordDisplacement, Bool.false_eq_true, ite_false, hk, ← mul_neg]
    exact le_mul_of_one_le_right Lpos.le (by omega)

private theorem untilted_le_tilted_of_wrap {L : ℕ} [NeZero L] (u : Vertex L)
    (w : List WindingDirection) (returning : torusWordEnd u w = u)
    (wrap : windingWordDisplacement w ≠ 0) :
    (1/8 : ℝ)^w.length ≤ (3/4 : ℝ)^L * ∑ d : WindingDirection, referenceTiltWeight d w := by
  obtain ⟨d, bound⟩ := large_signed_displacement_of_wrap L w u returning wrap
  have larger : (4/3 : ℝ)^L ≤ (4/3 : ℝ)^signedWordDisplacement d w := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) bound
  calc
    _ = (3/4 : ℝ)^L * ((1/8 : ℝ)^w.length * (4/3 : ℝ)^L) := by
      rw [mul_left_comm, ← mul_pow, show (3/4 : ℝ) * (4/3) = 1 by norm_num, one_pow, mul_one]
    _ ≤ (3/4 : ℝ)^L * referenceTiltWeight d w := by
      rw [referenceTiltWeight_eq_zpow]
      gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.single_le_sum (fun a _ => referenceTiltWeight_nonneg a w) (Finset.mem_univ d)

/-- For each cutoff, the extra diagonal torus paths whose lifts fail to
close have total reference mass at most the eight-direction tilt bound. -/
theorem torus_wrapping_return_partial_le (L : ℕ) [NeZero L] (u : Vertex L) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1),
      ∑ w ∈ (nonbacktrackingWordsOfLength (n+1)).filter
        (fun w => torusWordEnd u w = u ∧ windingWordDisplacement w ≠ 0),
        (1/8 : ℝ)^w.length) ≤ 8*(170/19)*(3/4 : ℝ)^L := by
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1),
        ∑ w ∈ nonbacktrackingWordsOfLength (n+1),
          (3/4 : ℝ)^L * ∑ d : WindingDirection, referenceTiltWeight d w := by
      apply Finset.sum_le_sum
      intro n _
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro w _
      split
      · next h => exact untilted_le_tilted_of_wrap u w h.1 h.2
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ => referenceTiltWeight_nonneg d w)
    _ = (3/4 : ℝ)^L * ∑ d : WindingDirection, ∑ n ∈ Finset.range (N+1),
          ∑ w ∈ nonbacktrackingWordsOfLength (n+1), referenceTiltWeight d w := by
      simp_rw [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ n ∈ Finset.range (N+1), ∑ d : WindingDirection,
            ∑ w ∈ nonbacktrackingWordsOfLength (n+1), referenceTiltWeight d w := by
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun d _ => referenceTilt_positive_partial_le d N) (by positivity))
      rw [Finset.sum_const, nsmul_eq_mul]
      have card : (Finset.univ : Finset WindingDirection).card = 8 := by decide
      rw [card]
      push_cast
      exact le_of_eq (mul_comm _ _)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdReferenceTilt

-- P1 SOURCE PaperA.DeepColdChargedCavity block
/-
module

public import PaperA.DeepColdTorusDetours
public import PaperA.RelayCavityNullLaw

/-! The deletion estimate for the zero-homology partition uses the even
partition for all inserted bonds and applies the rank factor only once. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.Ising PaperA.Relay.Current

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem sourceSumOn_union_le_mul_pow (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (insertion : ∀ (A : Finset E) (e : E), e ∉ A →
      sourceSumOn G x (insert e A) 0 / sourceSumOn G x A 0 ≤ ρ)
    (A D : Finset E) (disjoint : Disjoint D A) :
    sourceSumOn G x (D ∪ A) 0 ≤ ρ^D.card * sourceSumOn G x A 0 := by
  induction D using Finset.induction_on generalizing A with
  | empty => simp
  | @insert e D absent ih =>
    rw [Finset.disjoint_insert_left] at disjoint
    have head : sourceSumOn G x (insert e A) 0 ≤ ρ * sourceSumOn G x A 0 :=
      (div_le_iff₀ (sourceSumOn_zero_pos G x hx A)).mp (insertion A e disjoint.1)
    have tail : Disjoint D (insert e A) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨absent, disjoint.2⟩
    rw [Finset.card_insert_of_notMem absent, pow_succ]
    have unions : insert e D ∪ A = D ∪ insert e A := by
      ext f
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [unions, mul_assoc]
    exact (ih (insert e A) tail).trans (mul_le_mul_of_nonneg_left head (pow_nonneg hρ _))

private theorem nullPartition_le_even (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (W : Bits E →ₗ[Bit] Bits (Fin 4)) :
    nullPartition G x W ≤ sourceSum G x 0 := by
  rw [← sum_sourcePoint G x 0]
  exact Finset.sum_le_sum fun A _ => by
    unfold nullPoint
    split
    · exact le_rfl
    · exact sourcePoint_nonneg G hx _ _

def deletedBondActivity (D : Finset E) (x : E → ℝ) (e : E) : ℝ :=
  if e ∈ D then 0 else x e

/-- A uniform single-insertion factor yields the cavity bound for the
zero-homology partition, with a single factor of sixteen for the cut. -/
theorem nullPartition_deletion_ratio_ge (G : Graph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (W : Bits E →ₗ[Bit] Bits (Fin 4))
    {ρ : ℝ} (hρ : 0 < ρ)
    (insertion : ∀ (A : Finset E) (e : E), e ∉ A →
      sourceSumOn G x (insert e A) 0 / sourceSumOn G x A 0 ≤ ρ)
    (D : Finset E) :
    1 / (16 * ρ^D.card) ≤
      nullPartition G (deletedBondActivity D x) W /
        nullPartition G x W := by
  let A := Finset.univ \ D
  let y (e : E) := if e ∈ A then x e else 0
  have mask : deletedBondActivity D x = y := by
    funext e
    by_cases inside : e ∈ D <;> simp [deletedBondActivity, y, A, inside]
  rw [mask]
  have y_mem (e : E) : 0 ≤ y e ∧ y e ≤ 1 := by
    unfold y
    split
    · exact hx e
    · exact ⟨le_rfl, zero_le_one⟩
  have joined : D ∪ A = Finset.univ := by
    ext e
    simp [A]
  have apart : Disjoint D A := by
    exact Finset.disjoint_left.mpr fun _ he hf => (Finset.mem_sdiff.mp hf).2 he
  have full : sourceSumOn G x Finset.univ 0 = sourceSum G x 0 := by
    rw [sourceSumOn_eq_zero_extension]
    simp
  have cavity : sourceSumOn G x A 0 = sourceSum G y 0 := sourceSumOn_eq_zero_extension G x A 0
  have hx0 (e : E) : 0 ≤ x e := (hx e).1
  have pressure := sourceSumOn_union_le_mul_pow G x hx0 hρ.le insertion A D apart
  rw [joined, full, cavity] at pressure
  have rank := nullPartition_lower G y y_mem W
  have compensation : sourceSum G x 0 ≤ (16 * ρ^D.card) * nullPartition G y W := calc
    _ ≤ ρ^D.card * sourceSum G y 0 := pressure
    _ ≤ ρ^D.card * (16 * nullPartition G y W) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ.le _)
      linarith only [rank]
    _ = _ := by ring
  have factor : 0 < 16 * ρ^D.card := by positivity
  have nullPos := nullPartition_pos G hx0 W
  apply (le_div_iff₀ nullPos).mpr
  rw [one_div, inv_mul_eq_div]
  apply (div_le_iff₀ factor).mpr
  change nullPartition G x W ≤ nullPartition G y W * (16 * ρ^D.card)
  rw [mul_comm]
  exact (nullPartition_le_even G x hx0 W).trans compensation

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdChargedCavity

-- P1 SOURCE PaperA.DeepColdReferenceKernel block
/-
module

public import PaperA.DeepColdReferenceTilt

/-! Endpoint-resolved nonbacktracking series. At activity 1/8 the
immediate-reversal recurrence is equivalent to a simple-walk resolvent. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical

variable {G : Type*} [AddCommGroup G]

def windingEndpoint (step : WindingDirection → G) (w : List WindingDirection) : G :=
  (w.map step).sum

def endpointReferenceWeight (step : WindingDirection → G) (v : G)
    (w : List WindingDirection) : ℝ :=
  if windingEndpoint step w = v then (1/8 : ℝ)^w.length else 0

private theorem endpointReferenceWeight_nonneg (step : WindingDirection → G) (v : G)
    (w : List WindingDirection) : 0 ≤ endpointReferenceWeight step v w := by
  unfold endpointReferenceWeight
  split
  · positivity
  · exact le_rfl

private theorem endpointReferenceWeight_cons (step : WindingDirection → G) (v : G)
    (a : WindingDirection) (w : List WindingDirection) :
    endpointReferenceWeight step v (a :: w) =
      (1/8) * endpointReferenceWeight step (v - step a) w := by
  have move : windingEndpoint step (a :: w) = v ↔ windingEndpoint step w = v - step a := by
    change step a + windingEndpoint step w = v ↔ _
    rw [add_comm, eq_sub_iff_add_eq]
  unfold endpointReferenceWeight
  rw [move]
  split <;> simp [pow_succ, mul_comm]

private theorem sum_endpoint_prefix (step : WindingDirection → G) (v : G)
    (U : Finset WindingDirection) (words : WindingDirection → Finset (List WindingDirection)) :
    ∑ w ∈ U.biUnion (fun a => (words a).map (dirConsEmbedding a)), endpointReferenceWeight step v w =
      (1/8) * ∑ a ∈ U, ∑ w ∈ words a, endpointReferenceWeight step (v - step a) w := by
  rw [Finset.sum_biUnion, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_map, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => endpointReferenceWeight_cons step v a w
  · intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro w ha hb
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, _, h⟩ := Finset.mem_map.mp hb
    exact ne (List.cons.inj (show b :: v = a :: u from h)).1.symm

def nonbacktrackingEndpointLayer (step : WindingDirection → G) (v : G) (n : ℕ) : ℝ :=
  ∑ w ∈ nonbacktrackingWordsOfLength n, endpointReferenceWeight step v w

def endpointTailLayer (step : WindingDirection → G) (a : WindingDirection)
    (v : G) (n : ℕ) : ℝ :=
  ∑ w ∈ windingShortWords a n, endpointReferenceWeight step v w

def endpointDelta (v : G) : ℝ := if v = 0 then 1 else 0

private theorem endpointDelta_le_one (v : G) : endpointDelta v ≤ 1 := by
  unfold endpointDelta
  split <;> norm_num

private theorem endpointTailLayer_zero (step : WindingDirection → G) (a : WindingDirection)
    (v : G) : endpointTailLayer step a v 0 = endpointDelta v := by
  simp [endpointTailLayer, windingShortWords, endpointReferenceWeight, windingEndpoint,
    endpointDelta, eq_comm]

private theorem endpointTailLayer_succ (step : WindingDirection → G) (a : WindingDirection)
    (v : G) (n : ℕ) :
    endpointTailLayer step a v (n+1) =
      (1/8) * ∑ b ∈ Finset.univ.erase (reverseDirection a), endpointTailLayer step b (v-step b) n := by
  have eq : (Finset.univ.filter fun b : WindingDirection => b ≠ reverseDirection a) =
      Finset.univ.erase (reverseDirection a) := by
    ext b
    simp
  unfold endpointTailLayer
  rw [windingShortWords, eq, sum_endpoint_prefix]

theorem nonbacktrackingEndpointLayer_zero (step : WindingDirection → G) (v : G) :
    nonbacktrackingEndpointLayer step v 0 = endpointDelta v := by
  simp [nonbacktrackingEndpointLayer, nonbacktrackingWordsOfLength, endpointReferenceWeight,
    windingEndpoint, endpointDelta, eq_comm]

private theorem nonbacktrackingEndpointLayer_succ (step : WindingDirection → G)
    (v : G) (n : ℕ) : nonbacktrackingEndpointLayer step v (n+1) =
      (1/8) * ∑ a, endpointTailLayer step a (v-step a) n := by
  rw [nonbacktrackingEndpointLayer, nonbacktrackingWordsOfLength, sum_endpoint_prefix]
  rfl

private theorem endpointTailLayer_nonneg (step : WindingDirection → G) (a : WindingDirection)
    (v : G) (n : ℕ) : 0 ≤ endpointTailLayer step a v n :=
  Finset.sum_nonneg fun w _ => endpointReferenceWeight_nonneg step v w

private theorem direction_card : Fintype.card WindingDirection = 8 := by decide

private theorem directions_without_reverse_card (a : WindingDirection) :
    ((Finset.univ : Finset WindingDirection).erase (reverseDirection a)).card = 7 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, direction_card]

private theorem endpointTailLayer_le (step : WindingDirection → G) (a : WindingDirection)
    (v : G) (n : ℕ) : endpointTailLayer step a v n ≤ (7/8 : ℝ)^n := by
  induction n generalizing a v with
  | zero => simpa [endpointTailLayer_zero] using endpointDelta_le_one v
  | succ n ih =>
    rw [endpointTailLayer_succ, pow_succ]
    calc
      _ ≤ (1/8 : ℝ) * ∑ _b ∈ Finset.univ.erase (reverseDirection a), (7/8 : ℝ)^n :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ih b (v-step b)) (by norm_num)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, directions_without_reverse_card]
        push_cast
        ring

private theorem geometric_reference_summable : Summable (fun n : ℕ => (7/8 : ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem endpointTailLayer_summable (step : WindingDirection → G) (a : WindingDirection)
    (v : G) : Summable (endpointTailLayer step a v) :=
  geometric_reference_summable.of_nonneg_of_le (endpointTailLayer_nonneg step a v)
    (endpointTailLayer_le step a v)

def referenceEndpointTail (step : WindingDirection → G) (a : WindingDirection) (v : G) : ℝ :=
  ∑' n, endpointTailLayer step a v n

private theorem referenceEndpointTail_eq (step : WindingDirection → G) (a : WindingDirection)
    (v : G) :
    referenceEndpointTail step a v = endpointDelta v +
      (1/8) * ∑ b ∈ Finset.univ.erase (reverseDirection a), referenceEndpointTail step b (v-step b) := by
  rw [referenceEndpointTail, (endpointTailLayer_summable step a v).tsum_eq_zero_add]
  simp_rw [endpointTailLayer_zero, endpointTailLayer_succ]
  rw [tsum_mul_left, Summable.tsum_finsetSum]
  · rfl
  · exact fun b _ => endpointTailLayer_summable step b (v-step b)

/-- Summed endpoint kernel of the nonbacktracking walk, including the
empty word at the origin. -/
def nonbacktrackingReferenceKernel (step : WindingDirection → G) (v : G) : ℝ :=
  endpointDelta v + (1/8) * ∑ a, referenceEndpointTail step a (v-step a)

private theorem nonbacktrackingEndpointLayer_succ_summable (step : WindingDirection → G)
    (v : G) : Summable (fun n => nonbacktrackingEndpointLayer step v (n+1)) := by
  simp_rw [nonbacktrackingEndpointLayer_succ]
  apply geometric_reference_summable.of_nonneg_of_le
  · intro n
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => endpointTailLayer_nonneg step a (v-step a) n)
  · intro n
    calc
      _ ≤ (1/8 : ℝ) * ∑ _a : WindingDirection, (7/8 : ℝ)^n :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => endpointTailLayer_le step a (v-step a) n)
          (by norm_num)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, direction_card]
        push_cast
        ring

theorem nonbacktrackingReferenceKernel_eq_tsum (step : WindingDirection → G) (v : G) :
    nonbacktrackingReferenceKernel step v = ∑' n, nonbacktrackingEndpointLayer step v n := by
  have sum := (summable_nat_add_iff 1).mp (nonbacktrackingEndpointLayer_succ_summable step v)
  rw [sum.tsum_eq_zero_add, nonbacktrackingEndpointLayer_zero]
  simp_rw [nonbacktrackingEndpointLayer_succ]
  rw [tsum_mul_left, Summable.tsum_finsetSum]
  · rfl
  · exact fun a _ => endpointTailLayer_summable step a (v-step a)

private theorem tail_eq_kernel_sub_reverse (step : WindingDirection → G) (a : WindingDirection)
    (v : G) :
    referenceEndpointTail step a v =
      nonbacktrackingReferenceKernel step v -
        (1/8) * referenceEndpointTail step (reverseDirection a) (v-step (reverseDirection a)) := by
  rw [referenceEndpointTail_eq, nonbacktrackingReferenceKernel,
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  ring

private theorem referenceEndpointTail_kernel_pair (step : WindingDirection → G)
    (reverse : ∀ a, step (reverseDirection a) = -step a) (a : WindingDirection) (v : G) :
    (63/64 : ℝ) * referenceEndpointTail step a (v-step a) =
      nonbacktrackingReferenceKernel step (v-step a) - (1/8) * nonbacktrackingReferenceKernel step v := by
  have move : v - step a - step (reverseDirection a) = v := by simp [reverse]
  have first := tail_eq_kernel_sub_reverse step a (v-step a)
  rw [move] at first
  have second := tail_eq_kernel_sub_reverse step (reverseDirection a) v
  rw [reverseDirection_reverse] at second
  linear_combination first - (1/8 : ℝ) * second

/-- Resolvent equation at activity 1/8, for the actual endpoint series. -/
theorem nonbacktrackingReferenceKernel_resolvent (step : WindingDirection → G)
    (reverse : ∀ a, step (reverseDirection a) = -step a) (v : G) :
    nonbacktrackingReferenceKernel step v =
      (63/71 : ℝ) * endpointDelta v +
        (8/71 : ℝ) * ∑ a, nonbacktrackingReferenceKernel step (v-step a) := by
  have terms := Finset.sum_congr (s₁ := (Finset.univ : Finset WindingDirection)) rfl
    (fun a _ => referenceEndpointTail_kernel_pair step reverse a v)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    direction_card, nsmul_eq_mul] at terms
  have value : nonbacktrackingReferenceKernel step v = endpointDelta v +
      (1/8) * ∑ a, referenceEndpointTail step a (v-step a) := rfl
  push_cast at terms
  linear_combination (63/71 : ℝ) * value + (8/71 : ℝ) * terms

/-- The probability of a given endpoint after the indicated number of
steps, with all eight signed directions equally likely. -/
def simpleWindingEndpoint (step : WindingDirection → G) : ℕ → G → ℝ
  | 0, v => endpointDelta v
  | n+1, v => (1/8) * ∑ a, simpleWindingEndpoint step n (v-step a)

theorem simpleWindingEndpoint_mem (step : WindingDirection → G) (n : ℕ) (v : G) :
    0 ≤ simpleWindingEndpoint step n v ∧ simpleWindingEndpoint step n v ≤ 1 := by
  induction n generalizing v with
  | zero =>
    exact ⟨by unfold simpleWindingEndpoint endpointDelta; split <;> norm_num,
      endpointDelta_le_one v⟩
  | succ n ih =>
    rw [simpleWindingEndpoint]
    refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => (ih (v-step a)).1), ?_⟩
    calc
      _ ≤ (1/8 : ℝ) * ∑ _a : WindingDirection, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (ih (v-step a)).2) (by norm_num)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, direction_card]; norm_num

private theorem simple_discount_summable : Summable (fun n : ℕ => (64/71 : ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem simpleWindingEndpoint_discount_summable (step : WindingDirection → G) (v : G) :
    Summable (fun n => (64/71 : ℝ)^n * simpleWindingEndpoint step n v) :=
  simple_discount_summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (simpleWindingEndpoint_mem step n v).1)
    (fun n => mul_le_of_le_one_right (by positivity) (simpleWindingEndpoint_mem step n v).2)

private def discountedSimpleKernel (step : WindingDirection → G) (v : G) : ℝ :=
  (63/71 : ℝ) * ∑' n, (64/71 : ℝ)^n * simpleWindingEndpoint step n v

private theorem discountedSimpleKernel_resolvent (step : WindingDirection → G) (v : G) :
    discountedSimpleKernel step v =
      (63/71 : ℝ) * endpointDelta v + (8/71 : ℝ) * ∑ a, discountedSimpleKernel step (v-step a) := by
  rw [discountedSimpleKernel, (simpleWindingEndpoint_discount_summable step v).tsum_eq_zero_add]
  have term (n : ℕ) :
      (64/71 : ℝ)^(n+1) * simpleWindingEndpoint step (n+1) v =
        (8/71 : ℝ) * ∑ a, (64/71 : ℝ)^n * simpleWindingEndpoint step n (v-step a) := by
    rw [simpleWindingEndpoint, pow_succ, ← Finset.mul_sum]
    ring
  simp_rw [term]
  rw [tsum_mul_left, Summable.tsum_finsetSum]
  · simp only [pow_zero, one_mul, simpleWindingEndpoint, discountedSimpleKernel, ← Finset.mul_sum]
    ring
  · exact fun a _ => simpleWindingEndpoint_discount_summable step (v-step a)

private theorem referenceEndpointTail_mem (step : WindingDirection → G) (a : WindingDirection)
    (v : G) : 0 ≤ referenceEndpointTail step a v ∧ referenceEndpointTail step a v ≤ 8 := by
  refine ⟨tsum_nonneg (endpointTailLayer_nonneg step a v), ?_⟩
  calc
    _ ≤ ∑' n : ℕ, (7/8 : ℝ)^n :=
      (endpointTailLayer_summable step a v).tsum_le_tsum (endpointTailLayer_le step a v)
        geometric_reference_summable
    _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private theorem nonbacktrackingReferenceKernel_mem (step : WindingDirection → G) (v : G) :
    0 ≤ nonbacktrackingReferenceKernel step v ∧ nonbacktrackingReferenceKernel step v ≤ 9 := by
  unfold nonbacktrackingReferenceKernel
  refine ⟨add_nonneg ?_ (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun a _ => (referenceEndpointTail_mem step a (v-step a)).1)), ?_⟩
  · show 0 ≤ endpointDelta v
    unfold endpointDelta
    split <;> norm_num
  calc
    _ ≤ 1 + (1/8 : ℝ) * ∑ _a : WindingDirection, (8 : ℝ) :=
      add_le_add (endpointDelta_le_one v)
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => (referenceEndpointTail_mem step a (v-step a)).2) (by norm_num))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, direction_card]; norm_num

private theorem discountedSimpleKernel_mem (step : WindingDirection → G) (v : G) :
    0 ≤ discountedSimpleKernel step v ∧ discountedSimpleKernel step v ≤ 9 := by
  refine ⟨mul_nonneg (by norm_num) (tsum_nonneg fun n =>
    mul_nonneg (by positivity) (simpleWindingEndpoint_mem step n v).1), ?_⟩
  calc
    _ ≤ (63/71 : ℝ) * ∑' n : ℕ, (64/71 : ℝ)^n := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (simpleWindingEndpoint_discount_summable step v).tsum_le_tsum
        (fun n => mul_le_of_le_one_right (by positivity) (simpleWindingEndpoint_mem step n v).2)
        simple_discount_summable
    _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- The nonbacktracking endpoint kernel is the geometrically discounted
simple-walk kernel. This applies both to the lattice and its torus quotients. -/
theorem nonbacktrackingReferenceKernel_eq_discounted_simple (step : WindingDirection → G)
    (reverse : ∀ a, step (reverseDirection a) = -step a) (v : G) :
    nonbacktrackingReferenceKernel step v =
      (63/71 : ℝ) * ∑' n, (64/71 : ℝ)^n * simpleWindingEndpoint step n v := by
  change nonbacktrackingReferenceKernel step v = discountedSimpleKernel step v
  let diff (z : G) := nonbacktrackingReferenceKernel step z - discountedSimpleKernel step z
  have residual (z : G) : diff z = (8/71 : ℝ) * ∑ a, diff (z-step a) := by
    unfold diff
    nth_rw 1 [nonbacktrackingReferenceKernel_resolvent step reverse z, discountedSimpleKernel_resolvent]
    rw [Finset.sum_sub_distrib]
    ring
  have bound (n : ℕ) (z : G) : |diff z| ≤ 9*(64/71 : ℝ)^n := by
    induction n generalizing z with
    | zero =>
      have A := nonbacktrackingReferenceKernel_mem step z
      have B := discountedSimpleKernel_mem step z
      rw [pow_zero, mul_one, abs_le]
      exact ⟨by dsimp [diff]; linarith only [A.1, B.2], by dsimp [diff]; linarith only [A.2, B.1]⟩
    | succ n ih =>
      rw [residual z, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8/71), pow_succ]
      calc
        _ ≤ (8/71 : ℝ) * ∑ a, |diff (z-step a)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ (8/71 : ℝ) * ∑ _a : WindingDirection, 9*(64/71 : ℝ)^n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ih (z-step a)) (by norm_num)
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, direction_card]
          push_cast
          ring
  have decay : Filter.Tendsto (fun n : ℕ => 9*(64/71 : ℝ)^n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 64/71) (by norm_num))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ge_of_tendsto' decay (fun n => bound n v)) (abs_nonneg _)))


open PaperA.Cubical.Grid PaperA.FK.Torus.IsingGeometry

private theorem torusWordEnd_eq_add_endpoint {L : ℕ} [NeZero L] (u : Vertex L)
    (w : List WindingDirection) :
    torusWordEnd u w = u + windingEndpoint torusWindingStep w := by
  induction w generalizing u with
  | nil => simp [torusWordEnd, windingEndpoint]
  | cons a w ih =>
    rw [torusWordEnd, ih]
    simp [windingEndpoint, add_assoc]

private theorem latticeEndpoint_eq_displacement (w : List WindingDirection) :
    windingEndpoint windingDirectionVector w = windingWordDisplacement w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have eq : windingEndpoint windingDirectionVector (a :: w) =
        windingDirectionVector a + windingEndpoint windingDirectionVector w := rfl
    rw [eq, ih]
    rfl

private theorem closed_torus_of_zero_lift (L : ℕ) [NeZero L] (w : List WindingDirection)
    (h : windingWordDisplacement w = 0) : torusWordEnd (0 : Vertex L) w = 0 := by
  funext i
  apply (ZMod.finEquiv L).injective
  rw [torusWordEnd_eq_lift, h]
  simp

private theorem torus_diagonal_layer_eq (L : ℕ) [NeZero L] (n : ℕ) :
    nonbacktrackingEndpointLayer (torusWindingStep (L := L)) 0 n =
      nonbacktrackingEndpointLayer windingDirectionVector 0 n +
        ∑ w ∈ (nonbacktrackingWordsOfLength n).filter
          (fun w => torusWordEnd (0 : Vertex L) w = 0 ∧ windingWordDisplacement w ≠ 0),
          (1/8 : ℝ)^w.length := by
  rw [nonbacktrackingEndpointLayer, nonbacktrackingEndpointLayer, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have move : torusWordEnd (0 : Vertex L) w = windingEndpoint torusWindingStep w := by
    rw [torusWordEnd_eq_add_endpoint, zero_add]
  unfold endpointReferenceWeight
  rw [latticeEndpoint_eq_displacement, ← move]
  by_cases lifted : windingWordDisplacement w = 0
  · have torus := closed_torus_of_zero_lift L w lifted
    simp [lifted, torus]
  · by_cases torus : torusWordEnd (0 : Vertex L) w = 0 <;> simp [lifted, torus]

/-- Comparison of the full torus and infinite-lattice diagonal series.
The additive correction uses only returning words with a nonzero lift. -/
theorem torus_reference_diagonal_le_lattice_add_wrap (L : ℕ) [NeZero L] :
    nonbacktrackingReferenceKernel (torusWindingStep (L := L)) 0 ≤
      nonbacktrackingReferenceKernel windingDirectionVector 0 + 8*(170/19)*(3/4 : ℝ)^L := by
  let torus := nonbacktrackingEndpointLayer (torusWindingStep (L := L)) 0
  let lattice := nonbacktrackingEndpointLayer windingDirectionVector 0
  let error : ℝ := 8*(170/19)*(3/4 : ℝ)^L
  have error_nonneg : 0 ≤ error := by dsimp [error]; positivity
  have torus_sum : Summable torus :=
    (summable_nat_add_iff 1).mp (nonbacktrackingEndpointLayer_succ_summable _ _)
  have lattice_sum : Summable lattice :=
    (summable_nat_add_iff 1).mp (nonbacktrackingEndpointLayer_succ_summable _ _)
  rw [nonbacktrackingReferenceKernel_eq_tsum, nonbacktrackingReferenceKernel_eq_tsum]
  refine le_of_tendsto_of_tendsto' torus_sum.hasSum.tendsto_sum_nat
    (lattice_sum.hasSum.tendsto_sum_nat.add tendsto_const_nhds) ?_
  intro N
  change (∑ n ∈ Finset.range N, torus n) ≤ (∑ n ∈ Finset.range N, lattice n) + error
  rcases N with (_ | _ | N)
  · simpa using error_nonneg
  · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, torus, lattice, nonbacktrackingEndpointLayer_zero, endpointDelta, ite_true]
    exact le_add_of_nonneg_right error_nonneg
  · have torus_split : (∑ n ∈ Finset.range (N+1+1), torus n) =
        (∑ n ∈ Finset.range (N+1), torus (n+1)) + torus 0 := by rw [Finset.sum_range_succ']
    have lattice_split : (∑ n ∈ Finset.range (N+1+1), lattice n) =
        (∑ n ∈ Finset.range (N+1), lattice (n+1)) + lattice 0 := by rw [Finset.sum_range_succ']
    rw [torus_split, lattice_split]
    simp only [torus, lattice, nonbacktrackingEndpointLayer_zero, endpointDelta, ite_true]
    simp_rw [torus_diagonal_layer_eq]
    rw [Finset.sum_add_distrib]
    have wrap := torus_wrapping_return_partial_le L (0 : Vertex L) N
    dsimp [error]
    linarith only [wrap]


private theorem reference_kernel_equivariant (step : WindingDirection → G)
    (reverse : ∀ a, step (reverseDirection a) = -step a) (f : G ≃+ G)
    (perm : Equiv.Perm WindingDirection) (maps : ∀ a, f (step a) = step (perm a)) (v : G) :
    nonbacktrackingReferenceKernel step (f v) = nonbacktrackingReferenceKernel step v := by
  have move (n : ℕ) (z : G) : simpleWindingEndpoint step n (f z) = simpleWindingEndpoint step n z := by
    induction n generalizing z with
    | zero => simp [simpleWindingEndpoint, endpointDelta]
    | succ n ih =>
      rw [simpleWindingEndpoint, simpleWindingEndpoint]
      congr 1
      calc
        _ = ∑ a, simpleWindingEndpoint step n (f z-step (perm a)) := (Equiv.sum_comp perm _).symm
        _ = _ := Finset.sum_congr rfl fun a _ => by rw [← maps, ← map_sub f, ih]
  rw [nonbacktrackingReferenceKernel_eq_discounted_simple step reverse,
    nonbacktrackingReferenceKernel_eq_discounted_simple step reverse]
  simp_rw [move]

private def torusCoordinatePerm (L : ℕ) [NeZero L] (perm : Equiv.Perm Axis) :
    Vertex L ≃+ Vertex L where
  toFun v i := v (perm.symm i)
  invFun v i := v (perm i)
  left_inv v := funext fun _ => congrArg v (perm.symm_apply_apply _)
  right_inv v := funext fun _ => congrArg v (perm.apply_symm_apply _)
  map_add' _ _ := rfl

private theorem torusStep_coordinate_perm (L : ℕ) [NeZero L] (perm : Equiv.Perm Axis)
    (a : WindingDirection) :
    torusCoordinatePerm L perm (torusWindingStep a) =
      torusWindingStep ((perm.prodCongr (Equiv.refl Bool)) a) := by
  funext i
  have eq : perm.symm i = a.1 ↔ i = perm a.1 := by
    constructor
    · intro h
      simpa using congrArg perm h
    · intro h
      simpa using congrArg perm.symm h
  change (if perm.symm i = a.1 then signedUnit a.2 else 0) =
    (if i = perm a.1 then signedUnit a.2 else 0)
  simp only [eq]

private theorem torus_reference_neighbors_equal (L : ℕ) [NeZero L] (a b : WindingDirection) :
    nonbacktrackingReferenceKernel torusWindingStep (torusWindingStep (L := L) a) =
      nonbacktrackingReferenceKernel torusWindingStep (torusWindingStep (L := L) b) := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  let perm := Equiv.swap i j
  have permuted : nonbacktrackingReferenceKernel torusWindingStep (torusWindingStep (L := L) (j,p)) =
      nonbacktrackingReferenceKernel torusWindingStep (torusWindingStep (L := L) (i,p)) := by
    have h := reference_kernel_equivariant torusWindingStep torusWindingStep_reverse
      (torusCoordinatePerm L perm) (perm.prodCongr (Equiv.refl Bool))
      (torusStep_coordinate_perm L perm) (torusWindingStep (i,p))
    simpa [torusStep_coordinate_perm, perm] using h
  rw [← permuted]
  by_cases same : p = q
  · rw [same]
  have opposite : (j, q) = reverseDirection (j, p) := by cases p <;> cases q <;> simp_all [reverseDirection]
  rw [opposite]
  let turn : Equiv.Perm WindingDirection :=
    (show Function.Involutive reverseDirection from reverseDirection_reverse).toPerm reverseDirection
  have h := reference_kernel_equivariant torusWindingStep torusWindingStep_reverse
    (AddEquiv.neg (Vertex L)) turn (fun a => (torusWindingStep_reverse a).symm)
    (torusWindingStep (j,p))
  simpa only [torusWindingStep_reverse, AddEquiv.neg_apply] using h.symm

/-- At the reference activity the torus nearest-neighbor and diagonal
kernels differ by the exact factor from the insertion estimate. -/
theorem torus_reference_neighbor_sub_activity (L : ℕ) [NeZero L] (a : WindingDirection) :
    nonbacktrackingReferenceKernel torusWindingStep (torusWindingStep (L := L) a) - 1/8 =
      (71/64 : ℝ) * (nonbacktrackingReferenceKernel (torusWindingStep (L := L)) 0 - 1) := by
  have h := nonbacktrackingReferenceKernel_resolvent (torusWindingStep (L := L))
    torusWindingStep_reverse 0
  simp only [endpointDelta, ite_true, zero_sub, ← torusWindingStep_reverse] at h
  have sum : (∑ b, nonbacktrackingReferenceKernel torusWindingStep
      (torusWindingStep (L := L) (reverseDirection b))) =
      ∑ _b : WindingDirection, nonbacktrackingReferenceKernel torusWindingStep
        (torusWindingStep (L := L) a) := by
    exact Finset.sum_congr rfl fun b _ => torus_reference_neighbors_equal L (reverseDirection b) a
  rw [sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, direction_card] at h
  norm_num at h
  linarith only [h]

open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Ising.Torus

private theorem torus_bond_step {L : ℕ} [NeZero L] (hL : 5 ≤ L) (e : Bond L) :
    ∃ a : WindingDirection, (graph L).src e + torusWindingStep a = (graph L).dst e := by
  let i := e.val.axis
  let u := (bondAnchor e).2
  have anchored := anchoredBond_ends hL i u
  rw [bondOfAnchor_bondAnchor hL e] at anchored
  have forward : forwardVertex i u = u + torusWindingStep (i, true) := by
    funext j
    by_cases h : j = i <;> simp [forwardVertex, torusWindingStep, signedUnit, h]
  rw [forward] at anchored
  rcases anchored with ⟨left, right⟩ | ⟨left, right⟩
  · exact ⟨(i,true), by rw [left, right]⟩
  · refine ⟨reverseDirection (i,true), ?_⟩
    rw [left, right, torusWindingStep_reverse, add_neg_cancel_right]

private theorem detour_length_chain_and_end {L : ℕ} [NeZero L] (e : Bond L)
    (w : List WindingDirection) (hw : w ∈ torusReferenceDetours e) :
    3 ≤ w.length ∧ w.length ≤ Fintype.card (Bond L) ∧
      w.IsChain nonbacktrackingRelation ∧ torusWordEnd ((graph L).src e) w = (graph L).dst e := by
  obtain ⟨in_union, chain, last⟩ := Finset.mem_filter.mp hw
  obtain ⟨n, in_range, in_words⟩ := Finset.mem_biUnion.mp in_union
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp in_words
  simpa only [List.length_ofFn] using ⟨(Finset.mem_Icc.mp in_range).1,
    (Finset.mem_Icc.mp in_range).2, chain, last⟩

private theorem torus_detour_le_reference_neighbor {L : ℕ} [NeZero L]
    (e : Bond L) (a : WindingDirection) (step : (graph L).src e + torusWindingStep a = (graph L).dst e) :
    torusReferenceDetourWeight e ≤ (1/8 : ℝ) *
      (nonbacktrackingReferenceKernel torusWindingStep (torusWindingStep (L := L) a) - 1/8) := by
  let v : Vertex L := torusWindingStep a
  let mass := endpointReferenceWeight torusWindingStep v
  let cap := Finset.range (Fintype.card (Bond L)+2)
  let words := cap.biUnion nonbacktrackingWordsOfLength
  let good := torusReferenceDetours e
  have short : [a] ∉ good := by
    intro h
    have := (detour_length_chain_and_end e [a] h).1
    simp at this
  have inside : insert [a] good ⊆ words := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_range.mpr (by omega),
        (mem_nonbacktrackingWordsOfLength 1 [a]).mpr (by simp)⟩
    · obtain ⟨_, length, chain, _⟩ := detour_length_chain_and_end e w hw
      exact Finset.mem_biUnion.mpr
        ⟨w.length, Finset.mem_range.mpr (by omega),
          (mem_nonbacktrackingWordsOfLength _ w).mpr ⟨rfl,chain⟩⟩
  have one : mass [a] = (1/8 : ℝ) := by simp [mass, endpointReferenceWeight, windingEndpoint, v]
  have sum_mass : torusReferenceDetourWeight e = (1/8 : ℝ) * ∑ w ∈ good, mass w := by
    rw [torusReferenceDetourWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    have end_eq := (detour_length_chain_and_end e w hw).2.2.2
    rw [torusWordEnd_eq_add_endpoint, ← step] at end_eq
    simp [mass, endpointReferenceWeight, v, add_left_cancel end_eq, pow_succ, mul_comm]
  have bounded : (1/8 : ℝ) + ∑ w ∈ good, mass w ≤
      nonbacktrackingReferenceKernel torusWindingStep v := calc
    _ = ∑ w ∈ insert [a] good, mass w := by rw [Finset.sum_insert short, one]
    _ ≤ ∑ w ∈ words, mass w :=
      Finset.sum_le_sum_of_subset_of_nonneg inside fun w _ _ => endpointReferenceWeight_nonneg _ _ w
    _ = ∑ n ∈ cap, nonbacktrackingEndpointLayer torusWindingStep v n := by
      unfold words
      rw [Finset.sum_biUnion]
      · rfl
      · intro n _ m _ ne
        apply Finset.disjoint_left.mpr
        intro w hn hm
        exact ne (((mem_nonbacktrackingWordsOfLength n w).mp hn).1.symm.trans
          ((mem_nonbacktrackingWordsOfLength m w).mp hm).1)
    _ ≤ _ := by
      rw [nonbacktrackingReferenceKernel_eq_tsum]
      have sums : Summable (nonbacktrackingEndpointLayer torusWindingStep v) :=
        (summable_nat_add_iff 1).mp (nonbacktrackingEndpointLayer_succ_summable _ _)
      exact sums.sum_le_tsum cap fun _ _ => Finset.sum_nonneg fun w _ =>
        endpointReferenceWeight_nonneg _ _ w
  rw [sum_mass]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [bounded]

/-- The diagonal budget in the infinite-lattice walk suffices for the
explicit constants in the uniform torus detour bound. -/
theorem torus_reference_detours_le_of_lattice_diagonal {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (e : Bond L) (diagonal : nonbacktrackingReferenceKernel windingDirectionVector 0 ≤ 74/71) :
    torusReferenceDetourWeight e ≤ 3/512 + (6035/608)*(3/4 : ℝ)^L := by
  obtain ⟨a, edge⟩ := torus_bond_step hL e
  have nearby := torus_detour_le_reference_neighbor e a edge
  rw [torus_reference_neighbor_sub_activity] at nearby
  have wrapping := torus_reference_diagonal_le_lattice_add_wrap L
  linarith only [nearby, wrapping, diagonal]

/-- The explicit even partition insertion estimate, reduced to the one
infinite-lattice diagonal bound at the reference activity. -/
theorem torus_even_insertion_explicit_of_lattice_diagonal {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (A : Finset (Bond L)) (e : Bond L) (absent : e ∉ A) {x : ℝ}
    (hx : 0 ≤ x) (hx8 : x ≤ 1/8)
    (diagonal : nonbacktrackingReferenceKernel windingDirectionVector 0 ≤ 74/71) :
    sourceSumOn (graph L) (fun _ => x) (insert e A) 0 /
        sourceSumOn (graph L) (fun _ => x) A 0 ≤
      1 + (8*x)^4 * (3/512 + (6035/608)*(3/4 : ℝ)^L) := by
  exact (torus_even_insertion_le_reference_detours hL A e absent hx hx8).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (torus_reference_detours_le_of_lattice_diagonal hL e diagonal) (by positivity)))

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdReferenceKernel

-- P1 SOURCE PaperA.DeepColdCyclePreimages block
/-
module

public import PaperA.IsingStaticSliceCoordinates
public import PaperA.RelayMarkSizes

/-! Bound the multiplicity of charged component insertion using the
transverse sites of a fixed longitudinal cut. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Relay.Exchange PaperA.Relay.Marked PaperA.Relay.Tube

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
private theorem transverse_site_card (i : Axis) : Fintype.card (SliceSite L i) = L^3 := by
  have axes : Fintype.card (TransverseAxis i) = 3 := by
    change Fintype.card {j : Axis // ¬ j = i} = 3
    rw [Fintype.card_subtype_compl]
    have singleton : Fintype.card {j : Axis // j = i} = 1 :=
      Fintype.card_unique
    rw [singleton]
    decide
  simp [SliceSite, Fintype.card_pi, axes]

/-- At most one whole charged component can use a given outgoing site
to cross a fixed cut. The maximum number of charged preimages of an
output chain is therefore the transverse volume. -/
theorem torus_axial_whole_components_card_le (hL : 5 ≤ L) (i : Axis) (k : Fin L)
    (S : Finset (Bond L)) (family : Finset (Finset (Bond L)))
    (admissible : ∀ C ∈ family, Whole (graph L) S C ∧
      (incident (graph L)).mulVecLin (edgeBits C) = 0 ∧ h (edgeBits C) i ≠ 0) :
    family.card ≤ L^3 := by
  have hits (C : ↥family) : ∃ e ∈ C.val, crossesLayer i k e := by
    obtain ⟨_, evenC, wind⟩ := admissible C.val C.property
    have flux : layerFlux i k C.val ≠ 0 := by
      rw [layerFlux_constant hL i C.val evenC k (-1), ← winding_eq_layerFlux hL]
      exact wind
    by_contra nobody
    push Not at nobody
    exact flux (Finset.sum_eq_zero fun e he => ite_eq_right (nobody e he))
  choose crossing present on_cut using hits
  let site (C : ↥family) : SliceSite L i := ((sliceVertexEquiv L i).symm (bondAnchor (crossing C)).2).2
  have inj : Function.Injective site := by
    intro C D same
    have anchorC := on_cut C
    have anchorD := on_cut D
    have coordinate :
        ((sliceVertexEquiv L i).symm (bondAnchor (crossing C)).2).1 =
          ((sliceVertexEquiv L i).symm (bondAnchor (crossing D)).2).1 :=
      anchorC.2.trans anchorD.2.symm
    have vertex : (bondAnchor (crossing C)).2 = (bondAnchor (crossing D)).2 :=
      (sliceVertexEquiv L i).symm.injective (Prod.ext coordinate same)
    have edge : crossing C = crossing D :=
      (bondAnchorEquiv hL).injective (Prod.ext (anchorC.1.trans anchorD.1.symm) vertex)
    apply Subtype.ext
    exact whole_eq_of_shared_edge (admissible C.val C.property).1 (admissible D.val D.property).1
      (present C) (edge.symm ▸ present D)
  simpa only [Fintype.card_coe, transverse_site_card] using Fintype.card_le_of_injective site inj

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdCyclePreimages

-- P1 SOURCE PaperA.DeepColdLatticeReturns block
/-
module

public import PaperA.DeepColdReferenceKernel
public import PaperA.DeepColdReturnMajorant
public import PaperA.DeepColdChargedCavity
public import PaperA.DeepColdCertificateAlgebra
import Mathlib.Data.Nat.Choose.Sum

/-! The simple random walk on the actual four-dimensional lattice splits
into two planar walks. In each plane the rotated coordinates are
independent one-dimensional walks. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical

private def coinWalk : ℕ → ℤ → ℝ
  | 0, z => endpointDelta z
  | n+1, z => (coinWalk n (z-1) + coinWalk n (z+1)) / 2

private def coordinateIndicator (z : ℤ) (i j : ℕ) : ℝ :=
  if z = (i : ℤ) - (j : ℤ) then 1 else 0

private theorem coinWalk_eq_choose (n : ℕ) (z : ℤ) :
    coinWalk n z =
      (1/2 : ℝ)^n * ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * coordinateIndicator z k (n-k) := by
  induction n generalizing z with
  | zero => simp [coinWalk, endpointDelta, coordinateIndicator]
  | succ n ih =>
    rw [coinWalk, ih, ih, Finset.sum_choose_succ_mul (coordinateIndicator z), pow_succ]
    have minus : (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * coordinateIndicator (z-1) k (n-k)) =
        ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * coordinateIndicator z (k+1) (n-k) := by
      apply Finset.sum_congr rfl
      intro k _
      have same : z-1 = (k : ℤ)-(n-k : ℕ) ↔ z = ((k+1 : ℕ) : ℤ)-(n-k : ℕ) := by
        push_cast
        omega
      simp only [coordinateIndicator, same]
    have plus : (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * coordinateIndicator (z+1) k (n-k)) =
        ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * coordinateIndicator z k (n+1-k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have index : n+1-k = n-k+1 := by have := Finset.mem_range.mp hk; omega
      have same : z+1 = (k : ℤ)-(n-k : ℕ) ↔ z = (k : ℤ)-(n+1-k : ℕ) := by
        rw [index]
        push_cast
        omega
      simp only [coordinateIndicator, same]
    rw [minus, plus]
    ring

private theorem coinWalk_zero_even (n : ℕ) :
    coinWalk (2*n) 0 = (1/2 : ℝ)^(2*n) * (Nat.centralBinom n : ℝ) := by
  rw [coinWalk_eq_choose, Nat.centralBinom]
  congr 1
  rw [Finset.sum_eq_single n]
  · have eq : 2*n-n = n := by omega
    simp [coordinateIndicator, eq]
  · intro k hk ne
    have le : k ≤ 2*n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have not_equal : (0 : ℤ) ≠ (k : ℤ) - (2*n-k : ℕ) := by omega
    simp [coordinateIndicator, not_equal]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

private theorem coinWalk_zero_odd (n : ℕ) : coinWalk (2*n+1) 0 = 0 := by
  rw [coinWalk_eq_choose]
  have no_returns :
      (∑ k ∈ Finset.range (2*n+1+1), ((2*n+1).choose k : ℝ) * coordinateIndicator 0 k (2*n+1-k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have le : k ≤ 2*n+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have not_equal : (0 : ℤ) ≠ (k : ℤ) - (2*n+1-k : ℕ) := by omega
    simp [coordinateIndicator, not_equal]
  rw [no_returns, mul_zero]

def planarWalk : ℕ → ℤ × ℤ → ℝ
  | 0, v => endpointDelta v
  | n+1, (x,y) =>
    (planarWalk n (x-1,y) + planarWalk n (x+1,y) +
      planarWalk n (x,y-1) + planarWalk n (x,y+1)) / 4

private theorem planarWalk_rotated (n : ℕ) (x y : ℤ) :
    planarWalk n (x,y) = coinWalk n (x+y) * coinWalk n (x-y) := by
  induction n generalizing x y with
  | zero =>
    have zero : ((x,y) : ℤ × ℤ) = 0 ↔ x+y=0 ∧ x-y=0 := by
      simp only [Prod.zero_eq_mk, Prod.mk.injEq]
      omega
    by_cases first : x+y=0 <;> by_cases second : x-y=0 <;>
      simp [planarWalk, coinWalk, endpointDelta, zero, first, second]
  | succ n ih =>
    rw [planarWalk, coinWalk, coinWalk]
    simp_rw [ih]
    rw [show x - 1 + y = x+y-1 by omega, show x - 1 - y = x-y-1 by omega,
      show x + 1 + y = x+y+1 by omega, show x + 1 - y = x-y+1 by omega,
      show x + (y-1) = x+y-1 by omega, show x - (y-1) = x-y+1 by omega,
      show x + (y+1) = x+y+1 by omega, show x - (y+1) = x-y-1 by omega]
    ring

private theorem planarWalk_zero_even (n : ℕ) :
    planarWalk (2*n) 0 = planarBinomialReturn n := by
  change planarWalk (2*n) (0,0) = _
  rw [planarWalk_rotated]
  simp only [add_zero, sub_zero, coinWalk_zero_even, planarBinomialReturn]
  have factor : ((1/2 : ℝ)^(2*n))^2 = ((16 : ℝ)^n)⁻¹ := by
    rw [← pow_mul, show 2*n*2 = 4*n by omega, pow_mul, ← inv_pow]
    norm_num
  simp only [div_eq_mul_inv, one_mul] at factor ⊢
  rw [← factor]
  ring

private theorem planarWalk_zero_odd (n : ℕ) : planarWalk (2*n+1) 0 = 0 := by
  change planarWalk (2*n+1) (0,0) = _
  simp [planarWalk_rotated, coinWalk_zero_odd]

private def blendPlanes (n : ℕ) (v w : ℤ × ℤ) : ℝ :=
  (1/2 : ℝ)^n * ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
    (planarWalk k v * planarWalk (n-k) w)

private theorem blendPlanes_succ (n : ℕ) (v w : ℤ × ℤ) :
    blendPlanes (n+1) v w =
      (1/2 : ℝ) * ((1/2 : ℝ)^n * ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        (planarWalk (k+1) v * planarWalk (n-k) w)) +
      (1/2 : ℝ) * ((1/2 : ℝ)^n * ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        (planarWalk k v * planarWalk (n+1-k) w)) := by
  unfold blendPlanes
  rw [Finset.sum_choose_succ_mul (fun k j => planarWalk k v * planarWalk j w), pow_succ]
  ring

private theorem blendPlanes_step (n : ℕ) (x y z t : ℤ) :
    blendPlanes (n+1) (x,y) (z,t) =
      (blendPlanes n (x-1,y) (z,t) + blendPlanes n (x+1,y) (z,t) +
        blendPlanes n (x,y-1) (z,t) + blendPlanes n (x,y+1) (z,t) +
        blendPlanes n (x,y) (z-1,t) + blendPlanes n (x,y) (z+1,t) +
        blendPlanes n (x,y) (z,t-1) + blendPlanes n (x,y) (z,t+1)) / 8 := by
  rw [blendPlanes_succ]
  unfold blendPlanes
  have move (k : ℕ) (hk : k ∈ Finset.range (n+1)) : n+1-k = (n-k)+1 := by
    have := Finset.mem_range.mp hk
    omega
  have term_left :
      (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        (planarWalk (k+1) (x,y) * planarWalk (n-k) (z,t))) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        (((planarWalk k (x-1,y) + planarWalk k (x+1,y) + planarWalk k (x,y-1) +
          planarWalk k (x,y+1))/4) * planarWalk (n-k) (z,t)) := by
    exact Finset.sum_congr rfl fun _ _ => by rw [planarWalk]
  have term_right :
      (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        (planarWalk k (x,y) * planarWalk (n+1-k) (z,t))) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        (planarWalk k (x,y) *
          ((planarWalk (n-k) (z-1,t) + planarWalk (n-k) (z+1,t) +
            planarWalk (n-k) (z,t-1) + planarWalk (n-k) (z,t+1))/4)) := by
    exact Finset.sum_congr rfl fun k hk => by rw [move k hk, planarWalk]
  rw [term_left, term_right]
  simp only [div_eq_mul_inv, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc]
  simp only [mul_comm (4⁻¹ : ℝ) (planarWalk _ _), ← mul_assoc, ← Finset.sum_mul]
  ring

private theorem fourDimensionalWalk_blend (n : ℕ) (v : Axis → ℤ) :
    simpleWindingEndpoint windingDirectionVector n v = blendPlanes n (v 0,v 1) (v 2,v 3) := by
  induction n generalizing v with
  | zero =>
    have all : v = 0 ↔ (v 0 = 0 ∧ v 1 = 0) ∧ v 2 = 0 ∧ v 3 = 0 := by
      constructor
      · intro h
        simp [h]
      · intro h
        funext i
        fin_cases i
        · exact h.1.1
        · exact h.1.2
        · exact h.2.1
        · exact h.2.2
    rw [simpleWindingEndpoint]
    simp only [blendPlanes, pow_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, planarWalk, endpointDelta, all,
      Prod.zero_eq_mk, Prod.mk.injEq]
    by_cases h : v 0 = 0 ∧ v 1 = 0 <;> by_cases j : v 2 = 0 ∧ v 3 = 0 <;> simp [h,j]
  | succ n ih =>
    rw [simpleWindingEndpoint, blendPlanes_step]
    simp_rw [ih]
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, Pi.sub_apply, windingDirectionVector,
      sub_neg_eq_add, add_assoc, add_comm]
    ring

/-- The probability of a four-dimensional return is the binomial
mixture of the two independent planar return probabilities. -/
theorem fourDimensionalWalk_return_eq_mixture (n : ℕ) :
    simpleWindingEndpoint windingDirectionVector n 0 =
      (1/2 : ℝ)^n * ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        (planarWalk k 0 * planarWalk (n-k) 0) := by
  rw [fourDimensionalWalk_blend]
  rfl

private theorem sum_range_split_at_even (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (2*n+1), f k) =
      (∑ k ∈ Finset.range (n+1), f (2*k)) + ∑ k ∈ Finset.range n, f (2*k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have grow : 2*(n+1)+1 = (2*n+1)+1+1 := by omega
    rw [grow, Finset.sum_range_succ f (2*n+1+1), Finset.sum_range_succ f (2*n+1), ih,
      Finset.sum_range_succ (fun k => f (2*k)) (n+1),
      Finset.sum_range_succ (fun k => f (2*k+1)) n]
    rw [show 2*n+1+1 = 2*(n+1) by omega]
    ring

private theorem fourDimensionalWalk_zero_even (n : ℕ) :
    simpleWindingEndpoint windingDirectionVector (2*n) 0 =
      (1/4 : ℝ)^n * ∑ k ∈ Finset.range (n+1), ((2*n).choose (2*k) : ℝ) *
        (planarBinomialReturn k * planarBinomialReturn (n-k)) := by
  rw [fourDimensionalWalk_return_eq_mixture]
  let f (k : ℕ) : ℝ := ((2*n).choose k : ℝ) * (planarWalk k 0 * planarWalk (2*n-k) 0)
  change (1/2 : ℝ)^(2*n) * (∑ k ∈ Finset.range (2*n+1), f k) = _
  rw [sum_range_split_at_even]
  have vanish : (∑ k ∈ Finset.range n, f (2*k+1)) = 0 := by
    exact Finset.sum_eq_zero fun k _ => by simp [f, planarWalk_zero_odd]
  rw [vanish, add_zero, pow_mul]
  have r : (1/2 : ℝ)^2 = 1/4 := by norm_num
  rw [r]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have sub : 2*n-2*k = 2*(n-k) := by omega
  simp only [f, sub, planarWalk_zero_even]

private theorem fourDimensionalWalk_zero_odd (n : ℕ) :
    simpleWindingEndpoint windingDirectionVector (2*n+1) 0 = 0 := by
  rw [fourDimensionalWalk_return_eq_mixture]
  suffices (∑ k ∈ Finset.range (2*n+1+1), ((2*n+1).choose k : ℝ) *
      (planarWalk k 0 * planarWalk (2*n+1-k) 0)) = 0 by rw [this, mul_zero]
  apply Finset.sum_eq_zero
  intro k hk
  have within : k ≤ 2*n+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rcases Nat.even_or_odd k with ⟨j, even⟩ | ⟨j, odd⟩
  · have eq : 2*n+1-k = 2*(n-j)+1 := by omega
    simp [eq, planarWalk_zero_odd]
  · rw [odd]
    simp [planarWalk_zero_odd]

private theorem sum_odd_choose (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), ((2*n+2).choose (2*k+1) : ℝ)) = 2^(2*n+1) := by
  calc
    _ = ∑ k ∈ Finset.range (n+1), (((2*n+1).choose (2*k) : ℝ) + ((2*n+1).choose (2*k+1) : ℝ)) := by
      exact Finset.sum_congr rfl fun k _ => by rw [Nat.choose_succ_succ, Nat.cast_add]
    _ = (∑ k ∈ Finset.range (2*n+1+1), ((2*n+1).choose k : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_range_succ (fun k => ((2*n+1).choose k : ℝ)) (2*n+1),
        sum_range_split_at_even, Finset.sum_range_succ (fun k => ((2*n+1).choose (2*k+1) : ℝ)) n]
      ring
    _ = _ := by exact_mod_cast Nat.sum_range_choose (2*n+1)

private theorem choose_even_denominator (n k : ℕ) (hk : k ≤ n) :
    ((2*n).choose (2*k) : ℝ) / ((2*(k : ℝ)+1)*(2*((n-k : ℕ) : ℝ)+1)) =
      ((2*n+2).choose (2*k+1) : ℝ) / ((2*(n : ℝ)+1)*(2*(n : ℝ)+2)) := by
  have first : (2*(n : ℝ)+1) * ((2*n).choose (2*k) : ℝ) =
      ((2*n+1).choose (2*k+1) : ℝ) * (2*(k : ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (2*n) (2*k)
  have last : ((2*n+1).choose (2*k+1) : ℝ) * (2*(n : ℝ)+2) =
      ((2*n+2).choose (2*k+1) : ℝ) * (2*((n-k : ℕ) : ℝ)+1) := by
    have eq : 2*n+1+1-(2*k+1) = 2*(n-k)+1 := by omega
    have h := Nat.choose_mul_succ_eq (2*n+1) (2*k+1)
    rw [eq] at h
    exact_mod_cast h
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination (2*(n : ℝ)+2)*first + (2*(k : ℝ)+1)*last

private theorem even_choose_weighted_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), ((2*n).choose (2*k) : ℝ) /
      ((2*(k : ℝ)+1)*(2*((n-k : ℕ) : ℝ)+1))) =
        (4 : ℝ)^n / (((n : ℝ)+1)*(2*(n : ℝ)+1)) := by
  calc
    _ = ∑ k ∈ Finset.range (n+1), ((2*n+2).choose (2*k+1) : ℝ) /
        ((2*(n : ℝ)+1)*(2*(n : ℝ)+2)) :=
      Finset.sum_congr rfl fun k hk => choose_even_denominator n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by
      rw [← Finset.sum_div, sum_odd_choose, pow_succ, pow_mul]
      norm_num
      have h1 : (n : ℝ)+1 ≠ 0 := by positivity
      have h2 : 2*(n : ℝ)+1 ≠ 0 := by positivity
      have h3 : 2*(n : ℝ)+2 ≠ 0 := by positivity
      field_simp [h1,h2,h3]

private def planarReturnBound (k : ℕ) : ℝ :=
  3/(4*(2*(k : ℝ)+1)) + (if k = 0 then 1/4 else 0)

private theorem plane_bound_nonneg (k : ℕ) : 0 ≤ planarReturnBound k := by
  unfold planarReturnBound
  split <;> positivity

private theorem planar_product_bound (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    planarBinomialReturn k * planarBinomialReturn (n-k) ≤
      (9/16 : ℝ)/((2*(k : ℝ)+1)*(2*((n-k : ℕ) : ℝ)+1)) +
        (if k=0 then (3/16 : ℝ)/(2*(n : ℝ)+1) else 0) +
        (if k=n then (3/16 : ℝ)/(2*(n : ℝ)+1) else 0) := by
  have bound : planarBinomialReturn k * planarBinomialReturn (n-k) ≤
      planarReturnBound k * planarReturnBound (n-k) :=
    mul_le_mul (planar_binomial_return_majorant k).2 (planar_binomial_return_majorant (n-k)).2
      (by unfold planarBinomialReturn; positivity) (plane_bound_nonneg k)
  apply bound.trans_eq
  have nn : n ≠ 0 := hn.ne'
  by_cases zero : k=0
  · subst k
    simp [planarReturnBound, nn, Ne.symm nn]
    field_simp
    ring
  by_cases edge : k=n
  · subst k
    simp [planarReturnBound, nn]
    field_simp
    ring
  have inner : n-k ≠ 0 := by omega
  simp only [planarReturnBound, zero, edge, inner, ite_false, add_zero]
  have pos₁ : 2*(k : ℝ)+1 ≠ 0 := by positivity
  have pos₂ : 2*((n-k : ℕ) : ℝ)+1 ≠ 0 := by positivity
  field_simp [pos₁,pos₂]
  ring

/-- Pointwise upper bound for the actual four-dimensional simple walk,
at each positive even return time. -/
theorem fourDimensionalWalk_positive_even_return_le (n : ℕ) (hn : 0 < n) :
    simpleWindingEndpoint windingDirectionVector (2*n) 0 ≤
      (9/16 : ℝ) / (((n : ℝ)+1)*(2*(n : ℝ)+1)) +
        (3/8 : ℝ) / ((2*(n : ℝ)+1)*4^n) := by
  rw [fourDimensionalWalk_zero_even]
  let d : ℝ := (3/16)/(2*(n : ℝ)+1)
  let c (k : ℕ) : ℝ := ((2*n).choose (2*k) : ℝ)
  let main (k : ℕ) : ℝ := (9/16)/((2*(k : ℝ)+1)*(2*((n-k : ℕ) : ℝ)+1))
  have ends_left : (∑ k ∈ Finset.range (n+1), c k * (if k=0 then d else 0)) = d := by
    rw [Finset.sum_eq_single 0]
    · simp [c]
    · intro k _ h
      simp [h]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  have ends_right : (∑ k ∈ Finset.range (n+1), c k * (if k=n then d else 0)) = d := by
    rw [Finset.sum_eq_single n]
    · simp [c]
    · intro k _ h
      simp [h]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  have cross : (∑ k ∈ Finset.range (n+1), c k * main k) =
      (9/16 : ℝ) * ((4 : ℝ)^n / (((n : ℝ)+1)*(2*(n : ℝ)+1))) := by
    rw [← even_choose_weighted_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold c main
    simp only [div_eq_mul_inv]
    ring
  calc
    _ ≤ (1/4 : ℝ)^n * ∑ k ∈ Finset.range (n+1), c k *
        (main k + (if k=0 then d else 0) + (if k=n then d else 0)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (planar_product_bound n k hn (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
        (Nat.cast_nonneg _)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ends_left, ends_right, cross, d]
      have inv : (1/4 : ℝ)^n = ((4 : ℝ)^n)⁻¹ := by rw [← inv_pow, one_div]
      rw [inv]
      have pow_pos' : (4 : ℝ)^n ≠ 0 := by positivity
      have n1 : (n : ℝ)+1 ≠ 0 := by positivity
      have n2 : 2*(n : ℝ)+1 ≠ 0 := by positivity
      field_simp [pow_pos', n1, n2]
      ring

/-- The diagonal bound for the actual nonbacktracking walk on ℤ⁴. -/
theorem lattice_nonbacktracking_reference_diagonal_lt :
    nonbacktrackingReferenceKernel windingDirectionVector 0 < 74/71 := by
  let f (n : ℕ) := (64/71 : ℝ)^n * simpleWindingEndpoint windingDirectionVector n 0
  have sum : Summable f := simpleWindingEndpoint_discount_summable _ _
  have sub_sum : Summable (fun n => f (2*(n+1))) :=
    sum.comp_injective (fun _ _ h => by omega)
  have f0 : f 0 = 1 := by simp [f, simpleWindingEndpoint, endpointDelta]
  have even : HasSum (fun n => f (2*n)) (1 + ∑' n, f (2*(n+1))) := by
    have h : HasSum (fun n => f (2*n)) (f (2*0) + ∑' n, f (2*(n+1))) :=
      sub_sum.hasSum.zero_add
    simpa [f0] using h
  have odd_zero : (fun n => f (2*n+1)) = fun _ => 0 :=
    funext fun n => by simp [f, fourDimensionalWalk_zero_odd]
  have odd : HasSum (fun n => f (2*n+1)) 0 := by rw [odd_zero]; exact hasSum_zero
  have hs : (∑' n, f n) = 1 + ∑' n, f (2*(n+1)) := by
    simpa only [add_zero] using (even.even_add_odd odd).tsum_eq
  rw [nonbacktrackingReferenceKernel_eq_discounted_simple _ windingDirectionVector_reverse]
  change (63/71 : ℝ) * (∑' n, f n) < _
  rw [hs]
  exact deepCold_infinite_diagonal_of_return_majorant
    (fun n => simpleWindingEndpoint windingDirectionVector (2*(n+1)) 0)
    (fun n => (simpleWindingEndpoint_mem _ _ _).1)
    (fun n => by
      have h := fourDimensionalWalk_positive_even_return_le (n+1) (by omega)
      push_cast at h
      convert h using 1
      ring)

open PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Relay.Current

/-- The uniform inflation factor of Appendix J at finite size. -/
def deepColdInsertionFactor (L : ℕ) (x : ℝ) : ℝ :=
  1 + (8*x)^4 * (3/512 + (6035/608)*(3/4 : ℝ)^L)

/-- The explicit insertion inequality for every torus subgraph missing
the inserted bond, including those encountered in a cavity fill. -/
theorem torus_deepCold_even_insertion {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (A : Finset (Bond L)) (e : Bond L) (absent : e ∉ A) {x : ℝ}
    (hx : 0 ≤ x) (hx8 : x ≤ 1/8) :
    sourceSumOn (graph L) (fun _ => x) (insert e A) 0 /
        sourceSumOn (graph L) (fun _ => x) A 0 ≤ deepColdInsertionFactor L x :=
  torus_even_insertion_explicit_of_lattice_diagonal hL A e absent hx hx8
    lattice_nonbacktracking_reference_diagonal_lt.le

/-- The charged-cavity estimate with the exact torus factor and a single
loss of sixteen for any finite deleted set. -/
theorem torus_deepCold_null_cavity {L : ℕ} [NeZero L] (hL : 5 ≤ L) {x : ℝ}
    (hx : 0 ≤ x) (hx8 : x ≤ 1/8) (W : Bits (Bond L) →ₗ[Bit] Bits (Fin 4))
    (D : Finset (Bond L)) :
    1 / (16 * deepColdInsertionFactor L x ^ D.card) ≤
      nullPartition (graph L) (deletedBondActivity D (fun _ => x)) W /
        nullPartition (graph L) (fun _ => x) W := by
  have factor : 0 < deepColdInsertionFactor L x := by
    unfold deepColdInsertionFactor
    positivity
  have insertion (A : Finset (Bond L)) (e : Bond L) (absent : e ∉ A) :
      sourceSumOn (graph L) (fun _ => x)
          (let _ : DecidableEq (Bond L) := Classical.decEq _; insert e A) 0 /
        sourceSumOn (graph L) (fun _ => x) A 0 ≤ deepColdInsertionFactor L x := by
    have same : (let _ : DecidableEq (Bond L) := Classical.decEq _; insert e A) = insert e A := by
      ext f
      simp only [Finset.mem_insert]
    rw [same]
    exact torus_deepCold_even_insertion hL A e absent hx hx8
  exact nullPartition_deletion_ratio_ge (graph L) (fun _ => x)
    (fun _ => ⟨hx, hx8.trans (by norm_num)⟩) W factor insertion D


open Filter

theorem tendsto_deepColdInsertionFactor (x : ℝ) :
    Tendsto (fun L : ℕ => deepColdInsertionFactor L x) atTop (nhds (deepColdInsertionLimit x)) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3/4)
    (by norm_num : (3/4 : ℝ) < 1)
  have lim : Tendsto (fun L : ℕ => deepColdInsertionFactor L x) atTop
      (nhds (1 + (8*x)^4 * (3/512 + (6035/608)*0))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.add (tendsto_const_nhds.mul decay)))
  have value : 1 + (8*x)^4 * (3/512 + (6035/608)*0) = deepColdInsertionLimit x := by
    unfold deepColdInsertionLimit
    ring
  rwa [value] at lim

/-- The activity seen by a cycle converges to the activity in the
static upper certificate. -/
theorem tendsto_deepColdEffectiveActivityOnTorus (x : ℝ) :
    Tendsto (fun L : ℕ => x/(deepColdInsertionFactor L x)^7) atTop
      (nhds (deepColdEffectiveActivity x)) := by
  have denom : (deepColdInsertionLimit x)^7 ≠ 0 := by
    unfold deepColdInsertionLimit
    positivity
  exact tendsto_const_nhds.div ((tendsto_deepColdInsertionFactor x).pow 7) denom


end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdLatticeReturns

-- P1 SOURCE PaperA.DeepColdCavityCutSize block
/-
module

public import PaperA.IsingTorusPaths
public import PaperA.IsingStaticWholeComponents
public import PaperA.IsingStaticTorusWalkDistance

/-! The cavity of an even edge set costs at most seven ambient
bonds per occupied bond. The count uses both endpoints of each
occupied edge and applies to the actual torus, including seam bonds. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Ising.Torus PaperA.Relay.Exchange PaperA.Relay.Marked PaperA.Relay.Tube

variable {V E : Type*} [Fintype V] [Fintype E]

private def markedVertexFinset (G : Graph V E) (C : Finset E) : Finset V :=
  Finset.univ.filter fun v => v ∈ markedVertices G C

omit [Fintype E] in
private theorem mem_markedVertexFinset (G : Graph V E) (C : Finset E) (v : V) :
    v ∈ markedVertexFinset G C ↔ v ∈ markedVertices G C := by simp [markedVertexFinset]

omit [Fintype V] in
private theorem mem_incidentEdges (G : Graph V E) (v : V) (e : E) :
    e ∈ incidentEdges G v ↔ G.src e = v ∨ G.dst e = v := by simp [incidentEdges]

omit [Fintype V] in
private theorem incidentInter_eq_filter (G : Graph V E) (C : Finset E) (v : V) :
    incidentEdges G v ∩ C = C.filter (fun e => G.src e = v ∨ G.dst e = v) := by
  ext e
  simp [mem_incidentEdges, and_comm]

omit [Fintype V] in
private theorem occupied_degree_bit (G : Graph V E) (loopless : ∀ e, G.src e ≠ G.dst e)
    (C : Finset E) (v : V) :
    ((incidentEdges G v ∩ C).card : Bit) = (incident G).mulVecLin (edgeBits C) v := by
  rw [incidentInter_eq_filter, ← Finset.sum_boole, incident_edgeBits_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases src : G.src e = v <;> by_cases dst : G.dst e = v
  · exact (loopless e (src.trans dst.symm)).elim
  · simp [src, dst, Ne.symm dst, incident]
  · simp [src, Ne.symm src, dst, incident]
  · simp [src, Ne.symm src, dst, Ne.symm dst, incident]

private theorem marked_vertex_has_two_edges (G : Graph V E) (loopless : ∀ e, G.src e ≠ G.dst e)
    (C : Finset E) (evenC : (incident G).mulVecLin (edgeBits C) = 0)
    (v : V) (marked : v ∈ markedVertexFinset G C) :
    2 ≤ (incidentEdges G v ∩ C).card := by
  obtain ⟨e, inC, hit⟩ := (mem_markedVertexFinset G C v).mp marked
  have positive : 0 < (incidentEdges G v ∩ C).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨(mem_incidentEdges G v e).mpr hit,inC⟩⟩
  have parity : ((incidentEdges G v ∩ C).card : Bit) = 0 := by
    rw [occupied_degree_bit G loopless, evenC]
    rfl
  have twice : (incidentEdges G v ∩ C).card % 2 = 0 := by
    simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val parity
  omega

private theorem total_marked_degree (G : Graph V E) (loopless : ∀ e, G.src e ≠ G.dst e)
    (C : Finset E) : (∑ v ∈ markedVertexFinset G C, (incidentEdges G v ∩ C).card) = 2*C.card := by
  have degree_count (v : V) : (incidentEdges G v ∩ C).card =
      ∑ e ∈ C, if G.src e = v ∨ G.dst e = v then (1 : ℕ) else 0 := by
    rw [incidentInter_eq_filter, Finset.sum_boole]
    rfl
  simp_rw [degree_count]
  rw [Finset.sum_comm]
  have ends (e : E) (he : e ∈ C) :
      ((markedVertexFinset G C).filter (fun v => G.src e = v ∨ G.dst e = v)) =
        {G.src e, G.dst e} := by
    have hs : G.src e ∈ markedVertexFinset G C :=
      (mem_markedVertexFinset G C _).mpr ⟨e,he,.inl rfl⟩
    have hd : G.dst e ∈ markedVertexFinset G C :=
      (mem_markedVertexFinset G C _).mpr ⟨e,he,.inr rfl⟩
    ext v
    constructor
    · intro hv
      rcases (Finset.mem_filter.mp hv).2 with eh | eh <;> simp [← eh]
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Finset.mem_filter.mpr ⟨hs,.inl rfl⟩
      · have : v = G.dst e := Finset.mem_singleton.mp hv
        subst v
        exact Finset.mem_filter.mpr ⟨hd,.inr rfl⟩
  calc
    _ = ∑ _e ∈ C, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_boole, ends e he, Finset.card_insert_of_notMem]
      · simp
      · simpa using loopless e
    _ = _ := by simp [Nat.mul_comm]

private theorem marked_vertices_card_le (G : Graph V E) (loopless : ∀ e, G.src e ≠ G.dst e)
    (C : Finset E) (evenC : (incident G).mulVecLin (edgeBits C) = 0) :
    (markedVertexFinset G C).card ≤ C.card := by
  have terms : 2*(markedVertexFinset G C).card ≤ 2*C.card := calc
    _ = ∑ _v ∈ markedVertexFinset G C, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ _ := (Finset.sum_le_sum fun v hv =>
      marked_vertex_has_two_edges G loopless C evenC v hv).trans_eq (total_marked_degree G loopless C)
  omega

omit [Fintype V] in
def cavityDeletedBonds (G : Graph V E) (C : Finset E) : Finset E :=
  Finset.univ \ cavity G C

private theorem cavity_cut_card_le (G : Graph V E) (loopless : ∀ e, G.src e ≠ G.dst e)
    (degree : ∀ v, (incidentEdges G v).card ≤ 8) (C : Finset E)
    (evenC : (incident G).mulVecLin (edgeBits C) = 0) :
    (cavityDeletedBonds G C).card ≤ 7*C.card := by
  let U := markedVertexFinset G C
  let D := cavityDeletedBonds G C
  have used : C ⊆ D := fun e he =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun outside =>
      (mem_cavity.mp outside) (.inl ⟨e,he,.inl rfl⟩)⟩
  have cover : D \ C ⊆ U.biUnion (fun v => incidentEdges G v \ C) := by
    intro e he
    have hD := Finset.mem_sdiff.mp he
    have touching : Hits G (markedVertices G C) e := by
      by_contra distant
      exact (Finset.mem_sdiff.mp hD.1).2 (mem_cavity.mpr distant)
    rcases touching with src | dst
    · exact Finset.mem_biUnion.mpr ⟨G.src e, (mem_markedVertexFinset G C _).mpr src,
        Finset.mem_sdiff.mpr ⟨(mem_incidentEdges G _ _).mpr (.inl rfl),hD.2⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨G.dst e, (mem_markedVertexFinset G C _).mpr dst,
        Finset.mem_sdiff.mpr ⟨(mem_incidentEdges G _ _).mpr (.inr rfl),hD.2⟩⟩
  have outside_degree (v : V) (hv : v ∈ U) : (incidentEdges G v \ C).card ≤ 6 := by
    have occupied := marked_vertex_has_two_edges G loopless C evenC v hv
    have total := Finset.card_sdiff_add_card_inter (incidentEdges G v) C
    have atMost := degree v
    omega
  have outside : (D\C).card ≤ U.card*6 :=
    (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul U _ _ outside_degree)
  have size := marked_vertices_card_le G loopless C evenC
  have total := Finset.card_sdiff_add_card_eq_card used
  change D.card ≤ 7*C.card
  change U.card ≤ C.card at size
  omega

variable {L : ℕ} [NeZero L]

private theorem torus_loopless (hL : 5 ≤ L) (e : Bond L) :
    (graph L).src e ≠ (graph L).dst e := by
  let i := e.val.axis
  let a := (bondAnchor e).2
  have ends := anchoredBond_ends hL i a
  rw [bondOfAnchor_bondAnchor hL e] at ends
  have separated : a ≠ forwardVertex i a := by
    intro eq
    have atI := congrFun eq i
    simp only [forwardVertex, Function.update_self] at atI
    exact one_ne_zero_torus hL (add_left_cancel (atI.symm.trans (add_zero _).symm))
  rcases ends with ⟨src,dst⟩ | ⟨src,dst⟩
  · rw [src,dst]
    exact separated
  · rw [src,dst]
    exact separated.symm

/-- Deleting all vertices of an even occupied support removes at most
seven times as many ambient edges as there are occupied edges. -/
theorem torus_even_cavity_cut_card_le (hL : 5 ≤ L) (C : Finset (Bond L))
    (evenC : (incident (graph L)).mulVecLin (edgeBits C) = 0) :
    (cavityDeletedBonds (graph L) C).card ≤ 7*C.card :=
  cavity_cut_card_le (graph L) (torus_loopless hL) (torus_degree_le_eight hL) C evenC

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdCavityCutSize

-- P1 SOURCE PaperA.DeepColdCycleAssembly block
/-
module

public import PaperA.DeepColdCyclePreimages
public import PaperA.DeepColdLatticeReturns
public import PaperA.DeepColdCavityCutSize
public import PaperA.RelayCavityFactorization
public import PaperA.IsingStaticAxialSymmetry

/-! Weighted insertion of one charged component. Summing over the
inserted component counts an output at most once per occupied transverse
site on the fixed axial cut. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising PaperA.Relay.Current PaperA.Relay.Exchange PaperA.Relay.Marked

variable {V E : Type*} [Fintype V] [Fintype E]

def HasWindingCharge (G : Graph V E) (W : Bits E →ₗ[Bit] Bits Axis) (b : Bits Axis)
    (A : Finset E) : Prop :=
  (incident G).mulVecLin (edgeBits A) = 0 ∧ W (edgeBits A) = b

private abbrev ChargedComponentSample (G : Graph V E) (W : Bits E →ₗ[Bit] Bits Axis)
    (b : Bits Axis) (C : Finset E) :=
  {A : Finset E // HasWindingCharge G W b A ∧ Whole G A C}

omit [Fintype E] in
private theorem singletonMarkUnion (C : Finset E) : markUnion ({C} : Finset (Finset E)) = C := by
  simp [markUnion]

omit [Fintype V] in
private theorem keeps_inserted_whole (G : Graph V E) {C B : Finset E}
    (whole : Whole G C C) (inside : B ⊆ cavity G C) : Whole G (unionEdges (C,B)) C := by
  have marks : HasMarks G {C} (markUnion {C}) := by
    intro D hD
    rw [Finset.mem_singleton.mp hD, singletonMarkUnion]
    exact whole
  have hd : B ⊆ cavity G (markUnion {C}) := by rwa [singletonMarkUnion]
  simpa only [singletonMarkUnion] using (add_background_keeps_marks marks hd)
    C (Finset.mem_singleton_self C)

omit [Fintype V] in
private theorem separate_background_in_cavity (G : Graph V E) {C A : Finset E}
    (whole : Whole G A C) : removeMark A C ⊆ cavity G C := by
  have marks : HasMarks G {C} A := by
    intro D hD
    rwa [Finset.mem_singleton.mp hD]
  simpa only [singletonMarkUnion] using delete_whole_in_cavity marks

private def chargedCavityEquiv (G : Graph V E) (W : Bits E →ₗ[Bit] Bits Axis)
    (b : Bits Axis) (C : Finset E) (charge : HasWindingCharge G W b C)
    (whole : Whole G C C) : CavitySample G W C ≃ ChargedComponentSample G W b C where
  toFun B := by
    refine ⟨unionEdges (C,B.val), ⟨?_, keeps_inserted_whole G whole B.property.2⟩⟩
    have parts := edgeBits_disjoint_union (cavity_disjoint_mark G B.property.2)
    exact ⟨by rw [parts, map_add, charge.1, B.property.1.1, add_zero],
      by rw [parts, map_add, charge.2, B.property.1.2, add_zero]⟩
  invFun A := by
    let B := removeMark A.val C
    have inside : B ⊆ cavity G C := separate_background_in_cavity G A.property.2
    have parts : edgeBits A.val = edgeBits C + edgeBits B := by
      calc
        _ = edgeBits (unionEdges (C,B)) := congrArg edgeBits (union_delete_mark A.property.2.subset).symm
        _ = _ := edgeBits_disjoint_union (cavity_disjoint_mark G inside)
    refine ⟨B, ⟨⟨?_,?_⟩,inside⟩⟩
    · have hA := A.property.1.1
      rw [parts, map_add, charge.1, zero_add] at hA
      exact hA
    · have hA := A.property.1.2
      rw [parts, map_add, charge.2] at hA
      exact add_left_cancel (hA.trans (add_zero b).symm)
  left_inv B := Subtype.ext (delete_mark_union (cavity_disjoint_mark G B.property.2))
  right_inv A := Subtype.ext (union_delete_mark A.property.2.subset)

omit [Fintype V] in
private theorem charged_mass_of_whole_component (G : Graph V E) (W : Bits E →ₗ[Bit] Bits Axis)
    (b : Bits Axis) (C : Finset E) (charge : HasWindingCharge G W b C)
    (whole : Whole G C C) (z : E → ℝ) :
    (∑ A : Finset E, if HasWindingCharge G W b A ∧ Whole G A C then sourceWeight z A else 0) =
      sourceWeight z C * nullPartition G (cavityActivity (cavity G C) z) W := by
  have partition :
      nullPartition G (cavityActivity (cavity G C) z) W =
        ∑ B : CavitySample G W C, sourceWeight z B.val := by
    unfold nullPartition
    simp_rw [nullPoint_cavity_eq_weight_ite]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun B => by simp) _
  rw [partition, Finset.mul_sum, ← Finset.sum_filter]
  have on_outputs : (∑ A ∈ Finset.univ.filter
      (fun A => HasWindingCharge G W b A ∧ Whole G A C), sourceWeight z A) =
      ∑ A : ChargedComponentSample G W b C, sourceWeight z A.val :=
    Finset.sum_subtype _ (fun A => by simp) _
  rw [on_outputs]
  rw [← Equiv.sum_comp (chargedCavityEquiv G W b C charge whole)
    (fun A : ChargedComponentSample G W b C => sourceWeight z A.val)]
  exact Finset.sum_congr rfl fun B _ => sourceWeight_adjoin_mark G z B.property.2

private theorem homogeneous_charged_partition (G : Graph V E) (W : Bits E →ₗ[Bit] Bits Axis)
    (w : ℝ) (b : Bits Axis) :
    classPartition G (fun _ => w) W b =
      ∑ A : Finset E, if HasWindingCharge G W b A then (Real.exp (-w))^A.card else 0 := by
  rw [homogeneous_classPartition_eq_sourceEventSum]
  unfold sourceEventSum HasWindingCharge
  apply Finset.sum_congr rfl
  intro A _
  by_cases evenA : (incident G).mulVecLin (edgeBits A) = 0 <;>
    by_cases hA : W (edgeBits A) = b <;> simp [evenA, hA, sourceWeight]

private theorem homogeneous_null_partition (G : Graph V E) (W : Bits E →ₗ[Bit] Bits Axis)
    (w : ℝ) :
    classPartition G (fun _ => w) W 0 = nullPartition G (fun _ => Real.exp (-w)) W := by
  rw [homogeneous_charged_partition]
  unfold nullPartition
  apply Finset.sum_congr rfl
  intro A _
  rw [nullPoint_eq_weight_ite]
  by_cases valid : HasWindingCharge G W 0 A
  · have also : NullSubgraph G W A := valid
    simp [valid, also, sourceWeight]
  · have also : ¬NullSubgraph G W A := valid
    simp [valid, also]

variable {L : ℕ} [NeZero L]

/-- Sum over all insertions of a member of the family into its compatible
zero-homology backgrounds. The weight upstairs is the actual axial
homology partition sum, with at most L^3 preimages per output. -/
theorem torus_axial_family_cavity_weight_le (hL : 5 ≤ L) (i : Axis) (w : ℝ)
    (family : Finset (Finset (Bond L)))
    (admissible : ∀ C ∈ family, Whole (graph L) C C ∧
      HasWindingCharge (graph L) h (Pi.single i (1 : Bit)) C) :
    (∑ C ∈ family, (Real.exp (-w))^C.card *
      nullPartition (graph L) (cavityActivity (cavity (graph L) C) (fun _ => Real.exp (-w))) h) ≤
      (L : ℝ)^3 * classPartition (graph L) (fun _ => w) h (Pi.single i (1 : Bit)) := by
  let G := graph L
  let x := Real.exp (-w)
  let b : Bits Axis := Pi.single i (1 : Bit)
  let good := HasWindingCharge G h b
  let item (A C : Finset (Bond L)) : ℝ := if good A ∧ Whole G A C then x^A.card else 0
  have count (A : Finset (Bond L)) : (family.filter (Whole G A)).card ≤ L^3 := by
    apply torus_axial_whole_components_card_le hL i 0 A
    intro C hC
    obtain ⟨inFamily, whole⟩ := Finset.mem_filter.mp hC
    have charge := (admissible C inFamily).2
    refine ⟨whole, charge.1, ?_⟩
    rw [charge.2]
    simp
  have assemble (C : Finset (Bond L)) (hC : C ∈ family) :
      x^C.card * nullPartition G (cavityActivity (cavity G C) (fun _ => x)) h =
        ∑ A : Finset (Bond L), item A C := by
    have eq := charged_mass_of_whole_component G h b C (admissible C hC).2
      (admissible C hC).1 (fun _ => x)
    simpa [item, good, sourceWeight] using eq.symm
  have output_bound (A : Finset (Bond L)) :
      (∑ C ∈ family, item A C) ≤ (L : ℝ)^3 * (if good A then x^A.card else 0) := by
    by_cases charged : good A
    · have n : ((family.filter (Whole G A)).card : ℝ) ≤ (L : ℝ)^3 := by exact_mod_cast count A
      simp only [item, charged, true_and, ite_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right n (by dsimp [x]; positivity)
    · simp [item, charged]
  change (∑ C ∈ family, x^C.card * nullPartition G (cavityActivity (cavity G C) (fun _ => x)) h) ≤
    (L : ℝ)^3 * classPartition G (fun _ => w) h b
  calc
    _ = ∑ C ∈ family, ∑ A : Finset (Bond L), item A C := Finset.sum_congr rfl assemble
    _ = ∑ A : Finset (Bond L), ∑ C ∈ family, item A C := Finset.sum_comm
    _ ≤ ∑ A : Finset (Bond L), (L : ℝ)^3 * (if good A then x^A.card else 0) :=
      Finset.sum_le_sum fun A _ => output_bound A
    _ = _ := by
      rw [← Finset.mul_sum, homogeneous_charged_partition]

/-- Any family of distinct connected even supports of one axial charge
gives a finite lower bound on the physical winding ratio. The activity
is reduced by the seven incident bonds paid per occupied bond. -/
theorem native_axial_winding_ratio_ge_cycle_family (hL : 5 ≤ L) (i : Axis) {w : ℝ}
    (cold : Real.exp (-w) ≤ 1/8) (family : Finset (Finset (Bond L)))
    (admissible : ∀ C ∈ family, Whole (graph L) C C ∧
      HasWindingCharge (graph L) h (Pi.single i (1 : Bit)) C) :
    (∑ C ∈ family, (Real.exp (-w) / (deepColdInsertionFactor L (Real.exp (-w)))^7)^C.card) /
      (16*(L : ℝ)^3) ≤ nativeWindingRatio (L := L) w i := by
  let G := graph L
  let x := Real.exp (-w)
  let ρ := deepColdInsertionFactor L x
  let b : Bits Axis := Pi.single i 1
  let Z0 := nullPartition G (fun _ => x) h
  let Zb := classPartition G (fun _ => w) h b
  let Zc (C : Finset (Bond L)) := nullPartition G (cavityActivity (cavity G C) (fun _ => x)) h
  have xpos : 0 < x := Real.exp_pos _
  have rho_one : 1 ≤ ρ := by
    exact le_add_of_nonneg_right (by positivity)
  have rho_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one rho_one
  have Z0pos : 0 < Z0 := nullPartition_pos G (fun _ => xpos.le) h
  have volume_pos : 0 < 16*(L : ℝ)^3 := by
    have Lpos : 0 < L := by omega
    positivity
  have charge_mass : (∑ C ∈ family, x^C.card * Zc C) ≤ (L : ℝ)^3 * Zb :=
    torus_axial_family_cavity_weight_le hL i w family admissible
  have pay_cut (C : Finset (Bond L)) (hC : C ∈ family) :
      (x/ρ^7)^C.card * Z0 ≤ 16 * (x^C.card * Zc C) := by
    let D := cavityDeletedBonds G C
    have size : D.card ≤ 7*C.card := torus_even_cavity_cut_card_le hL C (admissible C hC).2.1
    have masked : deletedBondActivity D (fun _ => x) = cavityActivity (cavity G C) (fun _ => x) := by
      funext e
      by_cases inside : e ∈ cavity G C <;> simp [deletedBondActivity, D, cavityDeletedBonds,
        cavityActivity, inside]
    have estimate := torus_deepCold_null_cavity hL xpos.le cold h D
    rw [masked] at estimate
    have paid : 1/(16*ρ^(7*C.card)) ≤ Zc C / Z0 :=
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rho_one size) (by norm_num))).trans estimate
    have raw := (le_div_iff₀ Z0pos).mp paid
    calc
      _ = (16*x^C.card) * ((1/(16*ρ^(7*C.card)))*Z0) := by
        rw [div_pow, ← pow_mul]
        have power_nonzero : ρ^(7*C.card) ≠ 0 := (pow_pos rho_pos _).ne'
        field_simp [power_nonzero]
      _ ≤ (16*x^C.card) * Zc C := mul_le_mul_of_nonneg_left raw (by positivity)
      _ = _ := by ring
  change (∑ C ∈ family, (x/ρ^7)^C.card) / (16*(L : ℝ)^3) ≤ nativeWindingRatio (L := L) w i
  have ratio : nativeWindingRatio (L := L) w i = Zb/Z0 := by
    rw [nativeWindingRatio, homogeneous_null_partition]
  rw [ratio]
  apply (div_le_div_iff₀ volume_pos Z0pos).mpr
  calc
    _ = ∑ C ∈ family, (x/ρ^7)^C.card * Z0 := Finset.sum_mul ..
    _ ≤ ∑ C ∈ family, 16 * (x^C.card * Zc C) := Finset.sum_le_sum pay_cut
    _ = 16 * ∑ C ∈ family, x^C.card * Zc C := (Finset.mul_sum ..).symm
    _ ≤ 16 * ((L : ℝ)^3 * Zb) := mul_le_mul_of_nonneg_left charge_mass (by norm_num)
    _ = _ := by ring


end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdCycleAssembly

-- P1 SOURCE PaperA.DeepColdTransverseReturns block
/-
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! A return count for independently chosen transverse paths. At even
length, reflecting the second half turns a return into a collision of
two endpoint displacements. At odd length a unit-weight zero step
can be fixed before applying the even bound. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical

variable {A G : Type*} [Fintype A] [AddCommGroup G]

def tupleDisplacement (step : A → G) {n : ℕ} (p : Fin n → A) : G :=
  ∑ j, step (p j)

def tupleWeight (weight : A → ℝ) {n : ℕ} (p : Fin n → A) : ℝ :=
  ∏ j, weight (p j)

def zeroDisplacementWeight (step : A → G) (weight : A → ℝ) (n : ℕ) : ℝ :=
  ∑ p : Fin n → A, if tupleDisplacement step p = 0 then tupleWeight weight p else 0

def tupleEndpointSupport (step : A → G) (n : ℕ) : Finset G :=
  Finset.univ.image (@tupleDisplacement A G _ step n)

private theorem mem_tupleEndpointSupport (step : A → G) (n : ℕ) (z : G) :
    z ∈ tupleEndpointSupport step n ↔ ∃ p : Fin n → A, tupleDisplacement step p = z := by
  simp [tupleEndpointSupport]

omit [Fintype A] in
private theorem tupleDisplacement_append (step : A → G) {n m : ℕ}
    (p : Fin n → A) (q : Fin m → A) :
    tupleDisplacement step (Fin.append p q) = tupleDisplacement step p + tupleDisplacement step q := by
  simp [tupleDisplacement, Fin.sum_univ_add]

omit [Fintype A] in
private theorem tupleWeight_append (weight : A → ℝ) {n m : ℕ}
    (p : Fin n → A) (q : Fin m → A) :
    tupleWeight weight (Fin.append p q) = tupleWeight weight p * tupleWeight weight q := by
  simp [tupleWeight, Fin.prod_univ_add]

omit [Fintype A] in
private theorem tupleWeight_nonneg (weight : A → ℝ) (nonneg : ∀ a, 0 ≤ weight a)
    {n : ℕ} (p : Fin n → A) : 0 ≤ tupleWeight weight p :=
  Finset.prod_nonneg fun j _ => nonneg (p j)

private theorem sum_tupleWeight (weight : A → ℝ) (n : ℕ) :
    (∑ p : Fin n → A, tupleWeight weight p) = (∑ a, weight a)^n := by
  induction n with
  | zero =>
    simp [tupleWeight]
  | succ n ih =>
    let cons := Fin.consEquiv (fun _ : Fin (n+1) => A)
    rw [← Equiv.sum_comp cons, Fintype.sum_prod_type, pow_succ']
    change (∑ a : A, ∑ p : Fin n → A, tupleWeight weight (Fin.cons a p)) =
      (∑ a, weight a) * (∑ a, weight a)^n
    simp only [tupleWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
    change (∑ a : A, weight a * ∑ p : Fin n → A, tupleWeight weight p) = _
    rw [ih, Finset.sum_mul]

private theorem zeroDisplacementWeight_even_eq_collision (step : A → G) (weight : A → ℝ)
    (reflection : Equiv.Perm A) (negates : ∀ a, step (reflection a) = -step a)
    (preserves : ∀ a, weight (reflection a) = weight a) (n : ℕ) :
    zeroDisplacementWeight step weight (n+n) =
      ∑ p : Fin n → A, ∑ q : Fin n → A, if tupleDisplacement step p = tupleDisplacement step q
        then tupleWeight weight p * tupleWeight weight q else 0 := by
  unfold zeroDisplacementWeight
  rw [← Equiv.sum_comp (Fin.appendEquiv n n), Fintype.sum_prod_type]
  change (∑ p : Fin n → A, ∑ q : Fin n → A,
    if tupleDisplacement step (Fin.append p q) = 0 then tupleWeight weight (Fin.append p q) else 0) = _
  let reflectTuple : Equiv.Perm (Fin n → A) := Equiv.piCongrRight (fun _ => reflection)
  simp_rw [tupleDisplacement_append, tupleWeight_append]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Equiv.sum_comp reflectTuple]
  apply Finset.sum_congr rfl
  intro q _
  have reflect_step : tupleDisplacement step (reflectTuple q) = -tupleDisplacement step q := by
    change (∑ j, step (reflection (q j))) = -(∑ j, step (q j))
    simp [negates]
  have reflect_weight : tupleWeight weight (reflectTuple q) = tupleWeight weight q := by
    change (∏ j, weight (reflection (q j))) = ∏ j, weight (q j)
    simp [preserves]
  simp [reflect_step, reflect_weight, sub_eq_add_neg, ← sub_eq_zero]

/-- At every even length, the weighted return times the number of
possible half-displacements bounds the full weight of all sequences. -/
theorem zeroDisplacementWeight_even_card_mul_ge (step : A → G) (weight : A → ℝ)
    (reflection : Equiv.Perm A) (negates : ∀ a, step (reflection a) = -step a)
    (preserves : ∀ a, weight (reflection a) = weight a) (n : ℕ) :
    (∑ a, weight a)^(n+n) ≤
      ((tupleEndpointSupport step n).card : ℝ) * zeroDisplacementWeight step weight (n+n) := by
  let T (p : Fin n → A) := tupleDisplacement step p
  let W (p : Fin n → A) := tupleWeight weight p
  let endpoints := tupleEndpointSupport step n
  let mass (z : G) := ∑ p ∈ Finset.univ.filter (fun p : Fin n → A => T p = z), W p
  have maps (p : Fin n → A) (_ : p ∈ Finset.univ) : T p ∈ endpoints :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have total : (∑ z ∈ endpoints, mass z) = ∑ p, W p :=
    Finset.sum_fiberwise_of_maps_to maps W
  have collision : zeroDisplacementWeight step weight (n+n) = ∑ z ∈ endpoints, (mass z)^2 := by
    rw [zeroDisplacementWeight_even_eq_collision step weight reflection negates preserves]
    calc
      _ = ∑ p, W p * mass (T p) := by
        apply Finset.sum_congr rfl
        intro p _
        unfold mass
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro q _
        change (if T p = T q then W p * W q else 0) = if T q = T p then W p * W q else 0
        by_cases same : T p = T q
        · rw [ite_eq_left same, ite_eq_left same.symm]
        · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
      _ = ∑ z ∈ endpoints, ∑ p ∈ Finset.univ.filter (fun p : Fin n → A => T p = z),
          W p * mass (T p) := (Finset.sum_fiberwise_of_maps_to maps _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        calc
          _ = ∑ p ∈ Finset.univ.filter (fun p : Fin n → A => T p = z), W p * mass z :=
            Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
          _ = _ := by rw [← Finset.sum_mul, sq]
  rw [collision, pow_add, ← sum_tupleWeight weight n, ← total, ← sq]
  exact sq_sum_le_card_mul_sum_sq

/-- Prepending a neutral unit-weight letter preserves the contribution
from every returning sequence of the shorter length. -/
theorem zeroDisplacementWeight_le_succ (step : A → G) (weight : A → ℝ)
    (nonneg : ∀ a, 0 ≤ weight a) (neutral : A)
    (neutral_step : step neutral = 0) (neutral_weight : weight neutral = 1) (n : ℕ) :
    zeroDisplacementWeight step weight n ≤ zeroDisplacementWeight step weight (n+1) := by
  let cons := Fin.consEquiv (fun _ : Fin (n+1) => A)
  unfold zeroDisplacementWeight
  rw [← Equiv.sum_comp cons, Fintype.sum_prod_type]
  change _ ≤ ∑ a : A, ∑ p : Fin n → A, if tupleDisplacement step (Fin.cons a p) = 0
    then tupleWeight weight (Fin.cons a p) else 0
  have one_term : (∑ p : Fin n → A, if tupleDisplacement step (Fin.cons neutral p) = 0
      then tupleWeight weight (Fin.cons neutral p) else 0) =
      ∑ p : Fin n → A, if tupleDisplacement step p = 0 then tupleWeight weight p else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    have d : tupleDisplacement step (Fin.cons neutral p) = tupleDisplacement step p := by
      simp [tupleDisplacement, Fin.sum_univ_succ, neutral_step]
    have w : tupleWeight weight (Fin.cons neutral p) = tupleWeight weight p := by
      simp [tupleWeight, Fin.prod_univ_succ, neutral_weight]
    by_cases h : tupleDisplacement step p = 0
    · simp [d, w, h]
    · simp [d, h]
  rw [← one_term]
  have weight_nonneg (a : A) : 0 ≤ ∑ p : Fin n → A,
      if tupleDisplacement step (Fin.cons a p) = 0 then tupleWeight weight (Fin.cons a p) else 0 := by
    exact Finset.sum_nonneg fun p _ => by
      split
      · exact tupleWeight_nonneg weight nonneg _
      · exact le_rfl
  exact Finset.single_le_sum (fun a _ => weight_nonneg a) (Finset.mem_univ neutral)

variable {J : Type*} [Fintype J]

/-- At each coordinate the half-displacement lies between -nK and nK,
so the number of possible displacements is bounded by the box volume. -/
theorem tupleEndpointSupport_card_le_box (step : A → J → ℤ) (n K : ℕ)
    (bounds : ∀ a j, -(K : ℤ) ≤ step a j ∧ step a j ≤ K) :
    (tupleEndpointSupport step n).card ≤ (2*(n*K)+1)^Fintype.card J := by
  let S := tupleEndpointSupport step n
  let B : ℤ := (n*K : ℕ)
  have interval (z : ↥S) (j : J) : -B ≤ z.val j ∧ z.val j ≤ B := by
    obtain ⟨p, eq⟩ := (mem_tupleEndpointSupport step n z.val).mp z.property
    rw [← eq, tupleDisplacement, Finset.sum_apply]
    constructor
    · calc
        -B = ∑ _k : Fin n, -(K : ℤ) := by simp [B]
        _ ≤ _ := Finset.sum_le_sum fun k _ => (bounds (p k) j).1
    · calc
        _ ≤ ∑ _k : Fin n, (K : ℤ) := Finset.sum_le_sum fun k _ => (bounds (p k) j).2
        _ = B := by simp [B]
  let boxPoint (z : ↥S) (j : J) : Fin (2*(n*K)+1) :=
    ⟨(z.val j+B).toNat, by have hb := (interval z j).2; dsimp [B] at hb ⊢; omega⟩
  have inj : Function.Injective boxPoint := by
    intro z z' eq
    apply Subtype.ext
    funext j
    have same := congrArg Fin.val (congrFun eq j)
    change (z.val j+B).toNat = (z'.val j+B).toNat at same
    have zl := (interval z j).1
    have zr := (interval z' j).1
    omega
  calc
    _ = Fintype.card ↥S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (J → Fin (2*(n*K)+1)) := Fintype.card_le_of_injective boxPoint inj
    _ = _ := by simp [Fintype.card_pi]

private theorem zeroDisplacementWeight_nonneg (step : A → G) (weight : A → ℝ)
    (nonneg : ∀ a, 0 ≤ weight a) (n : ℕ) :
    0 ≤ zeroDisplacementWeight step weight n := by
  unfold zeroDisplacementWeight
  exact Finset.sum_nonneg fun p _ => by
    split
    · exact tupleWeight_nonneg weight nonneg p
    · exact le_rfl

/-- Uniform return-weight estimate for all layer counts. In odd size the
unit-weight neutral path is prescribed in one layer. -/
theorem zeroDisplacementWeight_ge_box (step : A → J → ℤ) (weight : A → ℝ)
    (nonneg : ∀ a, 0 ≤ weight a)
    (reflection : Equiv.Perm A) (negates : ∀ a, step (reflection a) = -step a)
    (preserves : ∀ a, weight (reflection a) = weight a)
    (neutral : A) (neutral_step : step neutral = 0) (neutral_weight : weight neutral = 1)
    (n K : ℕ) (bounds : ∀ a j, -(K : ℤ) ≤ step a j ∧ step a j ≤ K) :
    (∑ a, weight a)^(n-1) / ((n*K+1 : ℕ) : ℝ)^Fintype.card J ≤
      zeroDisplacementWeight step weight n := by
  let g := ∑ a, weight a
  let volume (m : ℕ) := ((m*K+1 : ℕ) : ℝ)^Fintype.card J
  have g_one : 1 ≤ g := by
    rw [← neutral_weight]
    exact Finset.single_le_sum (fun a _ => nonneg a) (Finset.mem_univ neutral)
  have volume_pos (m : ℕ) : 0 < volume m := by dsimp [volume]; positivity
  have even (m : ℕ) : g^(m+m) / volume (m+m) ≤ zeroDisplacementWeight step weight (m+m) := by
    have support := tupleEndpointSupport_card_le_box step m K bounds
    have exponent : 2*(m*K) = (m+m)*K := by ring
    rw [exponent] at support
    have size : ((tupleEndpointSupport step m).card : ℝ) ≤ volume (m+m) := by
      dsimp [volume]
      exact_mod_cast support
    have raw := zeroDisplacementWeight_even_card_mul_ge step weight reflection negates preserves m
    apply (div_le_iff₀ (volume_pos _)).mpr
    exact raw.trans ((mul_le_mul_of_nonneg_right size
      (zeroDisplacementWeight_nonneg step weight nonneg _)).trans_eq (mul_comm _ _))
  change g^(n-1) / volume n ≤ zeroDisplacementWeight step weight n
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have eq : n = m+m := by omega
    rw [eq]
    exact (div_le_div_of_nonneg_right (pow_le_pow_right₀ g_one (Nat.sub_le _ _))
      (volume_pos _).le).trans (even m)
  · have eq : n = m+m+1 := by omega
    rw [eq, Nat.add_sub_cancel]
    have grow : volume (m+m) ≤ volume (m+m+1) := by
      dsimp [volume]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right K (Nat.le_succ (m+m))) 1
    exact (div_le_div_of_nonneg_left (pow_nonneg (zero_le_one.trans g_one) _) (volume_pos _) grow).trans
      ((even m).trans (zeroDisplacementWeight_le_succ step weight nonneg neutral neutral_step neutral_weight _))


end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdTransverseReturns

-- P1 SOURCE PaperA.DeepColdMonotoneWords block
/-
module

public import PaperA.DeepColdTransverseReturns
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.OfFn

/-! The finite alphabet of monotone transverse words. Each axis uses
one sign throughout the word. The return-count theorem applies to these
words with their actual integer displacements and activity weights. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical

abbrev TransverseLetter (J : Type*) := J × Bool

def OneSignPerAxis {J : Type*} (w : List (TransverseLetter J)) : Prop :=
  ∀ a ∈ w, ∀ b ∈ w, a.1 = b.1 → a.2 = b.2

variable {J : Type*} [Fintype J]

def transverseWordsOfLength (J : Type*) [Fintype J] (n : ℕ) :
    Finset (List (TransverseLetter J)) :=
  (Finset.univ : Finset (Fin n → TransverseLetter J)).image List.ofFn

private theorem mem_transverseWordsOfLength (n : ℕ) (w : List (TransverseLetter J)) :
    w ∈ transverseWordsOfLength J n ↔ w.length = n := by
  constructor
  · intro hm
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hm
    exact List.length_ofFn
  · intro len
    subst n
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

def monotoneTransverseWords (J : Type*) [Fintype J] (K : ℕ) : Finset (List (TransverseLetter J)) :=
  ((Finset.range (K+1)).biUnion (transverseWordsOfLength J)).filter OneSignPerAxis

theorem mem_monotoneTransverseWords (K : ℕ) (w : List (TransverseLetter J)) :
    w ∈ monotoneTransverseWords J K ↔ w.length ≤ K ∧ OneSignPerAxis w := by
  constructor
  · intro hw
    obtain ⟨lengths, signs⟩ := Finset.mem_filter.mp hw
    obtain ⟨n, within, word⟩ := Finset.mem_biUnion.mp lengths
    exact ⟨(mem_transverseWordsOfLength n w).mp word ▸ Nat.le_of_lt_succ (Finset.mem_range.mp within), signs⟩
  · rintro ⟨length, signs⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le length),
        (mem_transverseWordsOfLength w.length w).mpr rfl⟩, signs⟩

abbrev TransverseMonotoneWord (J : Type*) [Fintype J] (K : ℕ) :=
  ↥(monotoneTransverseWords J K)

def transverseWordStep {J : Type*} (a : TransverseLetter J) (j : J) : ℤ :=
  if j = a.1 then if a.2 then 1 else -1 else 0

def transverseWordDisplacement {J : Type*} (w : List (TransverseLetter J)) (j : J) : ℤ :=
  (w.map (fun a => transverseWordStep a j)).sum

def monotoneTransversePartial (J : Type*) [Fintype J] (K : ℕ) (y : ℝ) : ℝ :=
  ∑ w ∈ monotoneTransverseWords J K, y^w.length

private def flipTransverseLetter {J : Type*} (a : TransverseLetter J) : TransverseLetter J :=
  (a.1, !a.2)

private theorem flip_letter_involutive {J : Type*} :
    Function.Involutive (flipTransverseLetter (J := J)) := by
  rintro ⟨j,b⟩
  cases b <;> rfl

private theorem flip_word_involutive {J : Type*} :
    Function.Involutive (List.map (flipTransverseLetter (J := J))) := by
  intro w
  rw [List.map_map]
  have eq : flipTransverseLetter ∘ flipTransverseLetter = (id : TransverseLetter J → _) :=
    funext flip_letter_involutive
  rw [eq, List.map_id]

private theorem flip_monotone {J : Type*} (w : List (TransverseLetter J))
    (monotone : OneSignPerAxis w) : OneSignPerAxis (w.map flipTransverseLetter) := by
  intro a ha b hb same
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
  exact congrArg Bool.not (monotone u hu v hv same)

private def transverseReflection (K : ℕ) : Equiv.Perm (TransverseMonotoneWord J K) :=
  (show Function.Involutive (fun w : TransverseMonotoneWord J K =>
    (⟨w.val.map flipTransverseLetter,
      (mem_monotoneTransverseWords K _).mpr
        ⟨by simpa using ((mem_monotoneTransverseWords K w.val).mp w.property).1,
          flip_monotone w.val ((mem_monotoneTransverseWords K w.val).mp w.property).2⟩⟩ :
        TransverseMonotoneWord J K)) from
    fun w => Subtype.ext (flip_word_involutive w.val)).toPerm _

private theorem transverseWordStep_flip {J : Type*} (a : TransverseLetter J) (j : J) :
    transverseWordStep (flipTransverseLetter a) j = -transverseWordStep a j := by
  obtain ⟨a,b⟩ := a
  by_cases same : j=a <;> cases b <;> simp [same, flipTransverseLetter, transverseWordStep]

private theorem transverseWordDisplacement_flip {J : Type*} (w : List (TransverseLetter J)) :
    transverseWordDisplacement (w.map flipTransverseLetter) = -transverseWordDisplacement w := by
  funext j
  induction w with
  | nil => simp [transverseWordDisplacement]
  | cons a w ih =>
    change transverseWordStep (flipTransverseLetter a) j +
        transverseWordDisplacement (w.map flipTransverseLetter) j =
      -(transverseWordStep a j + transverseWordDisplacement w j)
    rw [transverseWordStep_flip, ih, neg_add]
    rfl

private theorem transverseWordDisplacement_mem_interval {J : Type*}
    (w : List (TransverseLetter J)) (j : J) :
    -(w.length : ℤ) ≤ transverseWordDisplacement w j ∧ transverseWordDisplacement w j ≤ w.length := by
  induction w with
  | nil => simp [transverseWordDisplacement]
  | cons a w ih =>
    have step : -1 ≤ transverseWordStep a j ∧ transverseWordStep a j ≤ 1 := by
      unfold transverseWordStep
      split
      · cases a.2 <;> simp
      · norm_num
    change -((w.length+1 : ℕ) : ℤ) ≤ transverseWordStep a j + transverseWordDisplacement w j ∧
        transverseWordStep a j + transverseWordDisplacement w j ≤ (w.length+1 : ℕ)
    push_cast
    omega

private def emptyTransverseWord (K : ℕ) : TransverseMonotoneWord J K :=
  ⟨[], (mem_monotoneTransverseWords K []).mpr (by simp [OneSignPerAxis])⟩

theorem monotoneTransversePartial_ge_one (K : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ monotoneTransversePartial J K y := by
  have empty : ([] : List (TransverseLetter J)) ∈ monotoneTransverseWords J K :=
    (emptyTransverseWord (J := J) K).property
  have bound := Finset.single_le_sum (f := fun w : List (TransverseLetter J) => y^w.length)
    (fun w _ => pow_nonneg hy _) empty
  simpa [monotoneTransversePartial] using bound

theorem monotoneTransversePartial_mono_cutoff {K M : ℕ} (hKM : K ≤ M) {y : ℝ} (hy : 0 ≤ y) :
    monotoneTransversePartial J K y ≤ monotoneTransversePartial J M y := by
  unfold monotoneTransversePartial
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hy _)
  intro w hw
  obtain ⟨len, signs⟩ := (mem_monotoneTransverseWords K w).mp hw
  exact (mem_monotoneTransverseWords M w).mpr ⟨len.trans hKM, signs⟩

theorem continuous_monotoneTransversePartial (K : ℕ) :
    Continuous (monotoneTransversePartial J K) :=
  continuous_finsetSum _ (fun w _ => continuous_id.pow w.length)

/-- The weighted mass of cyclically closing layer choices, before
projecting the chosen transverse words to the physical torus. -/
theorem monotoneTransverse_return_weight_ge (K n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (monotoneTransversePartial J K y)^(n-1) /
      ((n*K+1 : ℕ) : ℝ)^Fintype.card J ≤
      zeroDisplacementWeight (fun w : TransverseMonotoneWord J K => transverseWordDisplacement w.val)
        (fun w => y^w.val.length) n := by
  let step (w : TransverseMonotoneWord J K) := transverseWordDisplacement w.val
  let weight (w : TransverseMonotoneWord J K) := y^w.val.length
  have bounds (w : TransverseMonotoneWord J K) (j : J) : -(K : ℤ) ≤ step w j ∧ step w j ≤ K := by
    have length := ((mem_monotoneTransverseWords K w.val).mp w.property).1
    have limited := transverseWordDisplacement_mem_interval w.val j
    have cast_len : (w.val.length : ℤ) ≤ K := by exact_mod_cast length
    exact ⟨(neg_le_neg cast_len).trans limited.1, limited.2.trans cast_len⟩
  have reflect (w : TransverseMonotoneWord J K) : step (transverseReflection K w) = -step w :=
    transverseWordDisplacement_flip w.val
  have preserve (w : TransverseMonotoneWord J K) : weight (transverseReflection K w) = weight w := by
    change y^(w.val.map flipTransverseLetter).length = y^w.val.length
    rw [List.length_map]
  have total : monotoneTransversePartial J K y = ∑ w : TransverseMonotoneWord J K, weight w :=
    (Finset.sum_coe_sort (monotoneTransverseWords J K) (fun w => y^w.length)).symm
  rw [total]
  exact zeroDisplacementWeight_ge_box step weight (fun w => pow_nonneg hy _) (transverseReflection K)
    reflect preserve (emptyTransverseWord K) rfl rfl n K bounds

/-- A subword has the same one-sign constraint as its parent word. -/
theorem oneSignPerAxis_of_mem_subset {J : Type*} {u w : List (TransverseLetter J)}
    (mono : OneSignPerAxis w) (inside : ∀ a ∈ u, a ∈ w) : OneSignPerAxis u :=
  fun a ha b hb eq => mono a (inside a ha) b (inside b hb) eq

theorem transverseWordDisplacement_append {J : Type*} (u w : List (TransverseLetter J)) :
    transverseWordDisplacement (u ++ w) =
      transverseWordDisplacement u + transverseWordDisplacement w := by
  funext j
  simp [transverseWordDisplacement, List.sum_append]

private theorem transverseWordDisplacement_sign {J : Type*} (w : List (TransverseLetter J))
    (j : J) (sign : Bool) (compatible : ∀ a ∈ w, a.1 = j → a.2 = sign) :
    if sign then 0 ≤ transverseWordDisplacement w j else transverseWordDisplacement w j ≤ 0 := by
  induction w with
  | nil => simp [transverseWordDisplacement]
  | cons a w ih =>
    have tail := ih (fun b hb => compatible b (List.mem_cons_of_mem _ hb))
    have step : if sign then 0 ≤ transverseWordStep a j else transverseWordStep a j ≤ 0 := by
      by_cases axis : a.1 = j
      · have signHere := compatible a List.mem_cons_self axis
        cases sign <;> simp [transverseWordStep, axis.symm, signHere]
      · cases sign <;> simp [transverseWordStep, Ne.symm axis]
    change if sign then 0 ≤ transverseWordStep a j + transverseWordDisplacement w j
      else transverseWordStep a j + transverseWordDisplacement w j ≤ 0
    cases b : sign <;> simp only [b, Bool.false_eq_true, ite_false, ite_true] at tail step ⊢
    · exact add_nonpos step tail
    · exact add_nonneg step tail

private theorem transverseWordDisplacement_first_nonzero {J : Type*} (a : TransverseLetter J)
    (w : List (TransverseLetter J)) (mono : OneSignPerAxis (a :: w)) :
    transverseWordDisplacement (a :: w) a.1 ≠ 0 := by
  have sign := transverseWordDisplacement_sign w a.1 a.2
    (fun b hb eq => mono b (List.mem_cons_of_mem _ hb) a List.mem_cons_self eq)
  change transverseWordStep a a.1 + transverseWordDisplacement w a.1 ≠ 0
  cases hs : a.2
  · simp only [hs, Bool.false_eq_true, ite_false] at sign
    simp only [transverseWordStep, ite_true, hs, Bool.false_eq_true, ite_false]
    omega
  · simp only [hs, ite_true] at sign
    simp only [transverseWordStep, ite_true, hs]
    omega

/-- A nonempty monotone segment shorter than the period has nonzero
transverse displacement even after reduction modulo the period. -/
theorem monotoneTransverse_displacement_ne_zero_mod {J : Type*} {L : ℕ}
    (w : List (TransverseLetter J)) (mono : OneSignPerAxis w) (nonempty : w ≠ [])
    (short : w.length < L) :
    ∃ j, (transverseWordDisplacement w j : ZMod L) ≠ 0 := by
  cases w with
  | nil => exact (nonempty rfl).elim
  | cons a w =>
    refine ⟨a.1, ?_⟩
    intro zero
    let d := transverseWordDisplacement (a :: w) a.1
    have nonzero : d ≠ 0 := transverseWordDisplacement_first_nonzero a w mono
    have bounded : -( (a :: w).length : ℤ) ≤ d ∧ d ≤ (a :: w).length :=
      transverseWordDisplacement_mem_interval (a :: w) a.1
    have multiple := (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd d L).mp zero))
    have pos : 0 < d.natAbs := by omega
    have absolute : d.natAbs ≤ (a :: w).length := by omega
    exact (not_le_of_gt (lt_of_le_of_lt absolute short)) (Nat.le_of_dvd pos multiple)

/-- Position of the walk after a prefix, in the periodic transverse
coordinates. -/
def transversePrefixPosition {J : Type*} (L : ℕ) (u : J → ZMod L)
    (w : List (TransverseLetter J)) (m : ℕ) : J → ZMod L :=
  fun j => u j + (transverseWordDisplacement (w.take m) j : ZMod L)

private theorem transversePrefixPosition_ne_of_lt {J : Type*} {L : ℕ}
    (u : J → ZMod L) (w : List (TransverseLetter J)) (mono : OneSignPerAxis w)
    (short : w.length < L) {m n : ℕ} (before : m < n) (last : n ≤ w.length) :
    transversePrefixPosition L u w m ≠ transversePrefixPosition L u w n := by
  let segment := (w.take n).drop m
  have split_word : w.take n = w.take m ++ segment := by
    have take_eq : (w.take n).take m = w.take m := by rw [List.take_take, min_eq_left before.le]
    simpa only [take_eq] using (List.take_append_drop m (w.take n)).symm
  have length : segment.length = n-m := by
    simp [segment, List.length_take, min_eq_left last]
  have segment_short : segment.length < L := by omega
  have segment_ne : segment ≠ [] := by
    intro h
    rw [h] at length
    simp at length
    omega
  have segment_mono : OneSignPerAxis segment := by
    apply oneSignPerAxis_of_mem_subset mono
    intro a ha
    exact List.mem_of_mem_take (List.mem_of_mem_drop ha)
  obtain ⟨j, displacement⟩ := monotoneTransverse_displacement_ne_zero_mod segment
    segment_mono segment_ne segment_short
  intro same
  have point := congrFun same j
  change u j + (transverseWordDisplacement (w.take m) j : ZMod L) =
      u j + (transverseWordDisplacement (w.take n) j : ZMod L) at point
  rw [split_word, transverseWordDisplacement_append, Pi.add_apply, Int.cast_add, ← add_assoc] at point
  exact displacement (add_left_cancel (point.symm.trans (add_zero _).symm))

/-- The projected transverse prefix vertices are pairwise distinct for
a monotone word shorter than the period. -/
theorem transversePrefixPosition_injective {J : Type*} {L : ℕ}
    (u : J → ZMod L) (w : List (TransverseLetter J)) (mono : OneSignPerAxis w)
    (short : w.length < L) :
    Function.Injective (fun m : Fin (w.length+1) => transversePrefixPosition L u w m.val) := by
  intro a b same
  apply Fin.ext
  rcases Nat.lt_trichotomy a.val b.val with left | eq | right
  · exact (transversePrefixPosition_ne_of_lt u w mono short left (Nat.le_of_lt_succ b.isLt) same).elim
  · exact eq
  · exact (transversePrefixPosition_ne_of_lt u w mono short right (Nat.le_of_lt_succ a.isLt) same.symm).elim


end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdMonotoneWords

-- P1 SOURCE PaperA.DeepColdTransverseSlicePaths block
/-
module

public import PaperA.DeepColdMonotoneWords
public import PaperA.IsingStaticSliceCoordinates

/-! Realize the monotone transverse words as physical paths within a
slice. Their actual vertex and bond supports are the images of their
prefix vertices and their consecutive signed bonds. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.Ising

private theorem image_fin_succ {T : Type*} [DecidableEq T] {n : ℕ} (f : Fin (n+1) → T) :
    Finset.univ.image f = insert (f 0) (Finset.univ.image (fun j : Fin n => f j.succ)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨j,rfl⟩
    exact Fin.cases (.inl rfl) (fun k => .inr ⟨k,rfl⟩) j
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨j.succ,rfl⟩

private theorem simplePath_of_indexed_vertices {V E : Type*} [DecidableEq V] [DecidableEq E] (G : Graph V E) (n : ℕ)
    (vertex : Fin (n+1) → V) (bond : Fin n → E)
    (vertices_distinct : Function.Injective vertex)
    (ends : ∀ j : Fin n, OrientedEnds G (bond j) (vertex j.castSucc) (vertex j.succ)) :
    SimplePath G (vertex 0) (vertex (Fin.last n)) (Finset.univ.image bond) (Finset.univ.image vertex) ∧
      (Finset.univ.image bond).card = n := by
  induction n with
  | zero =>
    have last : Fin.last 0 = (0 : Fin 1) := by decide
    have no_bonds : (Finset.univ : Finset (Fin 0)) = ∅ := by ext a; exact Fin.elim0 a
    rw [last, image_fin_succ vertex, no_bonds, Finset.image_empty, Finset.image_empty]
    exact ⟨.nil _, rfl⟩
  | succ n ih =>
    let vertices (j : Fin (n+1)) := vertex j.succ
    let edges (j : Fin n) := bond j.succ
    have tail_inj : Function.Injective vertices := vertices_distinct.comp (Fin.succ_injective (n+1))
    have tail_ends (j : Fin n) : OrientedEnds G (edges j) (vertices j.castSucc) (vertices j.succ) := by
      simpa only [vertices, edges, Fin.castSucc_succ] using ends j.succ
    obtain ⟨tail, tail_card⟩ := ih vertices edges tail_inj tail_ends
    have fresh_vertex : vertex 0 ∉ Finset.univ.image vertices := by
      rintro bad
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp bad
      have impossible : j.succ = 0 := vertices_distinct hj
      exact Fin.succ_ne_zero _ impossible
    have head : OrientedEnds G (bond 0) (vertex 0) (vertices 0) := by
      simpa only [vertices, Fin.castSucc_zero] using ends 0
    have fresh_edge : bond 0 ∉ Finset.univ.image edges := by
      intro contra
      have touch := tail.edgeEnds_mem contra
      exact fresh_vertex (head.elim (fun h => h.1 ▸ touch.1) (fun h => h.2 ▸ touch.2))
    have end_eq : vertices (Fin.last n) = vertex (Fin.last (n+1)) := rfl
    rw [image_fin_succ bond, image_fin_succ vertex]
    change SimplePath G (vertex 0) (vertex (Fin.last (n+1)))
      (insert (bond 0) (Finset.univ.image edges)) (insert (vertex 0) (Finset.univ.image vertices)) ∧
      (insert (bond 0) (Finset.univ.image edges)).card = n+1
    rw [← end_eq, Finset.card_insert_of_notMem fresh_edge, tail_card]
    let B := Finset.univ.image edges
    let T := Finset.univ.image vertices
    have edge_insert : (let _ : DecidableEq E := Classical.decEq _; insert (bond 0) B) = insert (bond 0) B := by
      ext f
      simp only [Finset.mem_insert]
    have vertex_insert : (let _ : DecidableEq V := Classical.decEq _; insert (vertex 0) T) = insert (vertex 0) T := by
      ext v
      simp only [Finset.mem_insert]
    have path : SimplePath G (vertex 0) (vertices (Fin.last n))
        (let _ : DecidableEq E := Classical.decEq _; insert (bond 0) B)
        (let _ : DecidableEq V := Classical.decEq _; insert (vertex 0) T) :=
      .cons head fresh_vertex fresh_edge tail
    exact ⟨(congrArg₂ (SimplePath G (vertex 0) (vertices (Fin.last n))) edge_insert vertex_insert).mp path, rfl⟩


variable {L : ℕ} [NeZero L]

def transverseSlicePrefix (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (k : ℕ) : SliceSite L i :=
  fun j => (ZMod.finEquiv L).symm (transversePrefixPosition L (fun d => ZMod.finEquiv L (u d)) w k j)

def transverseSlicePathBond (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (k : Fin w.length) : SliceBond L i :=
  let a := w.get k
  (a.1, if a.2 then transverseSlicePrefix i u w k.val else transverseSlicePrefix i u w (k.val+1))

private theorem transversePrefixPosition_succ {J : Type*} (L : ℕ) (u : J → ZMod L)
    (w : List (TransverseLetter J)) (k : Fin w.length) (j : J) :
    transversePrefixPosition L u w (k.val+1) j =
      transversePrefixPosition L u w k.val j + (transverseWordStep (w.get k) j : ZMod L) := by
  unfold transversePrefixPosition
  rw [List.take_succ_eq_append_getElem k.isLt, transverseWordDisplacement_append, Pi.add_apply,
    Int.cast_add, add_assoc]
  simp [transverseWordDisplacement]

private theorem transverseSliceForward_cast (i : Axis) (a : TransverseAxis i)
    (v : SliceSite L i) (j : TransverseAxis i) :
    ZMod.finEquiv L (sliceForward i a v j) =
      ZMod.finEquiv L (v j) + (if j=a then 1 else 0) := by
  by_cases same : j=a
  · subst j
    simp [sliceForward]
  · simp [sliceForward, same]

private theorem transverseSlicePathBond_ends (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (k : Fin w.length) :
    OrientedEnds (transverseSliceGraph L i) (transverseSlicePathBond i u w k)
      (transverseSlicePrefix i u w k.val) (transverseSlicePrefix i u w (k.val+1)) := by
  let a := w.get k
  let v := transverseSlicePrefix i u w k.val
  let z := transverseSlicePrefix i u w (k.val+1)
  have changeAt (j : TransverseAxis i) : ZMod.finEquiv L (z j) =
      ZMod.finEquiv L (v j) + (transverseWordStep a j : ZMod L) := by
    simpa [z, v, a, transverseSlicePrefix] using
      transversePrefixPosition_succ L (fun d => ZMod.finEquiv L (u d)) w k j
  have shape : transverseSlicePathBond i u w k = (a.1, if a.2 then v else z) := rfl
  by_cases direction : a.2
  · rw [shape, ite_eq_left direction]
    refine Or.inl ⟨rfl, ?_⟩
    change sliceForward i a.1 v = z
    funext j
    apply (ZMod.finEquiv L).injective
    rw [transverseSliceForward_cast, changeAt]
    by_cases same : j = a.1 <;> simp [transverseWordStep, same, direction]
  · rw [shape, ite_eq_right direction]
    refine Or.inr ⟨rfl, ?_⟩
    change sliceForward i a.1 z = v
    funext j
    apply (ZMod.finEquiv L).injective
    rw [transverseSliceForward_cast, changeAt]
    by_cases same : j = a.1 <;> simp [transverseWordStep, same, direction, add_assoc]

/-- Every monotone word shorter than the period is realized by a
vertex-simple path in the native transverse slice. The support has
exactly one bond per letter. -/
theorem transverseSlice_simplePath_of_monotone_word (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (mono : OneSignPerAxis w)
    (short : w.length < L) :
    SimplePath (transverseSliceGraph L i) u (transverseSlicePrefix i u w w.length)
      (Finset.univ.image (transverseSlicePathBond i u w))
      (Finset.univ.image (fun k : Fin (w.length+1) => transverseSlicePrefix i u w k.val)) ∧
        (Finset.univ.image (transverseSlicePathBond i u w)).card = w.length := by
  let vertex (k : Fin (w.length+1)) := transverseSlicePrefix i u w k.val
  have inj : Function.Injective vertex := by
    intro m n eq
    apply transversePrefixPosition_injective (fun d => ZMod.finEquiv L (u d)) w mono short
    funext j
    have point := congrFun eq j
    exact (ZMod.finEquiv L).symm.injective point
  have start : vertex 0 = u := by
    funext j
    simp [vertex, transverseSlicePrefix, transversePrefixPosition, transverseWordDisplacement]
  have end_eq : vertex (Fin.last w.length) = transverseSlicePrefix i u w w.length := rfl
  have chain := simplePath_of_indexed_vertices (transverseSliceGraph L i) w.length vertex
    (transverseSlicePathBond i u w) inj (transverseSlicePathBond_ends i u w)
  rwa [start, end_eq] at chain

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdTransverseSlicePaths

-- P1 SOURCE PaperA.DeepColdLayerCycles block
/-
module

public import PaperA.DeepColdTransverseSlicePaths
public import PaperA.IsingStaticSliceWeights

/-! Assemble a transverse word in each slice, followed by its one
longitudinal bond. The lift keeps the transverse positions continuous
at the cyclic seam when the sum of the integer displacements is zero. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.Ising
open PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

abbrev AxialLayerWords (L : ℕ) (i : Axis) := Fin L → List (TransverseLetter (TransverseAxis i))

def layerWordDisplacement (i : Axis) (words : AxialLayerWords L i) : TransverseAxis i → ℤ :=
  ∑ r : Fin L, transverseWordDisplacement (words r)

def layerWordDisplacementBefore (i : Axis) (words : AxialLayerWords L i) (k : ℕ) :
    TransverseAxis i → ℤ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), transverseWordDisplacement (words r)

omit [NeZero L] in
theorem layerWordDisplacementBefore_step (i : Axis) (words : AxialLayerWords L i) (r : Fin L) :
    layerWordDisplacementBefore i words (r.val+1) =
      layerWordDisplacementBefore i words r.val + transverseWordDisplacement (words r) := by
  let early := Finset.univ.filter (fun q : Fin L => q.val < r.val)
  have pick : Finset.univ.filter (fun q : Fin L => q.val < r.val+1) = insert r early := by
    ext q
    simp only [early, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro le
      by_cases same : q.val = r.val
      · exact Or.inl (Fin.ext same)
      · exact Or.inr (by omega)
    · rintro (rfl | earlier) <;> omega
  have fresh : r ∉ early := by simp [early]
  unfold layerWordDisplacementBefore
  rw [pick, Finset.sum_insert fresh, add_comm]

omit [NeZero L] in
theorem layerWordDisplacementBefore_period (i : Axis) (words : AxialLayerWords L i) :
    layerWordDisplacementBefore i words L = layerWordDisplacement i words := by
  unfold layerWordDisplacementBefore layerWordDisplacement
  simp

def layerWordLiftedSite (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i) (k : ℕ) :
    TransverseAxis i → ℤ :=
  fun j => (base j).val + layerWordDisplacementBefore i words k j

def layerWordSiteAt (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i) (k : ℕ) :
    SliceSite L i :=
  fun j => (ZMod.finEquiv L).symm (layerWordLiftedSite i base words k j : ZMod L)

def layerWordStart (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i) (r : Fin L) :
    SliceSite L i := layerWordSiteAt i base words r.val

private theorem torusCoordinate_cast_val (v : Fin L) :
    ((v.val : ℤ) : ZMod L) = ZMod.finEquiv L v := by
  rw [Int.cast_natCast]
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change (v.val : Fin (n+1)) = v
    exact Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt v.isLt])

omit [NeZero L] in
theorem layerWordLiftedSite_step (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i)
    (r : Fin L) :
    layerWordLiftedSite i base words (r.val+1) =
      layerWordLiftedSite i base words r.val + transverseWordDisplacement (words r) := by
  funext j
  simp only [layerWordLiftedSite, layerWordDisplacementBefore_step, Pi.add_apply, add_assoc]

omit [NeZero L] in
theorem layerWordLiftedSite_period (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i)
    (balance : layerWordDisplacement i words = 0) :
    layerWordLiftedSite i base words L = layerWordLiftedSite i base words 0 := by
  funext j
  simp only [layerWordLiftedSite, layerWordDisplacementBefore_period, balance, Pi.zero_apply, add_zero]
  have zero : layerWordDisplacementBefore i words 0 = 0 := by
    simp [layerWordDisplacementBefore]
  rw [zero, Pi.zero_apply, add_zero]

theorem layerWordStart_zero (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i) :
    layerWordStart i base words 0 = base := by
  have zero : layerWordDisplacementBefore i words 0 = 0 := by simp [layerWordDisplacementBefore]
  funext j
  unfold layerWordStart layerWordSiteAt layerWordLiftedSite
  rw [Fin.val_zero, zero, Pi.zero_apply, add_zero, torusCoordinate_cast_val, RingEquiv.symm_apply_apply]

private theorem layerSucc_zmod_endpoint (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i)
    (balance : layerWordDisplacement i words = 0) (r : Fin L) :
    layerWordSiteAt i base words (r.val+1) = layerWordStart i base words (r+1) := by
  by_cases room : r.val+1 < L
  · rw [layerWordStart, Fin.val_add_one_of_lt' room]
  · have end_eq : r.val+1 = L := by have := r.isLt; omega
    have wrap : r+1 = (0 : Fin L) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, end_eq, Nat.mod_self, Fin.val_zero]
    rw [wrap, end_eq, layerWordStart, Fin.val_zero]
    unfold layerWordSiteAt
    rw [layerWordLiftedSite_period i base words balance]

theorem layerWordPath_end (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i)
    (balance : layerWordDisplacement i words = 0) (r : Fin L) :
    transverseSlicePrefix i (layerWordStart i base words r) (words r) (words r).length =
      layerWordStart i base words (r+1) := by
  rw [← layerSucc_zmod_endpoint i base words balance]
  funext j
  apply (ZMod.finEquiv L).injective
  simp only [transverseSlicePrefix, transversePrefixPosition, layerWordStart, layerWordSiteAt,
    RingEquiv.apply_symm_apply, List.take_length, layerWordLiftedSite_step, Pi.add_apply, Int.cast_add]

def layerWordLongitudinal (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i) :
    SliceLongitudinal L i :=
  fun r => Pi.single (layerWordStart i base words (r+1)) (1 : Bit)

def layerWordTransverse (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i) :
    SliceTransverse L i :=
  fun r => Finset.univ.image (transverseSlicePathBond i (layerWordStart i base words r) (words r))

def layerWordChain (hL : 5 ≤ L) (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i) :
    Bits (Bond L) :=
  assembleSlices hL i (layerWordLongitudinal i base words) (layerWordTransverse i base words)

def layerWordSupport (hL : 5 ≤ L) (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i) :
    Finset (Bond L) := edgeSupport (layerWordChain hL i base words)

theorem layerWordChain_even (hL : 5 ≤ L) (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i)
    (balance : layerWordDisplacement i words = 0)
    (monotone : ∀ r, OneSignPerAxis (words r)) (short : ∀ r, (words r).length < L) :
    even (graph L) (layerWordChain hL i base words) := by
  apply (slice_even_iff hL i _).mpr
  intro r
  simp only [layerWordChain, sliceTransverse_assemble, sliceLongitudinal_assemble, layerWordTransverse]
  have path := (transverseSlice_simplePath_of_monotone_word i (layerWordStart i base words r)
    (words r) (monotone r) (short r)).1
  rw [path.boundary, layerWordPath_end i base words balance]
  unfold twoSource layerWordLongitudinal
  rw [sub_add_cancel]
  funext u
  by_cases begin_eq : u = layerWordStart i base words r <;>
    by_cases end_eq : u = layerWordStart i base words (r+1) <;>
      simp [Pi.single_apply, begin_eq, end_eq]

theorem layerWordChain_axial_one (hL : 5 ≤ L) (i : Axis) (base : SliceSite L i)
    (words : AxialLayerWords L i) (balance : layerWordDisplacement i words = 0)
    (monotone : ∀ r, OneSignPerAxis (words r)) (short : ∀ r, (words r).length < L) :
    h (layerWordChain hL i base words) i = 1 := by
  rw [← cutParity_sliceLongitudinal_eq_homology hL i _ (layerWordChain_even hL i base words balance
    monotone short) 0]
  simp [layerWordChain, sliceLongitudinal_assemble, layerWordLongitudinal, cutParity, Pi.single_apply]

private theorem card_assembleSlices_support (hL : 5 ≤ L) (i : Axis)
    (a : SliceLongitudinal L i) (t : SliceTransverse L i) :
    (edgeSupport (assembleSlices hL i a t)).card = ∑ r : Fin L, ((edgeSupport (a r)).card + (t r).card) := by
  have count {E : Type} [Fintype E] (s : Bits E) : (edgeSupport s).card = ∑ e, if s e ≠ 0 then 1 else 0 := by
    rw [Finset.sum_boole]
    rfl
  rw [count (assembleSlices hL i a t), ← Equiv.sum_comp (sliceBondEquiv hL i), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  change (∑ r : Fin L,
    ((∑ u : SliceSite L i, if assembleSlices hL i a t (longitudinalSliceBond hL i r u) ≠ 0 then 1 else 0) +
      (∑ e : SliceBond L i, if assembleSlices hL i a t (transverseSliceBond hL i r e) ≠ 0 then 1 else 0))) = _
  simp only [assembleSlices_longitudinal, assembleSlices_transverse, ← count, edgeSupport_edgeBits]

theorem layerWordSupport_card (hL : 5 ≤ L) (i : Axis) (base : SliceSite L i)
    (words : AxialLayerWords L i) (monotone : ∀ r, OneSignPerAxis (words r))
    (short : ∀ r, (words r).length < L) :
    (layerWordSupport hL i base words).card = L + ∑ r, (words r).length := by
  unfold layerWordSupport layerWordChain
  rw [card_assembleSlices_support hL i]
  have single (r : Fin L) : edgeSupport (layerWordLongitudinal i base words r) =
      {layerWordStart i base words (r+1)} := by
    ext u
    by_cases same : u = layerWordStart i base words (r+1) <;>
      simp [edgeSupport, layerWordLongitudinal, Pi.single_apply, same]
  have length (r : Fin L) : (layerWordTransverse i base words r).card = (words r).length :=
    (transverseSlice_simplePath_of_monotone_word i _ (words r) (monotone r) (short r)).2
  simp only [single, Finset.card_singleton, length, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rfl

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdLayerCycles

-- P1 SOURCE PaperA.DeepColdLayerSeam block
/-
module

public import PaperA.DeepColdLayerCycles

/-! A signed transverse step is the change of its two residue
representatives plus a multiple of the period. On the assembled axial
cycle the residue differences telescope and the integer transverse
displacements sum to zero. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Relay.Current

variable {L : ℕ} [NeZero L]

private def signedSliceEdgeSeam (i : Axis) (e : SliceBond L i) (positive : Bool)
    (j : TransverseAxis i) : ℤ :=
  if e.1 = j ∧ e.2 j = -1 then (if positive then 1 else -1) else 0

private theorem signedSliceEdgeSeam_bit (i : Axis) (e : SliceBond L i) (positive : Bool)
    (j : TransverseAxis i) :
    (signedSliceEdgeSeam i e positive j : Bit) = transverseSeam i e j := by
  by_cases cut : e.1=j ∧ e.2 j = -1
  · cases positive <;> simp [signedSliceEdgeSeam, transverseSeam, cut]
  · simp [signedSliceEdgeSeam, transverseSeam, cut]

private theorem sliceForward_displacement (i : Axis) (e : SliceBond L i) (j : TransverseAxis i) :
    (if j=e.1 then (1 : ℤ) else 0) =
      ((sliceForward i e.1 e.2 j).val : ℤ) - (e.2 j).val + (L : ℤ)*signedSliceEdgeSeam i e true j := by
  by_cases axis : j = e.1
  · let v := e.2 j
    have forward : sliceForward i e.1 e.2 j = v+1 := by simp [v, sliceForward, axis]
    rw [forward, ite_eq_left axis]
    by_cases seam : v.val + 1 = L
    · have value : (v+1).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, seam, Nat.mod_self]
      have wrap : v+1 = 0 := Fin.ext value
      have at_seam : e.2 j = -1 := by
        change v = -1
        rw [← add_sub_cancel_right v (1 : Fin L), wrap, zero_sub]
      have exact : ((v.val : ℤ) + 1) = (L : ℤ) := by exact_mod_cast seam
      change 1 = ((v+1).val : ℤ) - (v.val : ℤ) + (L : ℤ)*signedSliceEdgeSeam i e true j
      simp only [signedSliceEdgeSeam, axis.symm, at_seam, and_self, ite_true, value, Nat.cast_zero]
      omega
    · have room : v.val+1 < L := by have := v.isLt; omega
      have value : (v+1).val = v.val+1 := Fin.val_add_one_of_lt' room
      have no_seam : e.2 j ≠ -1 := by
        intro eq
        have wrap : v+1 = 0 := by simp [v, eq]
        rw [wrap, Fin.val_zero] at value
        omega
      change 1 = ((v+1).val : ℤ) - (v.val : ℤ) + (L : ℤ)*signedSliceEdgeSeam i e true j
      simp only [signedSliceEdgeSeam, no_seam, and_false, ite_false, value, Nat.cast_add,
        Nat.cast_one, mul_zero, add_zero]
      omega
  · have forward : sliceForward i e.1 e.2 j = e.2 j := by simp [sliceForward, axis]
    simp [forward, axis, Ne.symm axis, signedSliceEdgeSeam]

private theorem signedSliceEdgeSeam_reverse (i : Axis) (e : SliceBond L i) (j : TransverseAxis i) :
    signedSliceEdgeSeam i e false j = -signedSliceEdgeSeam i e true j := by
  by_cases cut : e.1=j ∧ e.2 j = -1 <;> simp [signedSliceEdgeSeam, cut]

private theorem transverseSlicePrefix_succ_cast (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (k : Fin w.length) (j : TransverseAxis i) :
    ZMod.finEquiv L (transverseSlicePrefix i u w (k.val+1) j) =
      ZMod.finEquiv L (transverseSlicePrefix i u w k.val j) + (transverseWordStep (w.get k) j : ZMod L) := by
  simp only [transverseSlicePrefix, RingEquiv.apply_symm_apply, transversePrefixPosition]
  rw [List.take_succ_eq_append_getElem k.isLt, transverseWordDisplacement_append, Pi.add_apply,
    Int.cast_add, add_assoc]
  simp [transverseWordDisplacement]

private theorem sliceForward_cast (i : Axis) (a : TransverseAxis i) (u : SliceSite L i)
    (j : TransverseAxis i) :
    ZMod.finEquiv L (sliceForward i a u j) = ZMod.finEquiv L (u j) + (if j=a then 1 else 0) := by
  by_cases axis : j=a
  · subst j
    simp [sliceForward]
  · simp [sliceForward, axis]

theorem transverseSlicePathBond_signed_ends (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (k : Fin w.length) :
    let G := transverseSliceGraph L i
    let e := transverseSlicePathBond i u w k
    let v := transverseSlicePrefix i u w k.val
    let z := transverseSlicePrefix i u w (k.val+1)
    if (w.get k).2 then G.src e = v ∧ G.dst e = z else G.src e = z ∧ G.dst e = v := by
  let a := w.get k
  let v := transverseSlicePrefix i u w k.val
  let z := transverseSlicePrefix i u w (k.val+1)
  have changeAt (d : TransverseAxis i) :
      ZMod.finEquiv L (z d) = ZMod.finEquiv L (v d) + (transverseWordStep a d : ZMod L) :=
    transverseSlicePrefix_succ_cast i u w k d
  change (if a.2 then _ else _)
  have shape : transverseSlicePathBond i u w k = (a.1, if a.2 then v else z) := rfl
  cases sign : a.2
  · have forward : sliceForward i a.1 z = v := by
      funext d
      apply (ZMod.finEquiv L).injective
      rw [sliceForward_cast, changeAt]
      by_cases axis : d=a.1 <;> simp [transverseWordStep, sign, axis, add_assoc]
    rw [shape]
    simp only [sign, Bool.false_eq_true, ite_false]
    exact ⟨rfl,forward⟩
  · have forward : sliceForward i a.1 v = z := by
      funext d
      apply (ZMod.finEquiv L).injective
      rw [sliceForward_cast, changeAt]
      by_cases axis : d=a.1 <;> simp [transverseWordStep, sign, axis]
    rw [shape]
    simp only [sign, ite_true]
    exact ⟨rfl,forward⟩

private theorem transverseSlicePathBond_displacement (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (k : Fin w.length) (j : TransverseAxis i) :
    transverseWordStep (w.get k) j =
      ((transverseSlicePrefix i u w (k.val+1) j).val : ℤ) - (transverseSlicePrefix i u w k.val j).val +
        (L : ℤ)*signedSliceEdgeSeam i (transverseSlicePathBond i u w k) (w.get k).2 j := by
  let a := w.get k
  let v := transverseSlicePrefix i u w k.val
  let z := transverseSlicePrefix i u w (k.val+1)
  have ends := transverseSlicePathBond_signed_ends i u w k
  change if a.2 then (transverseSliceGraph L i).src _ = v ∧ (transverseSliceGraph L i).dst _ = z
    else (transverseSliceGraph L i).src _ = z ∧ (transverseSliceGraph L i).dst _ = v at ends
  have shape : transverseSlicePathBond i u w k = (a.1, if a.2 then v else z) := rfl
  rw [shape] at ends
  change transverseWordStep a j = ((z j).val : ℤ) - (v j).val +
    (L : ℤ)*signedSliceEdgeSeam i (a.1, if a.2 then v else z) a.2 j
  cases sign : a.2
  · simp only [sign, Bool.false_eq_true, ite_false] at ends
    have forward : sliceForward i a.1 z = v := ends.2
    have forward_rule := sliceForward_displacement i (a.1,z) j
    change (if j=a.1 then (1 : ℤ) else 0) = ((sliceForward i a.1 z j).val : ℤ) -
      (z j).val + (L : ℤ)*signedSliceEdgeSeam i (a.1,z) true j at forward_rule
    rw [forward] at forward_rule
    simp only [sign, Bool.false_eq_true, ite_false, signedSliceEdgeSeam_reverse, transverseWordStep]
    by_cases axis : j=a.1 <;> simp only [axis, ite_true, ite_false] at forward_rule ⊢ <;>
      linarith only [forward_rule]
  · simp only [sign, ite_true] at ends
    have forward : sliceForward i a.1 v = z := ends.2
    have forward_rule := sliceForward_displacement i (a.1,v) j
    change (if j=a.1 then (1 : ℤ) else 0) = ((sliceForward i a.1 v j).val : ℤ) -
      (v j).val + (L : ℤ)*signedSliceEdgeSeam i (a.1,v) true j at forward_rule
    rw [forward] at forward_rule
    simpa only [sign, ite_true, transverseWordStep] using forward_rule

private def signedSlicePathSeam (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (j : TransverseAxis i) : ℤ :=
  ∑ k : Fin w.length, signedSliceEdgeSeam i (transverseSlicePathBond i u w k) (w.get k).2 j

private theorem transverseSlicePrefix_zero (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) : transverseSlicePrefix i u w 0 = u := by
  funext j
  simp [transverseSlicePrefix, transversePrefixPosition, transverseWordDisplacement]

private theorem transverseSlicePath_displacement_sum (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (j : TransverseAxis i) :
    transverseWordDisplacement w j =
      ((transverseSlicePrefix i u w w.length j).val : ℤ) - (u j).val +
        (L : ℤ)*signedSlicePathSeam i u w j := by
  let rep (k : ℕ) : ℤ := (transverseSlicePrefix i u w k j).val
  have indexed : (∑ k : Fin w.length, transverseWordStep (w.get k) j) = transverseWordDisplacement w j := by
    calc
      _ = ((List.ofFn w.get).map (fun a => transverseWordStep a j)).sum := by
        simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      _ = _ := by rw [List.ofFn_get]; rfl
  have step_sum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun k _ => transverseSlicePathBond_displacement i u w k j)
  rw [indexed, Finset.sum_add_distrib, ← Finset.mul_sum] at step_sum
  have changes :
      (∑ k : Fin w.length, (rep (k.val+1) - rep k.val)) = rep w.length - rep 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => rep (n+1)-rep n) w.length, Finset.sum_range_sub]
  change transverseWordDisplacement w j =
    (∑ k : Fin w.length, (rep (k.val+1) - rep k.val)) + (L : ℤ)*signedSlicePathSeam i u w j at step_sum
  rw [changes] at step_sum
  simpa only [rep, transverseSlicePrefix_zero] using step_sum

private theorem transverseSliceChainSeam_eq_signed_path (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (mono : OneSignPerAxis w)
    (short : w.length < L) (j : TransverseAxis i) :
    transverseChainSeam i (Finset.univ.image (transverseSlicePathBond i u w)) j =
      (signedSlicePathSeam i u w j : Bit) := by
  have card := (transverseSlice_simplePath_of_monotone_word i u w mono short).2
  have inj : Set.InjOn (transverseSlicePathBond i u w) (Finset.univ : Finset (Fin w.length)) := by
    apply Finset.injOn_of_card_image_eq
    simpa only [Finset.card_univ, Fintype.card_fin] using card
  unfold transverseChainSeam signedSlicePathSeam
  simp only [Finset.sum_apply, Int.cast_sum]
  rw [Finset.sum_image inj]
  exact Finset.sum_congr rfl fun k _ => (signedSliceEdgeSeam_bit _ _ _ _).symm

/-- An assembled layer cycle that closes in the integer transverse
lattice has no transverse winding and has exactly its axial bit. -/
theorem layerWordChain_homology (hL : 5 ≤ L) (i : Axis) (base : SliceSite L i)
    (words : AxialLayerWords L i) (balance : layerWordDisplacement i words = 0)
    (monotone : ∀ r, OneSignPerAxis (words r)) (short : ∀ r, (words r).length < L) :
    h (layerWordChain hL i base words) = Pi.single i (1 : Bit) := by
  funext d
  by_cases axis : d=i
  · subst d
    rw [Pi.single_eq_same]
    exact layerWordChain_axial_one hL i base words balance monotone short
  · let j : TransverseAxis i := ⟨d,axis⟩
    let shift (r : Fin L) : ℤ := (layerWordStart i base words r j).val
    let seam (r : Fin L) : ℤ := signedSlicePathSeam i (layerWordStart i base words r) (words r) j
    have each (r : Fin L) : transverseWordDisplacement (words r) j =
        shift (r+1) - shift r + (L : ℤ)*seam r := by
      have step := transverseSlicePath_displacement_sum i (layerWordStart i base words r) (words r) j
      rw [layerWordPath_end i base words balance r] at step
      exact step
    have sum_steps := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => each r)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at sum_steps
    have residue_sum : (∑ r : Fin L, shift (r+1)) = ∑ r : Fin L, shift r :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin L)) shift
    have displacement_zero : (∑ r : Fin L, transverseWordDisplacement (words r) j) = 0 := by
      simpa only [layerWordDisplacement, Finset.sum_apply, Pi.zero_apply] using congrFun balance j
    rw [displacement_zero, residue_sum, sub_self, zero_add] at sum_steps
    have period_ne : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
    have seam_zero : (∑ r : Fin L, seam r) = 0 :=
      (mul_eq_zero.mp sum_steps.symm).resolve_left period_ne
    have trans := congrFun (slice_transverse_homology hL i (layerWordLongitudinal i base words)
      (layerWordTransverse i base words)) j
    change h (layerWordChain hL i base words) d =
      (∑ r : Fin L, transverseChainSeam i (layerWordTransverse i base words r)) j at trans
    rw [trans, Finset.sum_apply]
    have cast (r : Fin L) : transverseChainSeam i (layerWordTransverse i base words r) j = (seam r : Bit) :=
      transverseSliceChainSeam_eq_signed_path i _ _ (monotone r) (short r) j
    simp_rw [cast]
    rw [← Int.cast_sum, seam_zero, Int.cast_zero, Pi.single_eq_of_ne axis]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdLayerSeam

-- P1 SOURCE PaperA.DeepColdLayerConnectivity block
/-
module

public import PaperA.DeepColdLayerCycles
public import PaperA.IsingStaticWholeComponents

/-! The assembled edge set is connected. Each transverse path joins
its layer entry to the unique outgoing longitudinal bond, and the
cyclic longitudinal walk reaches every layer. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Torus PaperA.Ising
open PaperA.Relay.Current PaperA.Relay.Exchange

variable {V E : Type*}

private theorem simplePath_reach_and_edge_reach {G : Graph V E} {u v : V}
    {A : Finset E} {P : Finset V} (path : SimplePath G u v A P) :
    Reach G A u v ∧ (∀ e ∈ A, Reach G A u (G.src e) ∧ Reach G A u (G.dst e)) := by
  induction path with
  | nil u =>
    exact ⟨.refl, fun e he => (Finset.notMem_empty e he).elim⟩
  | @cons u x v a A S ends freshV freshE path ih =>
    have head : Reach G (insert a A) u x :=
      Relation.ReflTransGen.single ⟨a,Finset.mem_insert_self _ _,ends⟩
    have extending : A ⊆ insert a A := fun _ h => Finset.mem_insert_of_mem h
    refine ⟨head.trans (reach_mono G extending ih.1), ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | old
    · rcases ends with fst | fst
      · exact ⟨fst.1 ▸ .refl, fst.2 ▸ head⟩
      · exact ⟨fst.1 ▸ head, fst.2 ▸ .refl⟩
    · exact ⟨head.trans (reach_mono G extending (ih.2 e old).1),
        head.trans (reach_mono G extending (ih.2 e old).2)⟩

variable {L : ℕ} [NeZero L]

theorem layerWordSupport_transverse_mem (hL : 5 ≤ L) (i : Axis) (base : SliceSite L i)
    (words : AxialLayerWords L i) (r : Fin L) (e : SliceBond L i) :
    transverseSliceBond hL i r e ∈ layerWordSupport hL i base words ↔
      e ∈ layerWordTransverse i base words r := by
  rw [layerWordSupport, mem_edgeSupport, layerWordChain, assembleSlices_transverse]
  simp [edgeBits]

theorem layerWordSupport_longitudinal_mem (hL : 5 ≤ L) (i : Axis) (base : SliceSite L i)
    (words : AxialLayerWords L i) (r : Fin L) (u : SliceSite L i) :
    longitudinalSliceBond hL i r u ∈ layerWordSupport hL i base words ↔
      u = layerWordStart i base words (r+1) := by
  rw [layerWordSupport, mem_edgeSupport, layerWordChain, assembleSlices_longitudinal]
  by_cases same : u = layerWordStart i base words (r+1) <;>
    simp [layerWordLongitudinal, same]

private theorem transverse_reach_embeds (hL : 5 ≤ L) (i : Axis) (base : SliceSite L i)
    (words : AxialLayerWords L i) (r : Fin L) {u v : SliceSite L i}
    (path : Reach (transverseSliceGraph L i) (layerWordTransverse i base words r) u v) :
    Reach (graph L) (layerWordSupport hL i base words)
      (sliceVertexEquiv L i (r,u)) (sliceVertexEquiv L i (r,v)) := by
  induction path with
  | refl => exact .refl
  | @tail a b prev step ih =>
    obtain ⟨e, he, ends⟩ := step
    refine ih.tail ⟨transverseSliceBond hL i r e,
      (layerWordSupport_transverse_mem hL i base words r e).mpr he, ?_⟩
    have physical := transverseSliceBond_ends hL i r e
    change OrientedEnds (graph L) (transverseSliceBond hL i r e)
      (sliceVertexEquiv L i (r,(transverseSliceGraph L i).src e))
      (sliceVertexEquiv L i (r,(transverseSliceGraph L i).dst e)) at physical
    rcases ends with ⟨src,dst⟩ | ⟨src,dst⟩
    · rwa [src,dst] at physical
    · rw [src,dst] at physical
      exact physical.symm

private theorem layerPath_reaches (i : Axis) (base : SliceSite L i) (words : AxialLayerWords L i)
    (balance : layerWordDisplacement i words = 0)
    (monotone : ∀ r, OneSignPerAxis (words r)) (short : ∀ r, (words r).length < L) (r : Fin L) :
    Reach (transverseSliceGraph L i) (layerWordTransverse i base words r)
      (layerWordStart i base words r) (layerWordStart i base words (r+1)) ∧
    (∀ e ∈ layerWordTransverse i base words r, Reach (transverseSliceGraph L i)
      (layerWordTransverse i base words r) (layerWordStart i base words r) ((transverseSliceGraph L i).src e) ∧
      Reach (transverseSliceGraph L i)
      (layerWordTransverse i base words r) (layerWordStart i base words r) ((transverseSliceGraph L i).dst e)) := by
  have simple := (transverseSlice_simplePath_of_monotone_word i (layerWordStart i base words r)
    (words r) (monotone r) (short r)).1
  rw [layerWordPath_end i base words balance] at simple
  exact simplePath_reach_and_edge_reach simple

/-- All occupied bonds of the assembled chain belong to one physical
component. In particular cavity insertion uses the assembled support
as one whole component. -/
theorem layerWordSupport_whole (hL : 5 ≤ L) (i : Axis) (base : SliceSite L i)
    (words : AxialLayerWords L i) (balance : layerWordDisplacement i words = 0)
    (monotone : ∀ r, OneSignPerAxis (words r)) (short : ∀ r, (words r).length < L) :
    Whole (graph L) (layerWordSupport hL i base words) (layerWordSupport hL i base words) := by
  let G := graph L
  let C := layerWordSupport hL i base words
  let start (r : Fin L) := sliceVertexEquiv L i (r,layerWordStart i base words r)
  let exit (r : Fin L) := sliceVertexEquiv L i (r,layerWordStart i base words (r+1))
  let forward (r : Fin L) := longitudinalSliceBond hL i r (layerWordStart i base words (r+1))
  have forward_mem (r : Fin L) : forward r ∈ C :=
    (layerWordSupport_longitudinal_mem hL i base words _ _).mpr rfl
  have forward_ends (r : Fin L) : OrientedEnds G (forward r) (exit r) (start (r+1)) :=
    longitudinalSliceBond_ends hL i r _
  have through_layer (r : Fin L) : Reach G C (start r) (exit r) :=
    transverse_reach_embeds hL i base words r (layerPath_reaches i base words balance monotone short r).1
  have advance (r : Fin L) : Reach G C (start r) (start (r+1)) :=
    (through_layer r).tail ⟨forward r,forward_mem r,forward_ends r⟩
  have all_layers (n : ℕ) (hn : n < L) : Reach G C (start 0) (start ⟨n,hn⟩) := by
    induction n with
    | zero =>
      have equal : (⟨0,hn⟩ : Fin L) = 0 := rfl
      rw [equal]
    | succ n ih =>
      have prev : n < L := by omega
      have index : (⟨n+1,hn⟩ : Fin L) = (⟨n,prev⟩ : Fin L)+1 :=
        (Fin.ext (Fin.val_add_one_of_lt' hn)).symm
      rw [index]
      exact (ih prev).trans (advance ⟨n,prev⟩)
  have every_bond (e : Bond L) (he : e ∈ C) : Reach G C (start 0) (G.src e) := by
    obtain ⟨⟨r,u | d⟩,rfl⟩ := (sliceBondEquiv hL i).surjective e
    · change longitudinalSliceBond hL i r u ∈ C at he
      have equal := (layerWordSupport_longitudinal_mem hL i base words r u).mp he
      change Reach G C (start 0) (G.src (longitudinalSliceBond hL i r u))
      rw [equal]
      change Reach G C (start 0) (G.src (forward r))
      rcases forward_ends r with ends | ends
      · rw [ends.1]
        exact (all_layers r.val r.isLt).trans (through_layer r)
      · rw [ends.1]
        exact all_layers (r+1).val (r+1).isLt
    · change transverseSliceBond hL i r d ∈ C at he
      have local_mem := (layerWordSupport_transverse_mem hL i base words r d).mp he
      have from_start := (layerPath_reaches i base words balance monotone short r).2 d local_mem
      have ends := transverseSliceBond_ends hL i r d
      change OrientedEnds G (transverseSliceBond hL i r d)
        (sliceVertexEquiv L i (r,(transverseSliceGraph L i).src d))
        (sliceVertexEquiv L i (r,(transverseSliceGraph L i).dst d)) at ends
      change Reach G C (start 0) (G.src (transverseSliceBond hL i r d))
      rcases ends with endpoints | endpoints
      · rw [endpoints.1]
        exact (all_layers r.val r.isLt).trans (transverse_reach_embeds hL i base words r from_start.1)
      · rw [endpoints.1]
        exact (all_layers r.val r.isLt).trans (transverse_reach_embeds hL i base words r from_start.2)
  refine ⟨⟨forward 0,forward_mem 0⟩,fun _ he => he, ?_,fun _ _ _ he _ => he⟩
  intro a ha b hb
  have same := ((componentOf_eq_iff_reach G C _ _).mpr (every_bond a ha)).symm.trans
    ((componentOf_eq_iff_reach G C _ _).mpr (every_bond b hb))
  exact connected_bonds_of_reach ((componentOf_eq_iff_reach G C _ _).mp same) ha hb (.inl rfl) (.inl rfl)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdLayerConnectivity

-- P1 SOURCE PaperA.DeepColdLayerRecovery block
/-
module

public import PaperA.DeepColdLayerSeam

/-! A simple indexed path can be read back from its edge support and
its initial vertex. In a transverse slice the recovered directed bonds
then recover the original signed transverse word. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising PaperA.Relay.Current

variable {V E : Type*}

private theorem path_index_zero_of_incident_at_start (G : Graph V E) {n : ℕ}
    (vertex : Fin (n+1) → V) (bond : Fin n → E)
    (injective : Function.Injective vertex)
    (ends : ∀ j : Fin n, OrientedEnds G (bond j) (vertex j.castSucc) (vertex j.succ))
    (j : Fin n) (incident : G.src (bond j) = vertex 0 ∨ G.dst (bond j) = vertex 0) : j.val = 0 := by
  have touches : vertex j.castSucc = vertex 0 ∨ vertex j.succ = vertex 0 := by
    rcases incident with atSrc | atDst <;> rcases ends j with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl (a.symm.trans atSrc)
    · exact Or.inr (a.symm.trans atSrc)
    · exact Or.inr (b.symm.trans atDst)
    · exact Or.inl (b.symm.trans atDst)
  rcases touches with same | impossible
  · exact congrArg Fin.val (injective same)
  · exact (Fin.succ_ne_zero j (injective impossible)).elim

private theorem pathImage_fin_succ [DecidableEq E] {n : ℕ} (f : Fin (n+1) → E) :
    Finset.univ.image f = insert (f 0) (Finset.univ.image (fun j : Fin n => f j.succ)) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨j,rfl⟩
    exact Fin.cases (.inl rfl) (fun k => .inr ⟨k,rfl⟩) j
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨j.succ,rfl⟩

private theorem recover_indexed_path [DecidableEq E] (G : Graph V E) (n : ℕ)
    (v w : Fin (n+1) → V) (p q : Fin n → E)
    (v_injective : Function.Injective v) (w_injective : Function.Injective w)
    (p_ends : ∀ j : Fin n, OrientedEnds G (p j) (v j.castSucc) (v j.succ))
    (q_ends : ∀ j : Fin n, OrientedEnds G (q j) (w j.castSucc) (w j.succ))
    (support : Finset.univ.image p = Finset.univ.image q) (start : v 0 = w 0) :
    v = w ∧ p = q := by
  induction n with
  | zero =>
    constructor
    · funext j
      have j0 : j = 0 := Fin.ext (by have := j.isLt; omega)
      rwa [j0]
    · funext j
      exact Fin.elim0 j
  | succ n ih =>
    let vTail (j : Fin (n+1)) := v j.succ
    let wTail (j : Fin (n+1)) := w j.succ
    let pTail (j : Fin n) := p j.succ
    let qTail (j : Fin n) := q j.succ
    have sourceP : OrientedEnds G (p 0) (v 0) (vTail 0) := by
      simpa only [vTail, Fin.castSucc_zero] using p_ends 0
    have sourceQ : OrientedEnds G (q 0) (w 0) (wTail 0) := by
      simpa only [wTail, Fin.castSucc_zero] using q_ends 0
    have hitP : (G.src (p 0) = v 0 ∨ G.dst (p 0) = v 0) :=
      sourceP.elim (fun h => .inl h.1) (fun h => .inr h.2)
    have hitQ : (G.src (q 0) = w 0 ∨ G.dst (q 0) = w 0) :=
      sourceQ.elim (fun h => .inl h.1) (fun h => .inr h.2)
    have first_bond : p 0 = q 0 := by
      have member : p 0 ∈ Finset.univ.image q := by
        rw [← support]
        exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp member
      have q_hit : G.src (q j) = w 0 ∨ G.dst (q j) = w 0 := by
        rw [eq,← start]
        exact hitP
      have j0 := path_index_zero_of_incident_at_start G w q w_injective q_ends j q_hit
      exact eq.symm.trans (congrArg q (Fin.ext j0))
    have first_next : vTail 0 = wTail 0 := by
      have distinct : vTail 0 ≠ v 0 := fun eq => Fin.succ_ne_zero _
        (v_injective eq)
      rw [← first_bond] at sourceQ
      rcases sourceP with ⟨pSrc,pDst⟩ | ⟨pSrc,pDst⟩ <;>
        rcases sourceQ with ⟨qSrc,qDst⟩ | ⟨qSrc,qDst⟩
      · exact pDst.symm.trans qDst
      · exact (distinct (pDst.symm.trans (qDst.trans start.symm))).elim
      · exact (distinct (pSrc.symm.trans (qSrc.trans start.symm))).elim
      · exact pSrc.symm.trans qSrc
    have pFresh : p 0 ∉ Finset.univ.image pTail := by
      rintro present
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp present
      have j0 := path_index_zero_of_incident_at_start G v p v_injective p_ends j.succ (by
        change p j.succ = p 0 at eq
        rwa [eq])
      exact Fin.succ_ne_zero _ (Fin.ext j0)
    have qFresh : q 0 ∉ Finset.univ.image qTail := by
      rintro present
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp present
      have j0 := path_index_zero_of_incident_at_start G w q w_injective q_ends j.succ (by
        change q j.succ = q 0 at eq
        rwa [eq])
      exact Fin.succ_ne_zero _ (Fin.ext j0)
    have equal_tail : Finset.univ.image pTail = Finset.univ.image qTail := by
      rw [pathImage_fin_succ p, pathImage_fin_succ q] at support
      change insert (p 0) (Finset.univ.image pTail) = insert (q 0) (Finset.univ.image qTail) at support
      ext e
      by_cases same : e = p 0
      · exact iff_of_false (by simpa [same] using pFresh) (by simpa [same, first_bond] using qFresh)
      · have diff : e ≠ q 0 := by rwa [← first_bond]
        have he := Finset.ext_iff.mp support e
        simpa [same,diff] using he
    have vi : Function.Injective vTail := v_injective.comp (Fin.succ_injective (n+1))
    have wi : Function.Injective wTail := w_injective.comp (Fin.succ_injective (n+1))
    have pe (j : Fin n) : OrientedEnds G (pTail j) (vTail j.castSucc) (vTail j.succ) := by
      simpa only [pTail, vTail, Fin.castSucc_succ] using p_ends j.succ
    have qe (j : Fin n) : OrientedEnds G (qTail j) (wTail j.castSucc) (wTail j.succ) := by
      simpa only [qTail, wTail, Fin.castSucc_succ] using q_ends j.succ
    obtain ⟨vertices,bonds⟩ := ih vTail wTail pTail qTail vi wi pe qe equal_tail first_next
    constructor
    · funext j
      exact Fin.cases start (fun k => congrFun vertices k) j
    · funext j
      exact Fin.cases first_bond (fun k => congrFun bonds k) j

variable {L : ℕ} [NeZero L]

private theorem transverseSlicePrefix_injective (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (mono : OneSignPerAxis w) (short : w.length < L) :
    Function.Injective (fun k : Fin (w.length+1) => transverseSlicePrefix i u w k.val) := by
  intro m n eq
  apply transversePrefixPosition_injective (fun d => ZMod.finEquiv L (u d)) w mono short
  funext j
  exact (ZMod.finEquiv L).symm.injective (congrFun eq j)

private theorem transverseSlicePathBond_oriented (i : Axis) (u : SliceSite L i)
    (w : List (TransverseLetter (TransverseAxis i))) (k : Fin w.length) :
    OrientedEnds (transverseSliceGraph L i) (transverseSlicePathBond i u w k)
      (transverseSlicePrefix i u w k.val) (transverseSlicePrefix i u w (k.val+1)) := by
  have ends := transverseSlicePathBond_signed_ends i u w k
  cases sign : (w.get k).2
  · exact Or.inr (by simpa only [sign, Bool.false_eq_true, ite_false] using ends)
  · exact Or.inl (by simpa only [sign, ite_true] using ends)

theorem transverseSlicePathBond_support_injective (i : Axis) (u : SliceSite L i)
    (p q : List (TransverseLetter (TransverseAxis i)))
    (pMono : OneSignPerAxis p) (qMono : OneSignPerAxis q)
    (pShort : p.length < L) (qShort : q.length < L)
    (same : Finset.univ.image (transverseSlicePathBond i u p) =
      Finset.univ.image (transverseSlicePathBond i u q)) :
    p = q := by
  have pCard := (transverseSlice_simplePath_of_monotone_word i u p pMono pShort).2
  have qCard := (transverseSlice_simplePath_of_monotone_word i u q qMono qShort).2
  have length_eq : p.length = q.length := by rw [← pCard, same, qCard]
  let v (k : Fin (p.length+1)) := transverseSlicePrefix i u p k.val
  let w (k : Fin (p.length+1)) := transverseSlicePrefix i u q k.val
  let pp := transverseSlicePathBond i u p
  let qq (k : Fin p.length) := transverseSlicePathBond i u q (Fin.cast length_eq k)
  have w_inj : Function.Injective w := by
    intro x y he
    have same := transverseSlicePrefix_injective i u q qMono qShort
      (a₁ := Fin.cast (congrArg (· + 1) length_eq) x)
      (a₂ := Fin.cast (congrArg (· + 1) length_eq) y) he
    exact Fin.ext (congrArg (fun k : Fin (q.length+1) => k.val) same)
  have q_image : Finset.univ.image qq = Finset.univ.image (transverseSlicePathBond i u q) := by
    ext e
    constructor
    · rintro member
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp member
      exact Finset.mem_image.mpr ⟨Fin.cast length_eq k,Finset.mem_univ _,rfl⟩
    · rintro member
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp member
      exact Finset.mem_image.mpr ⟨Fin.cast length_eq.symm k,Finset.mem_univ _,by simp [qq]⟩
  have start : v 0 = w 0 := by
    funext j
    simp [v, w, transverseSlicePrefix, transversePrefixPosition, transverseWordDisplacement]
  have pEnds (k : Fin p.length) : OrientedEnds (transverseSliceGraph L i) (pp k)
      (v k.castSucc) (v k.succ) := transverseSlicePathBond_oriented i u p k
  have qEnds (k : Fin p.length) : OrientedEnds (transverseSliceGraph L i) (qq k)
      (w k.castSucc) (w k.succ) := transverseSlicePathBond_oriented i u q (Fin.cast length_eq k)
  obtain ⟨vertices,bonds⟩ := recover_indexed_path (transverseSliceGraph L i) p.length v w pp qq
    (transverseSlicePrefix_injective i u p pMono pShort) w_inj pEnds qEnds (same.trans q_image.symm) start
  apply List.ext_get length_eq
  intro k hp hq
  let kp := (⟨k,hp⟩ : Fin p.length)
  let kq := (⟨k,hq⟩ : Fin q.length)
  let pa := p.get kp
  let qa := q.get kq
  have same_bond : transverseSlicePathBond i u p kp = transverseSlicePathBond i u q kq :=
    congrFun bonds kp
  have axes : pa.1 = qa.1 := congrArg (fun e : SliceBond L i => e.1) same_bond
  have anchor := congrArg Prod.snd same_bond
  change (if pa.2 then v kp.castSucc else v kp.succ) =
    (if qa.2 then w kp.castSucc else w kp.succ) at anchor
  have current := congrFun vertices kp.castSucc
  have following := congrFun vertices kp.succ
  have different : v kp.castSucc ≠ v kp.succ := by
    intro eq
    have bad := transverseSlicePrefix_injective i u p pMono pShort eq
    have indices := congrArg Fin.val bad
    simp only [Fin.val_castSucc, Fin.val_succ] at indices
    omega
  change pa = qa
  apply Prod.ext axes
  cases ps : pa.2 <;> cases qs : qa.2
  · rfl
  · simp only [ps, qs, Bool.false_eq_true, ite_false, ite_true] at anchor
    exact (different (current.trans anchor.symm)).elim
  · simp only [ps, qs, Bool.false_eq_true, ite_false, ite_true] at anchor
    exact (different (anchor.trans following.symm)).elim
  · rfl

/-- The actual torus support remembers the initial site and every
layer word. Thus the product of the number of initial sites and the
weight of the returning words counts distinct cycle supports. -/
theorem layerWordSupport_injective (hL : 5 ≤ L) (i : Axis)
    (base base' : SliceSite L i) (p q : AxialLayerWords L i)
    (pMono : ∀ r, OneSignPerAxis (p r)) (qMono : ∀ r, OneSignPerAxis (q r))
    (pShort : ∀ r, (p r).length < L) (qShort : ∀ r, (q r).length < L)
    (same : layerWordSupport hL i base p = layerWordSupport hL i base' q) :
    base = base' ∧ p = q := by
  have chain : layerWordChain hL i base p = layerWordChain hL i base' q := by
    simpa only [layerWordSupport, edgeBits_edgeSupport] using congrArg edgeBits same
  have longitudinal := congrArg (sliceLongitudinal hL i) chain
  simp only [layerWordChain, sliceLongitudinal_assemble] at longitudinal
  have next (r : Fin L) : layerWordStart i base p (r+1) = layerWordStart i base' q (r+1) := by
    let site := layerWordStart i base p (r+1)
    have bit := congrFun (congrFun longitudinal r) site
    by_contra unlike
    change site ≠ layerWordStart i base' q (r+1) at unlike
    simp [layerWordLongitudinal, site, unlike] at bit
  have sites (r : Fin L) : layerWordStart i base p r = layerWordStart i base' q r := by
    simpa only [sub_add_cancel] using next (r-1)
  have start := sites 0
  rw [layerWordStart_zero, layerWordStart_zero] at start
  refine ⟨start, ?_⟩
  have transverse := congrArg (sliceTransverse hL i) chain
  simp only [layerWordChain, sliceTransverse_assemble] at transverse
  funext r
  have paths := congrFun transverse r
  unfold layerWordTransverse at paths
  rw [← sites r] at paths
  exact transverseSlicePathBond_support_injective i _ _ _ (pMono r) (qMono r)
    (pShort r) (qShort r) paths


end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdLayerRecovery

-- P1 SOURCE PaperA.DeepColdNativeCycleFamily block
/-
module

public import PaperA.DeepColdLayerRecovery
public import PaperA.DeepColdLayerConnectivity
public import PaperA.DeepColdCycleAssembly

/-! The finite monotone cycle family of Appendix J. The exact counting
uses the injective readback of its starting site and layer words. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising
open PaperA.Relay.Current PaperA.Relay.Exchange

variable {L : ℕ} [NeZero L]

private abbrev LayerChoice (L : ℕ) (i : Axis) (K : ℕ) :=
  Fin L → TransverseMonotoneWord (TransverseAxis i) K

private abbrev ReturningLayerChoice (L : ℕ) (i : Axis) (K : ℕ) :=
  {p : LayerChoice L i K //
    tupleDisplacement (fun w : TransverseMonotoneWord (TransverseAxis i) K =>
      transverseWordDisplacement w.val) p = 0}

private def chosenLayerWords (i : Axis) {K : ℕ} (p : ReturningLayerChoice L i K) : AxialLayerWords L i :=
  fun r => (p.val r).val

omit [NeZero L] in
private theorem chosenLayerWords_balance (i : Axis) {K : ℕ} (p : ReturningLayerChoice L i K) :
    layerWordDisplacement i (chosenLayerWords i p) = 0 := p.property

omit [NeZero L] in
private theorem chosenLayerWords_monotone (i : Axis) {K : ℕ} (p : ReturningLayerChoice L i K) (r : Fin L) :
    OneSignPerAxis (chosenLayerWords i p r) :=
  ((mem_monotoneTransverseWords K (p.val r).val).mp (p.val r).property).2

omit [NeZero L] in
private theorem chosenLayerWords_short (i : Axis) {K : ℕ} (short : K < L)
    (p : ReturningLayerChoice L i K) (r : Fin L) :
    (chosenLayerWords i p r).length < L :=
  (((mem_monotoneTransverseWords K (p.val r).val).mp (p.val r).property).1).trans_lt short

private def monotoneCycleFromLayers (hL : 5 ≤ L) (i : Axis) (K : ℕ)
    (p : SliceSite L i × ReturningLayerChoice L i K) : Finset (Bond L) :=
  layerWordSupport hL i p.1 (chosenLayerWords i p.2)

private theorem monotoneCycleFromLayers_injective (hL : 5 ≤ L) (i : Axis) {K : ℕ} (short : K < L) :
    Function.Injective (monotoneCycleFromLayers hL i K) := by
  intro a b same
  obtain ⟨site, words⟩ := layerWordSupport_injective hL i a.1 b.1 (chosenLayerWords i a.2) (chosenLayerWords i b.2)
    (chosenLayerWords_monotone i a.2) (chosenLayerWords_monotone i b.2)
    (chosenLayerWords_short i short a.2) (chosenLayerWords_short i short b.2) same
  apply Prod.ext site
  apply Subtype.ext
  funext r
  exact Subtype.ext (congrFun words r)

private theorem monotoneCycleFromLayers_admissible (hL : 5 ≤ L) (i : Axis) {K : ℕ} (short : K < L)
    (p : SliceSite L i × ReturningLayerChoice L i K) :
    Whole (graph L) (monotoneCycleFromLayers hL i K p) (monotoneCycleFromLayers hL i K p) ∧
      HasWindingCharge (graph L) h (Pi.single i (1 : Bit)) (monotoneCycleFromLayers hL i K p) := by
  let w := chosenLayerWords i p.2
  have balance := chosenLayerWords_balance i p.2
  have mono := chosenLayerWords_monotone i p.2
  have fits := chosenLayerWords_short i short p.2
  refine ⟨layerWordSupport_whole hL i p.1 w balance mono fits, ?_⟩
  have even_cycle := layerWordChain_even hL i p.1 w balance mono fits
  have homology := layerWordChain_homology hL i p.1 w balance mono fits
  simpa only [HasWindingCharge, even, monotoneCycleFromLayers, layerWordSupport, edgeBits_edgeSupport]
    using And.intro even_cycle homology

theorem transverseAxis_card (i : Axis) : Fintype.card (TransverseAxis i) = 3 := by
  change Fintype.card {j : Axis // ¬ j = i} = 3
  rw [Fintype.card_subtype_compl]
  have singleton : Fintype.card {j : Axis // j = i} = 1 := Fintype.card_unique
  rw [singleton]
  decide

omit [NeZero L] in
private theorem transverseSite_card (i : Axis) : Fintype.card (SliceSite L i) = L^3 := by
  simp [SliceSite, Fintype.card_pi]

omit [NeZero L] in
private theorem returningLayerWeight (i : Axis) (K : ℕ) (y : ℝ) :
    (∑ p : ReturningLayerChoice L i K, ∏ r : Fin L, y^((p.val r).val.length)) =
      zeroDisplacementWeight
        (fun w : TransverseMonotoneWord (TransverseAxis i) K => transverseWordDisplacement w.val)
        (fun w => y^w.val.length) L := by
  let good (p : LayerChoice L i K) : Prop :=
    tupleDisplacement (fun w : TransverseMonotoneWord (TransverseAxis i) K =>
      transverseWordDisplacement w.val) p = 0
  let weight (p : LayerChoice L i K) := ∏ r : Fin L, y^((p r).val.length)
  calc
    _ = ∑ p ∈ Finset.univ.filter good, weight p :=
      (Finset.sum_subtype _ (fun p => by simp [good]) weight).symm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hg : good p <;> simp [good, weight, tupleWeight] at hg ⊢

private theorem weight_mono_cycle_from_layers (hL : 5 ≤ L) (i : Axis) {K : ℕ}
    (short : K < L) (p : SliceSite L i × ReturningLayerChoice L i K) (y : ℝ) :
    y^(monotoneCycleFromLayers hL i K p).card = y^L * (∏ r : Fin L, y^((p.2.val r).val.length)) := by
  rw [monotoneCycleFromLayers, layerWordSupport_card hL i _ _ (chosenLayerWords_monotone i p.2)
    (chosenLayerWords_short i short p.2), pow_add, ← Finset.prod_pow_eq_pow_sum]
  rfl

/-- The actual weighted monotone-cycle family gives the finite axial
ratio bound for every transverse cutoff strictly below the period. -/
theorem native_deepCold_winding_ratio_ge_monotone (hL : 5 ≤ L) (i : Axis) {w : ℝ}
    (cold : Real.exp (-w) ≤ 1/8) {K : ℕ} (short : K < L) :
    let y := Real.exp (-w) / (deepColdInsertionFactor L (Real.exp (-w)))^7
    y^L * (monotoneTransversePartial (TransverseAxis i) K y)^(L-1) /
      (16*((L*K+1 : ℕ) : ℝ)^3) ≤ nativeWindingRatio (L := L) w i := by
  let x := Real.exp (-w)
  let y := x/(deepColdInsertionFactor L x)^7
  let family := Finset.univ.image (monotoneCycleFromLayers hL i K)
  let mass := zeroDisplacementWeight
    (fun w : TransverseMonotoneWord (TransverseAxis i) K => transverseWordDisplacement w.val)
    (fun w => y^w.val.length) L
  let g := monotoneTransversePartial (TransverseAxis i) K y
  let B : ℝ := ((L*K+1 : ℕ) : ℝ)^3
  change y^L * g^(L-1)/(16*B) ≤ nativeWindingRatio (L := L) w i
  have admissible (C : Finset (Bond L)) (member : C ∈ family) :
      Whole (graph L) C C ∧ HasWindingCharge (graph L) h (Pi.single i (1 : Bit)) C := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp member
    exact monotoneCycleFromLayers_admissible hL i short p
  have deep := native_axial_winding_ratio_ge_cycle_family hL i cold family admissible
  have sum_weight : (∑ C ∈ family, y^C.card) = (L : ℝ)^3 * (y^L * mass) := by
    unfold family
    rw [Finset.sum_image (monotoneCycleFromLayers_injective hL i short).injOn, Fintype.sum_prod_type]
    simp_rw [weight_mono_cycle_from_layers hL i short, ← Finset.mul_sum, returningLayerWeight]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, transverseSite_card, Nat.cast_pow]
    change y^L * ((L : ℝ)^3 * mass) = _
    ring
  change (∑ C ∈ family, y^C.card)/(16*(L : ℝ)^3) ≤ _ at deep
  rw [sum_weight] at deep
  have Lpos : 0 < (L : ℝ) := by
    exact_mod_cast (show 0 < L by omega)
  have reduced : (L : ℝ)^3 * (y^L * mass)/(16*(L : ℝ)^3) = y^L*mass/16 := by
    field_simp [Lpos.ne']
  rw [reduced] at deep
  have y_nonneg : 0 ≤ y := by unfold y x deepColdInsertionFactor; positivity
  have lower : g^(L-1)/B ≤ mass := by
    have := monotoneTransverse_return_weight_ge (J := TransverseAxis i) K L y_nonneg
    simpa only [transverseAxis_card] using this
  calc
    _ = y^L * (g^(L-1)/B)/16 := by ring
    _ ≤ y^L*mass/16 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left lower (pow_nonneg y_nonneg _)) (by norm_num)
    _ ≤ _ := deep

/-- The first line of the deep-cold finite winding lower certificate
from the manuscript, with denominator 16 L^6. -/
theorem native_deepCold_winding_ratio_finite_lower (hL : 5 ≤ L) (i : Axis) {w : ℝ}
    (cold : Real.exp (-w) ≤ 1/8) :
    let y := Real.exp (-w) / (deepColdInsertionFactor L (Real.exp (-w)))^7
    y^L * (monotoneTransversePartial (TransverseAxis i) (L-1) y)^(L-1) /
      (16*(L : ℝ)^6) ≤ nativeWindingRatio (L := L) w i := by
  intro y
  have Lpos : 0 < L := by omega
  have short : L-1<L := by omega
  have simple := native_deepCold_winding_ratio_ge_monotone hL i cold short
  have count : L*(L-1)+1 ≤ L*L := calc
    _ ≤ L*(L-1)+L := Nat.add_le_add_left (by omega) _
    _ = _ := by
      rw [← Nat.mul_succ]
      exact congrArg (L*·) (Nat.sub_add_cancel Lpos)
  have scale : 16*((L*(L-1)+1 : ℕ) : ℝ)^3 ≤ 16*(L : ℝ)^6 := by
    rw [show (6:ℕ) = 2*3 by decide, pow_mul, sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast count) _) (by norm_num)
  have y_nonneg : 0 ≤ y := by unfold y deepColdInsertionFactor; positivity
  have g_nonneg := zero_le_one.trans (monotoneTransversePartial_ge_one (J := TransverseAxis i) (L-1) y_nonneg)
  exact (div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg y_nonneg _) (pow_nonneg g_nonneg _))
    (by positivity) scale).trans simple

private theorem monotoneTransversePartial_ge_one_add_six (i : Axis) {K : ℕ} (one : 1 ≤ K)
    {y : ℝ} (hy : 0 ≤ y) : 1 + 6*y ≤ monotoneTransversePartial (TransverseAxis i) K y := by
  let singles : Finset (List (TransverseLetter (TransverseAxis i))) :=
    Finset.univ.image (fun a : TransverseLetter (TransverseAxis i) => [a])
  have no_empty : ([] : List (TransverseLetter (TransverseAxis i))) ∉ singles := by
    intro he
    obtain ⟨a,_,eq⟩ := Finset.mem_image.mp he
    cases eq
  have inside : insert [] singles ⊆ monotoneTransverseWords (TransverseAxis i) K := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | singleton
    · exact (mem_monotoneTransverseWords K []).mpr (by simp [OneSignPerAxis])
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp singleton
      exact (mem_monotoneTransverseWords K [a]).mpr ⟨one,by simp [OneSignPerAxis]⟩
  have exact_singles : (∑ w ∈ singles, y^w.length) = 6*y := by
    unfold singles
    have injective : Function.Injective (fun a : TransverseLetter (TransverseAxis i) => [a]) := by
      intro a b eq
      simpa using eq
    rw [Finset.sum_image injective.injOn]
    simp only [List.length_singleton, pow_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, transverseAxis_card]
    norm_num
  calc
    _ = ∑ w ∈ insert [] singles, y^w.length := by
      rw [Finset.sum_insert no_empty, exact_singles]
      simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg inside fun w _ _ => pow_nonneg hy _

private theorem deepColdInsertionFactor_lt_of_large {x : ℝ} (hx : 0 ≤ x) (hx8 : x ≤ 1/8)
    {L : ℕ} (large : 68 ≤ L) : deepColdInsertionFactor L x < 65/64 := by
  have ax1 : 8*x ≤ 1 := by linarith
  have scale : (8*x)^4 ≤ 1 := pow_le_one₀ (by positivity) ax1
  have decrease : (3/4 : ℝ)^L ≤ (3/4 : ℝ)^68 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) large
  unfold deepColdInsertionFactor
  calc
    _ ≤ 1 + (3/512 + (6035/608)*(3/4 : ℝ)^L) := by
      simpa only [one_mul] using add_le_add le_rfl
        (mul_le_mul_of_nonneg_right scale
          (show 0 ≤ 3/512 + (6035/608)*(3/4 : ℝ)^L by positivity))
    _ ≤ 1 + (3/512 + (6035/608)*(3/4 : ℝ)^68) := by gcongr
    _ < _ := by norm_num

/-- The simpler large-size lower bound in the second line of the deep-cold
finite winding estimate. -/
theorem native_deepCold_winding_ratio_large_lower {w : ℝ} {L : ℕ} [NeZero L] (i : Axis)
    (cold : Real.exp (-w) ≤ 1/8) (large : 68 ≤ L) :
    let a := 8*Real.exp (-w)
    (3/80 : ℝ) / (L : ℝ)^6 * ((a/9)*(1+2*a/3))^L ≤ nativeWindingRatio (L := L) w i := by
  let x := Real.exp (-w)
  let a := 8*x
  let ρ := deepColdInsertionFactor L x
  let y := x/ρ^7
  let g := monotoneTransversePartial (TransverseAxis i) (L-1) y
  let b := 1+2*a/3
  change (3/80 : ℝ) / (L : ℝ)^6 * ((a/9)*b)^L ≤ _
  have hx : 0 < x := Real.exp_pos _
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have a1 : a ≤ 1 := by dsimp [a,x]; linarith
  have rho_pos : 0 < ρ := by dsimp [ρ,deepColdInsertionFactor]; positivity
  have factor : ρ^7 ≤ (9/8 : ℝ) :=
    (pow_le_pow_left₀ rho_pos.le (deepColdInsertionFactor_lt_of_large hx.le cold large).le _).trans
      (by norm_num)
  have activity : a/9 ≤ y := by
    have eq : a/9 = x/(9/8) := by dsimp [a]; ring
    rw [eq]
    exact div_le_div_of_nonneg_left hx.le (pow_pos rho_pos _) factor
  have y_nonneg : 0 ≤ y := by dsimp [y]; positivity
  have b_nonneg : 0 ≤ b := by dsimp [b]; positivity
  have b_le_g : b ≤ g := by
    have inner := monotoneTransversePartial_ge_one_add_six i (show 1 ≤ L-1 by omega) y_nonneg
    dsimp [g, b]
    linarith only [activity, inner]
  have b_max : b ≤ 5/3 := by dsimp [b]; linarith
  have split : b^L = b^(L-1)*b := by
    rw [← pow_succ]
    congr 1
    omega
  have numerator : (3/5 : ℝ) * ((a/9)*b)^L ≤ y^L * g^(L-1) := calc
    _ = ((3/5 : ℝ)*b) * ((a/9)^L * b^(L-1)) := by rw [mul_pow, split]; ring
    _ ≤ 1 * ((a/9)^L * b^(L-1)) :=
      mul_le_mul_of_nonneg_right (by linarith only [b_max]) (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) activity _)
        (pow_le_pow_left₀ b_nonneg b_le_g _) (pow_nonneg b_nonneg _) (pow_nonneg y_nonneg _)
  have finite := native_deepCold_winding_ratio_finite_lower (show 5 ≤ L by omega) i cold
  change y^L*g^(L-1)/(16*(L : ℝ)^6) ≤ _ at finite
  calc
    _ = ((3/5 : ℝ)*((a/9)*b)^L)/(16*(L : ℝ)^6) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right numerator (by positivity)
    _ ≤ _ := finite


end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdNativeCycleFamily

-- P1 SOURCE PaperA.DeepColdMonotoneRateLimit block
/-
module

public import PaperA.DeepColdNativeCycleFamily
public import PaperA.NativeStaticSharpFreePaths

/-! Passing from the finite winding estimate to the physical axial rate,
with a fixed cutoff on the transverse words. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open Filter
open scoped Topology
open PaperA.Ising.Xi

/-- Every fixed transverse cutoff gives an upper bound on twice the
physical axial rate. The size of the torus tends to infinity first. -/
theorem native_deepCold_rate_le_partial {w : ℝ} (cold : plusCriticalPenalty < w)
    (deep : Real.exp (-w) ≤ 1/8) (K : ℕ) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    let y := deepColdEffectiveActivity (Real.exp (-w))
    2*ξ⁻¹ ≤ -2*Real.log (y * monotoneTransversePartial (TransverseAxis 0) K y) := by
  intro hw decay ξ y
  let x := Real.exp (-w)
  let ys (L : ℕ) := x/(deepColdInsertionFactor L x)^7
  let g := monotoneTransversePartial (TransverseAxis 0) K
  have ypos : 0 < y := by dsimp [y, deepColdEffectiveActivity, deepColdInsertionLimit]; positivity
  have gpos : 0 < g y := zero_lt_one.trans_le (monotoneTransversePartial_ge_one K ypos.le)
  have ylimit : Tendsto ys atTop (𝓝 y) := tendsto_deepColdEffectiveActivityOnTorus x
  have glimit : Tendsto (fun L => g (ys L)) atTop (𝓝 (g y)) :=
    (continuous_monotoneTransversePartial K).continuousAt.tendsto.comp ylimit
  have const_div_zero (c : ℝ) : Tendsto (fun L : ℕ => c/(L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have one_sub : Tendsto (fun L : ℕ => 1 - 1/(L : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (const_div_zero 1)
  have log_div_zero : Tendsto (fun L : ℕ => Real.log (L : ℝ)/(L : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun a : ℝ => Real.log a/a) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    exact h.comp tendsto_natCast_atTop_atTop
  let b (L : ℕ) := -Real.log (ys L) - (1-1/(L : ℝ))*Real.log (g (ys L)) +
    Real.log 16/(L : ℝ) + 6*(Real.log (L : ℝ)/(L : ℝ))
  have log_y := (Real.continuousAt_log ypos.ne').tendsto.comp ylimit
  have log_g := (Real.continuousAt_log gpos.ne').tendsto.comp glimit
  have blimit : Tendsto b atTop (𝓝 (-Real.log y - Real.log (g y))) := by
    simpa only [b, Function.comp_apply, one_mul, add_zero, mul_zero] using
      (((log_y.neg.sub (one_sub.mul log_g)).add (const_div_zero (Real.log 16))).add
        (log_div_zero.const_mul (6 : ℝ)))
  have bound : ∀ᶠ L : ℕ in atTop, -Real.log (windingRatioAtSize w 0 L)/(L : ℝ) ≤ b L := by
    filter_upwards [eventually_ge_atTop (5 : ℕ), eventually_ge_atTop (K+1)] with L hL hK
    have hN : 0 < L := by omega
    have hR : 0 < (L : ℝ) := by exact_mod_cast hN
    let localNeZero : NeZero L := ⟨hN.ne'⟩
    have yp : 0 < ys L := by dsimp [ys, x, deepColdInsertionFactor]; positivity
    have gp : 0 < g (ys L) := zero_lt_one.trans_le (monotoneTransversePartial_ge_one K yp.le)
    have mono : g (ys L) ≤ monotoneTransversePartial (TransverseAxis 0) (L-1) (ys L) :=
      monotoneTransversePartial_mono_cutoff (by omega) yp.le
    have finite := native_deepCold_winding_ratio_finite_lower hL 0 deep
    have lower : (ys L)^L*(g (ys L))^(L-1)/(16*(L : ℝ)^6) ≤ windingRatioAtSize w 0 L := by
      unfold windingRatioAtSize
      rw [dite_eq_right hN.ne']
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ gp.le mono _) (pow_nonneg yp.le _))
        (by positivity)).trans finite
    have hlog := Real.log_le_log (by positivity) lower
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    rw [Nat.cast_sub (show 1 ≤ L by omega), Nat.cast_one] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    calc
      _ ≤ -((L : ℝ)*Real.log (ys L) + ((L : ℝ)-1)*Real.log (g (ys L)) -
          (Real.log 16 + 6*Real.log (L : ℝ)))/(L : ℝ) := by
        exact div_le_div_of_nonneg_right (neg_le_neg hlog) hR.le
      _ = b L := by dsimp [b]; field_simp [hR.ne']; ring
  obtain ⟨rate, _, length, _, _⟩ := native_paper_static_rate_complete cold
  have conclusion := le_of_tendsto_of_tendsto rate blimit bound
  change _ = ξ⁻¹ at length
  rw [length] at conclusion
  rw [Real.log_mul ypos.ne' gpos.ne']
  linarith only [conclusion]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdMonotoneRateLimit

-- P1 SOURCE PaperA.DeepColdMonotoneGenerating block
/-
module

public import PaperA.DeepColdMonotoneWords
public import PaperA.DeepColdCertificateAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic

/-! Weighted enumeration of the transverse monotone words. For each
axis, include the two signed alphabets and subtract their intersection,
in which that axis is absent. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical Topology
open Filter

variable {J : Type*} [Fintype J]

private def maskCoeff : Option Bool → ℝ
  | none => -1
  | some _ => 1

private def maskSize (s : J → Option Bool) : ℝ :=
  ∑ j, if s j = none then 0 else 1

private def axisFits (w : List (TransverseLetter J)) (j : J) (b : Option Bool) : Prop :=
  ∀ c : Bool, (j,c) ∈ w → b = some c

private def maskAllows (s : J → Option Bool) (a : TransverseLetter J) : Prop :=
  s a.1 = some a.2

omit [Fintype J] in
private theorem one_sign_iff_no_conflict (w : List (TransverseLetter J)) :
    OneSignPerAxis w ↔ ∀ j, ¬ ((j,false) ∈ w ∧ (j,true) ∈ w) := by
  constructor
  · intro h j hj
    cases h (j,false) hj.1 (j,true) hj.2 rfl
  · intro h a ha b hb same
    obtain ⟨j,u⟩ := a
    obtain ⟨k,v⟩ := b
    change j = k at same
    subst k
    cases u <;> cases v
    · rfl
    · exact (h j ⟨ha,hb⟩).elim
    · exact (h j ⟨hb,ha⟩).elim
    · rfl

private theorem product_indicator {A : Type*} [Fintype A] (p : A → Prop) (q : A → ℝ) :
    (∏ j, if p j then q j else 0) = if ∀ j, p j then ∏ j, q j else 0 := by
  by_cases all : ∀ j, p j
  · simp [all]
  · obtain ⟨j,hj⟩ := not_forall.mp all
    rw [ite_eq_right all]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private theorem mask_weight_sum (w : List (TransverseLetter J)) :
    (if OneSignPerAxis w then 1 else 0 : ℝ) =
      ∑ s : J → Option Bool, if ∀ a ∈ w, maskAllows s a then ∏ j, maskCoeff (s j) else 0 := by
  let term (j : J) (b : Option Bool) := if axisFits w j b then maskCoeff b else 0
  have local_sum (j : J) : (∑ b, term j b) = if ¬ ((j,false) ∈ w ∧ (j,true) ∈ w) then 1 else 0 := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    by_cases hfalse : (j,false) ∈ w <;> by_cases htrue : (j,true) ∈ w <;>
      simp [term, axisFits, maskCoeff, Bool.forall_bool, hfalse, htrue]
  calc
    _ = ∏ j, if ¬ ((j,false) ∈ w ∧ (j,true) ∈ w) then (1 : ℝ) else 0 := by
      by_cases good : ∀ j, ¬ ((j,false) ∈ w ∧ (j,true) ∈ w)
      · simp [one_sign_iff_no_conflict, good]
      · simp only [one_sign_iff_no_conflict, good, ite_false]
        obtain ⟨j,hj⟩ := not_forall.mp good
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm
    _ = ∏ j, ∑ b, term j b := Finset.prod_congr rfl fun j _ => (local_sum j).symm
    _ = ∑ s : J → Option Bool, ∏ j, term j (s j) := Fintype.prod_sum term
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      have equivalence : (∀ j, axisFits w j (s j)) ↔ ∀ a ∈ w, maskAllows s a := by
        constructor
        · rintro h ⟨j,c⟩ hc
          exact h j c hc
        · intro h j c hc
          exact h (j,c) hc
      rw [show (∏ j, term j (s j)) = ∏ j, if axisFits w j (s j) then maskCoeff (s j) else 0 from rfl,
        product_indicator]
      simp only [equivalence]

private theorem sum_allowed_letters (s : J → Option Bool) :
    (∑ a : TransverseLetter J, if maskAllows s a then 1 else 0 : ℝ) = maskSize s := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  cases h : s j with
  | none => simp [maskAllows, h]
  | some b => cases b <;> simp [maskAllows, h]

private theorem mask_count (s : J → Option Bool) (n : ℕ) :
    (∑ f : Fin n → TransverseLetter J, if ∀ t, maskAllows s (f t) then 1 else 0 : ℝ) =
      (maskSize s)^n := by
  calc
    _ = ∑ f : Fin n → TransverseLetter J, ∏ t, if maskAllows s (f t) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      rw [product_indicator]
      simp
    _ = ∏ _ : Fin n, ∑ a : TransverseLetter J, if maskAllows s a then 1 else 0 :=
      (Fintype.prod_sum fun _ : Fin n => fun a : TransverseLetter J =>
        if maskAllows s a then (1 : ℝ) else 0).symm
    _ = _ := by rw [sum_allowed_letters, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem count_by_masks (n : ℕ) :
    (∑ f : Fin n → TransverseLetter J, if OneSignPerAxis (List.ofFn f) then 1 else 0 : ℝ) =
      ∑ s : J → Option Bool, (∏ j, maskCoeff (s j)) * (maskSize s)^n := by
  simp_rw [mask_weight_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← mask_count s n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have eq : (∀ a ∈ List.ofFn f, maskAllows s a) ↔ ∀ t, maskAllows s (f t) := by
    simp only [List.mem_ofFn]
    constructor
    · intro h t
      exact h (f t) ⟨t,rfl⟩
    · rintro h a ⟨t,rfl⟩
      exact h t
  simp only [eq, mul_ite, mul_one, mul_zero]

private def threeMasks : (Fin 3 → Option Bool) ≃ Option Bool × Option Bool × Option Bool where
  toFun s := (s 0, s 1, s 2)
  invFun t := Fin.cases t.1 (Fin.cases t.2.1 fun _ => t.2.2)
  left_inv s := by funext j; fin_cases j <;> rfl
  right_inv := by rintro ⟨a,b,c⟩; rfl

private theorem size_three_mask_sum (three : Fintype.card J = 3) (n : ℕ) :
    (∑ s : J → Option Bool, (∏ j, maskCoeff (s j)) * (maskSize s)^n) =
      8*(3 : ℝ)^n - 12*(2 : ℝ)^n + 6*(1 : ℝ)^n - (0 : ℝ)^n := by
  let e := Fintype.equivFinOfCardEq three
  let reindex := Equiv.arrowCongr e (Equiv.refl (Option Bool))
  let size (b : Option Bool) : ℝ := if b = none then 0 else 1
  calc
    _ = ∑ s : Fin 3 → Option Bool, (∏ j, maskCoeff (s j)) * (maskSize s)^n := by
      apply Fintype.sum_equiv reindex
      intro s
      congr 1
      · exact Fintype.prod_equiv e _ _ (by intro j; simp [reindex, Equiv.arrowCongr])
      · congr 1
        exact Fintype.sum_equiv e _ _ (by intro j; simp [reindex, Equiv.arrowCongr])
    _ = ∑ t : Option Bool × Option Bool × Option Bool,
        (maskCoeff t.1 * maskCoeff t.2.1 * maskCoeff t.2.2) *
        (size t.1 + size t.2.1 + size t.2.2)^n := by
      apply Fintype.sum_equiv threeMasks
      intro s
      rw [maskSize, Fin.prod_univ_three, Fin.sum_univ_three]
      rfl
    _ = _ := by
      norm_num [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, maskCoeff, size]
      ring

private theorem words_at_length (K n : ℕ) (hn : n ≤ K) (y : ℝ) :
    (∑ w ∈ monotoneTransverseWords J K with w.length = n, y^w.length) =
      (∑ f : Fin n → TransverseLetter J, if OneSignPerAxis (List.ofFn f) then 1 else 0) * y^n := by
  have sets : (monotoneTransverseWords J K).filter (fun w => w.length = n) =
      (transverseWordsOfLength J n).filter OneSignPerAxis := by
    ext w
    simp only [Finset.mem_filter, mem_monotoneTransverseWords]
    have length_iff : w ∈ transverseWordsOfLength J n ↔ w.length = n := by
      constructor
      · intro h
        obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
        exact List.length_ofFn
      · intro eq
        subst n
        exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩
    rw [length_iff]
    constructor
    · rintro ⟨⟨_, signs⟩, len⟩
      exact ⟨len, signs⟩
    · rintro ⟨len, signs⟩
      exact ⟨⟨len ▸ hn, signs⟩, len⟩
  rw [sets, Finset.sum_filter, transverseWordsOfLength, Finset.sum_image List.ofFn_injective.injOn,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  simp only [List.length_ofFn, ite_mul, one_mul, zero_mul]

/-- The length coefficients obtained by signed inclusion and exclusion
over the three transverse axes. -/
theorem monotoneTransversePartial_eq_sum {J : Type*} [Fintype J] (three : Fintype.card J = 3)
    (K : ℕ) (y : ℝ) : monotoneTransversePartial J K y =
      ∑ n ∈ Finset.range (K+1), (8*(3*y)^n - 12*(2*y)^n + 6*y^n - (0*y)^n) := by
  unfold monotoneTransversePartial
  have toRange : ∀ w ∈ monotoneTransverseWords J K, w.length ∈ Finset.range (K+1) := by
    intro w hw
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_monotoneTransverseWords K w).mp hw).1)
  rw [← Finset.sum_fiberwise_of_maps_to toRange]
  apply Finset.sum_congr rfl
  intro n hn
  rw [words_at_length K n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)), count_by_masks,
    size_three_mask_sum three n]
  simp only [mul_pow, one_pow, mul_one]
  ring

/-- The exact monotone-path generating function in the paper. -/
theorem tendsto_monotoneTransversePartial {J : Type*} [Fintype J] (three : Fintype.card J = 3)
    {y : ℝ} (hy : 0 ≤ y) (hy3 : y < 1/3) :
    Tendsto (fun K : ℕ => monotoneTransversePartial J K y) atTop (𝓝 (transverseMonotoneGenerating y)) := by
  have geom {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (K+1), r^n) atTop (𝓝 (1-r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr hr1).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have g3 := (geom (show 0 ≤ 3*y by positivity) (show 3*y < 1 by linarith)).const_mul 8
  have g2 := (geom (show 0 ≤ 2*y by positivity) (show 2*y < 1 by linarith)).const_mul 12
  have g1 := (geom hy (show y < 1 by linarith)).const_mul 6
  have g0 := geom (show 0 ≤ 0*y by positivity) (show 0*y < 1 by simp)
  simp_rw [monotoneTransversePartial_eq_sum three, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simpa only [transverseMonotoneGenerating, div_eq_mul_inv, zero_mul, sub_zero, inv_one] using
    ((g3.sub g2).add g1).sub g0

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdMonotoneGenerating

-- P1 SOURCE PaperA.DeepColdStaticMonotoneBound block
/-
module

public import PaperA.DeepColdMonotoneGenerating
public import PaperA.DeepColdMonotoneRateLimit
public import PaperA.StaticRateAtLogEightCold

/-! The explicit deep-cold upper certificate and the two-sided numerical
interval for the physical inverse correlation length. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open Filter PaperA.Ising.Xi
open scoped Topology

private theorem activity_at_log_eight : Real.exp (-Real.log 8) = 1/8 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8), one_div]

theorem plusCritical_penalty_lt_of_deepCold {w : ℝ} (deep : Real.exp (-w) ≤ 1/8) :
    plusCriticalPenalty < w := by
  rw [← activity_at_log_eight] at deep
  exact plusCritical_penalty_lt_log_eight.trans_le (neg_le_neg_iff.mp (Real.exp_le_exp.mp deep))

/-- Both inequalities in the monotone upper certificate of Proposition 16.3.
The physical correlation length is the same one as in Theorem 16.1. -/
theorem native_deepCold_static_monotone_upper {w : ℝ} (deep : Real.exp (-w) ≤ 1/8) :
    let cold := plusCritical_penalty_lt_of_deepCold deep
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    2*ξ⁻¹ ≤ deepColdStaticUpperCertificate (Real.exp (-w)) ∧
      deepColdStaticUpperCertificate (Real.exp (-w)) < 2*w := by
  intro cold hw decay ξ
  let x := Real.exp (-w)
  let y := deepColdEffectiveActivity x
  have hx : 0 < x := Real.exp_pos _
  have base : 1 ≤ deepColdInsertionLimit x := by
    unfold deepColdInsertionLimit
    exact le_add_of_nonneg_right (by positivity)
  have ypos : 0 < y := div_pos hx (pow_pos (zero_lt_one.trans_le base) _)
  have ysmall : y < 1/3 :=
    ((div_le_self hx.le (one_le_pow₀ base)).trans deep).trans_lt (by norm_num)
  let g (K : ℕ) := monotoneTransversePartial (TransverseAxis 0) K y
  have glimit : Tendsto g atTop (𝓝 (transverseMonotoneGenerating y)) :=
    tendsto_monotoneTransversePartial (transverseAxis_card 0) ypos.le ysmall
  have gpos : 0 < transverseMonotoneGenerating y := zero_lt_one.trans_le
    (le_of_tendsto_of_tendsto' tendsto_const_nhds glimit fun K => monotoneTransversePartial_ge_one K ypos.le)
  have loglimit : Tendsto (fun K => -2*Real.log (y * g K)) atTop
      (𝓝 (deepColdStaticUpperCertificate x)) := by
    exact ((Real.continuousAt_log (mul_pos ypos gpos).ne').tendsto.comp
      (glimit.const_mul y)).const_mul (-2)
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds loglimit
      (native_deepCold_rate_le_partial cold deep), deepColdStaticUpperCertificate_lt_membrane deep⟩

/-- The two-sided interval at the canonical penalty `log 8`, with
both endpoints linked to the physical inverse correlation length. -/
theorem native_rate_log_eight_interval :
    let cold := plusCritical_penalty_lt_log_eight
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    1.822 ≤ 2*ξ⁻¹ ∧ 2*ξ⁻¹ ≤ 2.386 := by
  intro cold hw decay ξ
  have upper := (native_deepCold_static_monotone_upper activity_at_log_eight.le).1
  change 2*ξ⁻¹ ≤ deepColdStaticUpperCertificate (Real.exp (-Real.log 8)) at upper
  rw [activity_at_log_eight] at upper
  exact ⟨native_rate_log_eight_lower_unconditional,
    upper.trans (deepColdStaticUpperCertificate_one_eighth_decimal.2.le.trans (by norm_num))⟩

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.DeepColdStaticMonotoneBound

-- P1 SOURCE PaperA.MovingColdWindingUpper block
/-
module

public import PaperA.IsingStaticNativeCollisionMass
public import PaperA.NativeStaticRateOrdered
public import PaperA.NativeOrderedPaper

/-! The finite upper bound in the moving-penalty estimate, with the
canonical rate at the penalty of the same torus. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped BigOperators Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.Xi

theorem class_partition_ratio_le_one {V E : Type*} [Fintype V] [Fintype E]
    (G : Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (b : Bits (Fin 4)) :
    classPartition G w H b / classPartition G w H 0 ≤ 1 := by
  rw [class_partition_ratio_eq_rank_tilt G w hw H b]
  have hn := rank_normalizer G (parameter_mem hw) H
  have pos : 0 < normalizer G (parameter w) H := (by norm_num : (0 : ℝ) < 1/16).trans_le hn.2
  apply (div_le_iff₀ pos).mpr
  rw [one_mul, hn.1]
  apply Finset.sum_le_sum
  intro η _
  split
  · exact le_rfl
  · exact div_nonneg (graphLaw_nonneg G (parameter_mem hw) η) (by positivity)

theorem native_winding_ratio_le_one {L : ℕ} [NeZero L] {w : ℝ} (hw : 0 ≤ w) (i : Axis) :
    nativeWindingRatio (L := L) w i ≤ 1 :=
  class_partition_ratio_le_one (graph L) (fun _ => w) (fun _ => hw) h (Pi.single i 1)

/-- The entire upper side of `op:axial`, uniformly in the size and in
the penalty, for every coordinate. -/
theorem native_moving_cold_winding_upper {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    {w : ℝ} (cold : plusCriticalPenalty < w) (i : Axis) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    nativeWindingRatio (L := L) w i ≤ min 1 (windingPrefactor L * Real.exp (-(ξ⁻¹*(L : ℝ)))) := by
  intro hw decay ξ
  apply le_min (native_winding_ratio_le_one hw.le i)
  have collision := current_collision_input_of_observations hw i decay (by
    intro N hN
    let _ : NeZero N := ⟨by omega⟩
    exact native_collision_observation_input hN hw i)
  have upper := native_winding_reverse_of_collision hL hw i collision
  have eq := nativeAxialMass_eq_free_inverse_length (Real.exp_pos (-w))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) decay
  change _ = ξ⁻¹ at eq
  rwa [eq] at upper

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.MovingColdWindingUpper

-- P1 SOURCE PaperA.MovingColdBoxWalk block
/-
module

public import PaperA.RelayChamberIntegerWalk
public import PaperA.RelayChamberBridgeFilling
public import PaperA.IsingTorusIsometries

/-! Lift connected paths in periodically embedded free boxes, and read
the full mod-two winding of the resulting closed integer walk. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical Fin.IntCast Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus PaperA.Relay PaperA.Relay.Tube
open PaperA.Relay.Current

variable {L R : ℕ} [NeZero L]

def shiftedBoxIntegerSite (shift : Axis → ℕ) (u : BoxVertex R) : ChamberIntegerVertex :=
  fun j => (u j).val + (shift j : ℤ)

def shiftedBoxBond (hL : 5 ≤ L) (fits : 2*R+1 ≤ L) (shift : Axis → ℕ) (e : BoxBond R) : Bond L :=
  translateBond hL (fun j => (shift j : Fin L)) ((boxEmbedding hL fits).edge e)

def shiftedBoxOpen (hL : 5 ≤ L) (fits : 2*R+1 ≤ L) (shift : Axis → ℕ)
    (ω : Finset (Bond L)) : Finset (BoxBond R) :=
  Finset.univ.filter (fun e => shiftedBoxBond hL fits shift e ∈ ω)

theorem shiftedBoxOpen_mono (hL : 5 ≤ L) (fits : 2*R+1 ≤ L) (shift : Axis → ℕ)
    {ω ω' : Finset (Bond L)} (sub : ω ⊆ ω') :
    shiftedBoxOpen hL fits shift ω ⊆ shiftedBoxOpen hL fits shift ω' := by
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub (Finset.mem_filter.mp he).2⟩

private theorem project_shiftedBoxSite (fits : 2*R+1 ≤ L) (shift : Axis → ℕ) (u : BoxVertex R) :
    chamberProjectInteger L (shiftedBoxIntegerSite shift u) =
      translateVertex (fun j => (shift j : Fin L)) (boxVertexEmbedding fits u) := by
  funext j
  change (((u j).val + (shift j : ℤ) : ℤ) : Fin L) = (u j).castLE fits + (shift j : Fin L)
  apply Fin.ext
  rw [← Int.natCast_add,Fin.val_intCast,← Int.natCast_emod,Int.toNat_natCast,
    Fin.val_add,Fin.val_castLE,Fin.val_natCast,Nat.add_mod (u j).val (shift j) L,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (u j).isLt fits)]

private theorem boxBond_forward_integer (hL : 5 ≤ L) (fits : 2*R+1 ≤ L) (shift : Axis → ℕ)
    (e : BoxBond R) :
    let b := shiftedBoxBond hL fits shift e
    let u := shiftedBoxIntegerSite shift ((boxGraph R).src e)
    let v := shiftedBoxIntegerSite shift ((boxGraph R).dst e)
    OrientedEnds (graph L) b (chamberProjectInteger L u) (chamberProjectInteger L v) ∧
      (∀ j, v j-u j = orientedIntegerBondStep b (chamberProjectInteger L u) j) ∧
      (∀ j, u j-v j = orientedIntegerBondStep b (chamberProjectInteger L v) j) := by
  intro b u v
  let eBox := boxEmbedding hL fits
  let move := translationRelabel hL (fun j => (shift j : Fin L))
  have ends : OrientedEnds (graph L) b (chamberProjectInteger L u) (chamberProjectInteger L v) := by
    rw [show u = shiftedBoxIntegerSite shift ((boxGraph R).src e) from rfl,
      show v = shiftedBoxIntegerSite shift ((boxGraph R).dst e) from rfl, project_shiftedBoxSite fits,
      project_shiftedBoxSite fits]
    have h := move.ends (eBox.edge e)
    rw [eBox.src_eq,eBox.dst_eq] at h
    exact h
  have anch : bondAnchor b = (e.val.1,chamberProjectInteger L u) := by
    change bondAnchor (translateBond hL _ (bondOfAnchor hL e.val.1 (boxVertexEmbedding fits e.val.2))) = _
    rw [translateBond_ofAnchor,bondAnchor_bondOfAnchor,show u = shiftedBoxIntegerSite shift e.val.2 from rfl,
      project_shiftedBoxSite fits]
  have distinct : chamberProjectInteger L v ≠ chamberProjectInteger L u := by
    rw [show u = shiftedBoxIntegerSite shift ((boxGraph R).src e) from rfl,
      show v = shiftedBoxIntegerSite shift ((boxGraph R).dst e) from rfl, project_shiftedBoxSite fits,
      project_shiftedBoxSite fits]
    intro eq
    have equal := (boxVertexEmbedding fits).injective ((translateVertex _).injective eq)
    have axis := congrArg (fun z : BoxVertex R => (z e.val.1).val) equal
    simp [boxGraph] at axis
  have step (j : Axis) : v j-u j = if j=e.val.1 then 1 else 0 := by
    by_cases hj : j=e.val.1
    · subst j
      simp [v,u,shiftedBoxIntegerSite,boxGraph]
    · simp [v,u,shiftedBoxIntegerSite,boxGraph,hj]
  refine ⟨ends, ?_, ?_⟩
  · intro j
    simpa [orientedIntegerBondStep,anch] using step j
  · intro j
    rw [orientedIntegerBondStep,anch,ite_eq_right distinct]
    have H := step j
    by_cases hj : j=e.val.1 <;> simp only [hj,ite_true,ite_false] at H ⊢ <;> linarith only [H]

theorem shiftedBox_reach_integerWalk (hL : 5 ≤ L) (fits : 2*R+1 ≤ L) (shift : Axis → ℕ)
    {ω : Finset (Bond L)} {u v : BoxVertex R}
    (reach : Reach (boxGraph R) (shiftedBoxOpen hL fits shift ω) u v) :
    ∃ word, ChamberIntegerWalk L (shiftedBoxIntegerSite shift u) (shiftedBoxIntegerSite shift v) word ∧
      ∀ e ∈ word, e ∈ ω := by
  induction reach with
  | refl => exact ⟨[], .nil _, by simp⟩
  | @tail a b _ step ih =>
    obtain ⟨word,walk,openWord⟩ := ih
    obtain ⟨e,he,ends⟩ := step
    have openEdge : shiftedBoxBond hL fits shift e ∈ ω := (Finset.mem_filter.mp he).2
    obtain ⟨positive,forward,backward⟩ := boxBond_forward_integer hL fits shift e
    have one : ChamberIntegerWalk L (shiftedBoxIntegerSite shift a) (shiftedBoxIntegerSite shift b)
        [shiftedBoxBond hL fits shift e] := by
      rcases ends with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · rw [← ha,← hb]
        exact .cons positive forward (.nil _)
      · rw [← ha,← hb]
        exact .cons positive.symm backward (.nil _)
    refine ⟨word ++ [shiftedBoxBond hL fits shift e], walk.append one, ?_⟩
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact openWord f h
    · exact (List.mem_singleton.mp h).symm ▸ openEdge

private theorem sheet_of_integerWalk (hL : 5 ≤ L) {ω : Finset (Bond L)}
    {u v : ChamberIntegerVertex} {word : List (Bond L)}
    (walk : ChamberIntegerWalk L u v word) (opened : ∀ e ∈ word, e ∈ ω) :
    ∃ δ, SheetBondWalk ω (chamberProjectInteger L u) (chamberProjectInteger L v) word δ ∧
      ∀ j, v j-u j = ((chamberProjectInteger L v j).val : ℤ) -
        ((chamberProjectInteger L u j).val : ℤ) + (L : ℤ)*δ j := by
  induction walk with
  | nil u => exact ⟨0,.nil _,fun j => by simp⟩
  | @cons a b c e word ends step tail ih =>
    obtain ⟨δ,p,hp⟩ := ih (fun f hf => opened f (List.mem_cons_of_mem _ hf))
    refine ⟨_, .cons (opened e List.mem_cons_self) ends p, fun j => ?_⟩
    simp only [Pi.add_apply, mul_add]
    linarith only [hp j, step j, bondSheetJump_signed_step hL ends j]

/-- A closed walk in the integer cover with displacement `L eᵢ` yields
the complete prescribed homology class, including the transverse bits. -/
theorem admissibleClass_of_axial_integerWalk (hL : 5 ≤ L) (i : Axis)
    {ω : Finset (Bond L)} {u v : ChamberIntegerVertex} {word : List (Bond L)}
    (walk : ChamberIntegerWalk L u v word) (opened : ∀ e ∈ word, e ∈ ω)
    (projection : chamberProjectInteger L u = chamberProjectInteger L v)
    (displacement : ∀ j, v j-u j = (L : ℤ)*(Pi.single i (1 : ℤ) : Axis → ℤ) j) :
    admissibleClass (graph L) h (Pi.single i 1) ω := by
  obtain ⟨δ,p,hp⟩ := sheet_of_integerWalk hL walk opened
  have shift : δ = Pi.single i (1 : ℤ) := by
    funext j
    have eq := hp j
    rw [← projection, sub_self, zero_add, displacement] at eq
    exact (mul_left_cancel₀ (by exact_mod_cast NeZero.ne L) eq).symm
  have evenWalk : even (graph L) (walkBits word) := by
    have bound := walk.to_bondWalk.boundary
    rw [← projection] at bound
    simp only [even,bound,twoSource,ZModModule.add_self]
  have occupation := chamberSheetBondWalk_support p
  have support : ∀ e, e ∉ ω → walkBits word e = 0 := by
    intro e he
    by_contra hn
    exact he (occupation (mem_edgeSupport.mpr hn))
  refine ⟨⟨walkBits word,⟨evenWalk,support⟩⟩, ?_⟩
  funext j
  rw [chamberSheetBondWalk_winding_bits hL p,shift]
  by_cases eq : j=i <;> simp [eq]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.MovingColdBoxWalk

-- P1 SOURCE PaperA.MovingColdPortGluing block
/-
module

public import PaperA.MovingColdBoxWalk

/-! Two reflected box connections and a short axial segment form an
occupied walk with displacement exactly one torus period. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical Fin.IntCast Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.FK.Torus.IsingGeometry
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus PaperA.Relay PaperA.Relay.Tube

variable {L R : ℕ} [NeZero L]

def windingAxialShift (i : Axis) (n : ℕ) : Axis → ℕ := fun j => if j=i then n else 0

def windingAxialCenter (R : ℕ) (i : Axis) (n : ℕ) : ChamberIntegerVertex :=
  shiftedBoxIntegerSite (windingAxialShift i n) (center R)

def closingAxisBond (hL : 5 ≤ L) (R : ℕ) (i : Axis) (n : ℕ) : Bond L :=
  bondOfAnchor hL i (chamberProjectInteger L (windingAxialCenter R i n))

private theorem projected_center_val (R : ℕ) (i : Axis) (n : ℕ) (j : Axis) :
    (chamberProjectInteger L (windingAxialCenter R i n) j).val = (R + windingAxialShift i n j) % L := by
  change (((R : ℤ) + (windingAxialShift i n j : ℤ) : ℤ) : Fin L).val = _
  rw [← Int.natCast_add,Fin.val_intCast,← Int.natCast_emod,Int.toNat_natCast]

private theorem offset_forward (R : ℕ) (i : Axis) (n : ℕ) :
    chamberProjectInteger L (windingAxialCenter R i (n+1)) =
      forwardVertex i (chamberProjectInteger L (windingAxialCenter R i n)) := by
  funext j
  apply Fin.ext
  by_cases hj : j=i
  · subst j
    simp only [forwardVertex,Function.update_self,Fin.val_add,projected_center_val,windingAxialShift,ite_true]
    rw [show (1 : Fin L).val = (1 : ℕ) % L from rfl, ← Nat.add_mod, Nat.add_assoc]
  · simp [forwardVertex,projected_center_val,windingAxialShift,hj]

private theorem projected_center_period (R : ℕ) (i : Axis) :
    chamberProjectInteger L (windingAxialCenter R i L) = chamberProjectInteger L (windingAxialCenter R i 0) := by
  funext j
  apply Fin.ext
  by_cases hj : j=i
  · subst j
    simp [projected_center_val,windingAxialShift]
  · simp [projected_center_val,windingAxialShift,hj]

private theorem closingAxis_prefixWalk (hL : 5 ≤ L) (R : ℕ) (i : Axis) (start k : ℕ)
    {ω : Finset (Bond L)} (opened : ∀ j < k, closingAxisBond hL R i (start+j) ∈ ω) :
    ∃ word, ChamberIntegerWalk L (windingAxialCenter R i start) (windingAxialCenter R i (start+k)) word ∧
      ∀ e ∈ word, e ∈ ω := by
  induction k with
  | zero => exact ⟨[], by simpa only [add_zero] using ChamberIntegerWalk.nil (windingAxialCenter R i start), by simp⟩
  | succ k ih =>
    obtain ⟨word,walk,openWord⟩ := ih (fun j hj => opened j (Nat.lt_succ_of_lt hj))
    let b := closingAxisBond hL R i (start+k)
    let u := windingAxialCenter R i (start+k)
    let v := windingAxialCenter R i (start+k+1)
    have endpoints : OrientedEnds (graph L) b (chamberProjectInteger L u) (chamberProjectInteger L v) := by
      apply ordered_or_swapped_of_pair_eq
      rw [show v = windingAxialCenter R i (start+k+1) from rfl,offset_forward]
      change ({(graph L).src (bondOfAnchor hL i (chamberProjectInteger L u)),
          (graph L).dst (bondOfAnchor hL i (chamberProjectInteger L u))} : Finset (Vertex L)) = _
      rw [graph_endpoints_bondOfAnchor]
      rfl
    have step (j : Axis) : v j-u j = orientedIntegerBondStep b (chamberProjectInteger L u) j := by
      have anch : bondAnchor b = (i,chamberProjectInteger L u) := bondAnchor_bondOfAnchor hL i _
      rw [orientedIntegerBondStep,anch]
      by_cases hj : j=i <;>
        simp [u,v,windingAxialCenter,shiftedBoxIntegerSite,windingAxialShift,hj]
    refine ⟨word ++ [b],walk.append (.cons endpoints step (.nil _)), ?_⟩
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact openWord e h
    · rw [List.mem_singleton.mp h]
      exact opened k (Nat.lt_succ_self _)

def twoPortWindingEvent (hL : 5 ≤ L) (fits : 2*R+1 ≤ L) (i : Axis)
    (u v : BoxVertex R) (ω : Finset (Bond L)) : Prop :=
  Reach (boxGraph R) (shiftedBoxOpen hL fits 0 ω) (center R) v ∧
  Reach (boxGraph R) (shiftedBoxOpen hL fits (windingAxialShift i (2*R)) ω) (center R) u ∧
  ∀ k < L-2*R, closingAxisBond hL R i (2*R+k) ∈ ω

theorem twoPortWindingEvent_admissible (hL : 5 ≤ L) (fits : 2*R+1 ≤ L) (i : Axis)
    {u v : BoxVertex R} (hu : (u i).val = 0) (hv : (v i).val = 2*R)
    (transverse : ∀ j, j ≠ i → u j = v j) {ω : Finset (Bond L)}
    (event : twoPortWindingEvent hL fits i u v ω) : admissibleClass (graph L) h (Pi.single i 1) ω := by
  obtain ⟨left,right,closing⟩ := event
  have rightRev : Reach (boxGraph R) (shiftedBoxOpen hL fits (windingAxialShift i (2*R)) ω) u (center R) :=
    (componentOf_eq_iff_reach _ _ _ _).mp ((componentOf_eq_iff_reach _ _ _ _).mpr right).symm
  obtain ⟨p,wp,hp⟩ := shiftedBox_reach_integerWalk hL fits 0 left
  obtain ⟨q,wq,hq⟩ := shiftedBox_reach_integerWalk hL fits (windingAxialShift i (2*R)) rightRev
  obtain ⟨s,ws,hs⟩ := closingAxis_prefixWalk hL R i (2*R) (L-2*R) closing
  have contact : shiftedBoxIntegerSite 0 v = shiftedBoxIntegerSite (windingAxialShift i (2*R)) u := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [shiftedBoxIntegerSite,windingAxialShift,hu,hv]
    · simp [shiftedBoxIntegerSite,windingAxialShift,hj,transverse j hj]
  have source : shiftedBoxIntegerSite 0 (center R) = windingAxialCenter R i 0 := by
    funext j
    simp [shiftedBoxIntegerSite,windingAxialCenter,windingAxialShift]
  have target : 2*R+(L-2*R) = L := by omega
  rw [contact,source] at wp
  change ChamberIntegerWalk L _ (windingAxialCenter R i (2*R)) q at wq
  rw [target] at ws
  apply admissibleClass_of_axial_integerWalk hL i ((wp.append wq).append ws)
  · intro e he
    rcases List.mem_append.mp he with both | finish
    · exact (List.mem_append.mp both).elim (hp e) (hq e)
    · exact hs e finish
  · exact (projected_center_period (L := L) R i).symm
  · intro j
    by_cases hj : j=i <;> simp [windingAxialCenter,shiftedBoxIntegerSite,windingAxialShift,hj]

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.MovingColdPortGluing

-- P1 SOURCE PaperA.MovingColdPortMass block
/-
module

public import PaperA.MovingColdPortGluing
public import PaperA.RelayChamberWitnessMass
import PaperA.FKGraphRelabel

/-! The two reflected box events retain their free connection lower
bounds under translation. FK association pays for all requirements. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators Fin.NatCast
open PaperA.Cubical PaperA.FK PaperA.FK.Torus
open PaperA.Ising.FreeLatticeBox PaperA.Ising.Torus PaperA.Ising.Xi

variable {L R : ℕ} [NeZero L]

private theorem shiftedBox_fk_ge (hL : 5 ≤ L) (fits : 2*R+1 ≤ L) (shift : Axis → ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (u : BoxVertex R) :
    cubeCorrelation x R (center R) u ≤ graphEvent (graph L) (bondFromActivity (fun _ => x))
      (fun ω => Reach (boxGraph R) (shiftedBoxOpen hL fits shift ω) (center R) u) := by
  let e := boxEmbedding hL fits
  let p : Bond L → ℝ := bondFromActivity (fun _ => x)
  have hp := bondFromActivity_mem (fun _ : Bond L => x) (fun _ => ⟨hx,hx₁⟩)
  let move := translationRelabel hL (fun j => (shift j : Fin L))
  have mass := graphEvent_restrict_ge e hp (fun ω => Reach (boxGraph R) ω (center R) u)
    (fun _ _ incl => reach_mono _ incl)
  change _ ≤ graphEvent (graph L) p _
  rw [move.graphEvent_map]
  have eq (ω : Finset (Bond L)) : shiftedBoxOpen hL fits shift (ω.map move.edge.toEmbedding) =
      e.restrict ω := by
    ext b
    rw [e.mem_restrict]
    simp only [shiftedBoxOpen,Finset.mem_filter,Finset.mem_univ,true_and]
    change move.edge (e.edge b) ∈ ω.map move.edge.toEmbedding ↔ e.edge b ∈ ω
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  simp_rw [eq]
  exact (sourceCorrelation_eq_fk_connected (boxGraph R) (fun _ => x)
    (fun _ => ⟨hx,hx₁⟩) (center R) u).le.trans mass

theorem twoPortWindingEvent_fk_ge (hL : 5 ≤ L) (fits : 2*R+1 ≤ L) (i : Axis)
    {x q : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hq : 0 ≤ q) {u v : BoxVertex R}
    (hu : q ≤ cubeCorrelation x R (center R) u) (hv : q ≤ cubeCorrelation x R (center R) v) :
    q^2*x^(L-2*R) ≤ graphEvent (graph L) (bondFromActivity (fun _ => x))
      (twoPortWindingEvent hL fits i u v) := by
  let p : Bond L → ℝ := bondFromActivity (fun _ => x)
  have hp := bondFromActivity_mem (fun _ : Bond L => x) (fun _ => ⟨hx,hx₁⟩)
  let A (t : Bool ⊕ Fin (L-2*R)) (ω : Finset (Bond L)) : Prop :=
    match t with
    | .inl false => Reach (boxGraph R) (shiftedBoxOpen hL fits 0 ω) (center R) v
    | .inl true => Reach (boxGraph R) (shiftedBoxOpen hL fits (windingAxialShift i (2*R)) ω) (center R) u
    | .inr j => closingAxisBond hL R i (2*R+j.val) ∈ ω
  let weight (t : Bool ⊕ Fin (L-2*R)) : ℝ := t.elim (fun _ => q) (fun _ => x)
  have point (t) : weight t ≤ graphEvent (graph L) p (A t) := by
    rcases t with b | j
    · cases b
      · exact hv.trans (shiftedBox_fk_ge hL fits 0 hx hx₁ v)
      · exact hu.trans (shiftedBox_fk_ge hL fits (windingAxialShift i (2*R)) hx hx₁ u)
    · let b := closingAxisBond hL R i (2*R+j.val)
      have lower := graphEvent_occupied_ge_two_vertex (graph L) hp b
      have energy : p b/(2-p b) = x := by
        have positive : 0 < 2-p b := by linarith [(hp b).2]
        apply (div_eq_iff positive.ne').mpr
        change 2*x/(1+x)=x*(2-2*x/(1+x))
        field_simp [show 1+x ≠ 0 by positivity]
        ring
      rwa [energy] at lower
  have growing (t) (a b : Finset (Bond L)) (incl : a ⊆ b) : A t a → A t b := by
    rcases t with side | j
    · cases side
      · exact reach_mono _ (shiftedBoxOpen_mono hL fits 0 incl)
      · exact reach_mono _ (shiftedBoxOpen_mono hL fits _ incl)
    · intro opened
      exact incl opened
  have weight_nonneg (t) : 0 ≤ weight t := by rcases t with b | j <;> assumption
  have product : (∏ t, weight t) = q^2*x^(L-2*R) := by simp [weight,Fintype.prod_sum_type]
  have event_eq : (fun ω => ∀ t ∈ Finset.univ, A t ω) = twoPortWindingEvent hL fits i u v := by
    funext ω
    apply propext
    constructor
    · intro h
      exact ⟨h (.inl false) (Finset.mem_univ _), h (.inl true) (Finset.mem_univ _),
        fun k hk => h (.inr ⟨k,hk⟩) (Finset.mem_univ _)⟩
    · intro h t _
      rcases t with side | k
      · cases side
        · exact h.1
        · exact h.2.1
      · exact h.2.2 k.val k.isLt
  rw [← product, ← event_eq]
  exact (Finset.prod_le_prod₀ (fun t _ => weight_nonneg t) (fun t _ => point t)).trans
    (graphEvent_all_ge_prod (graph L) hp Finset.univ A growing)

/-- A specified axis has an explicit common-port winding event, applicable
at any positive activity, including the critical activity. -/
theorem native_axial_fk_winding_ge_portFloor (hL : 5 ≤ L) (fits : 2*R+1 ≤ L) (i : Axis)
    {w : ℝ} (hw : 0 < w) :
    let hx : 0 < Real.exp (-w) := Real.exp_pos _
    let hx₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
    (chamberPortFloor hx hx₁ R)^2 * (Real.exp (-w))^(L-2*R) ≤
      graphEvent (graph L) (parameter (fun _ => w)) (admissibleClass (graph L) h (Pi.single i 1)) := by
  intro hx hx₁
  obtain ⟨u,v,hu,hv,transverse,lowerU,lowerV⟩ := exists_free_chamber_port_pair hx hx₁ R i
  have hf := twoPortWindingEvent_fk_ge hL fits i hx.le hx₁ (chamberPortFloor_pos hx hx₁ R).le lowerU lowerV
  refine hf.trans (graphEvent_mono_event (graph L) (parameter_mem (fun _ => hw.le)) ?_)
  exact fun _ => twoPortWindingEvent_admissible hL fits i hu hv transverse

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.MovingColdPortMass

-- P1 SOURCE PaperA.MovingColdWindingRate block
/-
module

public import PaperA.MovingColdPortMass
public import PaperA.MovingColdWindingUpper
public import PaperA.NativeExponentBelowMembrane

/-! The finite two-sided estimate for penalties in a bounded cold window. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

def movingColdWindingConstant (η : ℝ) : ℝ := Real.exp (-3*(plusCriticalPenalty+η))/1024

theorem movingColdWindingConstant_pos (η : ℝ) : 0 < movingColdWindingConstant η := by
  unfold movingColdWindingConstant
  positivity

omit [NeZero L] in
private theorem port_product_ge_uniform {w W : ℝ} (hw : 0 < w) (within : w ≤ W)
    (hL : 5 ≤ L) :
    let hx : 0 < Real.exp (-w) := Real.exp_pos _
    let hx₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)
    let m := nativeAxialMass hx hx₁
    let r := (L-1)/2
    (Real.exp (-3*W)/64)/(L : ℝ)^6 * Real.exp (-(m*(L : ℝ))) ≤
      (chamberPortFloor hx hx₁ r)^2 * (Real.exp (-w))^(L-2*r) := by
  intro hx hx₁ m r
  let x := Real.exp (-w)
  have rp : r = (L-1)/2 := rfl
  have close : L-2*r ≤ 2 := by omega
  have cubefits : 2*r+1 ≤ L := by omega
  have size : 2*(r+1) ≤ L+1 := by omega
  have Lp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have sizeR : 2*((r : ℝ)+1) ≤ (L : ℝ)+1 := by exact_mod_cast size
  have fitR : 2*(r : ℝ)+1 ≤ (L : ℝ) := by exact_mod_cast cubefits
  have m0 : 0 ≤ m := nativeAxialMass_nonnegative hx hx₁
  have mW : m ≤ W := (nativeAxialMass_lt_penalty hw).le.trans within
  have weight : (Real.exp (-W))^2 ≤ x^(L-2*r) :=
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg within)) _).trans
      (pow_le_pow_of_le_one hx.le hx₁ close)
  have den : (8*(2*(r : ℝ)+1)^3)^2 ≤ (8*(L : ℝ)^3)^2 := by gcongr
  have two_exponents : (Real.exp (-(m*((r : ℝ)+1))))^2 =
      Real.exp (-(m*(2*((r : ℝ)+1)))) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have exp_bound : Real.exp (-(m*((L : ℝ)+1))) ≤ Real.exp (-(m*(2*((r : ℝ)+1)))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left sizeR m0))
  have port : Real.exp (-(m*((L : ℝ)+1)))/(8*(L : ℝ)^3)^2 ≤ (chamberPortFloor hx hx₁ r)^2 := by
    unfold chamberPortFloor
    rw [Nat.cast_add,Nat.cast_one]
    change _ ≤ (Real.exp (-(m*((r : ℝ)+1)))/(8*(2*(r : ℝ)+1)^3))^2
    rw [div_pow,two_exponents]
    exact (div_le_div_of_nonneg_right exp_bound (by positivity)).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) den)
  have budget := Real.exp_le_exp.mpr (neg_le_neg mW)
  have factor : Real.exp (-3*W) = Real.exp (-W) * (Real.exp (-W))^2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have split : Real.exp (-(m*((L : ℝ)+1))) = Real.exp (-(m*(L : ℝ))) * Real.exp (-m) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (-(m*(L : ℝ))) * Real.exp (-W))/(8*(L : ℝ)^3)^2 * (Real.exp (-W))^2 := by
      rw [factor]
      ring
    _ ≤ (Real.exp (-(m*(L : ℝ))) * Real.exp (-m))/(8*(L : ℝ)^3)^2 * (Real.exp (-W))^2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left budget (Real.exp_pos _).le) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← split]
      exact mul_le_mul port weight (by positivity) (by positivity)

/-- The moving cold penalty can be chosen independently at every size.
The constant depends only on the width of the window above criticality. -/
theorem native_moving_cold_winding_bounds (hL : 5 ≤ L) (η : ℝ) {w : ℝ}
    (cold : plusCriticalPenalty < w) (within : w ≤ plusCriticalPenalty+η) (i : Axis) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    movingColdWindingConstant η / (L : ℝ)^6 * Real.exp (-(ξ⁻¹*(L : ℝ))) ≤
      nativeWindingRatio (L := L) w i ∧
    nativeWindingRatio (L := L) w i ≤ min 1 (windingPrefactor L * Real.exp (-(ξ⁻¹*(L : ℝ)))) := by
  intro hw decay ξ
  refine ⟨?_,native_moving_cold_winding_upper hL cold i⟩
  let r := (L-1)/2
  have fits : 2*r+1 ≤ L := by dsimp [r]; omega
  have fromPorts := native_axial_fk_winding_ge_portFloor hL fits i hw
  have fromRatio := (class_partition_ratio_bracket (graph L) (fun _ => w)
    (fun _ => hw.le) h (Pi.single i 1)).1
  have port := port_product_ge_uniform (L := L) hw within hL
  have eq := nativeAxialMass_eq_free_inverse_length (Real.exp_pos (-w))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw.le)) decay
  change _ = ξ⁻¹ at eq
  dsimp only at port
  rw [eq] at port
  calc
    _ = ((Real.exp (-3*(plusCriticalPenalty+η))/64)/(L : ℝ)^6 * Real.exp (-(ξ⁻¹*(L : ℝ))))/16 := by
      unfold movingColdWindingConstant
      ring
    _ ≤ _ := (div_le_div_of_nonneg_right (port.trans fromPorts) (by norm_num)).trans fromRatio

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.MovingColdWindingRate

-- P1 SOURCE PaperA.MovingColdWindingLogarithm block
/-
module

public import PaperA.MovingColdWindingRate

/-! Uniform logarithmic error and its relative consequence for moving
cold-side penalties. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical Topology
open Filter PaperA.Cubical PaperA.Ising.Xi

def movingColdLogConstant (η : ℝ) : ℝ :=
  42 + (|Real.log (movingColdWindingConstant η)| + Real.log (16*3^8))/Real.log 5

private theorem winding_prefactor_le_polynomial {L : ℕ} (hL : 1 ≤ L) :
    windingPrefactor L ≤ (16*3^8 : ℝ)*(L : ℝ)^36 := by
  have realL : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have pow4 : 1 ≤ (L : ℝ)^4 := one_le_pow₀ realL
  have base : 2*(L : ℝ)^4+1 ≤ 3*(L : ℝ)^4 := by linarith only [pow4]
  unfold windingPrefactor
  calc
    _ ≤ 16*(L : ℝ)^4*(3*(L : ℝ)^4)^8 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) base _) (by positivity)
    _ = _ := by rw [mul_pow,← pow_mul]; ring

/-- The `O(log L)` error in `-log R_L` has a constant independent of
the penalty and torus size within the stated window. -/
theorem native_moving_cold_winding_log_error {L : ℕ} [NeZero L] (hL : 5 ≤ L) (η : ℝ)
    {w : ℝ} (cold : plusCriticalPenalty < w) (within : w ≤ plusCriticalPenalty+η) (i : Axis) :
    let hw := (paper_ordered_coupling cold).1
    let decay := ordered_coupling_free_decay hw (paper_ordered_coupling cold).2
    let ξ := nativeCorrelationLength hw decay
    |-Real.log (nativeWindingRatio (L := L) w i) - ξ⁻¹*(L : ℝ)| ≤
      movingColdLogConstant η * Real.log (L : ℝ) := by
  intro hw decay ξ
  let R := nativeWindingRatio (L := L) w i
  let X := ξ⁻¹*(L : ℝ)
  let c := movingColdWindingConstant η
  let P : ℝ := 16*3^8
  let ℓ := Real.log (L : ℝ)
  have cp := movingColdWindingConstant_pos η
  have L5 : (5 : ℝ) ≤ L := by exact_mod_cast hL
  have Lp : 0 < (L : ℝ) := by positivity
  have pp : 0 < P := by dsimp [P]; positivity
  have ℓ₅ : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have ℓbound : Real.log 5 ≤ ℓ := Real.log_le_log (by norm_num) L5
  have ℓn : 0 ≤ ℓ := ℓ₅.le.trans ℓbound
  obtain ⟨floor,ceiling⟩ := native_moving_cold_winding_bounds hL η cold within i
  change c/(L : ℝ)^6 * Real.exp (-X) ≤ R at floor
  have Rp : 0 < R := (show 0 < c/(L : ℝ)^6*Real.exp (-X) by positivity).trans_le floor
  have cap : R ≤ P*(L : ℝ)^36 * Real.exp (-X) := (ceiling.trans (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_right (winding_prefactor_le_polynomial (by omega)) (Real.exp_pos _).le)
  have lower := Real.log_le_log (by positivity) floor
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div cp.ne' (by positivity),
    Real.log_pow, Real.log_exp] at lower
  have upper := Real.log_le_log Rp cap
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul pp.ne' (by positivity),
    Real.log_pow, Real.log_exp] at upper
  let k := |Real.log c| + Real.log P
  have P1 : 1 ≤ P := by dsimp [P]; norm_num
  have Plog0 := Real.log_nonneg P1
  have k0 : 0 ≤ k := add_nonneg (abs_nonneg _) Plog0
  have k₁ : -Real.log c ≤ k := (neg_le_abs _).trans (le_add_of_nonneg_right Plog0)
  have k₂ : Real.log P ≤ k := le_add_of_nonneg_left (abs_nonneg _)
  have kScale : k ≤ k / Real.log 5 * ℓ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ℓ₅]
    exact mul_le_mul_of_nonneg_left ℓbound k0
  change |-Real.log R-X| ≤ (42+k/Real.log 5)*ℓ
  change Real.log c - (↑(6 : ℕ) : ℝ)*ℓ + -X ≤ Real.log R at lower
  change Real.log R ≤ Real.log P + (↑(36 : ℕ) : ℝ)*ℓ + -X at upper
  rw [show (↑(6 : ℕ) : ℝ) = 6 by norm_num] at lower
  rw [show (↑(36 : ℕ) : ℝ) = 36 by norm_num] at upper
  apply abs_le.mpr
  constructor <;> nlinarith only [lower,upper,k₁,k₂,kScale,ℓn]

/-- When the moving axial scale dominates `log L`, dividing the
uniform estimate by that scale gives the relative limit. -/
theorem native_moving_cold_winding_relative_limit (η : ℝ) (w m : ℕ → ℝ) (i : Axis)
    (cold : ∀ L, 5 ≤ L → plusCriticalPenalty < w L)
    (within : ∀ L, 5 ≤ L → w L ≤ plusCriticalPenalty+η)
    (mass : ∀ L (hL : 5 ≤ L),
      let c := cold L hL
      let hw := (paper_ordered_coupling c).1
      let decay := ordered_coupling_free_decay hw (paper_ordered_coupling c).2
      let ξ := nativeCorrelationLength hw decay
      m L = ξ⁻¹)
    (growth : Tendsto (fun L : ℕ => m L*(L : ℝ)/Real.log (L : ℝ)) atTop atTop) :
    Tendsto (fun L : ℕ => -Real.log (windingRatioAtSize (w L) i L)/(m L*(L : ℝ))) atTop (𝓝 1) := by
  let f (L : ℕ) := -Real.log (windingRatioAtSize (w L) i L)/(m L*(L : ℝ))
  let C := movingColdLogConstant η
  let ratio (L : ℕ) := m L*(L : ℝ)/Real.log (L : ℝ)
  have limit : Tendsto (fun L => C*(ratio L)⁻¹) atTop (𝓝 0) := by
    simpa only [ratio,Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp growth).const_mul C
  have error : ∀ᶠ L : ℕ in atTop, |f L-1| ≤ C*(ratio L)⁻¹ := by
    filter_upwards [eventually_ge_atTop (5 : ℕ), growth.eventually (eventually_ge_atTop (1 : ℝ))] with L hL hr
    have Ln : L ≠ 0 := by omega
    let _ : NeZero L := ⟨Ln⟩
    have logpos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
    have big : 0 < m L*(L : ℝ) := by
      have h := (le_div_iff₀ logpos).mp hr
      linarith only [h,logpos]
    have bound := native_moving_cold_winding_log_error hL η (cold L hL) (within L hL) i
    dsimp only at bound
    have eq := mass L hL
    dsimp only at eq
    rw [← eq] at bound
    unfold f ratio
    rw [windingRatioAtSize,dite_eq_right Ln,div_sub_one (ne_of_gt big),abs_div,abs_of_pos big,inv_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right bound big.le
  have tends : Tendsto (fun L => |f L-1|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
      (Eventually.of_forall fun _ => abs_nonneg _) error
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using tends)

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.MovingColdWindingLogarithm

-- P1 SOURCE PaperA.CriticalWindingRatio block
/-
module

public import PaperA.MovingColdPortMass
public import PaperA.MovingColdWindingUpper
public import PaperA.RelayChamberCriticalMass

/-! At the critical penalty, each requested coordinate has a polynomial
FK winding probability. Positive association and addition in the cycle
space give the lower bound for each of the sixteen homology classes. -/

@[expose] public section
namespace PaperA.Ising.StaticWinding

noncomputable section
open scoped Classical BigOperators
open PaperA.Cubical PaperA.FK PaperA.FK.Torus PaperA.Ising.Xi

variable {L : ℕ} [NeZero L]

private theorem critical_penalty_pos : 0 < plusCriticalPenalty :=
  neg_pos.mpr (Real.log_neg (native_xi_positive_tanh plusCriticalCoupling_pos)
    (Real.tanh_lt_one plusCriticalCoupling))

private theorem critical_activity_eq : Real.exp (-plusCriticalPenalty) = Real.tanh plusCriticalCoupling := by
  rw [plusCriticalPenalty,neg_neg,Real.exp_log (native_xi_positive_tanh plusCriticalCoupling_pos)]

def criticalWindingAxisConstant : ℝ := (Real.exp (-plusCriticalPenalty))^2/64

theorem criticalWindingAxisConstant_pos : 0 < criticalWindingAxisConstant := by
  unfold criticalWindingAxisConstant
  positivity

theorem native_critical_axis_fk_winding_lower (hL : 5 ≤ L) (i : Axis) :
    criticalWindingAxisConstant / (L : ℝ)^6 ≤ graphEvent (graph L)
      (parameter (fun _ => plusCriticalPenalty)) (admissibleClass (graph L) h (Pi.single i 1)) := by
  let w := plusCriticalPenalty
  let r := (L-1)/2
  let x := Real.exp (-w)
  have hx : 0 < x := Real.exp_pos _
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr critical_penalty_pos.le)
  have fits : 2*r+1 ≤ L := by dsimp [r]; omega
  have nclose : L-2*r ≤ 2 := by dsimp [r]; omega
  have fitR : 2*(r : ℝ)+1 ≤ L := by exact_mod_cast fits
  have mass := nativeAxialMass_eq_zero_of_plusCritical_activity hx hx₁ critical_activity_eq
  have floor : chamberPortFloor hx hx₁ r = 1/(8*(2*(r : ℝ)+1)^3) := by
    unfold chamberPortFloor
    rw [mass, zero_mul, neg_zero, Real.exp_zero]
  have port : (1 : ℝ)/(8*(L : ℝ)^3) ≤ chamberPortFloor hx hx₁ r := by
    rw [floor]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have edge : x^2 ≤ x^(L-2*r) := pow_le_pow_of_le_one hx.le hx₁ nclose
  have event := native_axial_fk_winding_ge_portFloor hL fits i critical_penalty_pos
  dsimp only at event
  calc
    _ = (1/(8*(L : ℝ)^3))^2*x^2 := by unfold criticalWindingAxisConstant x w; ring
    _ ≤ _ := (mul_le_mul (pow_le_pow_left₀ (by positivity) port _) edge (by positivity)
      (by positivity)).trans event

private theorem winding_class_mono (b : Bits Axis) {ω η : Finset (Bond L)} (sub : ω ⊆ η) :
    admissibleClass (graph L) h b ω → admissibleClass (graph L) h b η := by
  rintro ⟨s,hs⟩
  have usable : s.val ∈ cycles (graph L) η := by
    have old := s.property
    change (incident (graph L)).mulVecLin s.val = 0 ∧ ∀ e ∉ ω, s.val e = 0 at old
    exact ⟨old.1,fun e he => old.2 e (fun h => he (sub h))⟩
  exact ⟨⟨s.val,usable⟩,hs⟩

private theorem sum_admissible_winding_classes (S : Finset Axis) (b : Axis → Bits Axis)
    (ω : Finset (Bond L)) (witness : ∀ i ∈ S, admissibleClass (graph L) h (b i) ω) :
    admissibleClass (graph L) h (∑ i ∈ S, b i) ω := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i S hi ih =>
    obtain ⟨a,ha⟩ := witness i (Finset.mem_insert_self _ _)
    obtain ⟨s,hs⟩ := ih (fun j hj => witness j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    refine ⟨a+s, ?_⟩
    change h (a.val+s.val) = _
    rw [map_add,ha,hs]

private theorem sum_coordinate_classes (b : Bits Axis) :
    (∑ i ∈ Finset.univ.filter (fun i => b i ≠ 0), (Pi.single i (1 : Bit) : Bits Axis)) = b := by
  funext j
  simp only [Finset.sum_apply]
  by_cases hj : b j = 0
  · rw [hj]
    apply Finset.sum_eq_zero
    intro i hi
    have ne : i ≠ j := by rintro rfl; exact (Finset.mem_filter.mp hi).2 hj
    simp [ne]
  · rw [Finset.sum_eq_single j]
    · have one := ((show ∀ z : Bit, z = 0 ∨ z = 1 by decide) (b j)).resolve_left hj
      simp [one]
    · intro i _ ne
      simp [ne]
    · intro absent
      exact (absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)).elim

/-- The critical partition-ratio bound for every homology class, with
an explicit positive constant depending on its number of nonzero bits. -/
theorem native_critical_winding_ratio_bounds (hL : 5 ≤ L) (b : Bits Axis) :
    let k := (Finset.univ.filter (fun i => b i ≠ 0)).card
    let R := classPartition (graph L) (fun _ => plusCriticalPenalty) h b /
      classPartition (graph L) (fun _ => plusCriticalPenalty) h 0
    criticalWindingAxisConstant^k/(16*(L : ℝ)^(6*k)) ≤ R ∧ R ≤ 1 := by
  intro k R
  let S := Finset.univ.filter (fun i => b i ≠ 0)
  let p := parameter (fun _ : Bond L => plusCriticalPenalty)
  let A (i : Axis) := admissibleClass (graph L) h (Pi.single i 1)
  have nonneg : 0 ≤ criticalWindingAxisConstant/(L : ℝ)^6 := by
    unfold criticalWindingAxisConstant
    positivity
  have hp := parameter_mem (fun _ : Bond L => critical_penalty_pos.le)
  have joint : (criticalWindingAxisConstant/(L : ℝ)^6)^k ≤
      graphEvent (graph L) p (fun ω => ∀ i ∈ S, A i ω) := by
    have prod : (∏ _i ∈ S, criticalWindingAxisConstant/(L : ℝ)^6) = _ := Finset.prod_const _
    rw [← prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => nonneg) (fun i _ => native_critical_axis_fk_winding_lower hL i)).trans
      (graphEvent_all_ge_prod (graph L) hp S A (fun i _ _ sub => winding_class_mono (Pi.single i 1) sub))
  have combine : graphEvent (graph L) p (fun ω => ∀ i ∈ S, A i ω) ≤
      graphEvent (graph L) p (admissibleClass (graph L) h b) :=
    graphEvent_mono_event (graph L) hp (by
      intro ω wit
      have sum := sum_admissible_winding_classes S (fun i => Pi.single i 1) ω wit
      exact (sum_coordinate_classes b) ▸ sum)
  have ratio := class_partition_ratio_bracket (graph L) (fun _ => plusCriticalPenalty)
    (fun _ => critical_penalty_pos.le) h b
  refine ⟨?_,class_partition_ratio_le_one _ _ (fun _ => critical_penalty_pos.le) _ _⟩
  calc
    _ = (criticalWindingAxisConstant/(L : ℝ)^6)^k/16 := by rw [div_pow,pow_mul]; ring
    _ ≤ _ := (div_le_div_of_nonneg_right (joint.trans combine) (by norm_num)).trans ratio.1

end
end PaperA.Ising.StaticWinding
-/
-- P1 END PaperA.CriticalWindingRatio
