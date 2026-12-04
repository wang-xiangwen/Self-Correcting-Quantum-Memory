module

public import PaperA.CubicalScan
public import PaperA.FKScanWeights
public import PaperA.PauliSlabAffineLocalForm
public import PaperA.PauliSlabAuxiliary
public import PaperA.PauliSlabAxisFrame
public import PaperA.PauliSlabLocalForm
public import PaperA.PauliSlabNetworkEvent
public import PaperA.PauliSlabScanCoordinates
public import PaperA.PauliSlabSheet
public import PaperA.ScanCongestion
public import PaperA.ScanPathComparison
public import PaperA.SlabGoodNetwork
public import PaperA.SlabNetworkFilms
public import PaperA.SlabScanGeometry
public import PaperA.WeightedPaths

/-!
# E.3 · A local form with a bad-event remainder

Paper label: sharp:lem:local-form.

Checked Lean declarations:
- `PaperA.PauliSlabAuxiliary.slabAuxiliaryJoint_eq_mul_openStrip`
- `PaperA.FK.scanRecordWeight_sum`
- `PaperA.FK.scanRecordWeight_sum_le`
- `PaperA.weightedPaths_le_of_congestion`
- `PaperA.Cubical.Grid.twoLayerScan`
- `PaperA.SlabNetworkFilms.edgeFilling_spec`
- `PaperA.SlabNetworkFilms.film_mem_patch`
- `PaperA.SlabNetworkFilms.reference_film_identities`
- `PaperA.SlabNetworkFilms.completed_films_boundary_supported`
- `PaperA.SlabNetworkFilms.ScanMesh.tube_inside_patch`
- `PaperA.SlabNetworkFilms.ScanMesh.film_mem_scan_patch`
- `PaperA.SlabNetworkFilms.scanPatch_faceSupport_card_le`
- `PaperA.SlabNetworkFilms.filmScanningPath_spec`
- `PaperA.SlabNetworkFilms.filmWord_twoLayerScan`
- `PaperA.SlabNetworkFilms.scanPatch_candidates_card_le`
- `PaperA.SlabNetworkFilms.ScanMesh.mem_candidateCells_of_mem_filmWord`
- `PaperA.ScanStep.restore_opened`
- `PaperA.ScanStep.eq_of_record_eq`
- `PaperA.affineJoint_scanPreimages_le`
- `PaperA.SlabNetworkFilms.filmScan_affineJoint_congestion`
- `PaperA.affineJoint_scanPaths_le`
- `PaperA.SlabNetworkFilms.filmScan_weightedPaths_le`
- `PaperA.PauliSlabFKLaw.weightedPaths_to_slabOrbit`
- `PaperA.PauliSlabScan.filmStep_slabScanSupport_subset`
- `PaperA.PauliSlabScan.sum_cubicalMoves_eq_sum_slabLabels`
- `PaperA.PauliSlabScan.physicalFilmScan_weightedPaths_le`
- `PaperA.PauliSlabScan.physicalRate_one_ge`
- `PaperA.PauliSlabScan.slabOrbitJumpSum_le_heatBathForm`
- `PaperA.PauliSlabScan.slabGoodShift_eq_sub_badRemainder`
- `PaperA.PauliSlabScan.physicalFilmScan_localForm`
- `PaperA.SlabNetworkFilms.ScanMesh.exists_films_of_goodNetwork`
- `PaperA.PauliSlabScan.framedFilmStep_support_subset`
- `PaperA.PauliSlabScan.physicalSlabGood_iff_graphGood`
- `PaperA.PauliSlabScan.physicalGoodNetwork_localForm`
- `PaperA.PauliSlabScan.framedSheetClass_eq_logicalMembraneBasis`
- `PaperA.PauliSlabScan.framedAffineFilmStep_support_subset`
- `PaperA.PauliSlabScan.affineGoodNetwork_weightedWordPaths_le`
- `PaperA.PauliSlabScan.affineSlabHeatBathRate_eq_native`
- `PaperA.PauliSlabScan.affineSlabHeatBathRate_ge`
- `PaperA.PauliSlabScan.affineGoodNetwork_localForm`
- `PaperA.PauliSlabScan.affineSlabSheetAt_eq`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKAffineJoint block
/-
module

public import PaperA.FKMarginal

/-! The auxiliary joint law on affine syndrome configurations and occupied
edges. The first marginal and the conditional edge law use finite products. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped BigOperators Classical

variable {A E : Type*} [Fintype A] [Fintype E]

/-- Product Bernoulli weight on the finite edge set. -/
def bernoulliMass (u : ℝ) (ω : Finset E) : ℝ :=
  selected ω (fun _ => u) (fun _ => 1 - u)

theorem bernoulliMass_eq_pow (u : ℝ) (ω : Finset E) :
    bernoulliMass u ω = u ^ ω.card * (1 - u) ^ (Fintype.card E - ω.card) := by
  simp [bernoulliMass, selected, Finset.prod_ite, Finset.filter_not,
    Finset.card_sdiff_of_subset (Finset.subset_univ _)]

/-- The product weight restricted to edge sets covering the syndrome. -/
def coveringWeight (u : ℝ) (s ω : Finset E) : ℝ :=
  if s ⊆ ω then bernoulliMass u ω else 0

private theorem coveringWeight_eq_selected (u : ℝ) (s ω : Finset E) :
    coveringWeight u s ω =
      selected ω (fun _ => u) (fun e => if e ∈ s then 0 else 1 - u) := by
  by_cases h : s ⊆ ω
  · rw [coveringWeight, ite_eq_left h, bernoulliMass, selected, selected]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ ω
    · simp [he]
    · have hnot : e ∉ s := fun hs => he (h hs)
      simp [he, hnot]
  · have hex : ∃ e ∈ s, e ∉ ω := by
      by_contra! hn
      exact h (fun e hs => hn e hs)
    obtain ⟨e, he, hω⟩ := hex
    have hz : selected ω (fun _ => u) (fun e => if e ∈ s then 0 else 1 - u) = 0 := by
      unfold selected
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, hω])
    simp [coveringWeight, h, hz]

private theorem prod_of_syndrome (u : ℝ) (s : Finset E) :
    (∏ e, if e ∈ s then u else 1) = u ^ s.card := by
  simp

theorem sum_coveringWeight (u : ℝ) (s : Finset E) :
    (∑ ω : Finset E, coveringWeight u s ω) = u ^ s.card := by
  simp_rw [coveringWeight_eq_selected]
  rw [sum_selected, ← prod_of_syndrome u s]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e ∈ s <;> simp [he]

/-- Mass of a point in the distribution of s ∪ η for independent
Bernoulli edges η. -/
def bernoulliUnionMass (u : ℝ) (s ω : Finset E) : ℝ :=
  ∑ η : Finset E, if s ∪ η = ω then bernoulliMass u η else 0

private theorem bernoulliUnionMass_eq_selected (u : ℝ) (s ω : Finset E) :
    bernoulliUnionMass u s ω =
      selected ω (fun e => if e ∈ s then 1 else u)
        (fun e => if e ∈ s then 0 else 1 - u) := by
  let occupied (e : E) := if e ∈ ω then u else 0
  let vacant (e : E) := if (e ∈ s ↔ e ∈ ω) then 1 - u else 0
  have hterm (η : Finset E) :
      (if s ∪ η = ω then bernoulliMass u η else 0) = selected η occupied vacant := by
    by_cases h : s ∪ η = ω
    · rw [ite_eq_left h, bernoulliMass, selected, selected]
      apply Finset.prod_congr rfl
      intro e _
      have heq : e ∈ s ∪ η ↔ e ∈ ω := by rw [h]
      by_cases he : e ∈ η
      · have hω := heq.mp (Finset.mem_union_right _ he)
        simp [occupied, he, hω]
      · have hs : e ∈ s ↔ e ∈ ω := by simpa only [Finset.mem_union, he, or_false] using heq
        simp [vacant, he, hs]
    · obtain ⟨e, he⟩ := not_forall.mp (fun hall => h (Finset.ext hall))
      have hz : selected η occupied vacant = 0 := by
        unfold selected
        apply Finset.prod_eq_zero (Finset.mem_univ e)
        by_cases hη : e ∈ η <;> by_cases hs : e ∈ s <;> by_cases hω : e ∈ ω <;>
          simp [Finset.mem_union, hη, hs, hω, occupied, vacant] at he ⊢
      simp [h, hz]
  unfold bernoulliUnionMass
  simp_rw [hterm]
  rw [sum_selected, selected]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e ∈ s <;> by_cases hω : e ∈ ω <;> simp [occupied, vacant, he, hω]

theorem coveringWeight_eq_pow_mul_unionMass (u : ℝ) (s ω : Finset E) :
    coveringWeight u s ω = u ^ s.card * bernoulliUnionMass u s ω := by
  rw [coveringWeight_eq_selected, bernoulliUnionMass_eq_selected, ← prod_of_syndrome u s,
    selected, selected, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e ∈ s <;> by_cases hω : e ∈ ω <;> simp [he, hω]

theorem bernoulliUnionMass_sum (u : ℝ) (hu : 0 < u) (s : Finset E) :
    (∑ ω : Finset E, bernoulliUnionMass u s ω) = 1 := by
  have h := sum_coveringWeight u s
  simp only [coveringWeight_eq_pow_mul_unionMass, ← Finset.mul_sum] at h
  apply mul_left_cancel₀ (pow_ne_zero s.card hu.ne')
  simpa only [mul_one] using h

/-- Sum of the Boltzmann weights on the affine configuration space. -/
def affinePartition (u : ℝ) (S : A → Finset E) : ℝ :=
  ∑ a, u ^ (S a).card

omit [Fintype E] in
theorem affinePartition_pos [Nonempty A] (u : ℝ) (hu : 0 < u) (S : A → Finset E) :
    0 < affinePartition u S :=
  Finset.sum_pos (fun _ _ => pow_pos hu _) Finset.univ_nonempty

def affineGibbs (u : ℝ) (S : A → Finset E) (a : A) : ℝ :=
  u ^ (S a).card / affinePartition u S

/-- The joint law specified by the covering indicator and the product
edge weight, using the affine Gibbs normalization. -/
def affineJoint (u : ℝ) (S : A → Finset E) (a : A) (ω : Finset E) : ℝ :=
  coveringWeight u (S a) ω / affinePartition u S

theorem affineJoint_eq_pow (u : ℝ) (S : A → Finset E) (a : A) (ω : Finset E) :
    affineJoint u S a ω =
      (if S a ⊆ ω then u ^ ω.card * (1 - u) ^ (Fintype.card E - ω.card) else 0) /
        affinePartition u S := by
  simp only [affineJoint, coveringWeight, bernoulliMass_eq_pow]

/-- Summing over edge configurations gives the original affine Gibbs point weight. -/
theorem affineJoint_firstMarginal (u : ℝ) (S : A → Finset E) (a : A) :
    (∑ ω : Finset E, affineJoint u S a ω) = affineGibbs u S a := by
  simp only [affineJoint, affineGibbs, ← Finset.sum_div, sum_coveringWeight]

theorem affineJoint_nonneg [Nonempty A] (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1)
    (S : A → Finset E) (a : A) (ω : Finset E) : 0 ≤ affineJoint u S a ω := by
  unfold affineJoint coveringWeight
  apply div_nonneg _ (affinePartition_pos u hu S).le
  split
  · rw [bernoulliMass_eq_pow]
    exact mul_nonneg (pow_nonneg hu.le _) (pow_nonneg (sub_nonneg.mpr hu1) _)
  · exact le_rfl

theorem affineJoint_sum [Nonempty A] (u : ℝ) (hu : 0 < u) (S : A → Finset E) :
    (∑ a, ∑ ω : Finset E, affineJoint u S a ω) = 1 := by
  simp only [affineJoint_firstMarginal, affineGibbs, ← Finset.sum_div]
  exact div_self (affinePartition_pos u hu S).ne'

/-- The edge configuration given a point is its syndrome with
independently sampled Bernoulli edges added. -/
theorem affineJoint_eq_gibbs_mul_unionMass (u : ℝ) (S : A → Finset E) (a : A) (ω : Finset E) :
    affineJoint u S a ω = affineGibbs u S a * bernoulliUnionMass u (S a) ω := by
  rw [affineJoint, coveringWeight_eq_pow_mul_unionMass, affineGibbs]
  ring

end
end PaperA.FK
-/
-- P1 END PaperA.FKAffineJoint

-- P1 SOURCE PaperA.PauliSlabAffineLocalForm block
/-
module

public import PaperA.PauliSlabNetworkEvent

/-! The local heat-bath comparison on the intrinsic face quotient for
an arbitrary affine background. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Slab
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabGibbs PaperA.PauliSlabPotential
open PaperA.PauliSlabFilling PaperA.PauliSlabReindex PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.PauliSlabFKLaw PaperA.LocalAgreement PaperA.ThermalFrame

variable {L k : ℕ} [NeZero L]

def affineSlabFaceMove (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (a : ↥(slabLabels hL k j B)) : slabFaceQuotient j B hk hsize :=
  slabScanMove j B hk hsize (atom (slabLabelWord hL j B hk hsize a).val)

private theorem add_support_card_le {E : Type*} [Fintype E] (s t : Bits E) :
    (affineSyndromeSupport (s + t)).card ≤ (affineSyndromeSupport s).card + (affineSyndromeSupport t).card := by
  apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro e he
  by_contra hn
  have hn' := not_or.mp (fun h => hn (Finset.mem_union.mpr h))
  have hs : s e = 0 := by
    by_contra h
    exact hn'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have ht : t e = 0 := by
    by_contra h
    exact hn'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact (Finset.mem_filter.mp he).2 (by change s e + t e = 0; rw [hs, ht, add_zero])

private theorem chain_support_card_add_le {A : Type*} (c d : Chain A) :
    (c + d).support.card ≤ c.support.card + d.support.card :=
  (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

private theorem faceKey_boundary_card_le (p : Face (Fin L)) (hp : legalFace p) :
    (d 4 (atom (faceKey p))).support.card ≤ 4 := by
  rw [d_faceKey hp]
  exact ((Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le).trans (by
    unfold boundaryFace sides
    apply (chain_support_card_add_le _ _).trans
    have hpair (x y : Edge (Fin L)) : (atom x + atom y).support.card ≤ 2 :=
      (chain_support_card_add_le _ _).trans (by simp [atom])
    exact add_le_add (hpair _ _) (hpair _ _))

/-- Each original face label can change at most four internal checks. -/
theorem affineSlabFaceMove_boundary_card_le (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (a : ↥(slabLabels hL k j B)) :
    (affineSyndromeSupport (graphBoundary j B hk hsize (affineSlabFaceMove hL j B hk hsize a))).card ≤ 4 := by
  let z := slabLabelWord hL j B hk hsize a
  have hc : atom z.val ∈ SlabFaceChains j B hk hsize := by
    intro w hw
    have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    exact he.symm ▸ z.property
  have hz : z.val = faceKey (labelSectorFace hL a.val) := rfl
  change (affineSyndromeSupport (graphBoundary j B hk hsize (slabScanMove j B hk hsize (atom z.val)))).card ≤ 4
  rw [slabScanMove_eq_mkQ j B hk hsize hc, graphBoundary_mkQ]
  let c := d 4 (atom z.val)
  change (affineSyndromeSupport (readEdge j B c)).card ≤ 4
  calc
    _ ≤ c.support.card := by
      apply Finset.card_le_card_of_injOn edgeWord
      · intro e he
        exact Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp he).2
      · exact (physicalEdgeCode hL j B).injective.injOn
    _ ≤ _ := by
      unfold c
      rw [hz]
      exact faceKey_boundary_card_le _ (labelSectorFace_legal hL a.val)

def affineSlabHeatBathRate (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (w : ℝ) (b : Bits (SlabInternalEdge k j B))
    (x : slabFaceQuotient j B hk hsize) (a : ↥(slabLabels hL k j B)) : ℝ :=
  let S := affineSlabSupport j B hk hsize b
  (1 + Real.exp (w * ((S (x + affineSlabFaceMove hL j B hk hsize a)).card - (S x).card : ℝ)))⁻¹

/-- For the physical background the affine rate is precisely the original
rate-one heat-bath jump, since the exterior energy cancels. -/
theorem affineSlabHeatBathRate_eq_native (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (w : ℝ) (base : PauliClass L)
    (x : slabFaceQuotient j B hk hsize) (a : ↥(slabLabels hL k j B)) :
    affineSlabHeatBathRate hL j B hk hsize w (internalBits hL j B base) x a =
      rate hL w 1 (quotientOrbitEquiv hL j B hk hsize base x).val a.val := by
  let Q := quotientOrbitEquiv hL j B hk hsize base
  let M := quotientTranslationMap hL j B hk hsize
  let z := affineSlabFaceMove hL j B hk hsize a
  let S := affineSlabSupport j B hk hsize (internalBits hL j B base)
  let E := syndromeEnergy (L := L) (fun _ => w) (fun _ => w)
  let N := (syndromeChecks (syndrome hL base) \ slabChecks k j B).card
  have hmove : (Q (x + z)).val = move hL a.val (Q x).val := by
    change base + M (x + z) = (base + M x) + labelClass hL a.val
    rw [map_add, add_assoc]
    exact congrArg (fun v => base + (M x + v)) (physical_move_of_slabLabelWord hL j B hk hsize a)
  have henergy (y : slabFaceQuotient j B hk hsize) :
      E (syndrome hL (Q y).val) = (S y).card * w + (N : ℝ) * w := by
    have hcard : (syndromeChecks (syndrome hL (Q y).val)).card =
        (S y).card + N := by
      rw [← Finset.card_inter_add_card_sdiff _ (slabChecks k j B),
        slabOrbit_exteriorChecks_eq hL k j B base (Q y).property]
      have he := slabScanSupport_eq_internalDefects hL j B hk hsize base y
      change S y = _ at he
      rw [he, internalDefects_card]
    change syndromeEnergy _ _ _ = _
    rw [homogeneousEnergy, hcard, Nat.cast_add, add_mul]
  change (1 + Real.exp (w * ((S (x + z)).card - (S x).card : ℝ)))⁻¹ =
    rate hL w 1 (Q x).val a.val
  unfold E at henergy
  rw [rate, one_div, bohrDrop, ← syndrome_move, ← hmove, henergy, henergy]
  congr 3
  ring

/-- The native rate-one heat-bath lower bound survives arbitrary affine backgrounds. -/
theorem affineSlabHeatBathRate_ge (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (w : ℝ) (hw : 0 ≤ w) (b : Bits (SlabInternalEdge k j B))
    (x : slabFaceQuotient j B hk hsize) (a : ↥(slabLabels hL k j B)) :
    (1 + (Real.exp (-w) ^ 4)⁻¹)⁻¹ ≤ affineSlabHeatBathRate hL j B hk hsize w b x a := by
  let S := affineSlabSupport j B hk hsize b
  let z := affineSlabFaceMove hL j B hk hsize a
  let D := graphBoundary j B hk hsize
  have hcard : (S (x + z)).card ≤ (S x).card + 4 := by
    change (affineSyndromeSupport (b + D (x + z))).card ≤ _
    rw [map_add, ← add_assoc]
    exact (add_support_card_le (b + D x) (D z)).trans
      (Nat.add_le_add_left (affineSlabFaceMove_boundary_card_le hL j B hk hsize a) _)
  have hreal : ((S (x + z)).card : ℝ) ≤ ((S x).card : ℝ) + 4 := by exact_mod_cast hcard
  have hinv : (Real.exp (-w) ^ 4)⁻¹ = Real.exp (w * 4) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  rw [hinv]
  unfold affineSlabHeatBathRate
  apply inv_anti₀ (by positivity)
  exact add_le_add le_rfl (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hw))

variable {Y : Type*} [SeminormedAddCommGroup Y]

def affineSlabHeatBathForm (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (w : ℝ) (b : Bits (SlabInternalEdge k j B))
    (f : slabFaceQuotient j B hk hsize → Y) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, ∑ a : ↥(slabLabels hL k j B),
    affineGibbs (Real.exp (-w)) (affineSlabSupport j B hk hsize b) x *
      affineSlabHeatBathRate hL j B hk hsize w b x a *
        ‖f (x + affineSlabFaceMove hL j B hk hsize a) - f x‖ ^ 2

def affineSlabSheetNormSq (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (w : ℝ) (b : Bits (SlabInternalEdge k j B))
    (f : slabFaceQuotient j B hk hsize → Y) : ℝ :=
  ∑ x, affineGibbs (Real.exp (-w)) (affineSlabSupport j B hk hsize b) x *
    ‖f (x + affineSlabSheet j B hk hsize) - f x‖ ^ 2

def affineSlabBadRemainder (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (w : ℝ) (b : Bits (SlabInternalEdge k j B))
    (G : Finset (SlabInternalEdge k j B) → Prop) (f : slabFaceQuotient j B hk hsize → Y) : ℝ :=
  ∑ x, ∑ ω : Finset (SlabInternalEdge k j B), if ¬ G ω then
    affineJoint (Real.exp (-w)) (affineSlabSupport j B hk hsize b) x ω *
      ‖f (x + affineSlabSheet j B hk hsize) - f x‖ ^ 2 else 0

private theorem affineSlabGoodShift_eq_sub_bad (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (w : ℝ) (b : Bits (SlabInternalEdge k j B))
    (G : Finset (SlabInternalEdge k j B) → Prop) (f : slabFaceQuotient j B hk hsize → Y) :
    (∑ x, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
      affineJoint (Real.exp (-w)) (affineSlabSupport j B hk hsize b) x ω *
        ‖f (x + affineSlabSheet j B hk hsize) - f x‖ ^ 2 else 0) =
      affineSlabSheetNormSq j B hk hsize w b f - affineSlabBadRemainder j B hk hsize w b G f := by
  unfold affineSlabSheetNormSq affineSlabBadRemainder
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← affineJoint_firstMarginal, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : G ω <;> simp [h]

private theorem weightedFaceJump_le_heatBath (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (w : ℝ) (hw : 0 ≤ w) (b : Bits (SlabInternalEdge k j B))
    (f : slabFaceQuotient j B hk hsize → Y) :
    (∑ x, ∑ a : ↥(slabLabels hL k j B),
      affineGibbs (Real.exp (-w)) (affineSlabSupport j B hk hsize b) x *
        ‖f (x + affineSlabFaceMove hL j B hk hsize a) - f x‖ ^ 2) ≤
      2 * (1 + (Real.exp (-w) ^ 4)⁻¹) * affineSlabHeatBathForm hL j B hk hsize w b f := by
  let μ := affineGibbs (Real.exp (-w)) (affineSlabSupport j B hk hsize b)
  let D := 1 + (Real.exp (-w) ^ 4)⁻¹
  let rate := affineSlabHeatBathRate hL j B hk hsize w b
  let diff (x : slabFaceQuotient j B hk hsize) (a : ↥(slabLabels hL k j B)) :=
    ‖f (x + affineSlabFaceMove hL j B hk hsize a) - f x‖ ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hμ (x : slabFaceQuotient j B hk hsize) : 0 ≤ μ x := by
    unfold μ affineGibbs
    exact div_nonneg (by positivity) (affinePartition_pos _ (Real.exp_pos _) _).le
  change (∑ x, ∑ a, μ x * diff x a) ≤ 2 * D * ((1 / 2 : ℝ) * ∑ x, ∑ a, μ x * rate x a * diff x a)
  have hscale : 2 * D * ((1 / 2 : ℝ) * ∑ x, ∑ a, μ x * rate x a * diff x a) =
      D * ∑ x, ∑ a, μ x * rate x a * diff x a := by ring
  rw [hscale]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro a _
  have hR : 1 ≤ D * rate x a := by
    calc
      _ = D * D⁻¹ := (mul_inv_cancel₀ hD.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (affineSlabHeatBathRate_ge hL j B hk hsize w hw b x a) hD.le
  calc
    _ ≤ (D * rate x a) * (μ x * diff x a) :=
      le_mul_of_one_le_left (mul_nonneg (hμ x) (sq_nonneg _)) hR
    _ = _ := by ring

/-- Appendix J's defective local form on the face quotient, for all proper
transverse widths and all affine edge backgrounds. -/
theorem affineGoodNetwork_localForm
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (b : Bits (SlabInternalEdge k j B))
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ) (hw : 0 ≤ w)
    (f : slabFaceQuotient j B hk hsize → Y) :
    filmKappa L k r w / 4 *
        (affineSlabSheetNormSq j B hk hsize w b f - affineSlabBadRemainder j B hk hsize w b
          (physicalSlabGraphGood hL j B hk hsize r hr hmesh) f) ≤
      affineSlabHeatBathForm hL j B hk hsize w b f := by
  let encode : Tile L → Fin L ⊕ Fin L
    | .vertex i => .inl i
    | .edge i => .inr i
  letI : Finite (Tile L) := Finite.of_injective encode (by
    intro a b h
    cases a <;> cases b <;> simp [encode] at h ⊢ <;> exact h)
  letI : Finite (Word L 4) :=
    inferInstanceAs (Finite (Tile L × Tile L × Tile L × Tile L × Unit))
  letI : Fintype (Word L 4) := Fintype.ofFinite _
  let S := affineSlabSupport j B hk hsize b
  let μ := affineGibbs (Real.exp (-w)) S
  let G := physicalSlabGood hL j B hk hsize r hr hmesh
  let move := framedScanMove j B hk hsize
  have hG : G = physicalSlabGraphGood hL j B hk hsize r hr hmesh := by
    funext ω
    exact propext (physicalSlabGood_iff_graphGood hL j B hk hsize r hr hmesh ω)
  have hpath := affineGoodNetwork_weightedWordPaths_le hL j B hk hsize b r hr hmesh w hw f
  change (∑ x, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
      affineJoint (Real.exp (-w)) S x ω * ‖f (x + affineSlabSheet j B hk hsize) - f x‖ ^ 2 else 0) ≤
    filmPathScale L k r w * ∑ y, ∑ i : Word L 4, μ y * ‖f (y + move (atom i)) - f y‖ ^ 2 at hpath
  have hsum (y : slabFaceQuotient j B hk hsize) :
      (∑ i : Word L 4, μ y * ‖f (y + move (atom i)) - f y‖ ^ 2) =
        ∑ a : ↥(slabLabels hL k j B), μ y * ‖f (y + affineSlabFaceMove hL j B hk hsize a) - f y‖ ^ 2 := by
    let E (z : Word L 4) := μ y * ‖f (y + slabScanMove j B hk hsize (atom z)) - f y‖ ^ 2
    calc
      _ = ∑ z : Word L 4, E (axisWordEquiv (slabAxisFrame j) z) := by
        simp only [move, framedScanMove, LinearMap.comp_apply, recode_atom, E]
      _ = ∑ z, E z := Equiv.sum_comp _ E
      _ = _ := sum_cubical_eq_sum_slabLabelWords hL j B hk hsize E (fun z hz => by
        simp [E, slabScanMove_atom_eq_zero j B hk hsize z hz])
  simp only [hsum] at hpath
  rw [affineSlabGoodShift_eq_sub_bad, hG] at hpath
  exact filmKappa_mul_le_heatBathForm r hr hmesh hk w _ _ _ hpath
    (weightedFaceJump_le_heatBath hL j B hk hsize w hw b f)

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.PauliSlabAffineLocalForm

-- P1 SOURCE PaperA.PauliSlabFKLaw block
/-
module

public import PaperA.PauliSlabReindex

/-! Transport the affine FK law from the cubical face quotient to the
physical Pauli orbit, preserving each point of the auxiliary joint law. -/

@[expose] public section
namespace PaperA.PauliSlabFKLaw
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Slab
open PaperA.PauliQuotient PaperA.PauliSlabAuxiliary PaperA.PauliSlabPotential
open PaperA.PauliSlabReindex PaperA.LocalAgreement

variable {L k : ℕ} [NeZero L]

/-- Read the native syndrome bit on each of the actual internal checks. -/
def internalBits (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (x : PauliClass L) : Bits (SlabInternalEdge k j B) :=
  fun e => match e.val with
  | .inl a => (syndrome hL x).val.1 a
  | .inr a => (syndrome hL x).val.2 a

theorem internalBits_support (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (x : PauliClass L) :
    affineSyndromeSupport (internalBits hL j B x) = internalDefects k j B (syndrome hL x) := by
  ext e
  simp only [affineSyndromeSupport, internalDefects, Finset.mem_filter, Finset.mem_univ, true_and]
  cases he : e.val <;>
    simp only [internalBits, he, syndromeChecks, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finsupp.mem_support_iff]

private theorem internalBits_add (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (x y : PauliClass L) :
    internalBits hL j B (x + y) = internalBits hL j B x + internalBits hL j B y := by
  funext e
  cases he : e.val <;> simp [internalBits, he, syndrome, map_add, Finsupp.add_apply]

private theorem readEdge_d (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (c : SlabFaceChains j B hk hsize)
    (e : SlabInternalEdge k j B) :
    readEdge j B (d 4 c.val) e =
      boundaryOnTwoChains (localFaceToTwo j B hk hsize c) (edgeBond e).val := by
  let g := faceCoordinates c.val
  have hlegal := faceCoordinates_legal c.val
  have hd : d 4 c.val = recode edgeKey (boundary₂ g) := by
    rw [← d_faces g hlegal, face_roundtrip hL c.val (fun _ hw => (c.property hw).2)]
  change (d 4 c.val) (edgeKey (edgeBond e).val) = boundary₂ g (edgeBond e).val
  rw [hd]
  exact Finsupp.mapDomain_apply' {x | legalEdge x} _
    (fun _ h => boundary₂_valid_of_faces hlegal _ h)
    (fun _ h₁ _ h₂ he => key_injective hL h₁ h₂ he) (edgeBond e).property

private theorem internalBits_translationOnChains (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) (c : SlabFaceChains j B hk hsize) :
    internalBits hL j B (translationOnChains j B hk hsize c) = graphBoundaryOnChains j B hk hsize c := by
  funext e
  change _ = readEdge j B (d 4 c.val) e
  rw [readEdge_d hL j B hk hsize c e]
  have hj := (Finset.mem_filter.mp e.property).2
  cases he : e.val with
  | inl a =>
    rw [he] at hj
    have hs : slabKind j = .z := hj.1
    simp [internalBits, he, translationOnChains, placeFaceChain, hs, syndrome, edgeBond]
    rfl
  | inr a =>
    rw [he] at hj
    have hs : slabKind j = .x := hj.1
    simp [internalBits, he, translationOnChains, placeFaceChain, hs, syndrome, edgeBond]
    rfl

/-- The orbit/quotient bijection preserves the affine syndrome at every point. -/
theorem internalBits_quotientOrbitEquiv (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) (base : PauliClass L)
    (a : slabFaceQuotient j B hk hsize) :
    internalBits hL j B (quotientOrbitEquiv hL j B hk hsize base a).val =
      internalBits hL j B base + graphBoundary j B hk hsize a := by
  obtain ⟨c, rfl⟩ := (slabCubeBoundaries j B hk hsize).mkQ_surjective a
  rw [quotientOrbitEquiv_mkQ, internalBits_add, internalBits_translationOnChains, graphBoundary_mkQ]

/-- Reindexing by the local face quotient preserves the entire joint law. -/
theorem slabAuxiliaryJoint_reindex (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) (w : ℝ) (base : PauliClass L)
    (a : slabFaceQuotient j B hk hsize) (ω : Finset (SlabInternalEdge k j B)) :
    slabAuxiliaryJoint hL k j B w base (quotientOrbitEquiv hL j B hk hsize base a) ω =
      affineJoint (Real.exp (-w)) (fun z =>
        affineSyndromeSupport (internalBits hL j B base + graphBoundary j B hk hsize z)) a ω := by
  let Q := quotientOrbitEquiv hL j B hk hsize base
  let u := Real.exp (-w)
  let S (x : SlabOrbitPoint hL k j B base) := internalDefects k j B (syndrome hL x.val)
  let T (a : slabFaceQuotient j B hk hsize) :=
    affineSyndromeSupport (internalBits hL j B base + graphBoundary j B hk hsize a)
  have hS (z : slabFaceQuotient j B hk hsize) : S (Q z) = T z := by
    change internalDefects k j B (syndrome hL (Q z).val) =
      affineSyndromeSupport (internalBits hL j B base + graphBoundary j B hk hsize z)
    rw [← internalBits_quotientOrbitEquiv hL j B hk hsize base z, internalBits_support]
  have hZ : affinePartition u S = affinePartition u T := by
    unfold affinePartition
    calc
      _ = ∑ z, u ^ (S (Q z)).card := (Equiv.sum_comp Q (fun x => u ^ (S x).card)).symm
      _ = _ := Finset.sum_congr rfl fun z _ => by rw [hS]
  change affineJoint u S (Q a) ω = affineJoint u T a ω
  rw [affineJoint, affineJoint, hS, hZ]

/-- The edge marginal of the auxiliary law on the actual physical orbit. -/
def slabAuxiliaryEdgeMarginal (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (base : PauliClass L) (ω : Finset (SlabInternalEdge k j B)) : ℝ :=
  ∑ x : SlabOrbitPoint hL k j B base, slabAuxiliaryJoint hL k j B w base x ω

/-- The actual Pauli orbit's edge marginal has the slab FK tilt. -/
theorem slabAuxiliaryEdgeMarginal_eq_fk_tilt (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) (w : ℝ) (hw : 0 ≤ w)
    (base : PauliClass L) (ω : Finset (SlabInternalEdge k j B)) :
    let b := internalBits hL j B base
    let G := slabGraph j B
    let D := graphBoundary j B hk hsize
    let H := graphHomology hL j B hk hsize
    let p : SlabInternalEdge k j B → ℝ := parameter (fun _ => w)
    slabAuxiliaryEdgeMarginal hL j B w base ω =
      (graphLaw G p ω * affineTilt G H D b ω) /
        (∑ η, graphLaw G p η * affineTilt G H D b η) := by
  let Q := quotientOrbitEquiv hL j B hk hsize base
  have he : slabAuxiliaryEdgeMarginal hL j B w base ω =
      affineEdgeMarginal (Real.exp (-w)) (graphBoundary j B hk hsize) (internalBits hL j B base) ω := by
    unfold slabAuxiliaryEdgeMarginal affineEdgeMarginal
    calc
      _ = ∑ a, slabAuxiliaryJoint hL k j B w base (Q a) ω :=
        (Equiv.sum_comp Q (fun x => slabAuxiliaryJoint hL k j B w base x ω)).symm
      _ = _ := Finset.sum_congr rfl fun a _ => slabAuxiliaryJoint_reindex hL j B hk hsize w base a ω
  exact he.trans (slabFaceQuotient_edgeMarginal_eq_fk_tilt hL j B hk hsize (internalBits hL j B base) w hw ω)

end
end PaperA.PauliSlabFKLaw
-/
-- P1 END PaperA.PauliSlabFKLaw

-- P1 SOURCE PaperA.ScanCongestion block
/-
module

public import PaperA.FKScanWeights
public import PaperA.SlabScanGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.Nodup

/-! Record recovery and weighted congestion for a fixed scan target.
The film words and completed increments are functions of the old edge field. -/

@[expose] public section
namespace PaperA

noncomputable section
open scoped BigOperators Classical

variable {A E C I : Type*}

/-- A source state and a position within the scan of one cell. -/
structure ScanStep (A : Type*) (word : Finset E → C → List I) where
  start : A
  old : Finset E
  cell : C
  position : Fin (word old cell).length

namespace ScanStep

variable {word : Finset E → C → List I}

def label (s : ScanStep A word) : I := (word s.old s.cell).get s.position

def departure [AddMonoid A] (s : ScanStep A word)
    (completed : Finset E → C → A) (move : I → A) : A :=
  s.start + (completed s.old s.cell +
    (((word s.old s.cell).take s.position.val).map move).sum)

/-- Sum the moves of all words strictly before the chosen cell. -/
def completedMoves [AddMonoid A] [DecidableEq C] (cells : List C) (word : C → List I)
    (move : I → A) (c : C) : A :=
  (((cells.take (cells.idxOf c)).flatMap word).map move).sum

/-- The old occupied bits inside a strip, indexed by the strip itself. -/
def oldStrip [DecidableEq E] (ω D : Finset E) : Finset ↥D :=
  D.attach.filter fun e => e.val ∈ ω

/-- Keep the target outside the strip and restore its old bits inside. -/
def restore [DecidableEq E] (Ω D : Finset E) (ξ : Finset ↥D) : Finset E :=
  (Ω \ D) ∪ ξ.map (Function.Embedding.subtype (· ∈ D))

private theorem oldStrip_map [DecidableEq E] (ω D : Finset E) :
    (oldStrip ω D).map (Function.Embedding.subtype (· ∈ D)) = D ∩ ω := by
  ext e
  simp only [oldStrip, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.subtype_apply, Finset.mem_inter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  · intro h
    exact ⟨⟨e, h.1⟩, h.2, rfl⟩

theorem restore_opened [DecidableEq E] (ω D : Finset E) :
    restore (ω ∪ D) D (oldStrip ω D) = ω := by
  rw [restore, oldStrip_map]
  ext e
  by_cases he : e ∈ D <;> simp [he]

theorem oldStrip_missing_card [DecidableEq E] (ω D : Finset E) :
    D.card - (oldStrip ω D).card = (D \ ω).card := by
  rw [← Finset.card_map (f := Function.Embedding.subtype (· ∈ D)), oldStrip_map,
    ← Finset.card_sdiff_of_subset (Finset.inter_subset_left : D ∩ ω ⊆ D)]
  congr 1
  ext e
  by_cases he : e ∈ D <;> simp [he]

def reaches [AddMonoid A] [DecidableEq E] (s : ScanStep A word)
    (completed : Finset E → C → A) (move : I → A) (strip : C → I → Finset E)
    (y : A) (Ω : Finset E) (i : I) : Prop :=
  s.departure completed move = y ∧ s.old ∪ strip s.cell i = Ω ∧ s.label = i

/-- A record certifies the cell and the old bits inside its strip at label i. -/
def record [DecidableEq E] (s : ScanStep A word) (strip : C → I → Finset E) (i : I) :
    Σ c : C, Finset ↥(strip c i) :=
  ⟨s.cell, oldStrip s.old (strip s.cell i)⟩

/-- For a fixed target, equal records identify the same source step. Restore
the entire old field before consulting the deterministic film word. -/
theorem eq_of_record_eq [AddGroup A] [DecidableEq E]
    (nodup : ∀ ω c, (word ω c).Nodup) (completed : Finset E → C → A) (move : I → A)
    (strip : C → I → Finset E) (y : A) (Ω : Finset E) (i : I)
    {s t : ScanStep A word} (hs : s.reaches completed move strip y Ω i)
    (ht : t.reaches completed move strip y Ω i) (hrecord : s.record strip i = t.record strip i) :
    s = t := by
  rcases s with ⟨a, ω, c, p⟩
  rcases t with ⟨a', ω', c', p'⟩
  have hc : c = c' := congrArg Sigma.fst hrecord
  subst c'
  have hbits : oldStrip ω (strip c i) = oldStrip ω' (strip c i) :=
    sigma_mk_injective (β := fun c : C => Finset ↥(strip c i)) (i := c) hrecord
  obtain ⟨hy, hΩ, hi⟩ := hs
  obtain ⟨hy', hΩ', hi'⟩ := ht
  change ω ∪ strip c i = Ω at hΩ
  change ω' ∪ strip c i = Ω at hΩ'
  have hω : ω = ω' := by
    calc
      ω = restore (ω ∪ strip c i) (strip c i) (oldStrip ω (strip c i)) :=
        (restore_opened ω _).symm
      _ = restore (ω' ∪ strip c i) (strip c i) (oldStrip ω' (strip c i)) := by
        rw [hΩ, hΩ', hbits]
      _ = ω' := restore_opened ω' _
  subst ω'
  have hp : p = p' := (nodup ω c).injective_get (hi.trans hi'.symm)
  subst p'
  have ha : a = a' := add_right_cancel (hy.trans hy'.symm)
  subst a'
  rfl

end ScanStep

open FK

/-- Sum the joint weights of all source steps reaching one fixed target.
The injection into cell and strip records counts each old strip at most once. -/
theorem affineJoint_scanPreimages_le [AddGroup A] [Fintype A] [Fintype E] [DecidableEq E]
    {word : Finset E → C → List I} (nodup : ∀ ω c, (word ω c).Nodup)
    (completed : Finset E → C → A) (move : I → A) (strip : C → I → Finset E)
    (u : ℝ) (hu : 0 < u) (hu₁ : u ≤ 1) (S : A → Finset E) (y : A) (Ω : Finset E) (i : I)
    (sources : Finset (ScanStep A word)) (cells : Finset C) (M : ℕ)
    (hreach : ∀ s ∈ sources, s.reaches completed move strip y Ω i)
    (hcell : ∀ s ∈ sources, s.cell ∈ cells)
    (hD : ∀ c ∈ cells, (strip c i).card ≤ M)
    (hsource : ∀ s ∈ sources, S s.start ⊆ s.old)
    (htarget : ∀ s ∈ sources, S y ⊆ Ω) :
    (∑ s ∈ sources, affineJoint u S s.start s.old) ≤
      (cells.card : ℝ) * (u ^ M)⁻¹ * affineJoint u S y Ω := by
  let W := affineJoint u S y Ω
  let _ : Nonempty A := ⟨y⟩
  have hW : 0 ≤ W := affineJoint_nonneg u hu hu₁ S y Ω
  have hr : 0 ≤ (1 - u) / u := div_nonneg (sub_nonneg.mpr hu₁) hu.le
  let records := cells.sigma fun c => (Finset.univ : Finset (Finset ↥(strip c i)))
  let cost (z : Σ c : C, Finset ↥(strip c i)) :=
    ((1 - u) / u) ^ ((strip z.1 i).card - z.2.card) * W
  have hweight (s : ScanStep A word) (hs : s ∈ sources) :
      affineJoint u S s.start s.old = cost (s.record strip i) := by
    have hΩ := (hreach s hs).2.1
    have hy : S y ⊆ s.old ∪ strip s.cell i := by rw [hΩ]; exact htarget s hs
    rw [affineJoint_eq_mul_openStrip u hu S s.start y s.old (strip s.cell i)
      (hsource s hs) hy, hΩ]
    simp only [cost, ScanStep.record, ScanStep.oldStrip_missing_card, W]
  calc
    _ ≤ ∑ z ∈ records, cost z := by
      apply Finset.sum_le_sum_of_injOn (fun s => s.record strip i)
      · intro s hs t ht heq
        exact ScanStep.eq_of_record_eq nodup completed move strip y Ω i (hreach s hs) (hreach t ht) heq
      · intro z hz
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_sigma.mpr ⟨hcell s hs, Finset.mem_univ _⟩
      · exact fun s hs => (hweight s hs).le
      · intro z _ _
        exact mul_nonneg (pow_nonneg hr _) hW
    _ = ∑ c ∈ cells, ∑ ξ : Finset ↥(strip c i), ((1 - u) / u) ^ ((strip c i).card - ξ.card) * W :=
      Finset.sum_sigma _ _ _
    _ ≤ ∑ _c ∈ cells, (u ^ M)⁻¹ * W := by
      apply Finset.sum_le_sum
      intro c hc
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (scanRecordWeight_sum_le u hu hu₁ _ M (hD c hc)) hW
    _ = _ := by simp [mul_assoc, W, nsmul_eq_mul]

namespace SlabNetworkFilms

open PaperA.Cubical PaperA.Cubical.Grid

variable {L n : ℕ} [NeZero L]

/-- Sum the moves of all completed film words in the same fixed cell order
as the concatenated scan. -/
def completedFilmMoves [AddMonoid A] (patch : CoarseVertex n → Fin 4 → Arc L)
    (tie : Word L 4 ↪ ℕ) (films : CoarseVertex n → SlabChain L)
    (move : Word L 4 → A) (c : CoarseVertex n) : A :=
  ScanStep.completedMoves (orderedCells n) (fun v => filmWord (patch v) tie (films v)) move c

/-- Interpret the local two-layer strip on the finite edge labels in the field. -/
def fieldStrip [Fintype E] (edgeCode : E ↪ Word L 4) (B : Fin 4 → Arc L) (i : Word L 4) :
    Finset E :=
  Finset.univ.filter fun e => edgeCode e ∈ scanStrip B 0 (scanAnchor B 0 i)

theorem fieldStrip_card_le [Fintype E] (edgeCode : E ↪ Word L 4) (B : Fin 4 → Arc L) (i : Word L 4)
    (r k : ℕ) (hy : (B 1).width < 3 * r) (hz : (B 2).width + 1 = k) (ht : (B 3).width + 1 = k) :
    (fieldStrip edgeCode B i).card ≤ 8 * k ^ 2 * (3 * r + 1) := by
  let q := scanAnchor B 0 i
  have hf := scanStrip_finite B 0 q
  let _ : Fintype (scanStrip B 0 q) := hf.fintype
  have hcard : (fieldStrip edgeCode B i).card ≤ hf.toFinset.card := by
    apply Finset.card_le_card_of_injOn edgeCode _ (fun _ _ _ _ h => edgeCode.injective h)
    intro e he
    change edgeCode e ∈ hf.toFinset
    exact hf.mem_toFinset.mpr (Finset.mem_filter.mp he).2
  rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card] at hcard
  exact hcard.trans (twoLayerStrip_card_le B q r k hy hz ht)

/-- Fixed-target congestion for the actual sorted film words and concrete
coarse patches. The edge field uses an injective code into cubical edges. -/
theorem filmScan_affineJoint_congestion [AddGroup A] [Fintype A] [Fintype E] [DecidableEq E]
    (r k : ℕ) (hr : 0 < r) (hL : 6 * r < L) (T : Fin 2 → Arc L)
    (hT : ∀ j, (T j).width + 1 = k) (edgeCode : E ↪ Word L 4) (tie : Word L 4 ↪ ℕ)
    (films : Finset E → CoarseVertex (L / r) → SlabChain L)
    (hfilm : ∀ ω c, films ω c ∈ localChains ((ScanMesh.atSpacing L r hr hL).patch T c) 2)
    (move : Word L 4 → A) (u : ℝ) (hu : 0 < u) (hu₁ : u ≤ 1) (S : A → Finset E)
    (y : A) (Ω : Finset E) (i : Word L 4)
    (sources : Finset (ScanStep A (fun ω c =>
      filmWord ((ScanMesh.atSpacing L r hr hL).patch T c) tie (films ω c))))
    (hreach : ∀ s ∈ sources, s.reaches
      (fun ω => completedFilmMoves ((ScanMesh.atSpacing L r hr hL).patch T) tie (films ω) move)
      move (fun c => fieldStrip edgeCode ((ScanMesh.atSpacing L r hr hL).patch T c)) y Ω i)
    (hsource : ∀ s ∈ sources, S s.start ⊆ s.old)
    (htarget : ∀ s ∈ sources, S y ⊆ Ω) :
    (∑ s ∈ sources, affineJoint u S s.start s.old) ≤
      25 * (u ^ (8 * k ^ 2 * (3 * r + 1)))⁻¹ * affineJoint u S y Ω := by
  let m := ScanMesh.atSpacing L r hr hL
  let cells := m.candidateCells T i
  let M := 8 * k ^ 2 * (3 * r + 1)
  let strip c := fieldStrip edgeCode (m.patch T c)
  have hcell (s) (hs : s ∈ sources) : s.cell ∈ cells := by
    have hi := (hreach s hs).2.2
    apply m.mem_candidateCells_of_mem_filmWord T s.cell tie (films s.old s.cell) (hfilm _ _)
    rw [← hi]
    exact List.get_mem _ _
  have hD (c : CoarseVertex (L / r)) : (strip c i).card ≤ M :=
    fieldStrip_card_le edgeCode (m.patch T c) i r k
      (ScanMesh.atSpacing_enlarged_width_lt L r hr hL c.2) (hT 0) (hT 1)
  have hsum := affineJoint_scanPreimages_le
    (fun ω c => filmWord_nodup (m.patch T c) tie (films ω c))
    (fun ω => completedFilmMoves (m.patch T) tie (films ω) move)
    move strip u hu hu₁ S y Ω i sources cells M hreach hcell (fun c _ => hD c) hsource htarget
  have hcount : (cells.card : ℝ) ≤ 25 := by
    exact_mod_cast scanPatch_candidates_card_le r hr hL T i
  let _ : Nonempty A := ⟨y⟩
  have hW := affineJoint_nonneg u hu hu₁ S y Ω
  exact hsum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcount (inv_nonneg.mpr (pow_nonneg hu.le _))) hW)

end SlabNetworkFilms

end
end PaperA
-/
-- P1 END PaperA.ScanCongestion

-- P1 SOURCE PaperA.ScanPathComparison block
/-
module

public import PaperA.ScanCongestion
public import PaperA.WeightedPaths
public import PaperA.PauliSlabFKLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Sum the actual film steps over their targets and remove the auxiliary
edge field by the Gibbs first-marginal identity. -/

@[expose] public section
namespace PaperA

noncomputable section
open scoped BigOperators Classical
open FK

variable {A E C I Y : Type*}

namespace ScanStep

/-- Index the scanned steps by their original state, old field, film and position. -/
def indexEquiv (word : Finset E → C → List I) :
    ScanStep A word ≃ A × (Σ ω : Finset E, Σ c : C, Fin (word ω c).length) where
  toFun s := (s.start, ⟨s.old, s.cell, s.position⟩)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv := by rintro ⟨a, ω, c, t⟩; rfl
  right_inv := by rintro ⟨a, ω, c, t⟩; rfl

instance [Fintype A] [Fintype E] [Fintype C] (word : Finset E → C → List I) :
    Fintype (ScanStep A word) :=
  Fintype.ofEquiv _ (indexEquiv word).symm

def target [AddMonoid A] [DecidableEq E] {word : Finset E → C → List I} (s : ScanStep A word)
    (completed : Finset E → C → A) (move : I → A) (strip : C → I → Finset E) :
    A × Finset E × I :=
  (s.departure completed move, s.old ∪ strip s.cell s.label, s.label)

theorem reaches_of_target_eq [AddMonoid A] [DecidableEq E] {word : Finset E → C → List I}
    {s : ScanStep A word} {completed : Finset E → C → A} {move : I → A}
    {strip : C → I → Finset E} {t : A × Finset E × I} (h : s.target completed move strip = t) :
    s.reaches completed move strip t.1 t.2.1 t.2.2 := by
  subst t
  exact ⟨rfl, rfl, rfl⟩

end ScanStep

section ListEnergy

variable [AddMonoid A] [SeminormedAddCommGroup Y]

private def listEnergy (f : A → Y) (move : I → A) (a : A) (l : List I) : ℝ :=
  ∑ t : Fin l.length,
    let y := a + (((l.take t.val).map move).sum)
    ‖f (y + move (l.get t)) - f y‖ ^ 2

private theorem listEnergy_cons (f : A → Y) (move : I → A) (a : A) (i : I) (l : List I) :
    listEnergy f move a (i :: l) =
      ‖f (a + move i) - f a‖ ^ 2 + listEnergy f move (a + move i) l := by
  unfold listEnergy
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp [List.get_eq_getElem, List.take_succ_cons, add_assoc]

private theorem listEnergy_append (f : A → Y) (move : I → A) (a : A) (l m : List I) :
    listEnergy f move a (l ++ m) =
      listEnergy f move a l + listEnergy f move (a + (l.map move).sum) m := by
  induction l generalizing a with
  | nil => simp [listEnergy]
  | cons i l ih =>
    simp only [List.cons_append, listEnergy_cons, ih, add_assoc, List.map_cons, List.sum_cons]

private theorem listEnergy_flatMap [DecidableEq C] (f : A → Y) (move : I → A) (a : A)
    (cells : List C) (hcells : cells.Nodup) (word : C → List I) :
    listEnergy f move a (cells.flatMap word) =
      ∑ c ∈ cells.toFinset, listEnergy f move (a + ScanStep.completedMoves cells word move c) (word c) := by
  induction cells generalizing a with
  | nil => simp [listEnergy]
  | cons c cells ih =>
    obtain ⟨hc, ht⟩ := List.nodup_cons.mp hcells
    rw [List.flatMap_cons, listEnergy_append, List.toFinset_cons,
      Finset.sum_insert (by simpa using hc), ih (a + ((word c).map move).sum) ht]
    have hhead : ScanStep.completedMoves (c :: cells) word move c = 0 := by
      simp [ScanStep.completedMoves]
    rw [hhead, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hne : c ≠ j := by
      intro he
      subst j
      exact hc (List.mem_toFinset.mp hj)
    simp [ScanStep.completedMoves, List.idxOf_cons_ne cells hne, List.flatMap_cons,
      List.sum_append, add_assoc]

private theorem endpoint_sq_le_listEnergy (f : A → Y) (move : I → A) (a : A)
    (l : List I) (N : ℕ) (hN : l.length ≤ N) :
    ‖f (a + (l.map move).sum) - f a‖ ^ 2 ≤ (N : ℝ) * listEnergy f move a l := by
  let v (i : ℕ) := f (a + (((l.take i).map move).sum))
  have h := telescoping_norm_sq v l.length N hN
  have hs : (∑ i ∈ Finset.range l.length, ‖v (i + 1) - v i‖ ^ 2) = listEnergy f move a l := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ‖v (i + 1) - v i‖ ^ 2), listEnergy]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [v]
    rw [List.take_succ_eq_append_getElem t.isLt, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
    rfl
  have hstart : v 0 = f a := by simp [v]
  have hend : v l.length = f (a + (l.map move).sum) := by
    dsimp only [v]
    rw [List.take_length]
  rwa [hs, hstart, hend] at h

end ListEnergy

/-- The full good-field path bound. Film-local positions are summed once by
their fixed targets, and the target auxiliary field is summed out exactly. -/
theorem affineJoint_scanPaths_le [AddMonoid A] [Fintype A] [Fintype E] [Fintype C] [Fintype I]
    [DecidableEq E] [DecidableEq C] [SeminormedAddCommGroup Y]
    (cells : List C) (hcells : cells.Nodup) (hall : ∀ c : C, c ∈ cells)
    (word : Finset E → C → List I) (move : I → A) (strip : C → I → Finset E)
    (u : ℝ) (hu : 0 < u) (hu₁ : u ≤ 1) (S : A → Finset E)
    (G : Finset E → Prop) (sheet : A) (N : ℕ) (K : ℝ)
    (hN : ∀ ω, G ω → (cells.flatMap (word ω)).length ≤ N)
    (hSheet : ∀ ω, G ω → ((cells.flatMap (word ω)).map move).sum = sheet)
    (hcover : ∀ s : ScanStep A word, G s.old → S s.start ⊆ s.old →
      S (s.departure (fun ω => ScanStep.completedMoves cells (word ω) move) move) ⊆
        s.old ∪ strip s.cell s.label)
    (hcong : ∀ (y : A) (Ω : Finset E) (i : I) (src : Finset (ScanStep A word)),
      (∀ s ∈ src, s.reaches (fun ω => ScanStep.completedMoves cells (word ω) move) move strip y Ω i) →
      (∀ s ∈ src, S s.start ⊆ s.old) → (∀ s ∈ src, S y ⊆ Ω) →
      (∑ s ∈ src, affineJoint u S s.start s.old) ≤ K * affineJoint u S y Ω)
    (f : A → Y) :
    (∑ a, ∑ ω : Finset E, if G ω then affineJoint u S a ω * ‖f (a + sheet) - f a‖ ^ 2 else 0) ≤
      (N : ℝ) * K * ∑ y, ∑ i, affineGibbs u S y * ‖f (y + move i) - f y‖ ^ 2 := by
  let mass := affineJoint u S
  let good (a : A) (ω : Finset E) := G ω ∧ S a ⊆ ω
  let q (a : A) (ω : Finset E) := if good a ω then mass a ω else 0
  let completed ω := ScanStep.completedMoves cells (word ω) move
  let atTarget (s : ScanStep A word) := s.target completed move strip
  let cost (t : A × Finset E × I) := ‖f (t.1 + move t.2.2) - f t.1‖ ^ 2
  let sources (t : A × Finset E × I) :=
    Finset.univ.filter fun s : ScanStep A word => good s.start s.old ∧ atTarget s = t
  have hlocal (a : A) (ω : Finset E) :
      (if G ω then mass a ω * ‖f (a + sheet) - f a‖ ^ 2 else 0) ≤
        (N : ℝ) * (q a ω * listEnergy f move a (cells.flatMap (word ω))) := by
    by_cases h : G ω
    · by_cases hc : S a ⊆ ω
      · let _ : Nonempty A := ⟨a⟩
        have hmass := affineJoint_nonneg u hu hu₁ S a ω
        have hb := endpoint_sq_le_listEnergy f move a _ N (hN ω h)
        rw [hSheet ω h] at hb
        simpa [q, good, mass, h, hc, mul_left_comm] using mul_le_mul_of_nonneg_left hb hmass
      · have hz : mass a ω = 0 := by simp [mass, affineJoint, coveringWeight, hc]
        simp [h, hc, q, good, hz]
    · simp [h, q, good]
  have hsteps : (∑ a, ∑ ω : Finset E, q a ω * listEnergy f move a (cells.flatMap (word ω))) =
      ∑ s : ScanStep A word, q s.start s.old * cost (atTarget s) := by
    have hc : cells.toFinset = Finset.univ := by ext c; simp [hall c]
    rw [← Equiv.sum_comp (ScanStep.indexEquiv word).symm
      (fun s => q s.start s.old * cost (atTarget s)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro ω _
    rw [listEnergy_flatMap f move a cells hcells (word ω), hc, Finset.mul_sum, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    simp only [listEnergy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [add_assoc a (ScanStep.completedMoves cells (word ω) move c)]
    rfl
  have hgroup : (∑ s : ScanStep A word, q s.start s.old * cost (atTarget s)) =
      ∑ t, (∑ s ∈ sources t, mass s.start s.old) * cost t := by
    calc
      _ = ∑ s : ScanStep A word, ∑ t,
          if good s.start s.old ∧ atTarget s = t then mass s.start s.old * cost t else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : good s.start s.old
        · simp only [q, h, true_and, ite_true]
          symm
          rw [Finset.sum_eq_single (atTarget s)]
          · simp
          · intro t _ ht
            simp [Ne.symm ht]
          · simp
        · simp [q, h]
      _ = ∑ t, ∑ s : ScanStep A word,
          if good s.start s.old ∧ atTarget s = t then mass s.start s.old * cost t else 0 :=
        Finset.sum_comm
      _ = _ := by simp only [sources, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  have htargetMass (t : A × Finset E × I) :
      (∑ s ∈ sources t, mass s.start s.old) ≤ K * mass t.1 t.2.1 := by
    refine hcong t.1 t.2.1 t.2.2 (sources t) ?_ ?_ ?_
    · intro s hs
      exact ScanStep.reaches_of_target_eq (Finset.mem_filter.mp hs).2.2
    · intro s hs
      exact (Finset.mem_filter.mp hs).2.1.2
    · intro s hs
      obtain ⟨hg, htarget⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨hy, hΩ, hi⟩ := ScanStep.reaches_of_target_eq htarget
      rw [← hy, ← hΩ, ← hi]
      exact hcover s hg.1 hg.2
  have hmarginal : (∑ t : A × Finset E × I, mass t.1 t.2.1 * cost t) =
      ∑ y, ∑ i, affineGibbs u S y * ‖f (y + move i) - f y‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ Ω : Finset E, affineJoint u S y Ω * ‖f (y + move i) - f y‖ ^ 2) = _
    rw [← Finset.sum_mul, affineJoint_firstMarginal]
  calc
    _ ≤ ∑ a, ∑ ω : Finset E, (N : ℝ) * (q a ω * listEnergy f move a (cells.flatMap (word ω))) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun ω _ => hlocal a ω
    _ = (N : ℝ) * ∑ s : ScanStep A word, q s.start s.old * cost (atTarget s) := by
      simp only [← Finset.mul_sum, hsteps]
    _ = (N : ℝ) * ∑ t, (∑ s ∈ sources t, mass s.start s.old) * cost t := by rw [hgroup]
    _ ≤ (N : ℝ) * ∑ t : A × Finset E × I, K * (mass t.1 t.2.1 * cost t) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      apply Finset.sum_le_sum
      intro t _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (htargetMass t) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, hmarginal, ← mul_assoc]

namespace SlabNetworkFilms

open PaperA.Cubical PaperA.Cubical.Grid

private theorem orderedCells_nodup (n : ℕ) : (orderedCells n).Nodup := by
  unfold orderedCells
  exact (Finset.sort_nodup _ _).map ofLex.injective

private theorem mem_orderedCells {n : ℕ} (c : CoarseVertex n) : c ∈ orderedCells n := by
  unfold orderedCells
  exact List.mem_map.mpr ⟨toLex c, (Finset.mem_sort _).mpr (Finset.mem_univ _), rfl⟩

variable {L : ℕ} [NeZero L]

/-- The paper's weighted path inequality on the sorted cubical films of
the concrete mesh. Distinct face labels retain separate summands. -/
theorem filmScan_weightedPaths_le [AddGroup A] [Fintype A] [Fintype E] [DecidableEq E]
    [SeminormedAddCommGroup Y] [Fintype (Word L 4)]
    (r k : ℕ) (hr : 0 < r) (hL : 6 * r < L) (T : Fin 2 → Arc L)
    (hT : ∀ j, (T j).width + 1 = k) (edgeCode : E ↪ Word L 4) (tie : Word L 4 ↪ ℕ)
    (films : Finset E → CoarseVertex (L / r) → SlabChain L)
    (hfilm : ∀ ω c, films ω c ∈ localChains ((ScanMesh.atSpacing L r hr hL).patch T c) 2)
    (u : ℝ) (hu : 0 < u) (hu₁ : u ≤ 1) (S : A → Finset E) (G : Finset E → Prop)
    (root : Chain (Word L 2))
    (hfilmsum : ∀ ω, G ω → (∑ c, films ω c) = sweep (0 : Fin L) L (sweep 0 L root))
    (move : SlabChain L →+ A)
    (hcover : ∀ s : ScanStep A (fun ω c =>
        filmWord ((ScanMesh.atSpacing L r hr hL).patch T c) tie (films ω c)),
      G s.old → S s.start ⊆ s.old →
      S (s.departure
          (fun ω => completedFilmMoves ((ScanMesh.atSpacing L r hr hL).patch T) tie (films ω)
            (fun i => move (atom i)))
          (fun i => move (atom i))) ⊆
        s.old ∪ fieldStrip edgeCode ((ScanMesh.atSpacing L r hr hL).patch T s.cell) s.label)
    (f : A → Y) :
    (∑ a, ∑ ω : Finset E, if G ω then
        affineJoint u S a ω * ‖f (a + move (sweep (0 : Fin L) L (sweep 0 L root))) - f a‖ ^ 2
      else 0) ≤
      (((L / r) ^ 2 * (6 * k ^ 2 * (3 * r + 1) ^ 2) : ℕ) : ℝ) *
        (25 * (u ^ (8 * k ^ 2 * (3 * r + 1)))⁻¹) *
        ∑ y, ∑ i : Word L 4, affineGibbs u S y * ‖f (y + move (atom i)) - f y‖ ^ 2 := by
  let m := ScanMesh.atSpacing L r hr hL
  let word ω c := filmWord (m.patch T c) tie (films ω c)
  let step (i : Word L 4) := move (atom i)
  let strip c := fieldStrip edgeCode (m.patch T c)
  refine affineJoint_scanPaths_le (orderedCells (L / r)) (orderedCells_nodup _) mem_orderedCells
    word step strip u hu hu₁ S G _ _ _ ?_ ?_ hcover ?_ f
  · intro ω _
    exact scanningPath_length_le (m.patch T) tie (films ω) _
      (fun c => scanPatch_faceSupport_card_le r k hr hL T hT c _ (hfilm ω c))
  · intro ω hω
    let path := scanningPath (m.patch T) tie (films ω)
    change (path.map (fun i => move (atom i))).sum = _
    have hmap : (path.map atom).map move = path.map (fun i => move (atom i)) := List.map_map
    rw [← hmap, ← map_list_sum]
    change move (((scanningPath (m.patch T) tie (films ω)).map atom).sum) = _
    rw [scanningPath_sum, hfilmsum ω hω]
  · intro y Ω i src hreach hsource htarget
    exact filmScan_affineJoint_congestion r k hr hL T hT edgeCode tie films hfilm step u hu hu₁
      S y Ω i src hreach hsource htarget

end SlabNetworkFilms

namespace PauliSlabFKLaw

open PaperA.FK.Slab PaperA.PauliQuotient PaperA.PauliSlabPotential
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabReindex PaperA.PauliSlabGibbs PaperA.PauliGibbs

variable {L k : ℕ} [NeZero L]

/-- Transport a weighted path comparison from the local face quotient to
the true Pauli orbit, with the physical conditional Gibbs weights. -/
theorem weightedPaths_to_slabOrbit [Fintype I] [SeminormedAddCommGroup Y]
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (w : ℝ) (base : PauliClass L) (G : Finset (SlabInternalEdge k j B) → Prop)
    (sheet : slabFaceQuotient j B hk hsize) (move : I → slabFaceQuotient j B hk hsize)
    (K : ℝ) (f : PauliClass L → Y)
    (hbound :
      let Q := quotientOrbitEquiv hL j B hk hsize base
      let S (a : slabFaceQuotient j B hk hsize) :=
        affineSyndromeSupport (internalBits hL j B base + graphBoundary j B hk hsize a)
      let u := Real.exp (-w)
      (∑ a, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
          affineJoint u S a ω * ‖f (Q (a + sheet)).val - f (Q a).val‖ ^ 2 else 0) ≤
        K * ∑ a, ∑ i, affineGibbs u S a * ‖f (Q (a + move i)).val - f (Q a).val‖ ^ 2) :
    let M := quotientTranslationMap hL j B hk hsize
    let μ (x : SlabOrbitPoint hL k j B base) :=
      pauliGibbsWeight hL w x.val / (∑ y ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w y)
    (∑ x : SlabOrbitPoint hL k j B base, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
        slabAuxiliaryJoint hL k j B w base x ω * ‖f (x.val + M sheet) - f x.val‖ ^ 2 else 0) ≤
      K * ∑ x : SlabOrbitPoint hL k j B base, ∑ i, μ x * ‖f (x.val + M (move i)) - f x.val‖ ^ 2 := by
  let Q := quotientOrbitEquiv hL j B hk hsize base
  let M := quotientTranslationMap hL j B hk hsize
  let S (a : slabFaceQuotient j B hk hsize) :=
    affineSyndromeSupport (internalBits hL j B base + graphBoundary j B hk hsize a)
  let u := Real.exp (-w)
  let μ (x : SlabOrbitPoint hL k j B base) :=
    pauliGibbsWeight hL w x.val / (∑ y ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w y)
  have htranslate (a b : slabFaceQuotient j B hk hsize) : (Q (a + b)).val = (Q a).val + M b := by
    change base + M (a + b) = (base + M a) + M b
    simp only [map_add, add_assoc]
  have hmass (a : slabFaceQuotient j B hk hsize) (ω : Finset (SlabInternalEdge k j B)) :
      slabAuxiliaryJoint hL k j B w base (Q a) ω = affineJoint u S a ω :=
    slabAuxiliaryJoint_reindex hL j B hk hsize w base a ω
  have hgibbs (a : slabFaceQuotient j B hk hsize) : affineGibbs u S a = μ (Q a) := by
    rw [← affineJoint_firstMarginal]
    calc
      _ = ∑ ω : Finset (SlabInternalEdge k j B), slabAuxiliaryJoint hL k j B w base (Q a) ω :=
        Finset.sum_congr rfl fun ω _ => (hmass a ω).symm
      _ = _ := slabAuxiliaryJoint_firstMarginal hL k j B w base (Q a)
  let lhs (x : SlabOrbitPoint hL k j B base) :=
    ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
      slabAuxiliaryJoint hL k j B w base x ω * ‖f (x.val + M sheet) - f x.val‖ ^ 2 else 0
  let rhs (x : SlabOrbitPoint hL k j B base) :=
    ∑ i, μ x * ‖f (x.val + M (move i)) - f x.val‖ ^ 2
  change (∑ x, lhs x) ≤ K * ∑ x, rhs x
  rw [← Equiv.sum_comp Q lhs, ← Equiv.sum_comp Q rhs]
  have hl (a : slabFaceQuotient j B hk hsize) :
      lhs (Q a) = ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
        affineJoint u S a ω * ‖f (Q (a + sheet)).val - f (Q a).val‖ ^ 2 else 0 := by
    simp only [lhs, htranslate, hmass]
  have hr (a : slabFaceQuotient j B hk hsize) :
      rhs (Q a) = ∑ i, affineGibbs u S a * ‖f (Q (a + move i)).val - f (Q a).val‖ ^ 2 := by
    simp only [rhs, htranslate, hgibbs]
  simpa only [hl, hr] using hbound

end PauliSlabFKLaw

end
end PaperA
-/
-- P1 END PaperA.ScanPathComparison

-- P1 SOURCE PaperA.SlabScanGeometry block
/-
module

public import PaperA.SlabNetworkFilms
public import PaperA.CubicalScan
public import PaperA.CellCoordinates
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Pairwise

/-! The enlarged scanning rectangles and the four incident tubes of a
coarse cell, defined by forward arcs in the periodic physical coordinates. -/

@[expose] public section
namespace PaperA.SlabNetworkFilms

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile

variable {L n : ℕ} [NeZero L] [NeZero n]

structure ScanMesh (L n : ℕ) where
  circle : CirclePartition L n
  radius : ℕ
  short : ∀ i : Fin n, 2 * (circle.width i + 2 * radius) < L

namespace CirclePartition

omit [NeZero L] in
/-- Both regular gaps and the last gap belong to the paper's interval [r, 2r). -/
theorem atSpacing_width_bounds (L r : ℕ) (hr : 0 < r) (hn : 0 < L / r)
    (i : Fin (L / r)) :
    r ≤ (atSpacing L r hn).width i ∧ (atSpacing L r hn).width i < 2 * r := by
  change r ≤ ((if i.val + 1 < L / r then (i.val + 1) * r else L) -
        (if i.val < L / r then i.val * r else L)) ∧ _
  by_cases hnext : i.val + 1 < L / r
  · simp only [width, atSpacing, i.isLt, hnext, ite_true, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    omega
  · have hlast : i.val + 1 = L / r := by have hi := i.isLt; omega
    have hmul := congrArg (fun x : ℕ => x * r) hlast
    rw [Nat.add_mul, one_mul] at hmul
    have hdecomp := Nat.mod_add_div L r
    rw [Nat.mul_comm r (L / r)] at hdecomp
    have hmod := Nat.mod_lt L hr
    simp only [width, atSpacing, i.isLt, ite_true, ite_eq_right hnext]
    omega

end CirclePartition

namespace ScanMesh

omit [NeZero L] in
/-- The mesh with spacing r and collar radius floor(r/10). -/
def atSpacing (L r : ℕ) (hr : 0 < r) (hL : 6 * r < L) : ScanMesh L (L / r) where
  circle := CirclePartition.atSpacing L r (Nat.div_pos (by omega) hr)
  radius := r / 10
  short i := by
    have hi := (CirclePartition.atSpacing_width_bounds L r hr (Nat.div_pos (by omega) hr) i).2
    omega

omit [NeZero L] in
theorem atSpacing_enlarged_width_lt (L r : ℕ) (hr : 0 < r) (hL : 6 * r < L)
    (i : Fin (L / r)) :
    let m := atSpacing L r hr hL
    m.circle.width i + 2 * m.radius < 3 * r := by
  have hi := (CirclePartition.atSpacing_width_bounds L r hr (Nat.div_pos (by omega) hr) i).2
  change (CirclePartition.atSpacing L r (Nat.div_pos (by omega) hr)).width i +
    2 * (r / 10) < 3 * r
  omega

def enlargedArc (m : ScanMesh L n) (i : Fin n) : Arc L :=
  ⟨m.circle.start i - (m.radius : Fin L), m.circle.width i + 2 * m.radius,
    by have h := m.short i; omega⟩

def vertexArc (m : ScanMesh L n) (i : Fin n) : Arc L :=
  ⟨m.circle.start i - (m.radius : Fin L), 2 * m.radius, by have h := m.short i; omega⟩

omit [NeZero L] in
def box (A B : Arc L) (T : Fin 2 → Arc L) (i : Fin 4) : Arc L :=
  match i.val with
  | 0 => A
  | 1 => B
  | 2 => T 0
  | _ => T 1

/-- The collar of a coarse cell rectangle, with the two transverse arcs fixed. -/
def patch (m : ScanMesh L n) (T : Fin 2 → Arc L) (v : CoarseVertex n) : Fin 4 → Arc L :=
  box (m.enlargedArc v.1) (m.enlargedArc v.2) T

/-- The collar of a horizontal or vertical reference segment. -/
def tube (m : ScanMesh L n) (T : Fin 2 → Arc L) (e : CoarseEdge n) : Fin 4 → Arc L :=
  e.elim
    (fun v => box (m.enlargedArc v.1) (m.vertexArc v.2) T)
    (fun v => box (m.vertexArc v.1) (m.enlargedArc v.2) T)

private theorem insideTile_of_offset (A B : Arc L) (j : ℕ)
    (hstart : A.start = B.start + (j : Fin L)) (hwidth : j + A.width ≤ B.width)
    (a : Tile L) (ha : insideTile A a) : insideTile B a := by
  have hshort := B.width_lt
  have hj : (j : Fin L).val = j := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hval (x : Fin L) (hx : (x - A.start).val ≤ A.width) :
      (x - B.start).val = (x - A.start).val + j := by
    have hshift : x - B.start = (x - A.start) + (j : Fin L) := by rw [hstart]; abel
    rw [hshift, Fin.val_add_eq_of_add_lt (by rw [hj]; omega), hj]
  cases a with
  | vertex x =>
    change (x - A.start).val ≤ A.width at ha
    change (x - B.start).val ≤ B.width
    rw [hval x ha]
    omega
  | edge x =>
    change (x - A.start).val + 1 ≤ A.width at ha
    change (x - B.start).val + 1 ≤ B.width
    rw [hval x (by omega)]
    omega

omit [NeZero n] in
theorem vertexArc_inside_start (m : ScanMesh L n) (i : Fin n) (a : Tile L)
    (ha : insideTile (m.vertexArc i) a) : insideTile (m.enlargedArc i) a := by
  apply insideTile_of_offset (m.vertexArc i) _ 0 _ _ a ha
  · simp [vertexArc, enlargedArc]
  · simp [vertexArc, enlargedArc]

theorem vertexArc_inside_end (m : ScanMesh L n) (i : Fin n) (a : Tile L)
    (ha : insideTile (m.vertexArc (i + 1)) a) : insideTile (m.enlargedArc i) a := by
  apply insideTile_of_offset (m.vertexArc (i + 1)) _ (m.circle.width i) _ _ a ha
  · change m.circle.start (i + 1) - (m.radius : Fin L) =
      m.circle.start i - (m.radius : Fin L) + (m.circle.width i : Fin L)
    rw [← m.circle.start_add_width]
    abel
  · rfl

/-- All cells in each of the four incident tubes lie in the scanning box.
The end collars use the modular successor, including the closing interval. -/
theorem tube_inside_patch (m : ScanMesh L n) (T : Fin 2 → Arc L) (v : CoarseVertex n)
    (i : Fin 4) (w : Word L 4) (hw : insideWord (m.tube T (cellSides v i)) w) :
    insideWord (m.patch T v) w := by
  obtain ⟨a, b, tail⟩ := w
  obtain ⟨ha, hb, ht⟩ := hw
  fin_cases i
  · exact ⟨ha, vertexArc_inside_start m v.2 b hb, ht⟩
  · exact ⟨ha, vertexArc_inside_end m v.2 b hb, ht⟩
  · exact ⟨vertexArc_inside_start m v.1 a ha, hb, ht⟩
  · exact ⟨vertexArc_inside_end m v.1 a ha, hb, ht⟩

omit [NeZero n] in
/-- A forward coordinate sweep inside a box raises the local degree by one. -/
theorem sweep_mem_at_offset {j q : ℕ} (B : Fin (j + 1) → Arc L)
    (offset len : ℕ) (hwidth : offset + len ≤ (B 0).width)
    (c : Chain (Word L j)) (hc : c ∈ localChains (Fin.tail B) q) :
    sweep ((B 0).start + (offset : Fin L)) len c ∈ localChains B (q + 1) := by
  rw [sweep, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro t ht w hw
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  obtain ⟨hin, hdegree⟩ := hc hz
  refine ⟨⟨?_, hin⟩, ?_⟩
  · change (((B 0).start + (offset : Fin L) + (t : Fin L)) - (B 0).start).val + 1 ≤ (B 0).width
    rw [show (B 0).start + (offset : Fin L) + (t : Fin L) - (B 0).start =
      ((offset + t : ℕ) : Fin L) by rw [Nat.cast_add]; abel, Fin.val_natCast]
    have hmod := Nat.mod_le (offset + t) L
    have hlt := Finset.mem_range.mp ht
    omega
  · change degree z + 1 = q + 1
    rw [hdegree]

omit [NeZero n] in
/-- The reference rectangle is supported in the same scanning box. -/
theorem rectangle_mem_patch (m : ScanMesh L n) (T : Fin 2 → Arc L) (v : CoarseVertex n)
    (root : Chain (Word L 2)) (hroot : root ∈ localChains T 0) :
    m.circle.rectangle root v ∈ localChains (m.patch T v) 2 := by
  let B := m.patch T v
  have htail : Fin.tail (Fin.tail B) = T := by
    funext i
    fin_cases i <;> rfl
  have hx : (B 0).start + (m.radius : Fin L) = m.circle.start v.1 := by
    change (m.circle.start v.1 - (m.radius : Fin L)) + (m.radius : Fin L) = _
    exact sub_add_cancel _ _
  have hy : ((Fin.tail B) 0).start + (m.radius : Fin L) = m.circle.start v.2 := by
    change (m.circle.start v.2 - (m.radius : Fin L)) + (m.radius : Fin L) = _
    exact sub_add_cancel _ _
  have hwx : m.radius + m.circle.width v.1 ≤ (B 0).width := by
    change m.radius + m.circle.width v.1 ≤ m.circle.width v.1 + 2 * m.radius
    omega
  have hwy : m.radius + m.circle.width v.2 ≤ ((Fin.tail B) 0).width := by
    change m.radius + m.circle.width v.2 ≤ m.circle.width v.2 + 2 * m.radius
    omega
  have hys := sweep_mem_at_offset (Fin.tail B) m.radius (m.circle.width v.2) hwy root
    (by rw [htail]; exact hroot)
  rw [hy] at hys
  have hxs := sweep_mem_at_offset B m.radius (m.circle.width v.1) hwx _ hys
  rw [hx] at hxs
  exact hxs

/-- Every film assembled in the actual collars is a local two-chain in its
scanning box. -/
theorem film_mem_scan_patch (m : ScanMesh L n) (T : Fin 2 → Arc L) (v : CoarseVertex n)
    (P : NetworkPaths L n) (root : Chain (Word L 2)) (hroot : root ∈ localChains T 0)
    (hcycle : ∀ e, edgeCycle P e ∈ localChains (m.tube T e) 1) :
    film P (m.tube T) (m.circle.rectangle root) v ∈ localChains (m.patch T v) 2 :=
  film_mem_patch P (m.tube T) (m.circle.rectangle root) v (m.patch T v) hcycle
    (m.rectangle_mem_patch T v root hroot) (m.tube_inside_patch T v)

end ScanMesh

omit [NeZero L] [NeZero n] in
private theorem baseOffset_le_width (B : Fin 4 → Arc L) (w : Word L 4)
    (hw : insideWord B w) (i : Axis) : (baseOf w i - (B i).start).val ≤ (B i).width := by
  have ht : insideTile (B i) (tiles w i) := by
    obtain ⟨h0, h1, h2, h3, _⟩ := hw
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  unfold baseOf
  generalize he : tiles w i = t at ht ⊢
  cases t with
  | vertex x => exact ht
  | edge x => exact Nat.le_of_succ_le ht

omit [NeZero L] [NeZero n] in
private theorem coarseOrigin_le (L r : ℕ) (i : Fin (L / r)) : i.val * r + r ≤ L := by
  have h := Nat.mul_le_mul_right r (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  exact h.trans (Nat.div_mul_le_self L r)

omit [NeZero n] in
private theorem coarseOrigin_val (r : ℕ) (hr : 0 < r) (hL : 6 * r < L) (i : Fin (L / r)) :
    ((ScanMesh.atSpacing L r hr hL).circle.start i).val = i.val * r := by
  simp only [ScanMesh.atSpacing, CirclePartition.start, CirclePartition.atSpacing,
    i.isLt, ite_true, Fin.val_natCast]
  exact Nat.mod_eq_of_lt (by have h := coarseOrigin_le L r i; omega)

omit [NeZero n] in
/-- Any directed cyclic separation between distinct coarse origins is at
least r, including when the positive direction crosses the seam. -/
theorem coarseOrigin_separated (r : ℕ) (hr : 0 < r) (hL : 6 * r < L)
    {i j : Fin (L / r)} (hne : i ≠ j) :
    let m := ScanMesh.atSpacing L r hr hL
    r ≤ (m.circle.start j - m.circle.start i).val := by
  dsimp only
  let m := ScanMesh.atSpacing L r hr hL
  have hi : (m.circle.start i).val = i.val * r := coarseOrigin_val r hr hL i
  have hj : (m.circle.start j).val = j.val * r := coarseOrigin_val r hr hL j
  have hsep {a b : Fin (L / r)} (hab : a.val < b.val) : a.val * r + r ≤ b.val * r := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right r (Nat.succ_le_of_lt hab)
  have hval := Fin.intCast_val_sub_eq_sub_add_ite (m.circle.start j) (m.circle.start i)
  change r ≤ (m.circle.start j - m.circle.start i).val
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hne (Fin.ext he)) with hij | hji
  · have hs := hsep hij
    have hle : m.circle.start i ≤ m.circle.start j := by
      change (m.circle.start i).val ≤ (m.circle.start j).val
      rw [hi, hj]
      omega
    rw [ite_eq_left hle, hi, hj] at hval
    omega
  · have hs := hsep hji
    have hnot : ¬ m.circle.start i ≤ m.circle.start j := by
      change ¬ (m.circle.start i).val ≤ (m.circle.start j).val
      rw [hi, hj]
      omega
    have hlast := coarseOrigin_le L r i
    rw [ite_eq_right hnot, hi, hj] at hval
    omega

omit [NeZero n] in
def ScanMesh.containingArcs (m : ScanMesh L n) (x : Fin L) : Finset (Fin n) :=
  Finset.univ.filter fun i => (m.enlargedArc i).contains x

omit [NeZero n] in
/-- The possible origins for one coordinate occupy separate r-wide bins. -/
theorem containingArcs_card_le (r : ℕ) (hr : 0 < r) (hL : 6 * r < L) (x : Fin L) :
    ((ScanMesh.atSpacing L r hr hL).containingArcs x).card ≤ 3 := by
  let m := ScanMesh.atSpacing L r hr hL
  let lift (i : Fin (L / r)) := x - (m.enlargedArc i).start
  have hclose (i j : Fin (L / r)) (hsame : (lift i).val / r = (lift j).val / r)
      (hle : (lift i).val ≤ (lift j).val) : i = j := by
    by_contra hne
    have hdist := coarseOrigin_separated r hr hL (Ne.symm (show i ≠ j from hne))
    have heq : lift j - lift i = m.circle.start i - m.circle.start j := by
      change x - (m.circle.start j - (m.radius : Fin L)) -
        (x - (m.circle.start i - (m.radius : Fin L))) = _
      abel
    have hsub := Fin.sub_val_of_le (show lift i ≤ lift j from hle)
    rw [heq] at hsub
    have hmi := Nat.mod_add_div (lift i).val r
    have hmj := Nat.mod_add_div (lift j).val r
    rw [← hsame] at hmj
    have hmod := Nat.mod_lt (lift j).val hr
    change r ≤ (m.circle.start i - m.circle.start j).val at hdist
    omega
  calc
    _ ≤ (Finset.range 3).card := by
      apply Finset.card_le_card_of_injOn (fun i => (lift i).val / r)
      · intro i hi
        have hw : (lift i).val ≤ (m.enlargedArc i).width := (Finset.mem_filter.mp hi).2
        have hspan : (m.enlargedArc i).width < 3 * r := ScanMesh.atSpacing_enlarged_width_lt L r hr hL i
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr (hw.trans_lt hspan))
      · intro i _ j _ hsame
        rcases le_total (lift i).val (lift j).val with h | h
        · exact hclose i j hsame h
        · exact (hclose j i hsame.symm h).symm
    _ = 3 := Finset.card_range 3

omit [NeZero n] in
def ScanMesh.candidateCells (m : ScanMesh L n) (T : Fin 2 → Arc L) (w : Word L 4) :
    Finset (CoarseVertex n) :=
  Finset.univ.filter fun v => insideWord (m.patch T v) w

omit [NeZero n] in
/-- A fixed face belongs to at most three scanning arcs in each direction.
This proves the paper's bound of 25 possible coarse cells. -/
theorem scanPatch_candidates_card_le (r : ℕ) (hr : 0 < r) (hL : 6 * r < L)
    (T : Fin 2 → Arc L) (w : Word L 4) :
    ((ScanMesh.atSpacing L r hr hL).candidateCells T w).card ≤ 25 := by
  let m := ScanMesh.atSpacing L r hr hL
  have hsub : m.candidateCells T w ⊆
      (m.containingArcs (baseOf w 0)).product (m.containingArcs (baseOf w 1)) := by
    intro v hv
    have hin := (Finset.mem_filter.mp hv).2
    exact Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, baseOffset_le_width (m.patch T v) w hin 0⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, baseOffset_le_width (m.patch T v) w hin 1⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ 3 * 3 :=
      (Finset.card_product (m.containingArcs (baseOf w 0)) (m.containingArcs (baseOf w 1))).le.trans
        (Nat.mul_le_mul (containingArcs_card_le r hr hL (baseOf w 0))
          (containingArcs_card_le r hr hL (baseOf w 1)))
    _ ≤ 25 := by decide

omit [NeZero n] in
private def faceCode (B : Fin 4 → Arc L) (c : SlabChain L)
    (hc : c ∈ localChains B 2) (w : ↥c.support) :
    ↥((Finset.univ : Finset Axis).powersetCard 2) × (∀ i : Axis, Fin ((B i).width + 1)) :=
  ⟨⟨dirs w.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (degree_dirs w.val).symm.trans (hc w.property).2⟩⟩,
    fun i => ⟨(baseOf w.val i - (B i).start).val,
      Nat.lt_succ_of_le (baseOffset_le_width B w.val (hc w.property).1 i)⟩⟩

omit [NeZero n] in
private theorem faceCode_injective (B : Fin 4 → Arc L) (c : SlabChain L)
    (hc : c ∈ localChains B 2) : Function.Injective (faceCode B c hc) := by
  intro a b hab
  have hd : dirs a.val = dirs b.val := congrArg (fun e => e.1.val) hab
  have hbase : baseOf a.val = baseOf b.val := by
    funext i
    have hoffset := congrArg (fun e => (e.2 i).val) hab
    exact sub_left_inj.mp (Fin.ext hoffset)
  apply Subtype.ext
  simpa only [native_word] using congrArg₂ native hd hbase

omit [NeZero n] in
/-- At most one face per orientation and lifted anchor in a given box. -/
theorem localFaceSupport_card_le (B : Fin 4 → Arc L) (c : SlabChain L)
    (hc : c ∈ localChains B 2) :
    c.support.card ≤ 6 * ∏ i : Axis, ((B i).width + 1) := by
  have h := Fintype.card_le_of_injective (faceCode B c hc) (faceCode_injective B c hc)
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi, Fintype.card_fin,
    Finset.card_powersetCard, Finset.card_univ, show Nat.choose 4 2 = 6 by decide] using h

omit [NeZero n] in
/-- The paper's face-count bound F for the concrete scanning rectangle. -/
theorem scanPatch_faceSupport_card_le (r k : ℕ) (hr : 0 < r) (hL : 6 * r < L)
    (T : Fin 2 → Arc L) (hT : ∀ i, (T i).width + 1 = k)
    (v : CoarseVertex (L / r)) (c : SlabChain L)
    (hc : c ∈ localChains ((ScanMesh.atSpacing L r hr hL).patch T v) 2) :
    c.support.card ≤ 6 * k ^ 2 * (3 * r + 1) ^ 2 := by
  let m := ScanMesh.atSpacing L r hr hL
  let B := m.patch T v
  have hx : (B 0).width + 1 ≤ 3 * r + 1 := by
    have h := ScanMesh.atSpacing_enlarged_width_lt L r hr hL v.1
    exact Nat.succ_le_succ (Nat.le_of_lt h)
  have hy : (B 1).width + 1 ≤ 3 * r + 1 := by
    have h := ScanMesh.atSpacing_enlarged_width_lt L r hr hL v.2
    exact Nat.succ_le_succ (Nat.le_of_lt h)
  have hz : (B 2).width + 1 = k := hT 0
  have ht : (B 3).width + 1 = k := hT 1
  have h := localFaceSupport_card_le B c hc
  rw [Fin.prod_univ_four, hz, ht] at h
  calc
    _ ≤ 6 * (((B 0).width + 1) * ((B 1).width + 1) * k * k) := h
    _ ≤ 6 * ((3 * r + 1) * (3 * r + 1) * k * k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy)))
    _ = _ := by rw [pow_two, pow_two]; ac_rfl

omit [NeZero L] [NeZero n] in
private theorem sum_map_sort {A M : Type*} [AddCommMonoid M] (s : Finset A) (f : A → M)
    (r : A → A → Prop) [DecidableRel r] [IsTrans A r] [Std.Antisymm r] [Std.Total r] :
    ((s.sort r).map f).sum = ∑ a ∈ s, f a := by
  change (Multiset.map f (s.sort r : Multiset A)).sum = _
  rw [Finset.sort_eq]
  rfl

omit [NeZero L] [NeZero n] in
@[instance_reducible]
def filmOrder (B : Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ) : LinearOrder (Word L 4) :=
  LinearOrder.lift'
    (fun w => toLex (scanAnchor B 0 w, tie w))
    (fun _ _ h => tie.injective (congrArg (fun p => (ofLex p).2) h))

omit [NeZero L] [NeZero n] in
/-- Order a film by lifted scan coordinate, breaking ties by one fixed rank. -/
def filmWord (B : Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ) (c : SlabChain L) : List (Word L 4) :=
  let _ : LinearOrder (Word L 4) := filmOrder B tie
  c.support.sort (· ≤ ·)

omit [NeZero L] [NeZero n] in
theorem filmWord_length (B : Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ) (c : SlabChain L) :
    (filmWord B tie c).length = c.support.card := by
  simp [filmWord]

omit [NeZero L] [NeZero n] in
theorem filmWord_nodup (B : Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ) (c : SlabChain L) :
    (filmWord B tie c).Nodup := by
  simp [filmWord]

omit [NeZero L] [NeZero n] in
theorem mem_filmWord (B : Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ) (c : SlabChain L)
    (w : Word L 4) : w ∈ filmWord B tie c ↔ w ∈ c.support := by
  simp [filmWord]

omit [NeZero n] in
theorem ScanMesh.mem_candidateCells_of_mem_filmWord (m : ScanMesh L n) (T : Fin 2 → Arc L)
    (v : CoarseVertex n) (tie : Word L 4 ↪ ℕ) (c : SlabChain L)
    (hc : c ∈ localChains (m.patch T v) 2) {w : Word L 4} (hw : w ∈ filmWord (m.patch T v) tie c) :
    v ∈ m.candidateCells T w :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc ((mem_filmWord _ _ _ _).mp hw)).1⟩

omit [NeZero L] [NeZero n] in
theorem filmWord_pairwise (B : Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ) (c : SlabChain L) :
    (filmWord B tie c).Pairwise (fun a b =>
      toLex (scanAnchor B 0 a, tie a) ≤ toLex (scanAnchor B 0 b, tie b)) := by
  let _ : LinearOrder (Word L 4) := filmOrder B tie
  change (filmWord B tie c).Pairwise (· ≤ ·)
  exact Finset.pairwise_sort _ _

omit [NeZero L] [NeZero n] in
private theorem mem_take_iff_lt_get {A : Type*} [LinearOrder A] (l : List A) (hs : l.Pairwise (· < ·))
    (t : Fin l.length) (w : A) : w ∈ l.take t.val ↔ w ∈ l ∧ w < l.get t := by
  have hcompare (hw : w ∈ l) : l.idxOf w < t.val ↔ w < l.get t := by
    let j : Fin l.length := ⟨l.idxOf w, List.idxOf_lt_length_of_mem hw⟩
    have hj : l.get j = w := List.idxOf_get _
    constructor
    · intro hjt
      simpa only [hj] using hs.rel_get_of_lt (a := j) (b := t) hjt
    · intro hwt
      by_contra! hle
      have hsorted : l.Pairwise (· ≤ ·) := hs.imp le_of_lt
      have hh := hsorted.rel_get_of_le (a := t) (b := j) hle
      rw [hj] at hh
      exact (not_le_of_gt hwt) hh
  constructor
  · intro hw
    have hmem := List.mem_of_mem_take hw
    exact ⟨hmem, (hcompare hmem).mp ((List.mem_take_iff_idxOf_lt hmem).mp hw)⟩
  · rintro ⟨hw, hlt⟩
    exact (List.mem_take_iff_idxOf_lt hw).mpr ((hcompare hw).mpr hlt)

omit [NeZero L] [NeZero n] in
private theorem sum_atoms_apply_of_nodup {A : Type*} (l : List A) (hl : l.Nodup) (w : A) :
    ((l.map atom).sum) w = if w ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih ht]
    by_cases hw : w = a
    · subst w
      simp [atom, ha]
    · simp [atom, Finsupp.single_eq_of_ne hw, hw]

omit [NeZero L] [NeZero n] in
/-- The literal initial segment of the sorted film list is the cubical scan
prefix with the prescribed rule for faces in the same layer. -/
theorem filmWord_prefix_eq (B : Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ) (c : SlabChain L)
    (t : Fin (filmWord B tie c).length) :
    let l := filmWord B tie c
    let i := l.get t
    (((l.take t.val).map atom).sum) =
      scanPrefix B 0 c (scanAnchor B 0 i) (fun w => tie w < tie i) := by
  dsimp only
  let l := filmWord B tie c
  let i := l.get t
  let _ : LinearOrder (Word L 4) := filmOrder B tie
  have hpair : l.Pairwise (· ≤ ·) := filmWord_pairwise B tie c
  have hn : l.Nodup := filmWord_nodup B tie c
  have hsorted : l.Pairwise (· < ·) := (hpair.and hn).imp fun h => lt_of_le_of_ne h.1 h.2
  ext w
  have hmem : w ∈ l.take t.val ↔ w ∈ c.support ∧
      (scanAnchor B 0 w < scanAnchor B 0 i ∨
        scanAnchor B 0 w = scanAnchor B 0 i ∧ tie w < tie i) := by
    rw [mem_take_iff_lt_get l hsorted t w, mem_filmWord]
    change (w ∈ c.support ∧ toLex (scanAnchor B 0 w, tie w) <
      toLex (scanAnchor B 0 i, tie i)) ↔ _
    rw [Prod.Lex.toLex_lt_toLex]
  change (((l.take t.val).map atom).sum) w =
    scanPrefix B 0 c (scanAnchor B 0 i) (fun a => tie a < tie i) w
  have htake : (l.take t.val).Nodup := hn.take
  rw [sum_atoms_apply_of_nodup _ htake]
  simp only [hmem]
  by_cases hw : w ∈ c.support
  · have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hcw := hone (c w) (Finsupp.mem_support_iff.mp hw)
    simp [scanPrefix, Finsupp.filter_apply, hw, hcw]
  · have hcw := Finsupp.notMem_support_iff.mp hw
    simp [scanPrefix, Finsupp.filter_apply, hw, hcw]

omit [NeZero n] in
/-- At an actual position of the sorted film list, opening the two-layer
strip covers the boundaries of both adjacent list prefixes. -/
theorem filmWord_twoLayerScan (B : Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ)
    (c : SlabChain L) (ω : Set (Word L 4)) (t : Fin (filmWord B tie c).length)
    (hc : c ∈ localChains B 2) (hω : (↑(d 4 c).support : Set (Word L 4)) ⊆ ω)
    (r k : ℕ) (hy : (B 1).width < 3 * r) (hz : (B 2).width + 1 = k) (ht : (B 3).width + 1 = k) :
    let l := filmWord B tie c
    let i := l.get t
    let D := (scanStrip_finite B 0 (scanAnchor B 0 i)).toFinset
    let P := (((l.take t.val).map atom).sum)
    let P' := (((l.take (t.val + 1)).map atom).sum)
    D.card ≤ 8 * k ^ 2 * (3 * r + 1) ∧
      (↑(d 4 P).support : Set (Word L 4)) ⊆ ω ∪ ↑D ∧
      (↑(d 4 P').support : Set (Word L 4)) ⊆ ω ∪ ↑D := by
  dsimp only
  let l := filmWord B tie c
  let i := l.get t
  have hi : i ∈ c.support := (mem_filmWord B tie c i).mp (List.get_mem l t)
  have hnew : ¬ tie i < tie i := lt_irrefl _
  have hp := filmWord_prefix_eq B tie c t
  have hp' : (((l.take (t.val + 1)).map atom).sum) =
      (((l.take t.val).map atom).sum) + atom i := by
    rw [List.take_succ_eq_append_getElem (show t.val < l.length from t.isLt),
      List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl
  change _ ≤ _ ∧
    (↑(d 4 ((l.take t.val).map atom).sum).support : Set (Word L 4)) ⊆ _ ∧
    (↑(d 4 ((l.take (t.val + 1)).map atom).sum).support : Set (Word L 4)) ⊆ _
  rw [hp', hp]
  exact twoLayerScan B c ω i (fun w => tie w < tie i) hi hnew hc hω r k hy hz ht

omit [NeZero L] [NeZero n] in
theorem filmWord_sum (B : Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ) (c : SlabChain L) :
    ((filmWord B tie c).map atom).sum = c := by
  rw [filmWord, sum_map_sort]
  conv_rhs => rw [← expand_atoms c]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rw [hone (c w) (Finsupp.mem_support_iff.mp hw), one_smul]

omit [NeZero n] in
def orderedCells (n : ℕ) : List (CoarseVertex n) :=
  ((Finset.univ : Finset (Lex (CoarseVertex n))).sort (· ≤ ·)).map ofLex

omit [NeZero n] in
/-- Concatenate the fixed scans, retaining occurrences from different films. -/
def scanningPath (patch : CoarseVertex n → Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ)
    (films : CoarseVertex n → SlabChain L) : List (Word L 4) :=
  (orderedCells n).flatMap fun v => filmWord (patch v) tie (films v)

omit [NeZero L] [NeZero n] in
private theorem flatMap_length_le {A V : Type*} (l : List A) (f : A → List V)
    (F : ℕ) (h : ∀ a, (f a).length ≤ F) : (l.flatMap f).length ≤ l.length * F := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa [List.flatMap_cons, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (h a) ih

omit [NeZero L] [NeZero n] in
theorem scanningPath_length_le (patch : CoarseVertex n → Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ)
    (films : CoarseVertex n → SlabChain L) (F : ℕ) (hF : ∀ v, (films v).support.card ≤ F) :
    (scanningPath patch tie films).length ≤ n ^ 2 * F := by
  have h := flatMap_length_le (orderedCells n) (fun v => filmWord (patch v) tie (films v)) F
    (fun v => by rw [filmWord_length]; exact hF v)
  simpa [scanningPath, orderedCells, Fintype.card_lex, Fintype.card_prod, pow_two] using h

omit [NeZero L] [NeZero n] in
private theorem sum_map_flatMap {A V M : Type*} [AddMonoid M] (l : List A) (f : A → List V) (g : V → M) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

omit [NeZero L] [NeZero n] in
theorem scanningPath_sum (patch : CoarseVertex n → Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ)
    (films : CoarseVertex n → SlabChain L) :
    ((scanningPath patch tie films).map atom).sum = ∑ v, films v := by
  calc
    _ = ((orderedCells n).map (fun v => ((filmWord (patch v) tie (films v)).map atom).sum)).sum :=
      sum_map_flatMap _ _ _
    _ = ((orderedCells n).map films).sum := by
      have h : (fun v => ((filmWord (patch v) tie (films v)).map atom).sum) = films :=
        funext fun v => filmWord_sum (patch v) tie (films v)
      rw [h]
    _ = _ := by
      rw [orderedCells, List.map_map, sum_map_sort]
      exact Equiv.sum_comp ofLex films

omit [NeZero n] in
/-- For the actual tube-local films the full scan has length at most NF and
its increments sum to the tangent sheet. -/
theorem filmScanningPath_spec (r k : ℕ) (hr : 0 < r) (hL : 6 * r < L)
    [NeZero (L / r)] (P : NetworkPaths L (L / r)) (T : Fin 2 → Arc L)
    (hT : ∀ i, (T i).width + 1 = k) (root : Chain (Word L 2)) (hroot : root ∈ localChains T 0)
    (tie : Word L 4 ↪ ℕ)
    (hcycle : ∀ e, edgeCycle P e ∈ localChains ((ScanMesh.atSpacing L r hr hL).tube T e) 1) :
    let m := ScanMesh.atSpacing L r hr hL
    let path := scanningPath (m.patch T) tie (film P (m.tube T) (m.circle.rectangle root))
    path.length ≤ (L / r) ^ 2 * (6 * k ^ 2 * (3 * r + 1) ^ 2) ∧
      (path.map atom).sum = sweep (0 : Fin L) L (sweep 0 L root) := by
  dsimp only
  constructor
  · apply scanningPath_length_le
    intro v
    exact scanPatch_faceSupport_card_le r k hr hL T hT v _
      ((ScanMesh.atSpacing L r hr hL).film_mem_scan_patch T v P root hroot hcycle)
  · rw [scanningPath_sum, sum_films_eq_sheet]

end
end PaperA.SlabNetworkFilms
-/
-- P1 END PaperA.SlabScanGeometry
