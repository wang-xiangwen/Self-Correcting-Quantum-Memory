module

public import PaperA.CubicalTranslation
public import PaperA.FKAffineCount
public import PaperA.FKAffineJoint
public import PaperA.FKAffineMarginal
public import PaperA.FKDecreasingTilt
public import PaperA.FKSlabGraph
public import PaperA.FKSlabHomology
public import PaperA.PauliSlabAuxiliary
public import PaperA.PauliSlabFKBound
public import PaperA.PauliSlabFKLaw
public import PaperA.PauliSlabFilling
public import PaperA.PauliSlabHomology
public import PaperA.PauliSlabNetworkBound
public import PaperA.PauliSlabOrbit
public import PaperA.PauliSlabPlacement
public import PaperA.PauliSlabReindex
public import PaperA.PauliSlabSheet
public import PaperA.ProductChainRetraction

/-!
# E.1 · Physical orbit and normalized auxiliary law

Paper label: sharp:lem:affine.

Checked Lean declarations:
- `PaperA.PauliSlabOrbit.mem_slabOrbit_iff_sub_mem_translations`
- `PaperA.PauliSlabOrbit.mem_slabChainQuotientMap_ker`
- `PaperA.PauliSlabOrbit.slabChainQuotientEquiv`
- `PaperA.PauliSlabOrbit.slabSyndrome_add_translation`
- `PaperA.PauliSlabOrbit.slabBoltzmannWeight_eq_slabSyndrome`
- `PaperA.Cubical.Grid.exists_product_filling`
- `PaperA.PauliSlabFilling.insideProduct_faceKey_iff`
- `PaperA.PauliSlabFilling.mem_slabChainQuotientMap_ker_iff_local_filling`
- `PaperA.PauliSlabHomology.slabHomologyEquiv`
- `PaperA.PauliSlabHomology.slabH1_finrank`
- `PaperA.PauliSlabHomology.slabH2_finrank`
- `PaperA.PauliSlabHomology.tangentMembrane_coordinate`
- `PaperA.PauliSlabHomology.slabCoordinateCycle_project`
- `PaperA.FK.affineJoint_eq_pow`
- `PaperA.FK.affineJoint_firstMarginal`
- `PaperA.FK.affineJoint_sum`
- `PaperA.PauliSlabAuxiliary.slabAuxiliaryJoint_firstMarginal`
- `PaperA.FK.supportedAffine_card_mul_pow_rank`
- `PaperA.FK.coveredAffinePoints_card_mul_pow_rank`
- `PaperA.FK.affineWindRank_le`
- `PaperA.FK.affineEdgeMarginal_eq_normalized_fk_tilt`
- `PaperA.FK.Slab.boundary_encoding`
- `PaperA.FK.Slab.graphCycleEquiv`
- `PaperA.FK.Slab.graphHomology_eq_zero_iff`
- `PaperA.FK.Slab.graphHomology_rank_le_two`
- `PaperA.FK.Slab.slabFaceQuotient_edgeMarginal_eq_fk_tilt`
- `PaperA.PauliSlabReindex.placeFaceChain_range`
- `PaperA.PauliSlabReindex.translationOnChains_ker`
- `PaperA.PauliSlabReindex.quotientOrbitEquiv`
- `PaperA.PauliSlabFKLaw.internalBits_quotientOrbitEquiv`
- `PaperA.PauliSlabFKLaw.slabAuxiliaryJoint_reindex`
- `PaperA.PauliSlabFKLaw.slabAuxiliaryEdgeMarginal_eq_fk_tilt`
- `PaperA.FK.graphEvent_inter_le_mul`
- `PaperA.FK.graphTilt_decreasing_le`
- `PaperA.PauliSlabFKLaw.slabAuxiliaryGraphEvent_decreasing_le`
- `PaperA.PauliSlabScan.slabAuxiliaryGraphEvent_badNetwork_eq`
- `PaperA.PauliSlabScan.physicalSlabBadMass_orbit_le_fk`
- `PaperA.PauliSlabPlacement.embeddedSlabProduct_eq_shift`
- `PaperA.PauliSlabPlacement.productFaceQuotientEquiv`
- `PaperA.Cubical.Grid.shiftWordEquiv_d`
- `PaperA.FK.Slab.slabBoundaryKernel_finrank`
- `PaperA.FK.Slab.affineSlabSyndrome_fiber_card_two`
- `PaperA.PauliSlabScan.affineSlabSheet_boundary_zero`
- `PaperA.PauliSlabScan.affineSlabSheet_ne_zero`
- `PaperA.PauliSlabScan.affineSlabSheetAt_eq`
- `PaperA.PauliSlabFKLaw.affineSlabGraphEvent_decreasing_le`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKAffineCount block
/-
module

public import PaperA.FKCycleCount

/-! A supported affine fibre, when nonempty, is a translate of the
supported boundaries. Lifting it to the configuration space contributes
the constant multiplicity of the kernel of the boundary map. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical

variable {V E A H : Type*} [Fintype E] [Fintype A]
variable [AddCommGroup A] [Module Bit A] [AddCommGroup H] [Module Bit H]

/-- Include the cycles supported on occupied edges in the full cycle space. -/
def cycleInclusion (G : Graph V E) (ω : Finset E) : cycles G ω →ₗ[Bit] cycles G Finset.univ :=
  Submodule.inclusion (fun _ hs => ⟨hs.1, fun e he => (he (Finset.mem_univ e)).elim⟩)

def affineWindRank (G : Graph V E) (h : cycles G Finset.univ →ₗ[Bit] H) (ω : Finset E) : ℕ :=
  Module.finrank Bit (LinearMap.range (h.comp (cycleInclusion G ω)))

theorem affineWindRank_le [Module.Finite Bit H] (G : Graph V E)
    (h : cycles G Finset.univ →ₗ[Bit] H) (ω : Finset E) :
    affineWindRank G h ω ≤ Module.finrank Bit H :=
  (LinearMap.range (h.comp (cycleInclusion G ω))).finrank_le

/-- The occupied edges contain at least one syndrome in the affine image. -/
def affineAdmissible (D : A →ₗ[Bit] Bits E) (b : Bits E) (ω : Finset E) : Prop :=
  ∃ a : A, b + D a ∈ openSpace ω

omit [Fintype A] [Fintype E] in
theorem affineAdmissible_mono (D : A →ₗ[Bit] Bits E) (b : Bits E)
    {ω ω' : Finset E} (h : ω ⊆ ω') (ha : affineAdmissible D b ω) :
    affineAdmissible D b ω' := by
  obtain ⟨a, ha⟩ := ha
  exact ⟨a, fun e he => ha e (fun he' => he (h he'))⟩

abbrev SupportedAffine (D : A →ₗ[Bit] Bits E) (b : Bits E) (ω : Finset E) :=
  {s : Bits E // s ∈ openSpace ω ∧ s - b ∈ LinearMap.range D}

abbrev CoveredAffinePoints (D : A →ₗ[Bit] Bits E) (b : Bits E) (ω : Finset E) :=
  {a : A // b + D a ∈ openSpace ω}

private theorem card_ker_mul_pow_rank {X Y : Type*} [AddCommGroup X] [Module Bit X]
    [Finite X] [AddCommGroup Y] [Module Bit Y] (f : X →ₗ[Bit] Y) :
    Nat.card (LinearMap.ker f) * 2 ^ Module.finrank Bit (LinearMap.range f) = Nat.card X := by
  rw [Module.natCard_eq_pow_finrank (K := Bit) (V := LinearMap.ker f),
    Module.natCard_eq_pow_finrank (K := Bit) (V := X), Nat.card_zmod,
    ← pow_add, add_comm, f.finrank_range_add_finrank_ker]

private def supportedBoundaries (D : A →ₗ[Bit] Bits E) (ω : Finset E) : Submodule Bit (Bits E) :=
  LinearMap.range D ⊓ openSpace ω

private def supportedBoundariesEquivKer (G : Graph V E) (D : A →ₗ[Bit] Bits E)
    (h : cycles G Finset.univ →ₗ[Bit] H)
    (hD : LinearMap.range D ≤ cycles G Finset.univ)
    (hker : ∀ s : cycles G Finset.univ, h s = 0 ↔ s.val ∈ LinearMap.range D) (ω : Finset E) :
    supportedBoundaries D ω ≃ LinearMap.ker (h.comp (cycleInclusion G ω)) where
  toFun s := ⟨⟨s.val, (hD s.property.1).1, s.property.2⟩,
    LinearMap.mem_ker.mpr ((hker ⟨s.val, hD s.property.1⟩).2 s.property.1)⟩
  invFun s := ⟨s.val.val, (hker (cycleInclusion G ω s.val)).1 (LinearMap.mem_ker.mp s.property),
    s.val.property.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

private def supportedAffineEquiv (D : A →ₗ[Bit] Bits E) (b : Bits E) (ω : Finset E)
    (s₀ : SupportedAffine D b ω) :
    SupportedAffine D b ω ≃ supportedBoundaries D ω where
  toFun s := ⟨s.val - s₀.val, by
    change s.val - s₀.val ∈ LinearMap.range D ∧ s.val - s₀.val ∈ openSpace ω
    constructor
    · have h := (LinearMap.range D).sub_mem s.property.2 s₀.property.2
      rwa [sub_sub_sub_cancel_right] at h
    · exact (openSpace ω).sub_mem s.property.1 s₀.property.1⟩
  invFun s := ⟨s.val + s₀.val, by
    constructor
    · exact (openSpace ω).add_mem s.property.2 s₀.property.1
    · rw [add_sub_assoc]
      exact (LinearMap.range D).add_mem s.property.1 s₀.property.2⟩
  left_inv s := Subtype.ext (sub_add_cancel _ _)
  right_inv s := Subtype.ext (add_sub_cancel_right _ _)

omit [Fintype A] in
/-- An admissible affine syndrome slice has one binary factor for each
supported cycle with trivial homology. The background may have a nonzero boundary. -/
theorem supportedAffine_card_mul_pow_rank (G : Graph V E) (D : A →ₗ[Bit] Bits E)
    (h : cycles G Finset.univ →ₗ[Bit] H)
    (hD : LinearMap.range D ≤ cycles G Finset.univ)
    (hker : ∀ s : cycles G Finset.univ, h s = 0 ↔ s.val ∈ LinearMap.range D)
    (b : Bits E) (ω : Finset E) (ha : affineAdmissible D b ω) :
    Nat.card (SupportedAffine D b ω) * 2 ^ affineWindRank G h ω = Nat.card (cycles G ω) := by
  obtain ⟨a, ha⟩ := ha
  let s : SupportedAffine D b ω := ⟨b + D a, ha, by
    rw [add_sub_cancel_left]
    exact LinearMap.mem_range_self D a⟩
  rw [Nat.card_congr (supportedAffineEquiv D b ω s),
    Nat.card_congr (supportedBoundariesEquivKer G D h hD hker ω)]
  exact card_ker_mul_pow_rank (h.comp (cycleInclusion G ω))

private def coveredPointsEquiv (D : A →ₗ[Bit] Bits E) (b : Bits E) (ω : Finset E)
    (a₀ : CoveredAffinePoints D b ω) :
    CoveredAffinePoints D b ω ≃ (openSpace ω).comap D where
  toFun a := ⟨a.val - a₀.val, by
    change D (a.val - a₀.val) ∈ openSpace ω
    rw [map_sub]
    have hh := (openSpace ω).sub_mem a.property a₀.property
    rwa [sub_add_eq_sub_sub, add_sub_cancel_left] at hh⟩
  invFun a := ⟨a.val + a₀.val, by
    rw [map_add, ← add_assoc, add_comm b, add_assoc]
    exact (openSpace ω).add_mem a.property a₀.property⟩
  left_inv a := Subtype.ext (sub_add_cancel _ _)
  right_inv a := Subtype.ext (add_sub_cancel_right _ _)

private theorem coveredPoint_card_factor (D : A →ₗ[Bit] Bits E) (b : Bits E) (ω : Finset E)
    (a₀ : CoveredAffinePoints D b ω) :
    Nat.card (CoveredAffinePoints D b ω) =
      Nat.card (LinearMap.ker D) * Nat.card (SupportedAffine D b ω) := by
  let P := (openSpace ω).comap D
  let f := D.domRestrict P
  have hr : LinearMap.range f = supportedBoundaries D ω := by
    ext s
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨LinearMap.mem_range_self D a.val, a.property⟩
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  let e : LinearMap.ker f ≃ LinearMap.ker D :=
    ⟨fun a => ⟨a.val.val, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp a.property)⟩,
      fun a => ⟨⟨a.val, by
        change D a.val ∈ openSpace ω
        rw [LinearMap.mem_ker.mp a.property]
        exact (openSpace ω).zero_mem⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp a.property)⟩,
      fun _ => Subtype.ext (Subtype.ext rfl), fun _ => Subtype.ext rfl⟩
  let s₀ : SupportedAffine D b ω := ⟨b + D a₀.val, a₀.property, by
    rw [add_sub_cancel_left]
    exact LinearMap.mem_range_self D a₀.val⟩
  rw [Nat.card_congr (coveredPointsEquiv D b ω a₀), Nat.card_congr (supportedAffineEquiv D b ω s₀),
    ← hr, ← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := Bit) (V := LinearMap.range f),
    Nat.card_zmod]
  exact (card_ker_mul_pow_rank f).symm

/-- Counting configurations instead of syndromes multiplies the count by
the same kernel size for every occupied edge set. -/
theorem coveredAffinePoints_card_mul_pow_rank (G : Graph V E) (D : A →ₗ[Bit] Bits E)
    (h : cycles G Finset.univ →ₗ[Bit] H)
    (hD : LinearMap.range D ≤ cycles G Finset.univ)
    (hker : ∀ s : cycles G Finset.univ, h s = 0 ↔ s.val ∈ LinearMap.range D)
    (b : Bits E) (ω : Finset E) (ha : affineAdmissible D b ω) :
    Nat.card (CoveredAffinePoints D b ω) * 2 ^ affineWindRank G h ω =
      Nat.card (LinearMap.ker D) * Nat.card (cycles G ω) := by
  have h₀ : Nonempty (CoveredAffinePoints D b ω) := by
    obtain ⟨a, h⟩ := ha
    exact ⟨⟨a, h⟩⟩
  rw [coveredPoint_card_factor D b ω (Classical.choice h₀), mul_assoc,
    supportedAffine_card_mul_pow_rank G D h hD hker b ω ha]

end
end PaperA.FK
-/
-- P1 END PaperA.FKAffineCount

-- P1 SOURCE PaperA.FKAffineMarginal block
/-
module

public import PaperA.FKAffineCount
public import PaperA.FKAffineJoint

/-! Summing the affine joint law gives the cluster-weight-two FK law tilted
by admissibility and the rank of the occupied cycles in homology. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped BigOperators Classical

variable {V E A H : Type*} [Fintype V] [Fintype E] [Fintype A]
variable [AddCommGroup A] [Module Bit A] [AddCommGroup H] [Module Bit H]

/-- Convert a binary edge chain into its occupied set. -/
def affineSyndromeSupport (s : Bits E) : Finset E := Finset.univ.filter fun e => s e ≠ 0

private theorem affineSyndromeSupport_subset_iff (s : Bits E) (ω : Finset E) :
    affineSyndromeSupport s ⊆ ω ↔ s ∈ openSpace ω := by
  constructor
  · intro h e he
    by_contra hn
    exact he (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  · intro h e he
    by_contra hn
    exact (Finset.mem_filter.mp he).2 (h e hn)

def affineEdgeMarginal (u : ℝ) (D : A →ₗ[Bit] Bits E) (b : Bits E) (ω : Finset E) : ℝ :=
  ∑ a, affineJoint u (fun x => affineSyndromeSupport (b + D x)) a ω

/-- The FK tilt is zero on inadmissible edge sets and 2 to the negative
homological rank on admissible edge sets. -/
def affineTilt (G : Graph V E) (h : cycles G Finset.univ →ₗ[Bit] H)
    (D : A →ₗ[Bit] Bits E) (b : Bits E) (ω : Finset E) : ℝ :=
  if affineAdmissible D b ω then ((2 : ℝ) ^ affineWindRank G h ω)⁻¹ else 0

private theorem affineEdgeMarginal_eq_count (u : ℝ) (D : A →ₗ[Bit] Bits E)
    (b : Bits E) (ω : Finset E) :
    affineEdgeMarginal u D b ω =
      (Nat.card (CoveredAffinePoints D b ω) : ℝ) * bernoulliMass u ω /
        affinePartition u (fun x => affineSyndromeSupport (b + D x)) := by
  unfold affineEdgeMarginal affineJoint coveringWeight
  rw [← Finset.sum_div]
  congr 1
  simp_rw [affineSyndromeSupport_subset_iff]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem affineEdgeMarginal_sum (u : ℝ) (hu : 0 < u) (D : A →ₗ[Bit] Bits E) (b : Bits E) :
    (∑ ω : Finset E, affineEdgeMarginal u D b ω) = 1 := by
  unfold affineEdgeMarginal
  rw [Finset.sum_comm]
  exact affineJoint_sum u hu _

private theorem bernoulliMass_eq_fk_selected (w : ℝ) (ω : Finset E) :
    bernoulliMass (Real.exp (-w)) ω =
      (1 + Real.exp (-w)) ^ Fintype.card E *
        selected ω (fun e => parameter (fun _ => w) e / 2)
          (fun e => 1 - parameter (fun _ => w) e) := by
  rw [bernoulliMass, selected, selected,
    ← show (∏ _e : E, (1 + Real.exp (-w))) = (1 + Real.exp (-w)) ^ Fintype.card E by simp,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have h : 0 < 1 + Real.exp (-w) := by positivity
  by_cases he : e ∈ ω <;> simp only [he, ite_true, ite_false, parameter] <;> field_simp
  ring

private theorem affineEdgeMarginal_eq_scaled (G : Graph V E)
    (h : cycles G Finset.univ →ₗ[Bit] H) (D : A →ₗ[Bit] Bits E)
    (hD : LinearMap.range D ≤ cycles G Finset.univ)
    (hker : ∀ s : cycles G Finset.univ, h s = 0 ↔ s.val ∈ LinearMap.range D)
    (b : Bits E) (w : ℝ) (hw : 0 ≤ w) :
    ∃ C : ℝ, ∀ ω : Finset E,
      affineEdgeMarginal (Real.exp (-w)) D b ω =
        C * (graphLaw G (parameter (fun _ => w)) ω * affineTilt G h D b ω) := by
  let u := Real.exp (-w)
  let p : E → ℝ := parameter (fun _ => w)
  let Z := affinePartition u (fun x => affineSyndromeSupport (b + D x))
  let K : ℝ := Nat.card (LinearMap.ker D)
  refine ⟨K * (1 + u) ^ Fintype.card E * partition G p / ((2 : ℝ) ^ Fintype.card V * Z), ?_⟩
  intro ω
  rw [affineEdgeMarginal_eq_count]
  change ((Nat.card (CoveredAffinePoints D b ω) : ℝ) * bernoulliMass u ω) / Z = _
  by_cases ha : affineAdmissible D b ω
  · rw [affineTilt, ite_eq_left ha, bernoulliMass_eq_fk_selected w ω]
    let M : ℝ := Nat.card (cycles G ω)
    let r := affineWindRank G h ω
    have hcount : (Nat.card (CoveredAffinePoints D b ω) : ℝ) * (2 : ℝ) ^ r = K * M := by
      dsimp only [r, K, M]
      exact_mod_cast coveredAffinePoints_card_mul_pow_rank G D h hD hker b ω ha
    have hcard : (Nat.card (CoveredAffinePoints D b ω) : ℝ) = K * M / (2 : ℝ) ^ r :=
      (eq_div_iff (by positivity)).2 hcount
    have hmass : selected ω (fun e => p e / 2) (fun e => 1 - p e) =
        (weight G p ω / M) / (2 : ℝ) ^ Fintype.card V := by
      apply (eq_div_iff (by positivity)).2
      rw [mul_comm]
      exact (mass_per_cycle G p ω).symm
    have hM : M ≠ 0 := by
      dsimp only [M]
      exact_mod_cast (Nat.card_pos : 0 < Nat.card (cycles G ω)).ne'
    have hZ : Z ≠ 0 := (affinePartition_pos u (Real.exp_pos _) _).ne'
    have hP : partition G p ≠ 0 := (partition_pos G (parameter_mem (fun _ => hw))).ne'
    change (↑(Nat.card (CoveredAffinePoints D b ω)) *
      ((1 + u) ^ Fintype.card E * selected ω (fun e => p e / 2) (fun e => 1 - p e))) / Z =
      _ * (graphLaw G p ω * ((2 : ℝ) ^ r)⁻¹)
    rw [hcard, hmass, graphLaw]
    field_simp
  · let _ : IsEmpty (CoveredAffinePoints D b ω) := ⟨fun a => ha ⟨a.val, a.property⟩⟩
    simp [affineTilt, ha]

/-- The normalized affine edge marginal is the FK law tilted by the
admissibility indicator and the inverse homological rank factor. -/
theorem affineEdgeMarginal_eq_normalized_fk_tilt (G : Graph V E)
    (h : cycles G Finset.univ →ₗ[Bit] H) (D : A →ₗ[Bit] Bits E)
    (hD : LinearMap.range D ≤ cycles G Finset.univ)
    (hker : ∀ s : cycles G Finset.univ, h s = 0 ↔ s.val ∈ LinearMap.range D)
    (b : Bits E) (w : ℝ) (hw : 0 ≤ w) (ω : Finset E) :
    affineEdgeMarginal (Real.exp (-w)) D b ω =
      (graphLaw G (parameter (fun _ => w)) ω * affineTilt G h D b ω) /
        (∑ η, graphLaw G (parameter (fun _ => w)) η * affineTilt G h D b η) := by
  obtain ⟨C, hC⟩ := affineEdgeMarginal_eq_scaled G h D hD hker b w hw
  let W (η : Finset E) := graphLaw G (parameter (fun _ => w)) η * affineTilt G h D b η
  let T := ∑ η, W η
  have hn : C * T = 1 := by
    unfold T
    rw [Finset.mul_sum]
    simp_rw [show ∀ η, C * W η = affineEdgeMarginal (Real.exp (-w)) D b η from fun η => (hC η).symm]
    exact affineEdgeMarginal_sum _ (Real.exp_pos _) D b
  have hT : T ≠ 0 := by
    intro h0
    simp [h0] at hn
  change _ = W ω / T
  have hω : affineEdgeMarginal (Real.exp (-w)) D b ω = C * W ω := hC ω
  rw [hω]
  apply (eq_div_iff hT).2
  calc
    _ = W ω * (C * T) := by ring
    _ = _ := by rw [hn, mul_one]

end
end PaperA.FK
-/
-- P1 END PaperA.FKAffineMarginal

-- P1 SOURCE PaperA.FKSlabGraph block
/-
module

public import PaperA.FKTorus
public import PaperA.PauliSlabAuxiliary
public import PaperA.PauliSlabHomology

/-! The finite slab graph uses the actual internal check edges. Its
binary incidence operator agrees with the cubical boundary. -/

@[expose] public section
namespace PaperA.FK.Slab
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.NativeCSSChains
open PaperA.ThermalDynamics PaperA.PauliSlabPotential PaperA.PauliSlabGibbs
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabFilling

variable {L k : ℕ} [NeZero L]

abbrev SlabVertex (j : SlabDirection) (B : SlabBlock L k) :=
  {v : Vertex L // ∀ i : Fin 2, inBlock k (B i) (v (transverseAxis (tangentDirection j) i))}

theorem internalEdge_shape {j : SlabDirection} {B : SlabBlock L k}
    (e : SlabInternalEdge k j B) :
    legalEdge (Sum.elim id id e.val) ∧ shapeInSlab k j B (Sum.elim id id e.val).shape := by
  have h := (Finset.mem_filter.mp e.property).2
  cases he : e.val <;> rw [he] at h <;> exact h.2

/-- Forget the Pauli sector tag of an internal check edge. -/
def edgeBond {j : SlabDirection} {B : SlabBlock L k} (e : SlabInternalEdge k j B) :
    FK.Torus.Bond L :=
  ⟨Sum.elim id id e.val, (internalEdge_shape e).1⟩

theorem edgeBond_shape {j : SlabDirection} {B : SlabBlock L k}
    (e : SlabInternalEdge k j B) : shapeInSlab k j B (edgeBond e).val.shape :=
  (internalEdge_shape e).2

private theorem edgeBond_injective (j : SlabDirection) (B : SlabBlock L k) :
    Function.Injective (edgeBond (j := j) (B := B)) := by
  intro e f hef
  have hbond := congrArg Subtype.val hef
  change Sum.elim id id e.val = Sum.elim id id f.val at hbond
  have he := (Finset.mem_filter.mp e.property).2
  have hf := (Finset.mem_filter.mp f.property).2
  apply Subtype.ext
  cases he' : e.val <;> cases hf' : f.val <;> rw [he'] at he <;> rw [hf'] at hf <;>
    rw [he', hf'] at hbond
  · exact congrArg Sum.inl hbond
  · exact (PauliKind.noConfusion (he.1.symm.trans hf.1))
  · exact (PauliKind.noConfusion (he.1.symm.trans hf.1))
  · exact congrArg Sum.inr hbond

private theorem exists_internalEdge_of_shape {j : SlabDirection} {B : SlabBlock L k}
    (e : Edge (Fin L)) (he : legalEdge e) (h : shapeInSlab k j B e.shape) :
    ∃ a : SlabInternalEdge k j B, (edgeBond a).val = e := by
  cases hj : slabKind j with
  | x => exact ⟨⟨Sum.inr e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, he, h⟩⟩, rfl⟩
  | z => exact ⟨⟨Sum.inl e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, he, h⟩⟩, rfl⟩

/-- The graph of the physical slab, with its original internal edge labels. -/
def slabGraph (j : SlabDirection) (B : SlabBlock L k) :
    Graph (SlabVertex j B) (SlabInternalEdge k j B) where
  src e := ⟨(FK.Torus.graph L).src (edgeBond e), fun i => (edgeBond_shape e i).1⟩
  dst e := ⟨(FK.Torus.graph L).dst (edgeBond e), fun i => (edgeBond_shape e i).2⟩

def edgeWord {j : SlabDirection} {B : SlabBlock L k} (e : SlabInternalEdge k j B) : Word L 4 :=
  edgeKey (edgeBond e).val

def vertexWord {j : SlabDirection} {B : SlabBlock L k} (v : SlabVertex j B) : Word L 4 :=
  vertexKey (FK.Torus.diagonal v.val)

def edgeEncoding (j : SlabDirection) (B : SlabBlock L k) :
    Bits (SlabInternalEdge k j B) →ₗ[Bit] Chain (Word L 4) :=
  Fintype.linearCombination _ (fun e => atom (edgeWord e))

def vertexEncoding (j : SlabDirection) (B : SlabBlock L k) :
    Bits (SlabVertex j B) →ₗ[Bit] Chain (Word L 4) :=
  Fintype.linearCombination _ (fun v => atom (vertexWord v))

private theorem linearCombination_read {U X : Type*} [Fintype U] {f : U → X}
    (hf : Function.Injective f) (s : Bits U) (x : U) :
    (Fintype.linearCombination Bit (fun a => atom (f a)) s) (f x) = s x := by
  simp [Fintype.linearCombination_apply, Finset.sum_apply', atom, Finsupp.single_apply, hf.eq_iff]

theorem edgeEncoding_read (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (s : Bits (SlabInternalEdge k j B)) (e : SlabInternalEdge k j B) :
    edgeEncoding j B s (edgeWord e) = s e := by
  apply linearCombination_read
  intro a b hab
  apply edgeBond_injective j B
  exact Subtype.ext (key_injective hL (edgeBond a).property (edgeBond b).property hab)

theorem edgeEncoding_injective (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) :
    Function.Injective (edgeEncoding j B) := by
  intro s t h
  funext e
  rw [← edgeEncoding_read hL j B s e, h, edgeEncoding_read hL j B t e]

theorem vertexWord_eq_native (hL : 5 ≤ L) {j : SlabDirection} {B : SlabBlock L k}
    (v : SlabVertex j B) : vertexWord v = native ∅ v.val := by
  have h : FK.Torus.diagonal v.val = cellShape (· ∈ (∅ : Finset Axis)) v.val := by
    funext i
    simp [FK.Torus.diagonal, cellShape]
  rw [vertexWord, vertexKey, h, word_realize hL]

/-- Every degree-zero word in the product slab encodes a vertex of its graph. -/
theorem exists_vertexWord (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) {z : Word L 4}
    (hz : insideProduct (slabProduct j B hk hsize) z) (hdeg : degree z = 0) :
    ∃ v : SlabVertex j B, vertexWord v = z := by
  have hd : dirs z = ∅ := Finset.card_eq_zero.mp ((degree_dirs z).symm.trans hdeg)
  let x := baseOf z
  have hn : native ∅ x = z := by
    rw [← hd]
    exact native_word z
  let S := cellShape (· ∈ (∅ : Finset Axis)) x
  have hword : word ∅ S = z := (word_realize hL _ x).trans hn
  have hshape := (insideProduct_word_iff hL j B hk hsize ∅ S (legal_realize hL _ x)).mp (hword.symm ▸ hz)
  have hx (i : Fin 2) : inBlock k (B i) (x (transverseAxis (tangentDirection j) i)) := by
    simpa [S, cellShape] using (hshape i).1
  exact ⟨⟨x, hx⟩, (vertexWord_eq_native hL _).trans hn⟩

theorem vertexEncoding_injective (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) :
    Function.Injective (vertexEncoding j B) := by
  have hv : Function.Injective (vertexWord (j := j) (B := B)) := by
    intro a b hab
    apply Subtype.ext
    simpa only [vertexWord_eq_native hL, base_native] using congrArg baseOf hab
  intro s t h
  funext v
  rw [← linearCombination_read hv s v]
  change vertexEncoding j B s (vertexWord v) = t v
  rw [h]
  exact linearCombination_read hv t v

theorem d_edgeWord (j : SlabDirection) (B : SlabBlock L k) (e : SlabInternalEdge k j B) :
    d 4 (atom (edgeWord e)) =
      atom (vertexWord ((slabGraph j B).src e)) + atom (vertexWord ((slabGraph j B).dst e)) := by
  rw [edgeWord, d_edgeKey (edgeBond e).property, FK.Torus.boundary_single, map_add, recode_atom, recode_atom]
  rfl

/-- The graph incidence operator is the cubical boundary on the same edges. -/
theorem boundary_encoding (j : SlabDirection) (B : SlabBlock L k)
    (s : Bits (SlabInternalEdge k j B)) :
    d 4 (edgeEncoding j B s) = vertexEncoding j B ((incident (slabGraph j B)).mulVecLin s) := by
  simp only [edgeEncoding, Fintype.linearCombination_apply, map_sum, map_smul,
    vertexEncoding, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [d_edgeWord, smul_add]
  simp [incident, add_mul, add_smul, ite_mul, ite_smul, Finset.sum_add_distrib]

theorem even_iff (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (s : Bits (SlabInternalEdge k j B)) :
    FK.even (slabGraph j B) s ↔ d 4 (edgeEncoding j B s) = 0 := by
  rw [boundary_encoding, ← (vertexEncoding j B).map_zero]
  exact (vertexEncoding_injective hL j B).eq_iff.symm

theorem edgeWord_inside (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (e : SlabInternalEdge k j B) :
    insideProduct (slabProduct j B hk hsize) (edgeWord e) ∧ degree (edgeWord e) = 1 := by
  refine ⟨(insideProduct_edgeKey_iff hL j B hk hsize (edgeBond e).property).2 (edgeBond_shape e), ?_⟩
  let a := (edgeBond e).val
  have h : dirs (edgeWord e) = {a.axis} := (word_shape hL {a.axis} a.shape
    (by simpa [legalEdge] using (edgeBond e).property)).1
  rw [degree_dirs, h, Finset.card_singleton]

theorem edgeEncoding_mem (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (s : Bits (SlabInternalEdge k j B)) :
    edgeEncoding j B s ∈ productChains (slabProduct j B hk hsize) 1 := by
  rw [edgeEncoding, Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro e _
  apply Submodule.smul_mem
  intro x hx
  have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  exact he ▸ edgeWord_inside hL j B hk hsize e

private theorem exists_edgeWord (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) {x : Word L 4}
    (hx : insideProduct (slabProduct j B hk hsize) x) (hdeg : degree x = 1) :
    ∃ e : SlabInternalEdge k j B, edgeWord e = x := by
  obtain ⟨b, hb, he⟩ := exists_legal_edgeKey hL x hdeg
  have hh : shapeInSlab k j B b.shape :=
    (insideProduct_edgeKey_iff hL j B hk hsize hb).1 (he.symm ▸ hx)
  obtain ⟨e, he'⟩ := exists_internalEdge_of_shape b hb hh
  exact ⟨e, (congrArg edgeKey he').trans he⟩

/-- Read the cubical coefficients on the physical slab edges. -/
def readEdge (j : SlabDirection) (B : SlabBlock L k) :
    Chain (Word L 4) →ₗ[Bit] Bits (SlabInternalEdge k j B) :=
  LinearMap.pi fun e => Finsupp.lapply (edgeWord e)

theorem edgeEncoding_readEdge (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) {c : Chain (Word L 4)}
    (hc : c ∈ productChains (slabProduct j B hk hsize) 1) :
    edgeEncoding j B (readEdge j B c) = c := by
  ext x
  by_cases hx : ∃ e : SlabInternalEdge k j B, edgeWord e = x
  · obtain ⟨e, rfl⟩ := hx
    exact edgeEncoding_read hL j B (readEdge j B c) e
  · have hz : ∀ {g : Chain (Word L 4)}, g ∈ productChains (slabProduct j B hk hsize) 1 → g x = 0 := by
      intro g hg
      apply Finsupp.notMem_support_iff.mp
      intro h
      exact hx (exists_edgeWord hL j B hk hsize (hg h).1 (hg h).2)
    rw [hz (edgeEncoding_mem hL j B hk hsize (readEdge j B c)), hz hc]

end
end PaperA.FK.Slab
-/
-- P1 END PaperA.FKSlabGraph

-- P1 SOURCE PaperA.FKSlabHomology block
/-
module

public import PaperA.FKSlabGraph
public import PaperA.FKAffineMarginal

/-! The boundary map of the cubical slab descends to its face quotient.
Its image is exactly the homology kernel of the actual finite graph. -/

@[expose] public section
namespace PaperA.FK.Slab
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid
open PaperA.PauliSlabPotential PaperA.PauliSlabAuxiliary PaperA.PauliSlabFilling
open PaperA.PauliSlabHomology

variable {L k : ℕ} [NeZero L]

private theorem d_mem_productChains (C : Axis → Option (Arc L)) {q : ℕ}
    {c : Chain (Word L 4)} (hc : c ∈ productChains C (q + 1)) :
    d 4 c ∈ productChains C q := by
  have hg : c ∈ grade (q + 1) := fun _ h => (hc h).2
  have hd := productRetraction_mem C (d_grade hg)
  rwa [← d_productRetraction, productRetraction_eq_of_mem C hc] at hd

/-- View an actual graph cycle as a cubical cycle inside the slab. -/
def graphCycleEncoding (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    cycles (slabGraph j B) Finset.univ →ₗ[Bit] slabCycles j B hk hsize 1 :=
  ((edgeEncoding j B).comp (cycles (slabGraph j B) Finset.univ).subtype).codRestrict
    (slabCycles j B hk hsize 1)
    (fun s => ⟨edgeEncoding_mem hL j B hk hsize s.val,
      (even_iff hL j B s.val).1 s.property.1⟩)

/-- The full graph cycle space and the degree-one cubical cycle space agree. -/
def graphCycleEquiv (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    cycles (slabGraph j B) Finset.univ ≃ₗ[Bit] slabCycles j B hk hsize 1 := by
  refine LinearEquiv.ofBijective (graphCycleEncoding hL j B hk hsize) ⟨?_, ?_⟩
  · intro s t h
    apply Subtype.ext
    apply edgeEncoding_injective hL j B
    exact congrArg Subtype.val h
  · intro c
    let s := readEdge j B c.val
    have hc : edgeEncoding j B s = c.val := edgeEncoding_readEdge hL j B hk hsize c.property.1
    have he : FK.even (slabGraph j B) s := (even_iff hL j B s).2 (by
      rw [hc]
      exact c.property.2)
    exact ⟨⟨s, he, fun e hn => (hn (Finset.mem_univ e)).elim⟩, Subtype.ext hc⟩

/-- The two tangent homology coordinates on the full slab graph cycle space. -/
def graphHomology (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    cycles (slabGraph j B) Finset.univ →ₗ[Bit] (SlabMode j 1 → Bit) :=
  (slabCoordinates j B hk hsize 1).comp (graphCycleEncoding hL j B hk hsize)

def graphBoundaryOnChains (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    productChains (slabProduct j B hk hsize) 2 →ₗ[Bit] Bits (SlabInternalEdge k j B) :=
  (readEdge j B).comp ((d 4).domRestrict (productChains (slabProduct j B hk hsize) 2))

theorem edgeEncoding_graphBoundaryOnChains (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (c : productChains (slabProduct j B hk hsize) 2) :
    edgeEncoding j B (graphBoundaryOnChains j B hk hsize c) = d 4 c.val :=
  edgeEncoding_readEdge hL j B hk hsize (d_mem_productChains _ c.property)

/-- Local cube boundaries inside the space of slab face chains. -/
def slabCubeBoundaries (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) : Submodule Bit (productChains (slabProduct j B hk hsize) 2) :=
  (LinearMap.range ((d 4).domRestrict (productChains (slabProduct j B hk hsize) 3))).comap
    (productChains (slabProduct j B hk hsize) 2).subtype

instance (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    AddCommGroup (productChains (slabProduct j B hk hsize) 2) :=
  (productChains (slabProduct j B hk hsize) 2).addCommGroup

abbrev slabFaceQuotient (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) :=
  (productChains (slabProduct j B hk hsize) 2 : Type) ⧸ slabCubeBoundaries j B hk hsize

instance (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    Fintype (slabFaceQuotient j B hk hsize) := by
  let encode : Tile L → Fin L ⊕ Fin L
    | .vertex i => .inl i
    | .edge i => .inr i
  let _ : Finite (Tile L) := Finite.of_injective encode (by
    intro a b h
    cases a <;> cases b <;> simp [encode] at h ⊢ <;> exact h)
  let _ : Finite (Word L 4) :=
    inferInstanceAs (Finite (Tile L × Tile L × Tile L × Tile L × Unit))
  let _ : Finite (productChains (slabProduct j B hk hsize) 2) := Finite.of_injective
    (fun c : productChains (slabProduct j B hk hsize) 2 => fun x : Word L 4 => c.val x)
    (fun _ _ h => Subtype.ext (Finsupp.ext (congrFun h)))
  let _ : Finite (slabFaceQuotient j B hk hsize) := Finite.of_surjective _
    (slabCubeBoundaries j B hk hsize).mkQ_surjective
  exact Fintype.ofFinite _

/-- The binary syndrome change induced by a class of slab face chains. -/
def graphBoundary (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    slabFaceQuotient j B hk hsize →ₗ[Bit] Bits (SlabInternalEdge k j B) :=
  (slabCubeBoundaries j B hk hsize).liftQ (graphBoundaryOnChains j B hk hsize) (by
    intro c hc
    obtain ⟨g, hg⟩ := hc
    change d 4 g.val = c.val at hg
    change readEdge j B (d 4 c.val) = 0
    have hd := LinearMap.congr_fun (d_squared (L := L) 4) g.val
    change d 4 (d 4 g.val) = 0 at hd
    rw [← hg, hd, map_zero])

theorem graphBoundary_mkQ (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (c : productChains (slabProduct j B hk hsize) 2) :
    graphBoundary j B hk hsize ((slabCubeBoundaries j B hk hsize).mkQ c) =
      graphBoundaryOnChains j B hk hsize c := rfl

/-- Occupied internal checks for an arbitrary affine background on the slab. -/
abbrev affineSlabSupport (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (b : Bits (SlabInternalEdge k j B)) (a : slabFaceQuotient j B hk hsize) :
    Finset (SlabInternalEdge k j B) :=
  affineSyndromeSupport (b + graphBoundary j B hk hsize a)

/-- A degree-two cycle represents a zero-syndrome class in the slab quotient. -/
def slabCycleToBoundaryKernel (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) :
    slabCycles j B hk hsize 2 →ₗ[Bit] (graphBoundary j B hk hsize).ker :=
  ((slabCubeBoundaries j B hk hsize).mkQ.comp
    ((slabCycles j B hk hsize 2).inclusion inf_le_left)).codRestrict _ (fun c => by
      change graphBoundary j B hk hsize ((slabCubeBoundaries j B hk hsize).mkQ ⟨c.val, c.property.1⟩) = 0
      rw [graphBoundary_mkQ]
      change readEdge j B (d 4 c.val) = 0
      rw [show d 4 c.val = 0 from c.property.2, map_zero])

theorem slabCycleToBoundaryKernel_ker (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    (slabCycleToBoundaryKernel j B hk hsize).ker = slabBoundaries j B hk hsize 2 := by
  ext c
  change slabCycleToBoundaryKernel j B hk hsize c = 0 ↔ _
  rw [← Subtype.val_inj]
  change (Submodule.Quotient.mk (⟨c.val, c.property.1⟩ :
    productChains (slabProduct j B hk hsize) 2) : slabFaceQuotient j B hk hsize) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

theorem slabCycleToBoundaryKernel_surjective (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    Function.Surjective (slabCycleToBoundaryKernel j B hk hsize) := by
  intro q
  obtain ⟨c, hc⟩ := (slabCubeBoundaries j B hk hsize).mkQ_surjective q.val
  have hd : d 4 c.val = 0 := by
    rw [← edgeEncoding_graphBoundaryOnChains hL j B hk hsize c, ← graphBoundary_mkQ, hc]
    rw [show graphBoundary j B hk hsize q.val = 0 from q.property, map_zero]
  exact ⟨⟨c.val, c.property, hd⟩, Subtype.ext hc⟩

/-- In the physical face quotient the kernel of the induced boundary
is the intrinsic second homology of the slab. -/
def slabBoundaryKernelEquiv (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    slabHomology j B hk hsize 2 ≃ₗ[Bit] (graphBoundary j B hk hsize).ker := by
  unfold slabHomology
  rw [← slabCycleToBoundaryKernel_ker j B hk hsize]
  exact (slabCycleToBoundaryKernel j B hk hsize).quotKerEquivOfSurjective
    (slabCycleToBoundaryKernel_surjective hL j B hk hsize)

theorem slabBoundaryKernel_finrank (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    Module.finrank Bit (graphBoundary j B hk hsize).ker = 1 :=
  (slabBoundaryKernelEquiv hL j B hk hsize).finrank_eq.symm.trans (slabH2_finrank j B hk hsize)

theorem slabBoundaryKernel_card_two (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    Nat.card (graphBoundary j B hk hsize).ker = 2 := by
  rw [Module.natCard_eq_pow_finrank (K := Bit), Nat.card_zmod,
    slabBoundaryKernel_finrank hL j B hk hsize, pow_one]

/-- Every attainable affine syndrome has exactly two face-quotient preimages. -/
theorem affineSlabSyndrome_fiber_card_two (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (b : Bits (SlabInternalEdge k j B))
    (x : slabFaceQuotient j B hk hsize) :
    Nat.card {y // b + graphBoundary j B hk hsize y = b + graphBoundary j B hk hsize x} = 2 := by
  let D := graphBoundary j B hk hsize
  let e : ↥D.ker ≃ {y // b + D y = b + D x} :=
    { toFun := fun z => ⟨x + z.val, by rw [map_add, show D z.val = 0 from z.property, add_zero]⟩
      invFun := fun y => ⟨y.val - x, by
        change D (y.val - x) = 0
        rw [map_sub, add_left_cancel y.property, sub_self]⟩
      left_inv := fun z => Subtype.ext (add_sub_cancel_left x z.val)
      right_inv := fun y => Subtype.ext (by
        change x + (y.val - x) = y.val
        rw [add_comm, sub_add_cancel]) }
  exact (Nat.card_congr e.symm).trans (slabBoundaryKernel_card_two hL j B hk hsize)

theorem graphBoundary_range_le_cycles (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    LinearMap.range (graphBoundary j B hk hsize) ≤ cycles (slabGraph j B) Finset.univ := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨c, rfl⟩ := (slabCubeBoundaries j B hk hsize).mkQ_surjective z
  constructor
  · apply (even_iff hL j B _).2
    rw [graphBoundary_mkQ, edgeEncoding_graphBoundaryOnChains hL]
    exact LinearMap.congr_fun (d_squared (L := L) 4) c.val
  · intro e he
    exact (he (Finset.mem_univ e)).elim

/-- Trivial homology on the actual slab graph is equivalent to coming from
the boundary of a local face chain. -/
theorem graphHomology_eq_zero_iff (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (s : cycles (slabGraph j B) Finset.univ) :
    graphHomology hL j B hk hsize s = 0 ↔ s.val ∈ LinearMap.range (graphBoundary j B hk hsize) := by
  let c := graphCycleEncoding hL j B hk hsize s
  have hzero : graphHomology hL j B hk hsize s = 0 ↔
      ∃ g : productChains (slabProduct j B hk hsize) 2, d 4 g.val = edgeEncoding j B s.val := by
    change c ∈ LinearMap.ker (slabCoordinates j B hk hsize 1) ↔ _
    rw [slabCoordinates_ker]
    rfl
  rw [hzero]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(slabCubeBoundaries j B hk hsize).mkQ g, ?_⟩
    apply edgeEncoding_injective hL j B
    rwa [graphBoundary_mkQ, edgeEncoding_graphBoundaryOnChains hL]
  · rintro ⟨z, hz⟩
    obtain ⟨g, rfl⟩ := (slabCubeBoundaries j B hk hsize).mkQ_surjective z
    refine ⟨g, ?_⟩
    rw [← hz, graphBoundary_mkQ, edgeEncoding_graphBoundaryOnChains hL]

theorem graphHomology_rank_le_two (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (ω : Finset (SlabInternalEdge k j B)) :
    affineWindRank (slabGraph j B) (graphHomology hL j B hk hsize) ω ≤ 2 := by
  have h : Module.finrank Bit (SlabMode j 1 → Bit) = 2 := by
    rw [← (slabHomologyEquiv j B hk hsize 1).finrank_eq]
    exact slabH1_finrank j B hk hsize
  exact (affineWindRank_le (slabGraph j B) (graphHomology hL j B hk hsize) ω).trans_eq h

/-- The FK tilt formula on the actual slab graph, for any affine background
and for the cubical face quotient. -/
theorem slabFaceQuotient_edgeMarginal_eq_fk_tilt (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (b : Bits (SlabInternalEdge k j B)) (w : ℝ) (hw : 0 ≤ w)
    (ω : Finset (SlabInternalEdge k j B)) :
    let G := slabGraph j B
    let D := graphBoundary j B hk hsize
    let H := graphHomology hL j B hk hsize
    let p : SlabInternalEdge k j B → ℝ := parameter (fun _ => w)
    affineEdgeMarginal (Real.exp (-w)) D b ω =
      (graphLaw G p ω * affineTilt G H D b ω) /
        (∑ η, graphLaw G p η * affineTilt G H D b η) :=
  affineEdgeMarginal_eq_normalized_fk_tilt _ _ _
    (graphBoundary_range_le_cycles hL j B hk hsize) (graphHomology_eq_zero_iff hL j B hk hsize) b w hw ω

end
end PaperA.FK.Slab
-/
-- P1 END PaperA.FKSlabHomology

-- P1 SOURCE PaperA.PauliSlabFKBound block
/-
module

public import PaperA.PauliSlabFKLaw
public import PaperA.FKDecreasingTilt

/-! The decreasing-event bound for the auxiliary law on the actual
physical Pauli orbit, using ordinary FK before applying the rank tilt. -/

@[expose] public section
namespace PaperA.PauliSlabFKLaw
noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.PauliQuotient PaperA.PauliSlabPotential
open PaperA.PauliSlabAuxiliary

variable {L k : ℕ} [NeZero L]

/-- Probability of a graph event under the actual slab orbit edge marginal. -/
def slabAuxiliaryGraphEvent (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (base : PauliClass L) (C : Finset (SlabInternalEdge k j B) → Prop) : ℝ :=
  ∑ ω, if C ω then slabAuxiliaryEdgeMarginal hL j B w base ω else 0

def affineSlabGraphEvent (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (w : ℝ) (b : Bits (SlabInternalEdge k j B)) (C : Finset (SlabInternalEdge k j B) → Prop) : ℝ :=
  ∑ ω, if C ω then affineEdgeMarginal (Real.exp (-w)) (graphBoundary j B hk hsize) b ω else 0

/-- The auxiliary mass of a decreasing event of ordinary FK mass δ is
at most 4δ/(1+3δ) on the face quotient, for every affine background. -/
theorem affineSlabGraphEvent_decreasing_le (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) (w : ℝ) (hw : 0 ≤ w)
    (b : Bits (SlabInternalEdge k j B)) (C : Finset (SlabInternalEdge k j B) → Prop)
    (hC : ∀ a b, a ⊆ b → C b → C a) :
    let δ := graphEvent (slabGraph j B) (parameter (fun _ => w)) C
    affineSlabGraphEvent j B hk hsize w b C ≤ 4 * δ / (1 + 3 * δ) ∧
      4 * δ / (1 + 3 * δ) ≤ 4 * δ := by
  let G := slabGraph j B
  let D := graphBoundary j B hk hsize
  let H := graphHomology hL j B hk hsize
  let p : SlabInternalEdge k j B → ℝ := parameter (fun _ => w)
  let A := affineAdmissible D b
  let t (ω : Finset (SlabInternalEdge k j B)) : ℝ := ((2 : ℝ) ^ affineWindRank G H ω)⁻¹
  let Z := ∑ ω, if A ω then graphLaw G p ω * t ω else 0
  have hp : admissible p := parameter_mem (fun _ => hw)
  have hp_pos (e : SlabInternalEdge k j B) : 0 < p e := by
    unfold p parameter
    positivity
  have hAΩ : A Finset.univ := ⟨0, fun e he => (he (Finset.mem_univ e)).elim⟩
  have hA_pos := graphEvent_pos_of_univ G hp hp_pos A hAΩ
  have ht (ω : Finset (SlabInternalEdge k j B)) (_ : A ω) :
      (1 / 4 : ℝ) ≤ t ω ∧ t ω ≤ 1 := by
    let r := affineWindRank G H ω
    have hr : r ≤ 2 := graphHomology_rank_le_two hL j B hk hsize ω
    have hpos : 0 < (2 : ℝ) ^ r := by positivity
    change (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹ ∧ ((2 : ℝ) ^ r)⁻¹ ≤ 1
    constructor
    · have hpow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (2 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) hr
      simpa only [show ((2 : ℝ) ^ (2 : ℕ))⁻¹ = 1 / 4 by norm_num] using inv_anti₀ hpos hpow
    · exact (inv_le_one₀ hpos).2 (one_le_pow₀ (by norm_num))
  obtain ⟨_, hcut, hcrude⟩ := graphTilt_decreasing_le G hp A C
    (fun _ _ h ha => affineAdmissible_mono D b h ha) hC hA_pos t ht
  have hW (ω : Finset (SlabInternalEdge k j B)) :
      graphLaw G p ω * affineTilt G H D b ω =
        if A ω then graphLaw G p ω * t ω else 0 := by
    change graphLaw G p ω * (if A ω then t ω else 0) = _
    rw [mul_ite, mul_zero]
  have hZ : (∑ η, graphLaw G p η * affineTilt G H D b η) = Z :=
    Finset.sum_congr rfl fun η _ => hW η
  have hpoint (ω : Finset (SlabInternalEdge k j B)) :
      affineEdgeMarginal (Real.exp (-w)) D b ω =
        (if A ω then graphLaw G p ω * t ω else 0) / Z := by
    have he := slabFaceQuotient_edgeMarginal_eq_fk_tilt hL j B hk hsize b w hw ω
    change affineEdgeMarginal (Real.exp (-w)) D b ω =
      (graphLaw G p ω * affineTilt G H D b ω) / (∑ η, graphLaw G p η * affineTilt G H D b η) at he
    rwa [hW, hZ] at he
  have hevent : affineSlabGraphEvent j B hk hsize w b C =
      (∑ ω, if A ω ∧ C ω then graphLaw G p ω * t ω else 0) / Z := by
    unfold affineSlabGraphEvent
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    rw [hpoint]
    by_cases ha : A ω <;> by_cases hc : C ω <;> simp [ha, hc]
  rw [hevent]
  exact ⟨hcut, hcrude⟩

/-- Specialize the affine bound to the true Gibbs law of a physical orbit. -/
theorem slabAuxiliaryGraphEvent_decreasing_le (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) (w : ℝ) (hw : 0 ≤ w)
    (base : PauliClass L) (C : Finset (SlabInternalEdge k j B) → Prop)
    (hC : ∀ a b, a ⊆ b → C b → C a) :
    let δ := graphEvent (slabGraph j B) (parameter (fun _ => w)) C
    slabAuxiliaryGraphEvent hL j B w base C ≤ 4 * δ / (1 + 3 * δ) ∧
      4 * δ / (1 + 3 * δ) ≤ 4 * δ := by
  have heq : slabAuxiliaryGraphEvent hL j B w base C =
      affineSlabGraphEvent j B hk hsize w (internalBits hL j B base) C := by
    unfold slabAuxiliaryGraphEvent affineSlabGraphEvent
    apply Finset.sum_congr rfl
    intro ω _
    have h := (slabAuxiliaryEdgeMarginal_eq_fk_tilt hL j B hk hsize w hw base ω).trans
      (slabFaceQuotient_edgeMarginal_eq_fk_tilt hL j B hk hsize (internalBits hL j B base) w hw ω).symm
    rw [h]
  dsimp only
  rw [heq]
  exact affineSlabGraphEvent_decreasing_le hL j B hk hsize w hw _ C hC

end
end PaperA.PauliSlabFKLaw
-/
-- P1 END PaperA.PauliSlabFKBound

-- P1 SOURCE PaperA.PauliSlabHomology block
/-
module

public import PaperA.PauliSlabFilling

/-! Closing-cell coordinates on a product slab. The packed transverse arcs have no
closing edges, so only tangent coordinate cycles survive projection. -/

@[expose] public section
namespace PaperA.PauliSlabHomology
noncomputable section

open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile
open PaperA.PauliSlabPotential PaperA.PauliSlabFilling

variable {L k : ℕ} [NeZero L]

private theorem transverseAxis_exists_iff (I : MembraneDirection) (i : Axis) :
    (∃ t, transverseAxis I t = i) ↔ i ∉ I.val := by
  let e : Fin 2 ≃o ↥(I.valᶜ : Finset Axis) := (I.valᶜ : Finset Axis).orderIsoOfFin (by
    rw [Finset.card_compl, I.property]
    decide)
  constructor
  · rintro ⟨t, rfl⟩
    exact Finset.mem_compl.mp (e t).property
  · intro hi
    let m : ↥(I.valᶜ : Finset Axis) := ⟨i, Finset.mem_compl.mpr hi⟩
    exact ⟨e.symm m, congrArg Subtype.val (e.apply_symm_apply m)⟩

omit [NeZero L] in
private theorem slabProduct_eq_none_of_tangent (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) {i : Axis} (hi : i ∈ (tangentDirection j).val) :
    slabProduct j B hk hsize i = none := by
  rw [slabProduct, dite_eq_right (fun h => ((transverseAxis_exists_iff (tangentDirection j) i).1 h) hi)]

private theorem not_inside_blockArc_closing (b : Fin (L / k)) (hk : 0 < k)
    (hsize : k < L) : ¬ insideTile (blockArc b hk hsize) (edge closingCoordinate) := by
  let o := (blockArc b hk hsize).start
  have ho : o.val = b.val * k := rfl
  have hbound : o.val + k ≤ L := by
    have h : (b.val + 1) * k ≤ L :=
      (Nat.mul_le_mul_right k (Nat.succ_le_of_lt b.isLt)).trans (Nat.div_mul_le_self L k)
    rwa [Nat.add_mul, one_mul, ← ho] at h
  let x : Fin L := closingCoordinate
  have hx : x.val + 1 = L := by
    have hL := Nat.pos_of_ne_zero (NeZero.ne L)
    change (L - 1) + 1 = L
    omega
  have hsum : (L - o.val) + x.val = L + (x.val - o.val) := by omega
  intro hin
  change (x - o).val + 1 ≤ k - 1 at hin
  rw [Fin.val_sub, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : x.val - o.val < L)] at hin
  omega

private theorem dirs_subset_tangent_of_closing (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) {w : Word L 4}
    (hw : insideProduct (slabProduct j B hk hsize) w) (hc : usesClosingEdges w) :
    dirs w ⊆ (tangentDirection j).val := by
  intro i hi
  by_contra ht
  have he := (transverseAxis_exists_iff (tangentDirection j) i).2 ht
  have ha : insideAxis (slabProduct j B hk hsize i) (tiles w i) :=
    (insideProduct_four_iff _ (tiles w)).1 (by rwa [four_tiles]) i
  cases hi' : tiles w i with
  | vertex x =>
    have hm : activeTile (tiles w i) = true := (Finset.mem_filter.mp hi).2
    rw [hi'] at hm
    cases hm
  | edge x =>
    have hx : x = closingCoordinate (L := L) := by
      apply Fin.ext
      have h := edge_closes_of_usesClosingEdges hc hi'
      change x.val = L - 1
      omega
    rw [slabProduct, dite_eq_left he, hi', hx] at ha
    exact not_inside_blockArc_closing (B (Classical.choose he)) hk hsize ha

/-- In degree q, a slab coordinate is a q-element subset of the tangent axes. -/
abbrev SlabMode (j : SlabDirection) (q : ℕ) :=
  {I : Finset Axis // I ⊆ (tangentDirection j).val ∧ I.card = q}

/-- The ambient periodic cycle in one of the tangent orientations. -/
def projectedMode {j : SlabDirection} {q : ℕ} (I : SlabMode j q) : Chain (Word L 4) :=
  torusP 4 (atom (membraneRepresentative I.val))

private theorem projectedMode_coefficient {j : SlabDirection} {q : ℕ} (I J : SlabMode j q) :
    (projectedMode (L := L) I) (membraneRepresentative J.val) = if I = J then 1 else 0 := by
  simpa only [projectedMode, Subtype.val_inj] using coordinateProjection_coefficient (L := L) I.val J.val

/-- The periodic projection on slab chains has only tangent closing coordinates. -/
theorem slabProjection_expansion (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) {q : ℕ} (c : Chain (Word L 4))
    (hc : c ∈ productChains (slabProduct j B hk hsize) q) :
    torusP 4 c = ∑ I : SlabMode j q,
      (torusP 4 c) (membraneRepresentative I.val) • projectedMode I := by
  let reassemble : Map (Word L 4) (Word L 4) :=
    ∑ I : SlabMode j q, ((Finsupp.lapply (membraneRepresentative I.val)).comp (torusP 4)).smulRight
      (projectedMode I)
  suffices h : torusP 4 c = reassemble c by
    simpa only [reassemble, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, Finsupp.lapply_apply] using h
  apply on_support (torusP 4) reassemble c
  intro w hw
  simp only [reassemble, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, Finsupp.lapply_apply]
  by_cases h : usesClosingEdges w
  · let J : SlabMode j q := ⟨dirs w,
      dirs_subset_tangent_of_closing j B hk hsize (hc hw).1 h,
      (degree_dirs w).symm.trans (hc hw).2⟩
    rw [torusP_atom_eq_representative, ite_eq_left h]
    change projectedMode J = ∑ I, (projectedMode J) (membraneRepresentative I.val) • projectedMode I
    symm
    calc
      _ = ∑ I : SlabMode j q, (if J = I then (1 : ZMod 2) else 0) • projectedMode I := by
        apply Finset.sum_congr rfl
        intro I _
        rw [projectedMode_coefficient (L := L) J I]
      _ = _ := by
        rw [Finset.sum_eq_single J]
        · simp
        · intro I _ hne
          simp [Ne.symm hne]
        · simp
  · rw [torusP_atom_eq_representative, ite_eq_right h]
    simp

private def edgesUnrestricted : {n : ℕ} → (Fin n → Option (Arc L)) → Word L n → Prop
  | 0, _, _ => True
  | _ + 1, C, (a, w) =>
    (match a with | vertex _ => True | edge _ => C 0 = none) ∧ edgesUnrestricted (Fin.tail C) w

private theorem productRetraction_sweep_of_none {n : ℕ} (C : Fin (n + 1) → Option (Arc L))
    (h : C 0 = none) (c : Chain (Word L n)) :
    productRetraction C (sweep 0 L c) = sweep 0 L (productRetraction (Fin.tail C) c) := by
  simp only [sweep, LinearMap.sum_apply, map_sum, productRetraction_cons (n := n), axisRetraction, h]

private theorem torusP_retract_projected {n : ℕ} (C : Fin n → Option (Arc L)) (w : Word L n)
    (hw : edgesUnrestricted C w) :
    torusP n (productRetraction C (torusP n (atom w))) = torusP n (atom w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, w⟩ := w
    obtain ⟨ha, hw⟩ := hw
    simp only [← cons_atom (n := n) a w, p_cons (n := n)]
    cases a with
    | vertex x =>
      simp only [circleP, productRetraction_cons (n := n)]
      cases C 0 <;> simp only [axisRetraction, p_cons (n := n), circleP, ih _ _ hw]
    | edge x =>
      simp only [circleP]
      split
      · rw [productRetraction_sweep_of_none C ha, torusP_full_sweep, ih _ _ hw]
      · simp

private theorem representative_edgesUnrestricted {j : SlabDirection} {q : ℕ}
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) (I : SlabMode j q) :
    edgesUnrestricted (slabProduct j B hk hsize) (membraneRepresentative I.val) := by
  let t (i : Axis) : Tile L := if i ∈ I.val then edge closingCoordinate else vertex 0
  have he (i : Axis) : match t i with
      | vertex _ => True
      | edge _ => slabProduct j B hk hsize i = none := by
    have hn (hi : i ∈ I.val) := slabProduct_eq_none_of_tangent j B hk hsize (I.property.1 hi)
    by_cases hi : i ∈ I.val
    · simpa only [t, ite_eq_left hi] using hn hi
    · simp [t, hi]
  have hr : membraneRepresentative (L := L) I.val = four t := by
    unfold membraneRepresentative native
    congr 1
    funext i
    by_cases hi : i ∈ I.val <;> simp [t, hi]
  rw [hr]
  exact ⟨he 0, he 1, he 2, he 3, trivial⟩

/-- Put the full tangent coordinate cycle in the actual slab. -/
def slabCoordinateCycle {j : SlabDirection} {q : ℕ} (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (I : SlabMode j q) : Chain (Word L 4) :=
  productRetraction (slabProduct j B hk hsize)
    (torusP 4 (atom (membraneRepresentative I.val)))

/-- The embedded slab cycle has the same periodic projection as the ambient mode. -/
theorem slabCoordinateCycle_project {j : SlabDirection} {q : ℕ} (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (I : SlabMode j q) :
    torusP 4 (slabCoordinateCycle B hk hsize I) = projectedMode I :=
  torusP_retract_projected _ _ (representative_edgesUnrestricted B hk hsize I)

/-- Homogeneous cycles in the slab. -/
def slabCycles (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (q : ℕ) : Submodule (ZMod 2) (Chain (Word L 4)) :=
  productChains (slabProduct j B hk hsize) q ⊓ LinearMap.ker (d 4)

instance (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) (q : ℕ) :
    AddCommGroup (slabCycles j B hk hsize q) := (slabCycles j B hk hsize q).addCommGroup

theorem slabCoordinateCycle_mem {j : SlabDirection} {q : ℕ} (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (I : SlabMode j q) :
    slabCoordinateCycle B hk hsize I ∈ slabCycles j B hk hsize q := by
  have hq : degree (membraneRepresentative (L := L) I.val) = q := by
    simpa [degree_dirs, membraneRepresentative] using I.property.2
  have hg : atom (membraneRepresentative (L := L) I.val) ∈ grade q := by
    simpa only [hq] using grade_atom (membraneRepresentative (L := L) I.val)
  refine ⟨productRetraction_mem _ (torusP_grade hg), ?_⟩
  change d 4 (slabCoordinateCycle B hk hsize I) = 0
  rw [slabCoordinateCycle, d_productRetraction, torusP_cycle, map_zero]

/-- Boundaries of slab chains within the slab cycle space. -/
def slabBoundaries (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (q : ℕ) : Submodule (ZMod 2) (slabCycles j B hk hsize q) :=
  (LinearMap.range ((d 4).domRestrict (productChains (slabProduct j B hk hsize) (q + 1)))).comap
    (slabCycles j B hk hsize q).subtype

abbrev slabHomology (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (q : ℕ) :=
  (slabCycles j B hk hsize q : Type) ⧸ slabBoundaries j B hk hsize q

/-- Read the tangent closing-cell coordinates of a slab cycle. -/
def slabCoordinates (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (q : ℕ) :
    slabCycles j B hk hsize q →ₗ[ZMod 2] (SlabMode j q → ZMod 2) :=
  LinearMap.pi fun I => (Finsupp.lapply (membraneRepresentative I.val)).comp
    ((torusP 4).comp (slabCycles j B hk hsize q).subtype)

theorem slabCoordinates_surjective (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (q : ℕ) :
    Function.Surjective (slabCoordinates j B hk hsize q) := by
  intro a
  let c : Chain (Word L 4) := ∑ I, a I • slabCoordinateCycle B hk hsize I
  have hc : c ∈ slabCycles j B hk hsize q :=
    Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ (slabCoordinateCycle_mem B hk hsize I)
  refine ⟨⟨c, hc⟩, ?_⟩
  funext J
  change (torusP 4 c) (membraneRepresentative J.val) = a J
  have he : torusP 4 c = ∑ I, a I • projectedMode I := by
    simp only [c, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro I _
    rw [slabCoordinateCycle_project B hk hsize I]
  rw [he, Finset.sum_apply']
  simp only [Finsupp.smul_apply, smul_eq_mul]
  calc
    _ = ∑ I : SlabMode j q, a I * (if I = J then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro I _
      rw [projectedMode_coefficient (L := L) I J]
    _ = _ := by
      rw [Finset.sum_eq_single J]
      · simp
      · intro I _ hne
        simp [hne]
      · simp

theorem slabCoordinates_ker (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (q : ℕ) :
    (slabCoordinates j B hk hsize q).ker = slabBoundaries j B hk hsize q := by
  ext c
  change slabCoordinates j B hk hsize q c = 0 ↔
    ∃ g : productChains (slabProduct j B hk hsize) (q + 1), d 4 g.val = c.val
  constructor
  · intro hh
    have hc : c.val ∈ productChains (slabProduct j B hk hsize) q := c.property.1
    have hz : d 4 c.val = 0 := c.property.2
    have hgrade : c.val ∈ grade q := fun _ h => (hc h).2
    have hp : torusP 4 c.val = 0 := by
      rw [slabProjection_expansion j B hk hsize c.val hc]
      apply Finset.sum_eq_zero
      intro I _
      have h : (torusP 4 c.val) (membraneRepresentative I.val) = 0 := congrFun hh I
      rw [h, zero_smul]
    have hfill := torusP_eq_iff_boundary_of_cycles (c := c.val) (c' := 0)
      hgrade (Submodule.zero_mem (grade q)) hz (map_zero _)
    obtain ⟨g, hg, he⟩ := hfill.mp (by simpa only [map_zero] using hp)
    obtain ⟨f, hf, he'⟩ := exists_product_filling _ hc hg (by simpa only [add_zero] using he)
    exact ⟨⟨f, hf⟩, he'⟩
  · rintro ⟨g, hg⟩
    funext I
    change (torusP 4 c.val) (membraneRepresentative I.val) = 0
    rw [← hg, torusP_boundary_zero]
    rfl

/-- The homology of an actual slab has one binary coordinate per tangent mode. -/
def slabHomologyEquiv (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (q : ℕ) :
    slabHomology j B hk hsize q ≃ₗ[ZMod 2] (SlabMode j q → ZMod 2) := by
  unfold slabHomology
  rw [← slabCoordinates_ker j B hk hsize q]
  exact (slabCoordinates j B hk hsize q).quotKerEquivOfSurjective (slabCoordinates_surjective j B hk hsize q)

private theorem card_slabMode_one (j : SlabDirection) : Fintype.card (SlabMode j 1) = 2 := by
  let T := (tangentDirection j).val
  let f (i : ↥T) : SlabMode j 1 :=
    ⟨{i.val}, Finset.singleton_subset_iff.mpr i.property, Finset.card_singleton _⟩
  have hb : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (Finset.singleton_inj.mp (congrArg Subtype.val h))
    · intro I
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp I.property.2
      have hm : i ∈ T := I.property.1 (by rw [hi]; exact Finset.mem_singleton_self _)
      exact ⟨⟨i, hm⟩, Subtype.ext hi.symm⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hb), Fintype.card_coe]
  exact (tangentDirection j).property

/-- The unique two-dimensional tangent mode is the full tangent plane. -/
def tangentMembraneMode (j : SlabDirection) : SlabMode j 2 :=
  ⟨(tangentDirection j).val, Finset.Subset.rfl, (tangentDirection j).property⟩

private theorem card_slabMode_two (j : SlabDirection) : Fintype.card (SlabMode j 2) = 1 := by
  apply Fintype.card_eq_one_of_forall_eq (i := tangentMembraneMode j)
  intro I
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le I.property.1 (by
    change (tangentDirection j).val.card ≤ I.val.card
    rw [I.property.2, (tangentDirection j).property])

theorem slabH1_finrank (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) : Module.finrank (ZMod 2) (slabHomology j B hk hsize 1) = 2 := by
  rw [(slabHomologyEquiv j B hk hsize 1).finrank_eq, Module.finrank_fintype_fun_eq_card, card_slabMode_one]

theorem slabH2_finrank (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) : Module.finrank (ZMod 2) (slabHomology j B hk hsize 2) = 1 := by
  rw [(slabHomologyEquiv j B hk hsize 2).finrank_eq, Module.finrank_fintype_fun_eq_card, card_slabMode_two]

/-- The slab tangent membrane is a nonzero class and has coordinate one. -/
theorem tangentMembrane_coordinate (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) :
    (torusP 4 (slabCoordinateCycle B hk hsize (tangentMembraneMode j)))
      (membraneRepresentative (tangentDirection j).val) = 1 := by
  rw [slabCoordinateCycle_project]
  change (projectedMode (L := L) (tangentMembraneMode j))
    (membraneRepresentative (tangentMembraneMode j).val) = 1
  rw [projectedMode_coefficient, ite_eq_left rfl]

end
end PaperA.PauliSlabHomology
-/
-- P1 END PaperA.PauliSlabHomology

-- P1 SOURCE PaperA.PauliSlabNetworkBound block
/-
module

public import PaperA.PauliSlabIntegratedPotential
public import PaperA.PauliSlabFKBound

/-! Transfer a finite FK bad-network bound to the exact physical orbit law. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.PauliQuotient PaperA.ThermalDynamics
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabFKLaw PaperA.PauliSlabPotential
open PaperA.PauliSlabGibbs

variable {L k : ℕ} [NeZero L]

theorem slabAuxiliaryGraphEvent_badNetwork_eq (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    (w : ℝ) (base : PauliClass L) :
    slabAuxiliaryGraphEvent hL j B w base (fun ω => ¬ physicalSlabGraphGood hL j B hk hsize r hr hmesh ω) =
      ∑ x : SlabOrbitPoint hL k j B base, slabConditionalGibbs hL j B w base x *
        physicalSlabBadMass hL hk hsize r hr hmesh w j B (syndrome hL x.val) := by
  let C (ω : Finset (SlabInternalEdge k j B)) := ¬ physicalSlabGraphGood hL j B hk hsize r hr hmesh ω
  let μ := slabConditionalGibbs hL j B w base
  calc
    _ = ∑ ω : Finset (SlabInternalEdge k j B), ∑ x : SlabOrbitPoint hL k j B base,
        if C ω then slabAuxiliaryJoint hL k j B w base x ω else 0 := by
      unfold slabAuxiliaryGraphEvent slabAuxiliaryEdgeMarginal
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : C ω <;> simp [h, C] at *
    _ = ∑ x : SlabOrbitPoint hL k j B base, ∑ ω : Finset (SlabInternalEdge k j B),
        if C ω then slabAuxiliaryJoint hL k j B w base x ω else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      let s := internalDefects k j B (syndrome hL x.val)
      let u := Real.exp (-w)
      have hω (ω : Finset (SlabInternalEdge k j B)) :
          (if C ω then slabAuxiliaryJoint hL k j B w base x ω else 0) =
            μ x * (if C ω then bernoulliUnionMass u s ω else 0) := by
        rw [slabAuxiliaryJoint_eq_conditional_mul_unionMass]
        by_cases h : C ω
        · simp only [h, ite_true]
          rfl
        · simp only [h, ite_false, mul_zero]
      simp only [hω, ← Finset.mul_sum]
      calc
        _ = μ x * ∑ ω : Finset (SlabInternalEdge k j B),
            @ite ℝ (C ω) (Classical.propDecidable _) (bernoulliUnionMass u s ω) 0 := by
          apply congrArg (μ x * ·)
          apply Finset.sum_congr rfl
          intro ω _
          by_cases h : C ω <;> simp only [h, ite_true, ite_false]
        _ = _ := by
          rw [sum_good_unionMass C u s]
          unfold C physicalSlabBadMass
          have hdec : (fun a b : SlabInternalEdge k j B => Classical.propDecidable (a = b)) =
              (inferInstance : DecidableEq (SlabInternalEdge k j B)) := Subsingleton.elim _ _
          rw [hdec]
          apply congrArg (μ x * ·)
          apply Finset.sum_congr rfl
          intro η _
          by_cases h : physicalSlabGraphGood hL j B hk hsize r hr hmesh (s ∪ η) <;>
            simp only [s, u] at h ⊢

/-- The expected physical failure probability is bounded by the ordinary
FK probability with the rank-two conditioning factor. -/
theorem physicalSlabBadMass_orbit_le_fk (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L)
    (w : ℝ) (hw : 0 ≤ w) (base : PauliClass L) :
    let δ := graphEvent (slabGraph j B) (parameter (fun _ => w))
      (fun ω => ¬ physicalSlabGraphGood hL j B hk hsize r hr hmesh ω)
    (∑ x : SlabOrbitPoint hL k j B base, slabConditionalGibbs hL j B w base x *
        physicalSlabBadMass hL hk hsize r hr hmesh w j B (syndrome hL x.val)) ≤ 4 * δ / (1 + 3 * δ) ∧
        4 * δ / (1 + 3 * δ) ≤ 4 * δ := by
  dsimp only
  rw [← slabAuxiliaryGraphEvent_badNetwork_eq]
  apply slabAuxiliaryGraphEvent_decreasing_le hL j B hk hsize w hw base
  intro a b hab hb ha
  exact hb (physicalSlabGraphGood_mono hL j B hk hsize r hr hmesh hab ha)

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.PauliSlabNetworkBound

-- P1 SOURCE PaperA.PauliSlabPlacement block
/-
module

public import PaperA.PauliSlabReindex
public import PaperA.CubicalTranslation

/-! Native face labels and cube boundaries on slabs at arbitrary torus origins. -/

@[expose] public section
namespace PaperA.PauliSlabPlacement

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalDynamics PaperA.NativePauli
open PaperA.PauliQuotient PaperA.PauliSlabPotential PaperA.PauliSlabFilling
open PaperA.PauliSlabOrbit PaperA.PauliSlabReindex PaperA.FK.Slab

variable {L k : ℕ} [NeZero L]

instance productFaceChainAddCommGroup (P : Axis → Option (Arc L)) :
    AddCommGroup (productChains P 2) := (productChains P 2).addCommGroup

def embeddedSlabProduct (j : SlabDirection) (origin : Fin 2 → Fin L)
    (hk : 0 < k) (hsize : k < L) : Axis → Option (Arc L) :=
  fun i => if h : ∃ t, transverseAxis (tangentDirection j) t = i then
    some ⟨origin (Classical.choose h), k - 1, by omega⟩
  else none

/-- Every origin has the packed slab as its cubical chart. -/
theorem embeddedSlabProduct_eq_shift (j : SlabDirection) (B : SlabBlock L k)
    (origin : Fin 2 → Fin L) (hk : 0 < k) (hsize : k < L) :
    ∃ s : Vertex L, shiftProduct s (slabProduct j B hk hsize) =
      embeddedSlabProduct j origin hk hsize := by
  let s (i : Axis) : Fin L := if h : ∃ t, transverseAxis (tangentDirection j) t = i then
    origin (Classical.choose h) - (blockArc (B (Classical.choose h)) hk hsize).start
  else 0
  refine ⟨s, ?_⟩
  funext i
  by_cases hi : ∃ t, transverseAxis (tangentDirection j) t = i
  · simp only [shiftProduct, slabProduct, embeddedSlabProduct, s, dite_eq_left hi, Option.map, shiftArc]
    congr 1
    congr 1
    exact add_sub_cancel _ _
  · simp only [shiftProduct, slabProduct, embeddedSlabProduct, dite_eq_right hi, Option.map]

def labelSectorWord (hL : 5 ≤ L) (a : SingleFaceLabel L) : Word L 4 :=
  faceKey (labelSectorFace hL a)

/-- This span consists of the original labels supported on the indicated
product, using the shifted dual face for X. -/
def productTranslations (hL : 5 ≤ L) (kind : PauliKind) (P : Axis → Option (Arc L)) :
    Submodule (ZMod 2) (PauliClass L) :=
  Submodule.span (ZMod 2) (Set.range fun a :
    {a : SingleFaceLabel L // a.kind = kind ∧ insideProduct P (labelSectorWord hL a)} =>
    labelClass hL a.val)

def productFaceToSector (P : Axis → Option (Arc L)) :
    productChains P 2 →ₗ[ZMod 2] SectorClass L :=
  (cubeBoundaries L).mkQ.comp
    ((productChains P 2).subtype.codRestrict (grade 2) (fun c _ hc => (c.property hc).2))

def productFaceToPauli (kind : PauliKind) (P : Axis → Option (Arc L)) :
    productChains P 2 →ₗ[ZMod 2] PauliClass L :=
  match kind with
  | .z => (LinearMap.inl (ZMod 2) (SectorClass L) (SectorClass L)).comp (productFaceToSector P)
  | .x => (LinearMap.inr (ZMod 2) (SectorClass L) (SectorClass L)).comp (productFaceToSector P)

theorem productFaceToPauli_ker_iff (kind : PauliKind) (P : Axis → Option (Arc L))
    (c : productChains P 2) :
    c ∈ LinearMap.ker (productFaceToPauli kind P) ↔
      ∃ g : productChains P 3, d 4 g.val = c.val := by
  have hr : c ∈ LinearMap.ker (productFaceToPauli kind P) ↔
      productFaceToSector P c = 0 := by
    cases kind <;> simp [LinearMap.mem_ker, productFaceToPauli, Prod.ext_iff]
  rw [hr]
  change (cubeBoundaries L).mkQ (⟨c.val, fun _ hw => (c.property hw).2⟩ : TwoChain L) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨z, hz, he⟩ := exists_product_filling P c.property g.property hg
    exact ⟨⟨z, hz⟩, he⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g.val, fun _ hw => (g.property hw).2⟩, hg⟩

private def productFaceAtom (P : Axis → Option (Arc L)) {w : Word L 4}
    (hdeg : degree w = 2) (hP : insideProduct P w) : productChains P 2 :=
  ⟨atom w, fun _ hx =>
    (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)) ▸ ⟨hP, hdeg⟩⟩

private theorem productFaceAtom_eq_labelClass (hL : 5 ≤ L) (P : Axis → Option (Arc L))
    (a : SingleFaceLabel L) (hdeg : degree (labelSectorWord hL a) = 2)
    (hP : insideProduct P (labelSectorWord hL a)) :
    productFaceToPauli a.kind P (productFaceAtom P hdeg hP) = labelClass hL a := by
  cases hk : a.kind <;>
    simp [labelClass, labelSectorWord, labelSectorFace, hk, productFaceAtom,
      productFaceToPauli, productFaceToSector, faceChain]
  all_goals rfl

private theorem productFaceToPauli_atom_mem (hL : 5 ≤ L) (kind : PauliKind)
    (P : Axis → Option (Arc L)) {w : Word L 4} (hd : degree w = 2) (hP : insideProduct P w) :
    productFaceToPauli kind P (productFaceAtom P hd hP) ∈ productTranslations hL kind P := by
  obtain ⟨p, hp, rfl⟩ := every_face hL w hd
  let f : PhysicalFace (L := L) := ⟨p, hp⟩
  cases kind with
  | z =>
    let a : SingleFaceLabel L := ⟨.z, p, hp⟩
    apply Submodule.subset_span
    exact ⟨⟨a, rfl, hP⟩, (productFaceAtom_eq_labelClass hL P a hd hP).symm⟩
  | x =>
    let f' := dualToPhysicalFace hL f
    let a : SingleFaceLabel L := ⟨.x, f'.val, f'.property⟩
    have he : labelSectorWord hL a = faceKey p := by
      change faceKey ((dualToPhysicalFace hL).symm f').val = _
      rw [(dualToPhysicalFace hL).symm_apply_apply]
    have ha := productFaceAtom_eq_labelClass hL P a (he.symm ▸ hd) (he.symm ▸ hP)
    apply Submodule.subset_span
    refine ⟨⟨a, rfl, he.symm ▸ hP⟩, ha.symm.trans ?_⟩
    apply congrArg (productFaceToPauli .x P)
    exact Subtype.ext (congrArg atom he)

theorem productFaceToPauli_range (hL : 5 ≤ L) (kind : PauliKind) (P : Axis → Option (Arc L)) :
    LinearMap.range (productFaceToPauli kind P) = productTranslations hL kind P := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    let atomAt (w : ↥c.val.support) : productChains P 2 :=
      productFaceAtom P (c.property w.property).2 (c.property w.property).1
    have hc : (∑ w : ↥c.val.support, c.val w.val • atomAt w) = c := by
      apply Subtype.ext
      change (productChains P 2).subtype _ = _
      simp only [map_sum, map_smul]
      change (∑ w : ↥c.val.support, c.val w.val • atom w.val) = c.val
      exact (c.val.support.sum_coe_sort (fun w => c.val w • atom w)).trans (expand_atoms c.val)
    rw [← congrArg (productFaceToPauli kind P) hc, map_sum]
    apply Submodule.sum_mem
    intro w _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (productFaceToPauli_atom_mem hL kind P _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, ha, hp⟩, rfl⟩
    have hlegal : legalFace (labelSectorFace hL a) := by
      cases hk : a.kind
      · simpa [labelSectorFace, hk] using ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩).property
      · simpa [labelSectorFace, hk] using a.legal
    have hd : degree (labelSectorWord hL a) = 2 := (faceChain hL ⟨labelSectorFace hL a,
      hlegal⟩).property (by simp [faceChain, labelSectorWord, atom])
    refine ⟨productFaceAtom P hd hp, ?_⟩
    change productFaceToPauli kind P (productFaceAtom P hd hp) = labelClass hL a
    rw [← ha]
    exact productFaceAtom_eq_labelClass hL P a hd hp

/-- The native translation space of the physical face moves on an arbitrary
embedded product is the local face space modulo its own cube boundaries. -/
def productFaceQuotientEquiv (hL : 5 ≤ L) (kind : PauliKind) (P : Axis → Option (Arc L)) :
    ((productChains P 2 : Type) ⧸ (LinearMap.range ((d 4).domRestrict (productChains P 3))).comap
      (productChains P 2).subtype) ≃ₗ[ZMod 2] productTranslations hL kind P := by
  have hker : LinearMap.ker (productFaceToPauli kind P) =
      (LinearMap.range ((d 4).domRestrict (productChains P 3))).comap (productChains P 2).subtype := by
    ext c
    exact productFaceToPauli_ker_iff kind P c
  let e := (productFaceToPauli kind P).quotKerEquivRange
  rw [hker, productFaceToPauli_range hL kind P] at e
  exact e

end
end PaperA.PauliSlabPlacement
-/
-- P1 END PaperA.PauliSlabPlacement

-- P1 SOURCE PaperA.PauliSlabReindex block
/-
module

public import PaperA.FKSlabHomology

/-! Equivalence between the intrinsic slab face quotient and the true
physical Pauli orbit, using the original sector labels. -/

@[expose] public section
namespace PaperA.PauliSlabReindex
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalDynamics PaperA.NativePauli
open PaperA.PauliQuotient PaperA.PauliSlabPotential PaperA.PauliSlabGibbs
open PaperA.PauliSlabOrbit PaperA.PauliSlabFilling PaperA.PauliSlabAuxiliary PaperA.FK.Slab

variable {L k : ℕ} [NeZero L]

abbrev SlabFaceChains (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) := productChains (slabProduct j B hk hsize) 2

def localFaceToTwo (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) : SlabFaceChains j B hk hsize →ₗ[ZMod 2] TwoChain L :=
  (SlabFaceChains j B hk hsize).subtype.codRestrict (grade 2) (fun c _ hc => (c.property hc).2)

theorem localFaceToTwo_val (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (c : SlabFaceChains j B hk hsize) :
    (localFaceToTwo j B hk hsize c).val = c.val := rfl

/-- Place a local face chain in its native Pauli sector. -/
def placeFaceChain (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) : SlabFaceChains j B hk hsize →ₗ[ZMod 2] TwoChain L × TwoChain L :=
  match slabKind j with
  | .z => (LinearMap.inl (ZMod 2) (TwoChain L) (TwoChain L)).comp (localFaceToTwo j B hk hsize)
  | .x => (LinearMap.inr (ZMod 2) (TwoChain L) (TwoChain L)).comp (localFaceToTwo j B hk hsize)

private theorem faceChain_local (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (p : PhysicalFace (L := L))
    (hp : shapeInSlab k j B p.val.shape) :
    (faceChain hL p).val ∈ SlabFaceChains j B hk hsize := by
  intro w hw
  refine ⟨?_, (faceChain hL p).property hw⟩
  change w ∈ (atom (faceKey p.val)).support at hw
  have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  rw [he]
  exact (insideProduct_faceKey_iff hL j B hk hsize p.property).2 hp

private theorem placeFaceChain_atom_mem (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (c : SlabFaceChains j B hk hsize)
    (w : Word L 4) (hw : c.val = atom w) (hdeg : degree w = 2)
    (hinside : insideProduct (slabProduct j B hk hsize) w) :
    placeFaceChain j B hk hsize c ∈ slabFaceChainSpace hL k j B := by
  obtain ⟨p, hp, he⟩ := every_face hL w hdeg
  have hshape := (insideProduct_faceKey_iff hL j B hk hsize hp).1 (he.symm ▸ hinside)
  have htwo : localFaceToTwo j B hk hsize c = faceChain hL ⟨p, hp⟩ :=
    Subtype.ext (hw.trans (congrArg atom he).symm)
  apply Submodule.subset_span
  cases hj : slabKind j with
  | z =>
    let a : SingleFaceLabel L := ⟨.z, p, hp⟩
    have ha : a ∈ slabLabels hL k j B :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm, hshape⟩
    exact ⟨a, ha, by simp [labelChain, a, placeFaceChain, hj, htwo]⟩
  | x =>
    let phys := dualToPhysicalFace hL ⟨p, hp⟩
    let a : SingleFaceLabel L := ⟨.x, phys.val, phys.property⟩
    have hface : ((dualToPhysicalFace hL).symm (⟨a.face, a.legal⟩ : PhysicalFace (L := L))) = ⟨p, hp⟩ :=
      (dualToPhysicalFace hL).symm_apply_apply _
    have ha : a ∈ slabLabels hL k j B := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hj.symm, ?_⟩
      change shapeInSlab k j B ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩).val.shape
      rwa [hface]
    exact ⟨a, ha, by
      change (0, faceChain hL ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩)) = _
      simp [hface, placeFaceChain, hj, htwo]⟩

/-- Local degree-two chains in the selected sector are exactly the span
of the physical slab's face labels. -/
theorem placeFaceChain_range (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    LinearMap.range (placeFaceChain j B hk hsize) = slabFaceChainSpace hL k j B := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    let piece (w : ↥c.val.support) : SlabFaceChains j B hk hsize :=
      ⟨atom w.val, fun x hx =>
        (Finset.mem_singleton.mp (Finsupp.support_single_subset hx)) ▸ c.property w.property⟩
    have hc : (∑ w : ↥c.val.support, c.val w.val • piece w) = c := by
      apply Subtype.ext
      change (SlabFaceChains j B hk hsize).subtype (∑ w : ↥c.val.support, c.val w.val • piece w) = c.val
      simp only [map_sum, map_smul]
      change (∑ w : ↥c.val.support, c.val w.val • atom w.val) = c.val
      exact (c.val.support.sum_coe_sort (fun w => c.val w • atom w)).trans (expand_atoms c.val)
    rw [← congrArg (placeFaceChain j B hk hsize) hc, map_sum]
    apply Submodule.sum_mem
    intro w _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (placeFaceChain_atom_mem hL j B hk hsize (piece w)
      w.val rfl (c.property w.property).2 (c.property w.property).1)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    have hj : a.kind = slabKind j := (Finset.mem_filter.mp ha).2.1
    have hf : shapeInSlab k j B (labelSectorFace hL a).shape := (Finset.mem_filter.mp ha).2.2
    cases hs : a.kind with
    | z =>
      let p : PhysicalFace (L := L) := ⟨a.face, a.legal⟩
      have h := faceChain_local hL j B hk hsize p (by simpa [labelSectorFace, hs, p] using hf)
      refine ⟨⟨(faceChain hL p).val, h⟩, ?_⟩
      have htwo : localFaceToTwo j B hk hsize ⟨(faceChain hL p).val, h⟩ = faceChain hL p := Subtype.ext rfl
      simp [placeFaceChain, labelChain, hs, hj.symm.trans hs, htwo, p]
    | x =>
      let p := (dualToPhysicalFace hL).symm (⟨a.face, a.legal⟩ : PhysicalFace (L := L))
      have h := faceChain_local hL j B hk hsize p (by simpa [labelSectorFace, hs, p] using hf)
      refine ⟨⟨(faceChain hL p).val, h⟩, ?_⟩
      have htwo : localFaceToTwo j B hk hsize ⟨(faceChain hL p).val, h⟩ = faceChain hL p := Subtype.ext rfl
      simp [placeFaceChain, labelChain, hs, hj.symm.trans hs, htwo, p]

/-- Send an intrinsic slab face chain into the ambient physical quotient. -/
def translationOnChains (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) : SlabFaceChains j B hk hsize →ₗ[ZMod 2] PauliClass L :=
  ((cubeBoundaries L).mkQ.prodMap (cubeBoundaries L).mkQ).comp (placeFaceChain j B hk hsize)

theorem translationOnChains_range (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    LinearMap.range (translationOnChains j B hk hsize) = slabTranslations hL k j B := by
  rw [translationOnChains, LinearMap.range_comp, placeFaceChain_range hL]
  simpa only [slabChainQuotientMap, LinearMap.range_domRestrict] using slabChainQuotientMap_range hL k j B

theorem translationOnChains_ker (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    LinearMap.ker (translationOnChains j B hk hsize) = slabCubeBoundaries j B hk hsize := by
  ext c
  have hc : placeFaceChain j B hk hsize c ∈ slabFaceChainSpace hL k j B := by
    rw [← placeFaceChain_range hL j B hk hsize]
    exact LinearMap.mem_range_self _ _
  let a : slabFaceChainSpace hL k j B := ⟨placeFaceChain j B hk hsize c, hc⟩
  change a ∈ LinearMap.ker (slabChainQuotientMap hL k j B) ↔ _
  rw [mem_slabChainQuotientMap_ker_iff_local_filling hL j B hk hsize]
  change (∃ g₁ ∈ productChains (slabProduct j B hk hsize) 3,
      ∃ g₂ ∈ productChains (slabProduct j B hk hsize) 3,
      d 4 g₁ = (placeFaceChain j B hk hsize c).1.val ∧
        d 4 g₂ = (placeFaceChain j B hk hsize c).2.val) ↔
    ∃ g : productChains (slabProduct j B hk hsize) 3, d 4 g.val = c.val
  cases hj : slabKind j with
  | z =>
    have hpair : placeFaceChain j B hk hsize c = (localFaceToTwo j B hk hsize c, 0) := by
      simp [placeFaceChain, hj]
    have hfirst : (placeFaceChain j B hk hsize c).1.val = c.val :=
      (congrArg (fun p : TwoChain L × TwoChain L => p.1.val) hpair).trans (localFaceToTwo_val j B hk hsize c)
    have hsecond : (placeFaceChain j B hk hsize c).2.val = 0 :=
      congrArg (fun p : TwoChain L × TwoChain L => p.2.val) hpair
    constructor
    · rintro ⟨g, hg, _, _, h, _⟩
      exact ⟨⟨g, hg⟩, h.trans hfirst⟩
    · rintro ⟨g, hg⟩
      exact ⟨g.val, g.property, 0, Submodule.zero_mem _, hg.trans hfirst.symm, (map_zero _).trans hsecond.symm⟩
  | x =>
    have hpair : placeFaceChain j B hk hsize c = (0, localFaceToTwo j B hk hsize c) := by
      simp [placeFaceChain, hj]
    have hfirst : (placeFaceChain j B hk hsize c).1.val = 0 :=
      congrArg (fun p : TwoChain L × TwoChain L => p.1.val) hpair
    have hsecond : (placeFaceChain j B hk hsize c).2.val = c.val :=
      (congrArg (fun p : TwoChain L × TwoChain L => p.2.val) hpair).trans (localFaceToTwo_val j B hk hsize c)
    constructor
    · rintro ⟨_, _, g, hg, _, h⟩
      exact ⟨⟨g, hg⟩, h.trans hsecond⟩
    · rintro ⟨g, hg⟩
      exact ⟨0, Submodule.zero_mem _, g.val, g.property, (map_zero _).trans hfirst.symm, hg.trans hsecond.symm⟩

def quotientTranslationMap (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    slabFaceQuotient j B hk hsize →ₗ[ZMod 2] PauliClass L :=
  (slabCubeBoundaries j B hk hsize).liftQ (translationOnChains j B hk hsize)
    (translationOnChains_ker hL j B hk hsize).ge

theorem quotientTranslationMap_range (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    LinearMap.range (quotientTranslationMap hL j B hk hsize) = slabTranslations hL k j B := by
  rw [quotientTranslationMap, Submodule.range_liftQ, translationOnChains_range hL]

theorem quotientTranslationMap_injective (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    Function.Injective (quotientTranslationMap hL j B hk hsize) := by
  apply LinearMap.ker_eq_bot.mp
  exact (slabCubeBoundaries j B hk hsize).ker_liftQ_eq_bot' _
    (translationOnChains_ker hL j B hk hsize).symm

/-- The local face quotient corresponds bijectively to the actual orbit,
based at the prescribed Pauli point. -/
def quotientOrbitEquiv (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (base : PauliClass L) :
    slabFaceQuotient j B hk hsize ≃ SlabOrbitPoint hL k j B base :=
  Equiv.ofBijective (fun a =>
    ⟨base + quotientTranslationMap hL j B hk hsize a, by
      apply (mem_slabOrbit_iff_sub_mem_translations hL k j B base _).2
      rw [add_sub_cancel_left, ← quotientTranslationMap_range hL j B hk hsize]
      exact LinearMap.mem_range_self _ _⟩) (by
    constructor
    · intro a b hab
      apply quotientTranslationMap_injective hL j B hk hsize
      exact add_left_cancel (congrArg Subtype.val hab)
    · intro x
      have hx := (mem_slabOrbit_iff_sub_mem_translations hL k j B base x.val).1 x.property
      rw [← quotientTranslationMap_range hL j B hk hsize] at hx
      obtain ⟨a, ha⟩ := hx
      refine ⟨a, Subtype.ext ?_⟩
      change base + quotientTranslationMap hL j B hk hsize a = x.val
      rw [ha, add_sub_cancel])

theorem quotientOrbitEquiv_mkQ (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (base : PauliClass L) (c : SlabFaceChains j B hk hsize) :
    (quotientOrbitEquiv hL j B hk hsize base ((slabCubeBoundaries j B hk hsize).mkQ c)).val =
      base + translationOnChains j B hk hsize c := rfl

end
end PaperA.PauliSlabReindex
-/
-- P1 END PaperA.PauliSlabReindex

-- P1 SOURCE PaperA.PauliSlabSheet block
/-
module

public import PaperA.PauliSlabAxisFrame

/-! The terminal translation of the physical scan is the corresponding
element of the original twelve-element logical membrane basis. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid Tile PaperA.FK.Slab
open PaperA.PauliQuotient PaperA.ThermalDynamics PaperA.LogicalFiber PaperA.LogicalSignDecomposition
open PaperA.PauliSlabFilling PaperA.PauliSlabPotential PaperA.PauliSlabReindex PaperA.SlabNetworkFilms

variable {L k : ℕ} [NeZero L]

private def scanSheet (T : Fin 2 → Arc L) : SlabChain L :=
  sweep (0 : Fin L) L (sweep 0 L (atom (ScanMesh.transverseRoot T)))

private def scanSheetFace (T : Fin 2 → Arc L) (a b : Fin L) : Word L 4 :=
  (edge a, edge b, ScanMesh.transverseRoot T)

private theorem scanSheet_eq_sum (T : Fin 2 → Arc L) :
    scanSheet T = ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L, atom (scanSheetFace T a b) := by
  simp only [scanSheet, sweep, LinearMap.sum_apply, zero_add, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [cons_atom (n := 2), cons_atom (n := 3)]
  rfl

private theorem slabAxisFrame_tangent_pair (j : SlabDirection) :
    {slabAxisFrame j 0, slabAxisFrame j 1} = (tangentDirection j).val := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact slabAxisFrame_tangent j 0
    · rw [Finset.mem_singleton] at hi
      rw [hi]
      exact slabAxisFrame_tangent j 1
  · rw [(tangentDirection j).property, Finset.card_pair]
    intro h
    exact (by decide : (0 : Axis) ≠ 1) ((slabAxisFrame j).injective h)

omit [NeZero L] in
private theorem scanSheetFace_dirs (j : SlabDirection) (T : Fin 2 → Arc L) (a b : Fin L) :
    dirs (axisWordEquiv (slabAxisFrame j) (scanSheetFace T a b)) = (tangentDirection j).val := by
  rw [← slabAxisFrame_tangent_pair]
  ext i
  obtain ⟨i, rfl⟩ := (slabAxisFrame j).surjective i
  simp only [dirs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Equiv.apply_eq_iff_eq]
  rw [axisWordEquiv_tiles (slabAxisFrame j) _ i]
  fin_cases i
  · change true = true ↔ (0 : Axis) = 0 ∨ (0 : Axis) = 1
    simp
  · change true = true ↔ (1 : Axis) = 0 ∨ (1 : Axis) = 1
    simp
  · change false = true ↔ (2 : Axis) = 0 ∨ (2 : Axis) = 1
    simp
  · change false = true ↔ (3 : Axis) = 0 ∨ (3 : Axis) = 1
    simp

omit [NeZero L] in
private theorem usesClosingEdges_iff_tiles (z : Word L 4) :
    usesClosingEdges z ↔ ∀ (i : Axis) (x : Fin L), tiles z i = edge x → x.val + 1 = L := by
  constructor
  · intro h i x hi
    exact edge_closes_of_usesClosingEdges h hi
  · intro h
    rcases z with ⟨a, b, c, e, u⟩
    have hc (i : Axis) : match tiles (a, b, c, e, u) i with
        | vertex _ => True
        | edge x => x.val + 1 = L := by
      split
      · trivial
      · rename_i x hx
        exact h i x hx
    have ha := hc 0
    have hb := hc 1
    have hd := hc 2
    have he := hc 3
    cases a <;> cases b <;> cases c <;> cases e <;>
      simp only [tiles, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] at ha hb hd he <;>
      simp_all [usesClosingEdges]

omit [NeZero L] in
private theorem scanSheetFace_closes (j : SlabDirection) (T : Fin 2 → Arc L) (a b : Fin L) :
    usesClosingEdges (axisWordEquiv (slabAxisFrame j) (scanSheetFace T a b)) ↔
      a.val + 1 = L ∧ b.val + 1 = L := by
  rw [usesClosingEdges_iff_tiles]
  constructor
  · intro h
    exact ⟨h (slabAxisFrame j 0) a (axisWordEquiv_tiles _ _ 0),
      h (slabAxisFrame j 1) b (axisWordEquiv_tiles _ _ 1)⟩
  · rintro ⟨ha, hb⟩ i x hx
    obtain ⟨i, rfl⟩ := (slabAxisFrame j).surjective i
    rw [axisWordEquiv_tiles] at hx
    fin_cases i
    · cases hx
      exact ha
    · cases hx
      exact hb
    · cases hx
    · cases hx

private theorem scanSheet_cycle (T : Fin 2 → Arc L) : d 4 (scanSheet T) = 0 := by
  have hn : (L : Fin L) = 0 := by
    apply Fin.ext
    simp
  have hr : d 2 (atom (ScanMesh.transverseRoot T)) = 0 := d_vertex_atom _ rfl
  unfold scanSheet
  rw [d_sweep, d_sweep, hr, hn, add_zero, map_zero, zero_add, ZModModule.add_self, map_zero]
  rw [add_assoc, ZModModule.add_self, add_zero]

private theorem framedScanSheet_mem_of_root (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (T : Fin 2 → Arc L)
    (hT : ∀ i, (slabScanArcs B hk hsize i).contains (T i).start) :
    recode (axisWordEquiv (slabAxisFrame j)) (scanSheet T) ∈
      SlabFaceChains j B hk hsize := by
  let T₀ := slabScanArcs B hk hsize
  let e := axisWordEquiv (L := L) (slabAxisFrame j)
  rw [scanSheet_eq_sum, map_sum]
  apply Submodule.sum_mem
  intro a _
  rw [map_sum]
  apply Submodule.sum_mem
  intro b _
  rw [recode_atom]
  intro z hz
  have he : z = e (scanSheetFace T a b) := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
  subst z
  constructor
  · rw [← four_tiles (e (scanSheetFace T a b)), insideProduct_four_iff]
    intro i
    by_cases h : ∃ t, transverseAxis (tangentDirection j) t = i
    · rw [slabProduct, dite_eq_left h]
      let t := Classical.choose h
      have hi : i = slabAxisFrame j (Fin.natAdd 2 t) :=
        (Classical.choose_spec h).symm.trans (slabAxisFrame_transverse j t).symm
      change insideTile (T₀ t) (tiles (e (scanSheetFace T a b)) i)
      rw [hi, axisWordEquiv_tiles]
      have hroot (i : Fin 2) :
          insideTile (T₀ i) (tiles (scanSheetFace T a b) (Fin.natAdd 2 i)) := by
        fin_cases i
        · exact hT 0
        · exact hT 1
      exact hroot t
    · simp [slabProduct, h, insideAxis]
  · rw [degree_dirs, scanSheetFace_dirs]
    exact (tangentDirection j).property

private theorem framedScanSheet_mem (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) :
    recode (axisWordEquiv (slabAxisFrame j)) (scanSheet (slabScanArcs B hk hsize)) ∈
      SlabFaceChains j B hk hsize :=
  framedScanSheet_mem_of_root j B hk hsize _ (fun _ => by simp [Arc.contains])

/-- Only the cell with both periodic edges crossing the seam contributes
to the projection, so its physical orientation has coordinate one. -/
private theorem framedScanSheet_project (j : SlabDirection) (T : Fin 2 → Arc L) :
    torusP 4 (recode (axisWordEquiv (slabAxisFrame j)) (scanSheet T)) =
      coordinateMembraneClass (tangentDirection j) := by
  let I := tangentDirection j
  let e := axisWordEquiv (L := L) (slabAxisFrame j)
  rw [scanSheet_eq_sum, map_sum, map_sum]
  have hproj (a b : ℕ) :
      torusP 4 (recode e (atom (scanSheetFace T a b))) =
        if (a : Fin L).val + 1 = L ∧ (b : Fin L).val + 1 = L then coordinateMembraneClass I else 0 := by
    rw [recode_atom, torusP_atom_eq_representative, scanSheetFace_closes, scanSheetFace_dirs]
    split <;> simp [*, coordinateMembraneClass, I]
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hlast : ((L - 1 : ℕ) : Fin L).val + 1 = L := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    omega
  have hother (b : ℕ) (hb : b ∈ Finset.range L) (hne : b ≠ L - 1) :
      (b : Fin L).val + 1 ≠ L := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
    omega
  have hinner (a : ℕ) : torusP 4 (recode e (∑ b ∈ Finset.range L, atom (scanSheetFace T a b))) =
      if (a : Fin L).val + 1 = L then coordinateMembraneClass I else 0 := by
    simp only [map_sum, hproj]
    rw [Finset.sum_eq_single (L - 1)]
    · simp only [hlast, and_true]
    · intro b hb hne
      exact ite_eq_right (fun h => hother b hb hne h.2)
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  change (∑ a ∈ Finset.range L, torusP 4 (recode e (∑ b ∈ Finset.range L, atom (scanSheetFace T a b)))) =
    coordinateMembraneClass I
  simp only [hinner]
  rw [Finset.sum_eq_single (L - 1)]
  · exact ite_eq_left hlast
  · intro a ha hne
    exact ite_eq_right (hother a ha hne)
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem quotKerEquiv_apply_mkQ {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod 2) M] [Module (ZMod 2) N] (f : M →ₗ[ZMod 2] N) (hf : Function.Surjective f)
    {S : Submodule (ZMod 2) M} (h : S = f.ker) (c : M) :
    (Eq.mpr (congrArg (fun U : Submodule (ZMod 2) M => (M ⧸ U) ≃ₗ[ZMod 2] N) h)
      (f.quotKerEquivOfSurjective hf)) (S.mkQ c) = f c := by
  subst S
  exact f.quotKerEquivOfSurjective_apply_mk hf c

private theorem sectorKernelCoordinates_cycle (hL : 5 ≤ L) (c : torusTwoCycles L) :
    ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L))
      (cycleToSectorKernel hL c) = fun I => (torusP 4 c.val) (membraneRepresentative I.val) := by
  let q := (torusTwoBoundaries L).mkQ c
  have h : sectorKernelHomology hL q = cycleToSectorKernel hL c := by
    exact quotKerEquiv_apply_mkQ _ _ (cycleToSectorKernel_ker hL).symm c
  rw [← h, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact quotKerEquiv_apply_mkQ _ _ (membraneCoordinates_ker L).symm c

/-- Logical translation of the selected reference plane, with neither a
remaining choice of basis nor an assumed homology identification. -/
theorem framedSheetClass_eq_logicalMembraneBasis (hL : 5 ≤ L) (j : SlabDirection)
    (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    framedSheetClass hL j B hk hsize = (logicalMembraneBasis hL j).val := by
  let T := slabScanArcs B hk hsize
  let c := recode (axisWordEquiv (slabAxisFrame j)) (scanSheet T)
  have hc : c ∈ SlabFaceChains j B hk hsize := framedScanSheet_mem j B hk hsize
  have hz : d 4 c = 0 := by
    change d 4 (recode (axisWordEquiv (slabAxisFrame j)) (scanSheet T)) = 0
    rw [← axisWordEquiv_d (slabAxisFrame j), scanSheet_cycle, map_zero]
  let z : torusTwoCycles L := ⟨c, fun _ h => (hc h).2, hz⟩
  let q := cycleToSectorKernel hL z
  let E := logicalKernelCoordinates hL
  let v : logicalKernel hL := match j with
    | .inl _ => ⟨(q.val, 0), q.property, (LinearMap.ker _).zero_mem⟩
    | .inr _ => ⟨(0, q.val), (LinearMap.ker _).zero_mem, q.property⟩
  have hv : framedSheetClass hL j B hk hsize = v.val := by
    change quotientTranslationMap hL j B hk hsize (slabScanMove j B hk hsize c) = v.val
    rw [slabScanMove_eq_mkQ j B hk hsize hc]
    change translationOnChains j B hk hsize ⟨c, hc⟩ = v.val
    cases j <;> simp only [translationOnChains, LinearMap.comp_apply, placeFaceChain, slabKind,
      Sum.elim_inl, Sum.elim_inr, LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.prodMap_apply, map_zero] <;> rfl
  rw [hv]
  apply congrArg Subtype.val
  apply E.injective
  have hq : ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L)) q =
      fun I => if tangentDirection j = I then 1 else 0 := by
    rw [sectorKernelCoordinates_cycle]
    funext I
    change (torusP 4 c) (membraneRepresentative I.val) = _
    rw [framedScanSheet_project, coordinateMembraneClass_coefficient]
  rw [logicalMembraneBasis, Module.Basis.map_apply]
  change E v = E (E.symm _)
  rw [LinearEquiv.apply_symm_apply]
  cases j with
  | inl I =>
    apply Prod.ext
    · rw [Module.Basis.prod_apply_inl_fst]
      change ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L)) q =
        (Pi.basisFun (ZMod 2) MembraneDirection) I
      rw [hq]
      funext J
      by_cases h : I = J <;> simp [tangentDirection, Pi.basisFun_apply, h, eq_comm]
    · change ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L)) 0 = _
      rw [map_zero, Module.Basis.prod_apply_inl_snd]
  | inr I =>
    apply Prod.ext
    · change ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L)) 0 = _
      rw [map_zero, Module.Basis.prod_apply_inr_fst]
    · rw [Module.Basis.prod_apply_inr_snd]
      change ((sectorKernelHomology hL).symm.trans (torusSecondHomologyCoordinates L)) q =
        (Pi.basisFun (ZMod 2) MembraneDirection) I
      rw [hq]
      funext J
      by_cases h : I = J <;> simp [tangentDirection, Pi.basisFun_apply, h, eq_comm]

/-- The tangent membrane is a nonzero vector in the one-dimensional
kernel of the local boundary. -/
theorem affineSlabSheet_boundary_zero (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    graphBoundary j B hk hsize (affineSlabSheet j B hk hsize) = 0 := by
  let e := axisWordEquiv (L := L) (slabAxisFrame j)
  let u := scanSheet (slabScanArcs B hk hsize)
  let c := recode e u
  have hc : c ∈ SlabFaceChains j B hk hsize := framedScanSheet_mem j B hk hsize
  change graphBoundary j B hk hsize (slabScanMove j B hk hsize c) = 0
  rw [slabScanMove_eq_mkQ j B hk hsize hc, graphBoundary_mkQ]
  change readEdge j B (d 4 (recode e u)) = 0
  rw [← axisWordEquiv_d, show d 4 u = 0 from scanSheet_cycle _, map_zero, map_zero]

theorem affineSlabSheet_ne_zero (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    affineSlabSheet j B hk hsize ≠ 0 := by
  intro h
  have he := framedSheetClass_eq_logicalMembraneBasis hL j B hk hsize
  change quotientTranslationMap hL j B hk hsize (affineSlabSheet j B hk hsize) =
    (logicalMembraneBasis hL j).val at he
  rw [h, map_zero] at he
  exact (logicalMembraneBasis hL).ne_zero j (Subtype.ext he.symm)

/-- The tangent sheet at any transverse point of the slab. -/
def affineSlabSheetAt (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (p : Fin 2 → Fin L) : slabFaceQuotient j B hk hsize :=
  framedScanMove j B hk hsize (sweep (0 : Fin L) L (sweep 0 L (atom (vertex (p 0), vertex (p 1), ()))))

/-- Every transverse reference sheet represents the same class in the
intrinsic face quotient. -/
theorem affineSlabSheetAt_eq (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (p : Fin 2 → Fin L) (hp : ∀ i, (slabScanArcs B hk hsize i).contains (p i)) :
    affineSlabSheetAt j B hk hsize p = affineSlabSheet j B hk hsize := by
  let T := fun i : Fin 2 => (⟨p i, 0, Nat.pos_of_ne_zero (NeZero.ne L)⟩ : Arc L)
  let T₀ := slabScanArcs B hk hsize
  let e := axisWordEquiv (L := L) (slabAxisFrame j)
  let c := recode e (scanSheet T)
  let c₀ := recode e (scanSheet T₀)
  have hc : c ∈ SlabFaceChains j B hk hsize := framedScanSheet_mem_of_root j B hk hsize T hp
  have hc₀ : c₀ ∈ SlabFaceChains j B hk hsize := framedScanSheet_mem j B hk hsize
  have hcycle (U : Fin 2 → Arc L) : d 4 (recode e (scanSheet U)) = 0 := by
    rw [← axisWordEquiv_d (slabAxisFrame j), scanSheet_cycle, map_zero]
  have hproject : torusP 4 c = torusP 4 c₀ :=
    (framedScanSheet_project j T).trans (framedScanSheet_project j T₀).symm
  obtain ⟨g, hg, hd⟩ := (torusP_eq_iff_boundary_of_cycles
    (fun _ h => (hc h).2) (fun _ h => (hc₀ h).2) (hcycle T) (hcycle T₀)).mp hproject
  have hsum : c + c₀ ∈ SlabFaceChains j B hk hsize := Submodule.add_mem _ hc hc₀
  obtain ⟨g', hg', hd'⟩ := exists_product_filling _ hsum hg hd
  let move := slabScanMove j B hk hsize
  have he : move (c + c₀) = 0 := by
    change slabScanMove j B hk hsize (c + c₀) = 0
    rw [slabScanMove_eq_mkQ j B hk hsize hsum]
    change (Submodule.Quotient.mk ⟨c + c₀, hsum⟩ : slabFaceQuotient j B hk hsize) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨⟨g', hg'⟩, hd'⟩
  rw [map_add] at he
  change move c = move c₀
  simpa only [add_assoc, ZModModule.add_self, add_zero, zero_add] using congrArg (· + move c₀) he

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.PauliSlabSheet
