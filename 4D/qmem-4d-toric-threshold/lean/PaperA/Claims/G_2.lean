module

public import PaperA.PauliSlabAuxiliary
public import PaperA.PauliSlabGibbs
public import PaperA.PauliSlabIntegratedPotential
public import PaperA.PauliSlabOrbit
public import PaperA.PauliSlabOrbitForm
public import PaperA.PauliSlabPotential

/-!
# G.2 · Orbit-integrated potential

Paper label: ae:lem:potential.

Checked Lean declarations:
- `PaperA.PauliSlabPotential.slabLabelMultiplicity_le`
- `PaperA.PauliSlabPotential.sum_slabDirichletForm_le`
- `PaperA.PauliSlabPotential.pauliDirichletForm_ge_averagedSlabPotential`
- `PaperA.PauliSlabGibbs.couplingChecks_subset_slabChecks`
- `PaperA.PauliSlabGibbs.slabOrbit_exteriorChecks_eq`
- `PaperA.PauliSlabGibbs.slabOrbit_conditionalGibbs_eq`
- `PaperA.PauliSlabOrbit.slabSyndrome_add_translation`
- `PaperA.PauliSlabOrbit.slabBoltzmannWeight_eq_slabSyndrome`
- `PaperA.PauliSlabAuxiliary.slabAuxiliaryJoint_eq_conditional_mul_unionMass`
- `PaperA.PauliSlabScan.slabGoodShift_eq_syndromeGoodMass`
- `PaperA.PauliSlabScan.restrictedPauliDirichletForm_ge_slabSyndromeGoodMass`
- `PaperA.PauliSlabScan.physicalAveragedSlabPotential_eq_one_sub_mean_badMass`
- `PaperA.PauliSlabScan.pauliComplexDirichletForm_ge_physicalAveragedSlabPotential`
- `PaperA.PauliSlabScan.pauliComplexDirichletForm_ge_physicalCharacterPotential`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.FKScanWeights block
/-
module

public import PaperA.FKAffineJoint

/-! Changing the covered edge field by adding a fixed scan strip,
and summing the weights of all possible old bits in that strip. -/

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped BigOperators Classical

variable {A E : Type*} [Fintype A] [Fintype E]

/-- Opening the strip changes the weight by one factor per newly open edge.
This form also holds when one of the two weights is zero. -/
theorem bernoulliMass_eq_mul_openStrip [DecidableEq E] (u : ℝ) (hu : 0 < u) (ω D : Finset E) :
    bernoulliMass u ω =
      ((1 - u) / u) ^ (D \ ω).card * bernoulliMass u (ω ∪ D) := by
  have ho : (ω ∪ D).card = ω.card + (D \ ω).card := by
    rw [add_comm, Finset.card_sdiff_add_card, Finset.union_comm]
  have hc : Fintype.card E - ω.card =
      (Fintype.card E - (ω ∪ D).card) + (D \ ω).card := by
    have h := Finset.card_le_univ (ω ∪ D)
    omega
  have hopen : u ^ (ω ∪ D).card = u ^ ω.card * u ^ (D \ ω).card := by
    rw [ho, pow_add]
  rw [bernoulliMass_eq_pow u ω, bernoulliMass_eq_pow u (ω ∪ D), hc, hopen,
    pow_add, div_pow]
  have hpow : u ^ (D \ ω).card ≠ 0 := pow_ne_zero _ hu.ne'
  field_simp

/-- Joint-weight transport when the source and target syndromes are
covered by their respective edge configurations. -/
theorem affineJoint_eq_mul_openStrip [DecidableEq E] (u : ℝ) (hu : 0 < u) (S : A → Finset E)
    (a y : A) (ω D : Finset E) (ha : S a ⊆ ω) (hy : S y ⊆ ω ∪ D) :
    affineJoint u S a ω =
      ((1 - u) / u) ^ (D \ ω).card * affineJoint u S y (ω ∪ D) := by
  simp only [affineJoint, coveringWeight, ite_eq_left ha, ite_eq_left hy]
  rw [bernoulliMass_eq_mul_openStrip u hu ω D, mul_div_assoc]

omit [Fintype E] in
/-- The sum over all old bit strings on a fixed strip is exactly u⁻|D|. -/
theorem scanRecordWeight_sum (u : ℝ) (hu : 0 < u) (D : Finset E) :
    (∑ ξ : Finset ↥D, ((1 - u) / u) ^ (D.card - ξ.card)) = (u ^ D.card)⁻¹ := by
  let r := (1 - u) / u
  have hr (ξ : Finset ↥D) :
      selected ξ (fun _ => 1) (fun _ => r) = r ^ (D.card - ξ.card) := by
    have hfilter : D.attach.filter (fun x => x ∈ ξ) = ξ := by
      ext x
      simp
    have hsub : ξ ⊆ D.attach := fun x _ => Finset.mem_attach _ x
    simp [selected, Finset.prod_ite, Finset.filter_not, hfilter,
      Finset.card_sdiff_of_subset hsub]
  have hu' : 1 + r = u⁻¹ := by
    unfold r
    field_simp [hu.ne']
    ring
  change (∑ ξ : Finset ↥D, r ^ (D.card - ξ.card)) = _
  simp_rw [← hr]
  rw [sum_selected, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hu', inv_pow]

omit [Fintype E] in
theorem scanRecordWeight_sum_le (u : ℝ) (hu : 0 < u) (hu₁ : u ≤ 1) (D : Finset E)
    (M : ℕ) (hD : D.card ≤ M) :
    (∑ ξ : Finset ↥D, ((1 - u) / u) ^ (D.card - ξ.card)) ≤ (u ^ M)⁻¹ := by
  rw [scanRecordWeight_sum u hu D]
  exact inv_anti₀ (pow_pos hu _) (pow_le_pow_of_le_one hu.le hu₁ hD)

end
end PaperA.FK
-/
-- P1 END PaperA.FKScanWeights

-- P1 SOURCE PaperA.PauliSlabAuxiliary block
/-
module

public import PaperA.FKScanWeights
public import PaperA.PauliSlabGibbs

/-! The auxiliary law evaluated on the true Pauli slab orbit and its actual
internal check edges. -/

@[expose] public section
namespace PaperA.PauliSlabAuxiliary
noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.ThermalFrame PaperA.PauliQuotient PaperA.PauliGibbs
open PaperA.PauliSlabPotential PaperA.PauliSlabGibbs PaperA.LocalAgreement

variable {L : ℕ} [NeZero L]

abbrev SlabInternalEdge (k : ℕ) (j : SlabDirection) (B : SlabBlock L k) :=
  ↥(slabChecks k j B)

abbrev SlabOrbitPoint (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) (base : PauliClass L) :=
  ↥(slabOrbit hL k j B base)

/-- The occupied edges of a native syndrome on the slab edge set. -/
def internalDefects (k : ℕ) (j : SlabDirection) (B : SlabBlock L k)
    (s : Syndrome (L := L)) : Finset (SlabInternalEdge k j B) :=
  Finset.univ.filter fun e => e.val ∈ syndromeChecks s

theorem internalDefects_card (k : ℕ) (j : SlabDirection) (B : SlabBlock L k)
    (s : Syndrome (L := L)) :
    (internalDefects k j B s).card = (syndromeChecks s ∩ slabChecks k j B).card := by
  let e : SlabInternalEdge k j B ↪ Check (L := L) := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (internalDefects k j B s).map e = syndromeChecks s ∩ slabChecks k j B := by
    ext c
    constructor
    · intro hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hc
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, a.property⟩
    · intro hc
      obtain ⟨hs, hB⟩ := Finset.mem_inter.mp hc
      exact Finset.mem_map.mpr ⟨⟨c, hB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
  rw [← he, Finset.card_map]

/-- The auxiliary edge law on the actual finite orbit. -/
def slabAuxiliaryJoint (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) (w : ℝ) (base : PauliClass L)
    (x : SlabOrbitPoint hL k j B base) (ω : Finset (SlabInternalEdge k j B)) : ℝ :=
  affineJoint (Real.exp (-w)) (fun a : SlabOrbitPoint hL k j B base =>
    internalDefects k j B (syndrome hL a.val)) x ω

/-- Joint weights on the physical orbit before and after opening a scan strip. -/
theorem slabAuxiliaryJoint_eq_mul_openStrip (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) (w : ℝ) (base : PauliClass L)
    (a y : SlabOrbitPoint hL k j B base) (ω D : Finset (SlabInternalEdge k j B))
    (ha : internalDefects k j B (syndrome hL a.val) ⊆ ω)
    (hy : internalDefects k j B (syndrome hL y.val) ⊆ ω ∪ D) :
    slabAuxiliaryJoint hL k j B w base a ω =
      ((1 - Real.exp (-w)) / Real.exp (-w)) ^ (D \ ω).card *
        slabAuxiliaryJoint hL k j B w base y (ω ∪ D) := by
  unfold slabAuxiliaryJoint
  exact affineJoint_eq_mul_openStrip (Real.exp (-w)) (Real.exp_pos _)
    (fun x : SlabOrbitPoint hL k j B base => internalDefects k j B (syndrome hL x.val))
    a y ω D ha hy

/-- The joint auxiliary law sums to one on the true orbit and slab edges. -/
theorem slabAuxiliaryJoint_sum (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) (w : ℝ) (base : PauliClass L) :
    (∑ x : SlabOrbitPoint hL k j B base, ∑ ω : Finset (SlabInternalEdge k j B),
      slabAuxiliaryJoint hL k j B w base x ω) = 1 := by
  let _ : Nonempty (SlabOrbitPoint hL k j B base) :=
    ⟨⟨base, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SlabReachable.base⟩⟩⟩
  exact affineJoint_sum _ (Real.exp_pos _) _

/-- The first marginal is the physical Gibbs law conditioned on the slab orbit. -/
theorem slabAuxiliaryJoint_firstMarginal (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) (w : ℝ) (base : PauliClass L)
    (x : SlabOrbitPoint hL k j B base) :
    (∑ ω : Finset (SlabInternalEdge k j B), slabAuxiliaryJoint hL k j B w base x ω) =
      pauliGibbsWeight hL w x.val /
        (∑ y ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w y) := by
  unfold slabAuxiliaryJoint
  rw [affineJoint_firstMarginal, slabOrbit_conditionalGibbs_eq hL k j B w base x.property]
  unfold affineGibbs affinePartition
  simp only [internalDefects_card, slabBoltzmannWeight]
  congr 1
  symm
  rw [Finset.sum_subtype (p := fun y => y ∈ slabOrbit hL k j B base)
    (F := inferInstanceAs (Fintype (SlabOrbitPoint hL k j B base))) _ (by simp)]

/-- Given a true orbit point, the occupied edges are its internal syndrome
union independent Bernoulli edges on the slab. -/
theorem slabAuxiliaryJoint_eq_conditional_mul_unionMass (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) (w : ℝ) (base : PauliClass L)
    (x : SlabOrbitPoint hL k j B base) (ω : Finset (SlabInternalEdge k j B)) :
    slabAuxiliaryJoint hL k j B w base x ω =
      (pauliGibbsWeight hL w x.val / (∑ y ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w y)) *
        bernoulliUnionMass (Real.exp (-w)) (internalDefects k j B (syndrome hL x.val)) ω := by
  have h := slabAuxiliaryJoint_firstMarginal hL k j B w base x
  unfold slabAuxiliaryJoint at h ⊢
  rw [affineJoint_firstMarginal] at h
  rw [affineJoint_eq_gibbs_mul_unionMass, h]

end
end PaperA.PauliSlabAuxiliary
-/
-- P1 END PaperA.PauliSlabAuxiliary

-- P1 SOURCE PaperA.PauliSlabGibbs block
/-
module

public import PaperA.PauliSlabPotential
public import PaperA.LocalAgreement

/-! The global Gibbs law conditioned on the orbit of the original slab
jump labels has only the internal check penalties. -/

@[expose] public section
namespace PaperA.PauliSlabGibbs
noncomputable section

open scoped BigOperators Classical symmDiff
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.PauliQuotient PaperA.PauliGibbs PaperA.LocalAgreement
open PaperA.NativeCheckAlgebra PaperA.PauliSlabPotential

variable {L : ℕ} [NeZero L]

/-- Both endpoints of the cell lie in the chosen block on each transverse axis. -/
def shapeInSlab (k : ℕ) (j : SlabDirection) (B : SlabBlock L k)
    (s : Shape (Fin L)) : Prop :=
  ∀ i : Fin 2,
    let p := s (transverseAxis (tangentDirection j) i)
    inBlock k (B i) p.1 ∧ inBlock k (B i) p.2

/-- In the chosen sector, the internal checks are the legal edges of the product slab. -/
def slabChecks (k : ℕ) (j : SlabDirection) (B : SlabBlock L k) :
    Finset (Check (L := L)) :=
  Finset.univ.filter fun c => match c with
    | .inl e => slabKind j = .z ∧ legalEdge e ∧ shapeInSlab k j B e.shape
    | .inr e => slabKind j = .x ∧ legalEdge e ∧ shapeInSlab k j B e.shape

omit [NeZero L] in
private theorem boundary_shapeInSlab {k : ℕ} {j : SlabDirection} {B : SlabBlock L k}
    {f : Face (Fin L)} (hf : shapeInSlab k j B f.shape)
    {e : Edge (Fin L)} (he : e ∈ (boundaryFace f).support) :
    shapeInSlab k j B e.shape := by
  intro i
  let axis := transverseAxis (tangentDirection j) i
  have h₁ := boundary_corners f he (fun l => (e.shape l).1) (fun _ => Or.inl rfl)
    axis
  have h₂ := boundary_corners f he (fun l => (e.shape l).2) (fun _ => Or.inr rfl)
    axis
  change (e.shape axis).1 = (f.shape axis).1 ∨ (e.shape axis).1 = (f.shape axis).2 at h₁
  change (e.shape axis).2 = (f.shape axis).1 ∨ (e.shape axis).2 = (f.shape axis).2 at h₂
  change inBlock k (B i) (e.shape axis).1 ∧ inBlock k (B i) (e.shape axis).2
  exact ⟨h₁.elim (fun h => h ▸ (hf i).1) (fun h => h ▸ (hf i).2),
    h₂.elim (fun h => h ▸ (hf i).1) (fun h => h ▸ (hf i).2)⟩

/-- A slab move flips only internal checks in the sector of its physical label. -/
theorem couplingChecks_subset_slabChecks (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) {a : SingleFaceLabel L} (ha : a ∈ slabLabels hL k j B) :
    couplingChecks hL a ⊆ slabChecks k j B := by
  have hj : a.kind = slabKind j := (Finset.mem_filter.mp ha).2.1
  have hf : shapeInSlab k j B (labelSectorFace hL a).shape :=
    (Finset.mem_filter.mp ha).2.2
  have hlegal : legalFace (labelSectorFace hL a) := by
    cases hk : a.kind with
    | z => simpa [labelSectorFace, hk] using a.legal
    | x =>
      simpa [labelSectorFace, hk] using
        ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩).property
  have hflip (c : Check (L := L)) (hc : c ∈ couplingChecks hL a) :
      nativeCheckCouplingFlip hL a c = true := (Finset.mem_filter.mp hc).2
  intro c hc
  have hh := hflip c hc
  rw [nativeCheckCouplingFlip_eq_singleFaceDeltaBit] at hh
  cases hk : a.kind <;> cases c <;>
    simp [singleFaceDeltaBit, singleFaceSyndromeDelta, hk, decide_coeff_one_iff_mem_support] at hh
  all_goals
    rename_i e
    have he : e ∈ (boundaryFace (labelSectorFace hL a)).support := by
      simpa [labelSectorFace, hk] using hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hj.symm.trans hk, boundary_legal hlegal e he, boundary_shapeInSlab hf he⟩

/-- Reachability by the native jumps with labels in the slab. -/
inductive SlabReachable (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection) (B : SlabBlock L k)
    (base : PauliClass L) : PauliClass L → Prop
  | base : SlabReachable hL k j B base base
  | step {x : PauliClass L} {a : SingleFaceLabel L} :
      SlabReachable hL k j B base x → a ∈ slabLabels hL k j B →
      SlabReachable hL k j B base (move hL a x)

def slabOrbit (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection) (B : SlabBlock L k)
    (base : PauliClass L) : Finset (PauliClass L) :=
  Finset.univ.filter (SlabReachable hL k j B base)

private theorem move_exteriorChecks_eq (hL : 5 ≤ L) (k : ℕ)
    (j : SlabDirection) (B : SlabBlock L k) {a : SingleFaceLabel L}
    (ha : a ∈ slabLabels hL k j B) (x : PauliClass L) :
    syndromeChecks (syndrome hL (move hL a x)) \ slabChecks k j B =
      syndromeChecks (syndrome hL x) \ slabChecks k j B := by
  rw [syndrome_move, syndromeChecks_update]
  ext c
  by_cases hc : c ∈ slabChecks k j B
  · simp [hc]
  · have hnot : c ∉ couplingChecks hL a :=
      fun h => hc (couplingChecks_subset_slabChecks hL k j B ha h)
    simp [Finset.mem_symmDiff, hc, hnot]

/-- The exterior check configuration is constant throughout the physical slab orbit. -/
theorem slabOrbit_exteriorChecks_eq (hL : 5 ≤ L) (k : ℕ)
    (j : SlabDirection) (B : SlabBlock L k) (base : PauliClass L)
    {x : PauliClass L} (hx : x ∈ slabOrbit hL k j B base) :
    syndromeChecks (syndrome hL x) \ slabChecks k j B =
      syndromeChecks (syndrome hL base) \ slabChecks k j B := by
  have h := (Finset.mem_filter.mp hx).2
  clear hx
  induction h with
  | base => rfl
  | step _ ha ih => exact (move_exteriorChecks_eq hL k j B ha _).trans ih

/-- The Boltzmann weight of the syndrome restricted to the internal checks. -/
def slabBoltzmannWeight (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (x : PauliClass L) : ℝ :=
  Real.exp (-w) ^ (syndromeChecks (syndrome hL x) ∩ slabChecks k j B).card

/-- Conditioning the physical Gibbs law on an actual slab orbit cancels
the exterior check energy and leaves the normalized local weight. -/
theorem slabOrbit_conditionalGibbs_eq (hL : 5 ≤ L) (k : ℕ)
    (j : SlabDirection) (B : SlabBlock L k) (w : ℝ) (base : PauliClass L)
    {x : PauliClass L} (hx : x ∈ slabOrbit hL k j B base) :
    pauliGibbsWeight hL w x / (∑ y ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w y) =
      slabBoltzmannWeight hL k j B w x /
        (∑ y ∈ slabOrbit hL k j B base, slabBoltzmannWeight hL k j B w y) := by
  let S := slabChecks k j B
  let O := slabOrbit hL k j B base
  let N := (syndromeChecks (syndrome hL base) \ S).card
  let E := syndromeEnergy (L := L) (fun _ => w) (fun _ => w)
  let Z := partitionFunction E
  let C := Real.exp (-((N : ℝ) * w)) / Z / 4096
  have hC : 0 < C :=
    div_pos (div_pos (Real.exp_pos _) (syndromePartitionFunction_pos _ _)) (by norm_num)
  have hfactor (y : PauliClass L) (hy : y ∈ O) :
      pauliGibbsWeight hL w y = C * slabBoltzmannWeight hL k j B w y := by
    let c := syndromeChecks (syndrome hL y)
    have hcard : c.card = (c ∩ S).card + N := by
      rw [← Finset.card_inter_add_card_sdiff c S,
        slabOrbit_exteriorChecks_eq hL k j B base hy]
    have henergy : E (syndrome hL y) = ((c ∩ S).card : ℝ) * w + (N : ℝ) * w := by
      change (syndromeEnergy _ _ _) = _
      rw [homogeneousEnergy, show (syndromeChecks (syndrome hL y)).card = c.card from rfl, hcard]
      push_cast
      ring
    change Real.exp (-E (syndrome hL y)) / Z / 4096 = C * slabBoltzmannWeight hL k j B w y
    unfold slabBoltzmannWeight
    change _ = C * Real.exp (-w) ^ (c ∩ S).card
    rw [henergy, neg_add, Real.exp_add, ← Real.exp_nat_mul]
    have he : -(((c ∩ S).card : ℝ) * w) = ((c ∩ S).card : ℝ) * -w := by ring
    rw [he]
    unfold C
    ring
  have hsum : (∑ y ∈ O, pauliGibbsWeight hL w y) =
      C * ∑ y ∈ O, slabBoltzmannWeight hL k j B w y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hfactor
  change pauliGibbsWeight hL w x / (∑ y ∈ O, pauliGibbsWeight hL w y) =
    slabBoltzmannWeight hL k j B w x / (∑ y ∈ O, slabBoltzmannWeight hL k j B w y)
  rw [hfactor x hx, hsum, mul_div_mul_left _ _ hC.ne']

end
end PaperA.PauliSlabGibbs
-/
-- P1 END PaperA.PauliSlabGibbs

-- P1 SOURCE PaperA.PauliSlabIntegratedPotential block
/-
module

public import PaperA.PauliSlabSheet
public import PaperA.PauliSlabOrbitForm
public import PaperA.PauliSlabNetworkEvent

/-! The orbit-integrated potential in Appendix V, with the original
normalization, syndrome weights, and twelve logical translations. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Slab
open PaperA.LogicalFiber PaperA.LogicalSignDecomposition
open PaperA.PauliGibbs PaperA.PauliFiberDecay PaperA.PauliKilledReduction PaperA.PauliQuotient
open PaperA.PauliSlabPotential PaperA.ThermalDynamics PaperA.ThermalFrame
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabGibbs

variable {L k : ℕ} [NeZero L]

/-- The probability that the syndrome edges and the independent field
jointly furnish the prescribed network in this slab. -/
def physicalSlabPotential (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ)
    (j : SlabDirection) (B : SlabBlock L k) (s : Syndrome (L := L)) : ℝ :=
  slabSyndromeGoodMass j B w (physicalSlabGood hL j B hk hsize r hr hmesh) s

private abbrev wordFintype (L : ℕ) [NeZero L] : Fintype (Word L 4) :=
  Fintype.ofInjective (fun w : Word L 4 => (dirs w, baseOf w)) fun a b h => by
    have ha := native_word a
    have he := Prod.mk.inj h
    rw [he.1, he.2, native_word] at ha
    exact ha.symm

def physicalAveragedSlabPotential (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ) :
    SlabDirection → Syndrome (L := L) → ℝ :=
  averagedSlabPotential k (physicalSlabPotential hL hk hsize r hr hmesh w)

def filmGamma (L k r : ℕ) (w γ : ℝ) : ℝ :=
  γ * filmKappa L k r w * ((L / k : ℕ) : ℝ) ^ 2 / 6

/-- Orbit-integrated potential in the real form used by the killed-form reduction. -/
theorem pauliDirichletForm_ge_physicalAveragedSlabPotential
    (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r)
    (hmesh : 6 * r < L) (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (f : PauliClass L → ℝ) :
    filmGamma L k r w γ / 4 *
      (∑ j, pauliTranslationForm hL w (logicalMembraneBasis hL j)
        (physicalAveragedSlabPotential hL hk hsize r hr hmesh w j) f) ≤ pauliDirichletForm hL w γ f := by
  let : Fintype (Word L 4) := wordFintype L
  have hq : 0 < L / k := Nat.div_pos (by omega) hk
  apply pauliDirichletForm_ge_averagedSlabPotential hL k hq w γ (filmKappa L k r w) hγ
  intro j B
  apply restrictedPauliDirichletForm_ge_slabSyndromeGoodMass hL j B w γ (filmKappa L k r w)
    hγ (logicalMembraneBasis hL j) (physicalSlabGood hL j B hk hsize r hr hmesh) f
  intro base
  rw [← framedSheetClass_eq_logicalMembraneBasis hL j B hk hsize]
  exact physicalGoodNetwork_localForm hL j B hk hsize base r hr hmesh w hw f

/-- The complex Dirichlet form with the original native jumps. -/
def pauliComplexDirichletForm (hL : 5 ≤ L) (w γ : ℝ) (f : PauliClass L → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, ∑ a : SingleFaceLabel L,
    pauliGibbsWeight hL w x * rate hL w γ x a * ‖f (move hL a x) - f x‖ ^ 2

def pauliComplexTranslationForm (hL : 5 ≤ L) (w : ℝ) (σ : logicalKernel hL)
    (v : Syndrome (L := L) → ℝ) (f : PauliClass L → ℂ) : ℝ :=
  ∑ x, pauliGibbsWeight hL w x * v (syndrome hL x) * ‖f x - f (x + σ.val)‖ ^ 2

private theorem norm_sub_sq_complex (z t : ℂ) :
    ‖z - t‖ ^ 2 = (z.re - t.re) ^ 2 + (z.im - t.im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

theorem pauliComplexDirichletForm_eq (hL : 5 ≤ L) (w γ : ℝ) (f : PauliClass L → ℂ) :
    pauliComplexDirichletForm hL w γ f =
      pauliDirichletForm hL w γ (fun x => (f x).re) + pauliDirichletForm hL w γ (fun x => (f x).im) := by
  simp only [pauliComplexDirichletForm, pauliDirichletForm, norm_sub_sq_complex,
    mul_add, Finset.sum_add_distrib]

private theorem pauliComplexTranslationForm_eq (hL : 5 ≤ L) (w : ℝ) (σ : logicalKernel hL)
    (v : Syndrome (L := L) → ℝ) (f : PauliClass L → ℂ) :
    pauliComplexTranslationForm hL w σ v f =
      pauliTranslationForm hL w σ v (fun x => (f x).re) +
        pauliTranslationForm hL w σ v (fun x => (f x).im) := by
  simp only [pauliComplexTranslationForm, pauliTranslationForm, norm_sub_sq_complex, mul_add, Finset.sum_add_distrib]

/-- The first conclusion of the orbit-integrated potential lemma, for complex functions. -/
theorem pauliComplexDirichletForm_ge_physicalAveragedSlabPotential
    (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r)
    (hmesh : 6 * r < L) (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (f : PauliClass L → ℂ) :
    filmGamma L k r w γ / 4 *
      (∑ j, pauliComplexTranslationForm hL w (logicalMembraneBasis hL j)
        (physicalAveragedSlabPotential hL hk hsize r hr hmesh w j) f) ≤ pauliComplexDirichletForm hL w γ f := by
  simp only [pauliComplexDirichletForm_eq, pauliComplexTranslationForm_eq, Finset.sum_add_distrib, mul_add]
  exact add_le_add
    (pauliDirichletForm_ge_physicalAveragedSlabPotential hL hk hsize r hr hmesh w γ hw hγ _)
    (pauliDirichletForm_ge_physicalAveragedSlabPotential hL hk hsize r hr hmesh w γ hw hγ _)

/-- The twisted inequality for a complex function in a logical character space. -/
theorem pauliComplexDirichletForm_ge_physicalTwistedPotential
    (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r)
    (hmesh : 6 * r < L) (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (f : PauliClass L → ℂ)
    (sign : SlabDirection → ℂ) (hsign : ∀ j, sign j = 1 ∨ sign j = -1)
    (hf : ∀ j x, f (x + (logicalMembraneBasis hL j).val) = sign j * f x) :
    filmGamma L k r w γ *
      (∑ j ∈ Finset.univ.filter (fun j => sign j = -1), ∑ x,
        pauliGibbsWeight hL w x * physicalAveragedSlabPotential hL hk hsize r hr hmesh w j (syndrome hL x) *
          ‖f x‖ ^ 2) ≤ pauliComplexDirichletForm hL w γ f := by
  let v := physicalAveragedSlabPotential hL hk hsize r hr hmesh w
  let F (j : SlabDirection) := ∑ x, pauliGibbsWeight hL w x * v j (syndrome hL x) * ‖f x‖ ^ 2
  have hs (j : SlabDirection) :
      pauliComplexTranslationForm hL w (logicalMembraneBasis hL j) (v j) f =
        if sign j = -1 then 4 * F j else 0 := by
    rcases hsign j with hp | hn
    · have hne : sign j ≠ -1 := fun hn => (by norm_num : (1 : ℂ) ≠ -1) (hp.symm.trans hn)
      rw [ite_eq_right hne]
      simp [pauliComplexTranslationForm, hf, hp]
    · rw [ite_eq_left hn]
      unfold pauliComplexTranslationForm F
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [hf, hn, neg_one_mul, sub_neg_eq_add, ← two_mul, norm_mul]
      norm_num
      ring
  have h := pauliComplexDirichletForm_ge_physicalAveragedSlabPotential hL hk hsize r hr hmesh w γ hw hγ f
  change filmGamma L k r w γ / 4 * (∑ j, pauliComplexTranslationForm hL w (logicalMembraneBasis hL j) (v j) f) ≤ _ at h
  simp only [hs, ← Finset.sum_filter, ← Finset.mul_sum] at h
  change filmGamma L k r w γ * (∑ j ∈ Finset.univ.filter (fun j => sign j = -1), F j) ≤ _
  convert h using 1
  ring

/-- The probability of failure for the original graph event after adjoining
Bernoulli edges to the internal defects. -/
def physicalSlabBadMass (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ)
    (j : SlabDirection) (B : SlabBlock L k) (s : Syndrome (L := L)) : ℝ :=
  ∑ η : Finset (SlabInternalEdge k j B),
    if ¬ physicalSlabGraphGood hL j B hk hsize r hr hmesh (internalDefects k j B s ∪ η)
      then bernoulliMass (Real.exp (-w)) η else 0

theorem physicalSlabPotential_eq_one_sub_badMass (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ)
    (j : SlabDirection) (B : SlabBlock L k) (s : Syndrome (L := L)) :
    physicalSlabPotential hL hk hsize r hr hmesh w j B s =
      1 - physicalSlabBadMass hL hk hsize r hr hmesh w j B s := by
  let u := Real.exp (-w)
  have hmass : (∑ η : Finset (SlabInternalEdge k j B), bernoulliMass u η) = 1 := by
    simp [bernoulliMass, sum_selected]
  unfold physicalSlabPotential slabSyndromeGoodMass physicalSlabBadMass
  rw [← hmass, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro η _
  have heg := physicalSlabGood_iff_graphGood hL j B hk hsize r hr hmesh (internalDefects k j B s ∪ η)
  by_cases hg : physicalSlabGraphGood hL j B hk hsize r hr hmesh (internalDefects k j B s ∪ η) <;>
    simp [heg, hg, u]

/-- The normalized average agrees with the manuscript's definition v = 1 - β. -/
theorem physicalAveragedSlabPotential_eq_one_sub_mean_badMass (hL : 5 ≤ L)
    (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (w : ℝ)
    (j : SlabDirection) (s : Syndrome (L := L)) :
    physicalAveragedSlabPotential hL hk hsize r hr hmesh w j s =
      1 - (((L / k : ℕ) : ℝ) ^ 2)⁻¹ * ∑ B, physicalSlabBadMass hL hk hsize r hr hmesh w j B s := by
  have hq : 0 < L / k := Nat.div_pos (by omega) hk
  let Q := ((L / k : ℕ) : ℝ) ^ 2
  have hQ : Q ≠ 0 := by
    have hq' : 0 < ((L / k : ℕ) : ℝ) := by exact_mod_cast hq
    unfold Q
    positivity
  change Q⁻¹ * (∑ B, physicalSlabPotential hL hk hsize r hr hmesh w j B s) = _
  simp only [physicalSlabPotential_eq_one_sub_badMass, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, slabBlock_card, nsmul_eq_mul, mul_one, Nat.cast_pow]
  change Q⁻¹ * (Q - _) = 1 - Q⁻¹ * _
  rw [mul_sub, inv_mul_cancel₀ hQ]

/-- The second conclusion of Appendix V for a multiplicative logical character. -/
theorem pauliComplexDirichletForm_ge_physicalCharacterPotential
    (hL : 5 ≤ L) (hk : 0 < k) (hsize : k < L) (r : ℕ) (hr : 0 < r)
    (hmesh : 6 * r < L) (w γ : ℝ) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (f : PauliClass L → ℂ)
    (χ : logicalKernel hL → ℂ) (hχ₀ : χ 0 = 1) (hχ : ∀ a b, χ (a + b) = χ a * χ b)
    (hf : ∀ x a, f (x + a.val) = χ a * f x) :
    filmGamma L k r w γ *
      (∑ j ∈ Finset.univ.filter (fun j => χ (logicalMembraneBasis hL j) = -1), ∑ x,
        pauliGibbsWeight hL w x * physicalAveragedSlabPotential hL hk hsize r hr hmesh w j (syndrome hL x) *
          ‖f x‖ ^ 2) ≤ pauliComplexDirichletForm hL w γ f := by
  apply pauliComplexDirichletForm_ge_physicalTwistedPotential hL hk hsize r hr hmesh w γ hw hγ f
    (fun j => χ (logicalMembraneBasis hL j)) _ (fun j x => hf x (logicalMembraneBasis hL j))
  intro j
  apply mul_self_eq_one_iff.mp
  rw [← hχ, ZModModule.add_self, hχ₀]

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.PauliSlabIntegratedPotential

-- P1 SOURCE PaperA.PauliSlabLocalForm block
/-
module

public import PaperA.PauliSlabScanCoordinates
public import PaperA.PairSurvivalRates

/-! The native heat-bath form and the defective local comparison on a
physical slab orbit. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK.Slab
open PaperA.PauliQuotient PaperA.ThermalDynamics PaperA.LocalAgreement
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabGibbs PaperA.PauliSlabPotential PaperA.PauliSlabFilling
open PaperA.PauliGibbs PaperA.PauliSlabReindex PaperA.SlabNetworkFilms

variable {L k : ℕ} [NeZero L]

private theorem inv_exp_neg_four (w : ℝ) : (Real.exp (-w) ^ 4)⁻¹ = Real.exp (4 * w) := by
  rw [← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  norm_num

/-- Every original physical face update has acceptance rate at least
1 / (1 + u⁻⁴), where u = exp(-w). -/
theorem physicalRate_one_ge (hL : 5 ≤ L) (w : ℝ) (hw : 0 ≤ w)
    (x : PauliClass L) (a : SingleFaceLabel L) :
    (1 + (Real.exp (-w) ^ 4)⁻¹)⁻¹ ≤ rate hL w 1 x a := by
  rw [inv_exp_neg_four, rate, nativeHeatBath_eq_localRate]
  simpa only [one_mul, PairChainSurvival.gw, one_div] using
    PairChainSurvival.heatBathRate_ge w 1 hw zero_le_one (localCount hL a (syndrome hL x))

def slabConditionalGibbs (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (base : PauliClass L) (x : SlabOrbitPoint hL k j B base) : ℝ :=
  pauliGibbsWeight hL w x.val / (∑ y ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w y)

theorem slabConditionalGibbs_nonneg (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (base : PauliClass L) (x : SlabOrbitPoint hL k j B base) :
    0 ≤ slabConditionalGibbs hL j B w base x := by
  unfold slabConditionalGibbs
  exact div_nonneg (pauliGibbsWeight_pos hL w x.val).le
    (Finset.sum_nonneg fun y _ => (pauliGibbsWeight_pos hL w y).le)

variable {Y : Type*} [SeminormedAddCommGroup Y]

def slabOrbitJumpSum (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (base : PauliClass L) (f : PauliClass L → Y) : ℝ :=
  ∑ x : SlabOrbitPoint hL k j B base, ∑ a ∈ slabLabels hL k j B,
    slabConditionalGibbs hL j B w base x * ‖f (move hL a x.val) - f x.val‖ ^ 2

/-- The orbit-conditioned, rate-one Dirichlet form, with one summand per
directed physical label and the conventional factor of one half. -/
def slabOrbitHeatBathForm (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (base : PauliClass L) (f : PauliClass L → Y) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : SlabOrbitPoint hL k j B base, ∑ a ∈ slabLabels hL k j B,
    slabConditionalGibbs hL j B w base x * rate hL w 1 x.val a * ‖f (move hL a x.val) - f x.val‖ ^ 2

theorem slabOrbitJumpSum_le_heatBathForm (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (hw : 0 ≤ w) (base : PauliClass L) (f : PauliClass L → Y) :
    slabOrbitJumpSum hL j B w base f ≤
      2 * (1 + (Real.exp (-w) ^ 4)⁻¹) * slabOrbitHeatBathForm hL j B w base f := by
  let D := 1 + (Real.exp (-w) ^ 4)⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  let μ := slabConditionalGibbs hL j B w base
  let diff (x : SlabOrbitPoint hL k j B base) (a : SingleFaceLabel L) :=
    ‖f (move hL a x.val) - f x.val‖ ^ 2
  let weighted (x : SlabOrbitPoint hL k j B base) (a : SingleFaceLabel L) :=
    μ x * rate hL w 1 x.val a * diff x a
  change (∑ x, ∑ a ∈ slabLabels hL k j B, μ x * diff x a) ≤
    2 * D * ((1 / 2 : ℝ) * ∑ x, ∑ a ∈ slabLabels hL k j B, weighted x a)
  calc
    _ ≤ D * ∑ x, ∑ a ∈ slabLabels hL k j B, weighted x a := by
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro a _
      have hR : 1 ≤ D * rate hL w 1 x.val a := by
        calc
          1 = D * D⁻¹ := (mul_inv_cancel₀ hD.ne').symm
          _ ≤ D * rate hL w 1 x.val a :=
            mul_le_mul_of_nonneg_left (physicalRate_one_ge hL w hw x.val a) hD.le
      have hnonneg : 0 ≤ μ x * diff x a :=
        mul_nonneg (slabConditionalGibbs_nonneg hL j B w base x) (sq_nonneg _)
      calc
        _ ≤ (D * rate hL w 1 x.val a) * (μ x * diff x a) :=
          le_mul_of_one_le_left hnonneg hR
        _ = _ := by unfold weighted; ring
    _ = _ := by ring

def slabOrbitShiftNormSq (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (base σ : PauliClass L) (f : PauliClass L → Y) : ℝ :=
  ∑ x : SlabOrbitPoint hL k j B base,
    slabConditionalGibbs hL j B w base x * ‖f (x.val + σ) - f x.val‖ ^ 2

def slabBadRemainder (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (base σ : PauliClass L) (G : Finset (SlabInternalEdge k j B) → Prop)
    (f : PauliClass L → Y) : ℝ :=
  ∑ x : SlabOrbitPoint hL k j B base, ∑ ω : Finset (SlabInternalEdge k j B), if ¬ G ω then
    slabAuxiliaryJoint hL k j B w base x ω * ‖f (x.val + σ) - f x.val‖ ^ 2 else 0

/-- The good-event contribution is the full Gibbs squared difference
minus exactly the complementary joint mass contribution. -/
theorem slabGoodShift_eq_sub_badRemainder (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (base σ : PauliClass L) (G : Finset (SlabInternalEdge k j B) → Prop)
    (f : PauliClass L → Y) :
    (∑ x : SlabOrbitPoint hL k j B base, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
        slabAuxiliaryJoint hL k j B w base x ω * ‖f (x.val + σ) - f x.val‖ ^ 2 else 0) =
      slabOrbitShiftNormSq hL j B w base σ f - slabBadRemainder hL j B w base σ G f := by
  unfold slabOrbitShiftNormSq slabBadRemainder
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hμ : (∑ ω : Finset (SlabInternalEdge k j B), slabAuxiliaryJoint hL k j B w base x ω) =
      slabConditionalGibbs hL j B w base x := slabAuxiliaryJoint_firstMarginal hL k j B w base x
  rw [← hμ, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : G ω <;> simp [h]

def filmPathScale (L k r : ℕ) (w : ℝ) : ℝ :=
  (((L / r) ^ 2 * (6 * k ^ 2 * (3 * r + 1) ^ 2) : ℕ) : ℝ) *
    (25 * (Real.exp (-w) ^ (8 * k ^ 2 * (3 * r + 1)))⁻¹)

def filmKappa (L k r : ℕ) (w : ℝ) : ℝ :=
  2 / (filmPathScale L k r w * (1 + (Real.exp (-w) ^ 4)⁻¹))

omit [NeZero L] in
theorem filmPathScale_pos (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (hk : 0 < k)
    (w : ℝ) : 0 < filmPathScale L k r w := by
  have hdiv : 0 < L / r := Nat.div_pos (by omega) hr
  unfold filmPathScale
  positivity

omit [NeZero L] in
theorem filmKappa_mul_le_heatBathForm (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (hk : 0 < k)
    (w good jump heat : ℝ) (hpath : good ≤ filmPathScale L k r w * jump)
    (hheat : jump ≤ 2 * (1 + (Real.exp (-w) ^ 4)⁻¹) * heat) :
    filmKappa L k r w / 4 * good ≤ heat := by
  let C := filmPathScale L k r w
  let D := 1 + (Real.exp (-w) ^ 4)⁻¹
  have hC : 0 < C := filmPathScale_pos r hr hmesh hk w
  have hD : 0 < D := by dsimp [D]; positivity
  have hdenom : 0 < 2 * (C * D) := by positivity
  have hc : good / (2 * (C * D)) ≤ heat := by
    apply (div_le_iff₀ hdenom).mpr
    calc
      good ≤ C * jump := hpath
      _ ≤ C * (2 * D * heat) := mul_le_mul_of_nonneg_left hheat hC.le
      _ = _ := by ring
  have hκ : filmKappa L k r w / 4 = (2 * (C * D))⁻¹ := by
    change 2 / (C * D) / 4 = (2 * (C * D))⁻¹
    field_simp [hC.ne', hD.ne']
    ring
  rw [hκ, mul_comm, ← div_eq_mul_inv]
  exact hc

/-- Convert the weighted path comparison to the exact defective heat-bath
form, with the coefficient κ / 4. -/
theorem slabOrbitLocalForm_of_weightedPaths (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (hk : 0 < k)
    (w : ℝ) (hw : 0 ≤ w) (base σ : PauliClass L) (G : Finset (SlabInternalEdge k j B) → Prop)
    (f : PauliClass L → Y)
    (hpath : (∑ x : SlabOrbitPoint hL k j B base, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
      slabAuxiliaryJoint hL k j B w base x ω * ‖f (x.val + σ) - f x.val‖ ^ 2 else 0) ≤
      filmPathScale L k r w * slabOrbitJumpSum hL j B w base f) :
    filmKappa L k r w / 4 *
        (slabOrbitShiftNormSq hL j B w base σ f - slabBadRemainder hL j B w base σ G f) ≤
      slabOrbitHeatBathForm hL j B w base f := by
  rw [slabGoodShift_eq_sub_badRemainder] at hpath
  exact filmKappa_mul_le_heatBathForm r hr hmesh hk w _ _ _ hpath
    (slabOrbitJumpSum_le_heatBathForm hL j B w hw base f)

/-- The defective local form on the actual physical orbit, under the
compatibility and boundary conditions for the chosen scan films. -/
theorem physicalFilmScan_localForm [Fintype (Word L 4)]
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (base : PauliClass L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (T : Fin 2 → Arc L)
    (hT : ∀ a, (T a).width + 1 = k) (tie : Word L 4 ↪ ℕ)
    (films : Finset (SlabInternalEdge k j B) → CoarseVertex (L / r) → SlabChain L)
    (G : Finset (SlabInternalEdge k j B) → Prop) (root : Chain (Word L 2))
    (hpatch : ∀ c z, insideWord ((ScanMesh.atSpacing L r hr hmesh).patch T c) z →
      insideProduct (slabProduct j B hk hsize) z)
    (hfilm : ∀ ω c, films ω c ∈ localChains ((ScanMesh.atSpacing L r hr hmesh).patch T c) 2)
    (hbd : ∀ ω, G ω → ∀ c, (↑(d 4 (films ω c)).support : Set (Word L 4)) ⊆ edgeFieldWords hL j B ω)
    (hfilmsum : ∀ ω, G ω → (∑ c, films ω c) = sweep (0 : Fin L) L (sweep 0 L root))
    (w : ℝ) (hw : 0 ≤ w) (f : PauliClass L → Y) :
    let σ := quotientTranslationMap hL j B hk hsize
      (slabScanMove j B hk hsize (sweep (0 : Fin L) L (sweep 0 L root)))
    filmKappa L k r w / 4 *
        (slabOrbitShiftNormSq hL j B w base σ f - slabBadRemainder hL j B w base σ G f) ≤
      slabOrbitHeatBathForm hL j B w base f := by
  dsimp only
  apply slabOrbitLocalForm_of_weightedPaths hL j B r hr hmesh hk w hw base _ G f
  exact physicalFilmScan_weightedPaths_le hL j B hk hsize base r hr hmesh T hT tie
    films G root hpatch hfilm hbd hfilmsum w hw f

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.PauliSlabLocalForm

-- P1 SOURCE PaperA.PauliSlabOrbit block
/-
module

public import PaperA.PauliSlabGibbs

/-! The physical slab orbit is a translate of the image of its face chains
in the ambient Pauli quotient. Its internal syndrome is an affine boundary. -/

@[expose] public section
namespace PaperA.PauliSlabOrbit
noncomputable section

open scoped Classical
open PaperA.Cubical PaperA.ThermalFrame PaperA.ThermalDynamics PaperA.NativeChecks
open PaperA.PauliQuotient PaperA.PauliSlabPotential PaperA.PauliSlabGibbs PaperA.LocalAgreement

variable {L : ℕ} [NeZero L]

/-- The native face chain before quotienting by the stabilizer boundaries. -/
def labelChain (hL : 5 ≤ L) (a : SingleFaceLabel L) : TwoChain L × TwoChain L :=
  match a.kind with
  | .z => (faceChain hL ⟨a.face, a.legal⟩, 0)
  | .x => (0, faceChain hL ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩))

/-- The ambient two-chain subspace generated by the selected slab faces. -/
def slabFaceChainSpace (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection) (B : SlabBlock L k) :
    Submodule (ZMod 2) (TwoChain L × TwoChain L) :=
  Submodule.span (ZMod 2) (labelChain hL '' (slabLabels hL k j B : Set (SingleFaceLabel L)))

def slabTranslations (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection) (B : SlabBlock L k) :
    Submodule (ZMod 2) (PauliClass L) :=
  Submodule.span (ZMod 2) (labelClass hL '' (slabLabels hL k j B : Set (SingleFaceLabel L)))

/-- Restriction of the physical Pauli quotient map to the slab face chains. -/
def slabChainQuotientMap (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection) (B : SlabBlock L k) :
    slabFaceChainSpace hL k j B →ₗ[ZMod 2] PauliClass L :=
  ((cubeBoundaries L).mkQ.prodMap (cubeBoundaries L).mkQ).domRestrict (slabFaceChainSpace hL k j B)

private theorem quotient_labelChain (hL : 5 ≤ L) (a : SingleFaceLabel L) :
    ((cubeBoundaries L).mkQ.prodMap (cubeBoundaries L).mkQ) (labelChain hL a) = labelClass hL a := by
  cases hk : a.kind <;> simp [labelChain, labelClass, hk, sectorClass]

theorem slabChainQuotientMap_range (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) :
    LinearMap.range (slabChainQuotientMap hL k j B) = slabTranslations hL k j B := by
  unfold slabChainQuotientMap slabFaceChainSpace slabTranslations
  rw [LinearMap.range_domRestrict, Submodule.map_span, Set.image_image]
  congr 1
  exact Set.image_congr fun a _ => quotient_labelChain hL a

/-- The kernel consists exactly of slab chains which are ambient cube boundaries. -/
theorem mem_slabChainQuotientMap_ker (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) (c : slabFaceChainSpace hL k j B) :
    c ∈ LinearMap.ker (slabChainQuotientMap hL k j B) ↔
      c.val ∈ (cubeBoundaries L).prod (cubeBoundaries L) := by
  change ((cubeBoundaries L).mkQ c.val.1, (cubeBoundaries L).mkQ c.val.2) = (0, 0) ↔
    c.val.1 ∈ cubeBoundaries L ∧ c.val.2 ∈ cubeBoundaries L
  simp [Submodule.Quotient.mk_eq_zero]

/-- The slab face chains modulo the kernel map isomorphically to the orbit translations. -/
def slabChainQuotientEquiv (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection) (B : SlabBlock L k) :
    ((slabFaceChainSpace hL k j B : Type) ⧸ LinearMap.ker (slabChainQuotientMap hL k j B)) ≃ₗ[ZMod 2]
      slabTranslations hL k j B := by
  let e := (slabChainQuotientMap hL k j B).quotKerEquivRange
  rw [slabChainQuotientMap_range] at e
  exact e

private theorem reachable_add_of_mem_translations (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) {q : PauliClass L} (hq : q ∈ slabTranslations hL k j B) :
    ∀ base x, SlabReachable hL k j B base x → SlabReachable hL k j B base (x + q) := by
  change q ∈ Submodule.span (ZMod 2) (labelClass hL '' (slabLabels hL k j B : Set (SingleFaceLabel L))) at hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨a, ha, rfl⟩ := hq
    exact fun _ _ hx => .step hx ha
  | zero =>
    intro _ _ hx
    simpa only [add_zero] using hx
  | add q r _ _ hq hr =>
    intro base x hx
    rw [← add_assoc]
    exact hr base _ (hq base x hx)
  | smul a q _ hq =>
    by_cases ha : a = 0
    · intro _ _ hx
      simpa only [ha, zero_smul, add_zero] using hx
    · simpa only [zmod_two_eq_one_of_ne_zero a ha, one_smul] using hq

/-- Reachability by the native face jumps agrees in both directions with
translation by the span of their quotient classes. -/
theorem mem_slabOrbit_iff_sub_mem_translations (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) (base x : PauliClass L) :
    x ∈ slabOrbit hL k j B base ↔ x - base ∈ slabTranslations hL k j B := by
  constructor
  · intro hx
    have h := (Finset.mem_filter.mp hx).2
    clear hx
    induction h with
    | base => simpa only [sub_self] using (slabTranslations hL k j B).zero_mem
    | step hx ha ih =>
      have ha' : labelClass hL _ ∈ slabTranslations hL k j B := Submodule.subset_span ⟨_, ha, rfl⟩
      rw [move, add_sub_right_comm]
      exact (slabTranslations hL k j B).add_mem ih ha'
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hx := reachable_add_of_mem_translations hL k j B h base base .base
    simpa only [add_sub_cancel] using hx

/-- The internal syndrome, represented by the native edge chains in both sectors. -/
def slabSyndrome (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection) (B : SlabBlock L k)
    (x : PauliClass L) : EC L × EC L :=
  let s := (syndrome hL x).val
  (s.1.filter (fun e => Sum.inl e ∈ slabChecks k j B),
    s.2.filter (fun e => Sum.inr e ∈ slabChecks k j B))

/-- The occupied edges of the restricted syndrome give the weight in the
conditional Gibbs formula. -/
theorem slabBoltzmannWeight_eq_slabSyndrome (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) (w : ℝ) (x : PauliClass L) :
    slabBoltzmannWeight hL k j B w x =
      Real.exp (-w) ^ ((slabSyndrome hL k j B x).1.support.card +
        (slabSyndrome hL k j B x).2.support.card) := by
  have hs : (slabSyndrome hL k j B x).1.support.disjSum (slabSyndrome hL k j B x).2.support =
      syndromeChecks (syndrome hL x) ∩ slabChecks k j B := by
    ext c
    cases c <;> simp [slabSyndrome, syndromeChecks, Finsupp.support_filter]
  rw [slabBoltzmannWeight, ← hs, Finset.card_disjSum]

private theorem slabSyndrome_add (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) (x q : PauliClass L) :
    slabSyndrome hL k j B (x + q) = slabSyndrome hL k j B x + slabSyndrome hL k j B q := by
  simp [slabSyndrome, syndrome, map_add, Finsupp.filter_add]

private theorem slabSyndrome_eq_of_mem_translations (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) {q : PauliClass L} (hq : q ∈ slabTranslations hL k j B) :
    slabSyndrome hL k j B q = (syndrome hL q).val := by
  have ho : q ∈ slabOrbit hL k j B 0 :=
    (mem_slabOrbit_iff_sub_mem_translations hL k j B 0 q).2 (by simpa only [sub_zero] using hq)
  have he := slabOrbit_exteriorChecks_eq hL k j B 0 ho
  have hz : syndromeChecks (syndrome hL (0 : PauliClass L)) = ∅ := by
    simp [syndromeChecks, syndrome]
  rw [hz, Finset.empty_sdiff] at he
  have hs : syndromeChecks (syndrome hL q) ⊆ slabChecks k j B := by
    intro c hc
    by_contra hn
    have hm := Finset.mem_sdiff.mpr ⟨hc, hn⟩
    rw [he] at hm
    exact Finset.notMem_empty _ hm
  unfold slabSyndrome
  apply Prod.ext
  · apply (Finsupp.filter_eq_self_iff _ _).2
    intro e he
    exact hs (Finset.inl_mem_disjSum.mpr (Finsupp.mem_support_iff.mpr he))
  · apply (Finsupp.filter_eq_self_iff _ _).2
    intro e he
    exact hs (Finset.inr_mem_disjSum.mpr (Finsupp.mem_support_iff.mpr he))

/-- On the orbit, the internal background is translated by the boundary of
the native slab face chain, with addition over the two-element field. -/
theorem slabSyndrome_add_translation (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (B : SlabBlock L k) (base : PauliClass L) (c : slabFaceChainSpace hL k j B) :
    slabSyndrome hL k j B (base + slabChainQuotientMap hL k j B c) =
      slabSyndrome hL k j B base +
        (boundaryOnTwoChains c.val.1, boundaryOnTwoChains c.val.2) := by
  have hq : slabChainQuotientMap hL k j B c ∈ slabTranslations hL k j B := by
    rw [← slabChainQuotientMap_range hL k j B]
    exact LinearMap.mem_range_self _ _
  rw [slabSyndrome_add, slabSyndrome_eq_of_mem_translations hL k j B hq]
  rfl

end
end PaperA.PauliSlabOrbit
-/
-- P1 END PaperA.PauliSlabOrbit

-- P1 SOURCE PaperA.PauliSlabOrbitForm block
/-
module

public import PaperA.PauliSlabLocalForm

/-! Average the conditional slab form using the original Gibbs orbit masses
and identify the good field probability conditioned on a syndrome. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped BigOperators Classical
open PaperA.FK PaperA.FK.Slab PaperA.PauliSlabAuxiliary PaperA.PauliSlabGibbs
open PaperA.PauliSlabOrbit PaperA.PauliSlabPotential PaperA.PauliQuotient
open PaperA.PauliGibbs PaperA.PauliKilledReduction PaperA.ThermalDynamics PaperA.LogicalFiber
open PaperA.ThermalFrame

variable {L k : ℕ} [NeZero L]

/-- Probability of the chosen event after adding independent Bernoulli
edges to the actual internal defect support. -/
def slabSyndromeGoodMass (j : SlabDirection) (B : SlabBlock L k) (w : ℝ)
    (G : Finset (SlabInternalEdge k j B) → Prop) (s : Syndrome (L := L)) : ℝ :=
  ∑ η : Finset (SlabInternalEdge k j B),
    if G (internalDefects k j B s ∪ η) then bernoulliMass (Real.exp (-w)) η else 0

/-- Integrate an arbitrary event against the pushforward of the Bernoulli field. -/
theorem sum_good_unionMass {E : Type*} [Fintype E] (G : Finset E → Prop)
    (u : ℝ) (s : Finset E) :
    (∑ ω : Finset E, if G ω then bernoulliUnionMass u s ω else 0) =
      ∑ η : Finset E, if G (s ∪ η) then bernoulliMass u η else 0 := by
  calc
    _ = ∑ ω : Finset E, ∑ η : Finset E,
        if s ∪ η = ω then if G ω then bernoulliMass u η else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hg : G ω <;> simp [bernoulliUnionMass, hg]
    _ = ∑ η : Finset E, ∑ ω : Finset E,
        if s ∪ η = ω then if G ω then bernoulliMass u η else 0 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro η _
      rw [Finset.sum_eq_single (s ∪ η)]
      · simp
      · intro ω _ hne
        simp [Ne.symm hne]
      · simp

theorem slabGoodShift_eq_syndromeGoodMass {Y : Type*} [SeminormedAddCommGroup Y]
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (w : ℝ) (base σ : PauliClass L)
    (G : Finset (SlabInternalEdge k j B) → Prop) (f : PauliClass L → Y) :
    (∑ x : SlabOrbitPoint hL k j B base, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
      slabAuxiliaryJoint hL k j B w base x ω * ‖f (x.val + σ) - f x.val‖ ^ 2 else 0) =
      ∑ x : SlabOrbitPoint hL k j B base, slabConditionalGibbs hL j B w base x *
        slabSyndromeGoodMass j B w G (syndrome hL x.val) * ‖f (x.val + σ) - f x.val‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro x _
  have hpoint (ω : Finset (SlabInternalEdge k j B)) :
      (if G ω then slabAuxiliaryJoint hL k j B w base x ω * ‖f (x.val + σ) - f x.val‖ ^ 2 else 0) =
        slabConditionalGibbs hL j B w base x *
          (if G ω then bernoulliUnionMass (Real.exp (-w)) (internalDefects k j B (syndrome hL x.val)) ω
            else 0) * ‖f (x.val + σ) - f x.val‖ ^ 2 := by
    rw [slabAuxiliaryJoint_eq_conditional_mul_unionMass]
    by_cases h : G ω <;> simp [h, slabConditionalGibbs]
  simp only [hpoint, ← Finset.sum_mul, ← Finset.mul_sum, sum_good_unionMass, slabSyndromeGoodMass]
  have hdec : (fun a b : SlabInternalEdge k j B => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (SlabInternalEdge k j B)) := Subsingleton.elim _ _
  rw [hdec]

private theorem slabOrbit_mass_pos (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (base : PauliClass L) :
    0 < ∑ x ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w x := by
  have hb : base ∈ slabOrbit hL k j B base := by
    rw [mem_slabOrbit_iff_sub_mem_translations, sub_self]
    exact Submodule.zero_mem _
  exact Finset.sum_pos (fun x _ => pauliGibbsWeight_pos hL w x) ⟨base, hb⟩

private theorem sum_slabOrbit_conditional (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (w : ℝ) (base : PauliClass L) (F : PauliClass L → ℝ) :
    (∑ x ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w x) *
        ∑ x : SlabOrbitPoint hL k j B base, slabConditionalGibbs hL j B w base x * F x.val =
      ∑ x ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w x * F x := by
  let Z := ∑ x ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w x
  have hZ : Z ≠ 0 := (slabOrbit_mass_pos hL j B w base).ne'
  rw [Finset.mul_sum]
  have h (x : SlabOrbitPoint hL k j B base) :
      Z * (slabConditionalGibbs hL j B w base x * F x.val) = pauliGibbsWeight hL w x.val * F x.val := by
    change Z * (pauliGibbsWeight hL w x.val / Z * F x.val) = _
    field_simp
  calc
    _ = ∑ x : SlabOrbitPoint hL k j B base, pauliGibbsWeight hL w x.val * F x.val :=
      Finset.sum_congr rfl fun x _ => h x
    _ = _ := (Finset.sum_subtype (p := fun y => y ∈ slabOrbit hL k j B base)
      (F := inferInstanceAs (Fintype (SlabOrbitPoint hL k j B base))) (slabOrbit hL k j B base)
      (fun _ => Iff.rfl) (fun x => pauliGibbsWeight hL w x * F x)).symm

/-- An orbitwise bound for every base gives the corresponding bound with
the global, unconditioned Gibbs weight. -/
private theorem sum_le_of_slabOrbit_le (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (F H : PauliClass L → ℝ)
    (h : ∀ base : PauliClass L, (∑ x ∈ slabOrbit hL k j B base, F x) ≤ ∑ x ∈ slabOrbit hL k j B base, H x) :
    ∑ x, F x ≤ ∑ x, H x := by
  let S := slabTranslations hL k j B
  let Q := PauliClass L ⧸ S
  let q := S.mkQ
  let : Fintype Q := Fintype.ofSurjective q S.mkQ_surjective
  let base (a : Q) : PauliClass L := Classical.choose (S.mkQ_surjective a)
  have he (a : Q) : q (base a) = a := Classical.choose_spec (S.mkQ_surjective a)
  have hfilter (a : Q) : Finset.univ.filter (fun x => q x = a) = slabOrbit hL k j B (base a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_slabOrbit_iff_sub_mem_translations hL k j B (base a) x]
    have hq : q x = a ↔ q (x - base a) = 0 := by
      rw [map_sub, he a, sub_eq_zero]
    rw [hq]
    change x - base a ∈ LinearMap.ker S.mkQ ↔ _
    rw [S.ker_mkQ]
  rw [← Finset.sum_fiberwise Finset.univ q F, ← Finset.sum_fiberwise Finset.univ q H]
  exact Finset.sum_le_sum fun a _ => by rw [hfilter]; exact h (base a)


/-- Averaging a uniform orbitwise estimate gives the same bound under the
original stationary law. -/
theorem pauliStationary_expectation_le_of_slabOrbit (hL : 5 ≤ L)
    (j : SlabDirection) (B : SlabBlock L k) (w C : ℝ) (F : PauliClass L → ℝ)
    (h : ∀ base : PauliClass L, (∑ x : SlabOrbitPoint hL k j B base,
      slabConditionalGibbs hL j B w base x * F x.val) ≤ C) :
    (∑ x, pauliGibbsWeight hL w x * F x) ≤ C := by
  calc
    _ ≤ ∑ x, pauliGibbsWeight hL w x * C := by
      apply sum_le_of_slabOrbit_le hL j B
      intro base
      rw [← sum_slabOrbit_conditional hL j B w base F, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (h base) (slabOrbit_mass_pos hL j B w base).le
    _ = C := by rw [← Finset.sum_mul, pauliGibbsWeight_sum, one_mul]

/-- Integrate the defective form over all actual orbits in one slab. -/
theorem restrictedPauliDirichletForm_ge_slabSyndromeGoodMass (hL : 5 ≤ L)
    (j : SlabDirection) (B : SlabBlock L k) (w γ κ : ℝ) (hγ : 0 ≤ γ)
    (σ : logicalKernel hL) (G : Finset (SlabInternalEdge k j B) → Prop) (f : PauliClass L → ℝ)
    (hlocal : ∀ base, κ / 4 *
        (slabOrbitShiftNormSq hL j B w base σ.val f - slabBadRemainder hL j B w base σ.val G f) ≤
          slabOrbitHeatBathForm hL j B w base f) :
    γ * κ / 4 * pauliTranslationForm hL w σ (slabSyndromeGoodMass j B w G) f ≤
      restrictedPauliDirichletForm hL w γ (slabLabels hL k j B) f := by
  let A (x : PauliClass L) :=
    slabSyndromeGoodMass j B w G (syndrome hL x) * ‖f (x + σ.val) - f x‖ ^ 2
  let BRate (x : PauliClass L) :=
    ∑ a ∈ slabLabels hL k j B, rate hL w 1 x a * ‖f (move hL a x) - f x‖ ^ 2
  let ν := pauliGibbsWeight hL w
  have horbit (base : PauliClass L) :
      κ / 4 * (∑ x ∈ slabOrbit hL k j B base, ν x * A x) ≤
      (1 / 2 : ℝ) * (∑ x ∈ slabOrbit hL k j B base, ν x * BRate x) := by
    let Z := ∑ x ∈ slabOrbit hL k j B base, ν x
    have h := mul_le_mul_of_nonneg_left (hlocal base) (slabOrbit_mass_pos hL j B w base).le
    rw [← slabGoodShift_eq_sub_badRemainder, slabGoodShift_eq_syndromeGoodMass] at h
    have hA : (∑ x : SlabOrbitPoint hL k j B base, slabConditionalGibbs hL j B w base x *
          slabSyndromeGoodMass j B w G (syndrome hL x.val) * ‖f (x.val + σ.val) - f x.val‖ ^ 2) =
        ∑ x : SlabOrbitPoint hL k j B base, slabConditionalGibbs hL j B w base x * A x.val := by
      simp only [A, mul_assoc]
    have hBR : slabOrbitHeatBathForm hL j B w base f =
        (1 / 2 : ℝ) * ∑ x : SlabOrbitPoint hL k j B base, slabConditionalGibbs hL j B w base x * BRate x.val := by
      simp only [slabOrbitHeatBathForm, BRate, Finset.mul_sum, mul_assoc]
    rw [hA, hBR, mul_left_comm Z, mul_left_comm Z, sum_slabOrbit_conditional,
      sum_slabOrbit_conditional] at h
    exact h
  have hsum : (∑ x : PauliClass L, κ / 4 * (ν x * A x)) ≤
      ∑ x : PauliClass L, (1 / 2 : ℝ) * (ν x * BRate x) := by
    apply sum_le_of_slabOrbit_le hL j B
    intro base
    simpa only [← Finset.mul_sum] using horbit base
  have hform := mul_le_mul_of_nonneg_left hsum hγ
  simp only [← Finset.mul_sum] at hform
  have hshift : pauliTranslationForm hL w σ (slabSyndromeGoodMass j B w G) f = ∑ x, ν x * A x := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [A, Real.norm_eq_abs, sq_abs]
    ring
  have hheat : restrictedPauliDirichletForm hL w γ (slabLabels hL k j B) f =
      γ * ((1 / 2 : ℝ) * ∑ x, ν x * BRate x) := by
    rw [restrictedPauliDirichletForm, mul_left_comm γ]
    congr 1
    simp only [BRate, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro a _
    simp only [ν, rate, Real.norm_eq_abs, sq_abs, div_eq_mul_inv]
    ring
  rw [hshift, hheat]
  convert hform using 1
  ring

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.PauliSlabOrbitForm

-- P1 SOURCE PaperA.PauliSlabPotential block
/-
module

public import PaperA.LogicalSignDecomposition
public import Mathlib.Data.Finset.Sort

/-! Pack the physical face labels into transverse slabs and sum the local
comparisons using the original global Dirichlet form. -/

@[expose] public section
namespace PaperA.PauliSlabPotential
noncomputable section

open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalDynamics PaperA.ThermalFrame
open PaperA.PauliQuotient PaperA.PauliGibbs PaperA.PauliFiberDecay
open PaperA.PauliKilledReduction PaperA.LogicalSignDecomposition

variable {L : ℕ} [NeZero L]

abbrev SlabDirection := MembraneDirection ⊕ MembraneDirection
abbrev SlabBlock (L k : ℕ) := Fin 2 → Fin (L / k)

theorem slabBlock_card (L k : ℕ) : Fintype.card (SlabBlock L k) = (L / k) ^ 2 := by
  simp [SlabBlock, Fintype.card_pi]

def slabKind : SlabDirection → PauliKind := Sum.elim (fun _ => .z) (fun _ => .x)

def tangentDirection : SlabDirection → MembraneDirection := Sum.elim id id

/-- The two axes in the complement of the tangent plane. -/
def transverseAxis (I : MembraneDirection) (i : Fin 2) : Axis :=
  ((I.valᶜ : Finset Axis).orderIsoOfFin (by
    rw [Finset.card_compl, I.property]
    decide) i).val

/-- The geometry uses the same face coordinate convention as the quotient increment. -/
def labelSectorFace (hL : 5 ≤ L) (a : SingleFaceLabel L) : Face (Fin L) :=
  match a.kind with
  | .z => a.face
  | .x => ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩).val

def inBlock (k : ℕ) (b : Fin (L / k)) (x : Fin L) : Prop :=
  b.val * k ≤ x.val ∧ x.val < (b.val + 1) * k

/-- Original couplings whose sector face lies in the product slab. -/
def slabLabels (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection) (B : SlabBlock L k) :
    Finset (SingleFaceLabel L) :=
  Finset.univ.filter fun a =>
    a.kind = slabKind j ∧ ∀ i : Fin 2,
      let p := (labelSectorFace hL a).shape (transverseAxis (tangentDirection j) i)
      inBlock k (B i) p.1 ∧ inBlock k (B i) p.2

omit [NeZero L] in
private theorem block_eq_of_mem (k : ℕ) {b c : Fin (L / k)} {x : Fin L}
    (hb : inBlock k b x) (hc : inBlock k c x) : b = c := by
  apply Fin.ext
  rcases lt_trichotomy b.val c.val with h | h | h
  · have hm := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
    exact False.elim (not_le_of_gt hb.2 (hm.trans hc.1))
  · exact h
  · have hm := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
    exact False.elim ((not_le_of_gt hc.2) (hm.trans hb.1))

/-- A fixed label occurs in at most one block for any fixed direction. -/
theorem slabBlock_eq_of_label_mem (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    {a : SingleFaceLabel L} {B C : SlabBlock L k}
    (hB : a ∈ slabLabels hL k j B) (hC : a ∈ slabLabels hL k j C) : B = C := by
  funext i
  exact block_eq_of_mem k
    ((Finset.mem_filter.mp hB).2.2 i).1 ((Finset.mem_filter.mp hC).2.2 i).1

private def containingBlocks (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (a : SingleFaceLabel L) : Finset (SlabBlock L k) :=
  Finset.univ.filter fun B => a ∈ slabLabels hL k j B

private theorem containingBlocks_card_le (hL : 5 ≤ L) (k : ℕ) (j : SlabDirection)
    (a : SingleFaceLabel L) :
    (containingBlocks hL k j a).card ≤ if a.kind = slabKind j then 1 else 0 := by
  by_cases h : a.kind = slabKind j
  · rw [ite_eq_left h, Finset.card_le_one]
    exact fun _ hB _ hC => slabBlock_eq_of_label_mem hL k j
      (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hC).2
  · rw [ite_eq_right h, Nat.le_zero, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro B hB
    exact h (Finset.mem_filter.mp (Finset.mem_filter.mp hB).2).2.1

/-- A physical coupling has multiplicity at most six in the entire packing. -/
theorem slabLabelMultiplicity_le (hL : 5 ≤ L) (k : ℕ) (a : SingleFaceLabel L) :
    (∑ j : SlabDirection, ((Finset.univ : Finset (SlabBlock L k)).filter
      fun B => a ∈ slabLabels hL k j B).card) ≤ 6 := by
  change (∑ j, (containingBlocks hL k j a).card) ≤ 6
  calc
    _ ≤ ∑ j : SlabDirection, if a.kind = slabKind j then 1 else 0 :=
      Finset.sum_le_sum fun j _ => containingBlocks_card_le hL k j a
    _ = 6 := by
      cases a.kind <;> simp [slabKind, Fintype.sum_sum_type] <;> decide

/-- The Dirichlet form obtained by retaining a given set of native labels. -/
def restrictedPauliDirichletForm (hL : 5 ≤ L) (w γ : ℝ)
    (R : Finset (SingleFaceLabel L)) (f : PauliClass L → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, ∑ a ∈ R,
    pauliGibbsWeight hL w x * rate hL w γ x a * (f (move hL a x) - f x) ^ 2

/-- Slab energies charge the same original jump at most six times. -/
theorem sum_slabDirichletForm_le (hL : 5 ≤ L) (k : ℕ) (w γ : ℝ) (hγ : 0 ≤ γ)
    (f : PauliClass L → ℝ) :
    (∑ j : SlabDirection, ∑ B : SlabBlock L k,
      restrictedPauliDirichletForm hL w γ (slabLabels hL k j B) f) ≤
      6 * pauliDirichletForm hL w γ f := by
  let e (x : PauliClass L) (a : SingleFaceLabel L) :=
    pauliGibbsWeight hL w x * rate hL w γ x a * (f (move hL a x) - f x) ^ 2
  have he (x : PauliClass L) (a : SingleFaceLabel L) : 0 ≤ e x a := by
    have hr : 0 ≤ rate hL w γ x a := by unfold rate; positivity
    exact mul_nonneg (mul_nonneg (pauliGibbsWeight_pos hL w x).le hr) (sq_nonneg _)
  have hs (x : PauliClass L) :
      (∑ j : SlabDirection, ∑ B : SlabBlock L k, ∑ a ∈ slabLabels hL k j B, e x a) =
        ∑ a, (∑ j : SlabDirection, ((containingBlocks hL k j a).card : ℝ)) * e x a := by
    have hfilter (R : Finset (SingleFaceLabel L)) :
        (∑ a ∈ R, e x a) = ∑ a, if a ∈ R then e x a else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp only [hfilter]
    calc
      _ = ∑ j : SlabDirection, ∑ a, ∑ B : SlabBlock L k,
          if a ∈ slabLabels hL k j B then e x a else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ j : SlabDirection, ∑ B : SlabBlock L k,
          if a ∈ slabLabels hL k j B then e x a else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter]
        simp [containingBlocks, nsmul_eq_mul]
  change (∑ j : SlabDirection, ∑ B : SlabBlock L k,
    (1 / 2 : ℝ) * ∑ x, ∑ a ∈ slabLabels hL k j B, e x a) ≤
    6 * ((1 / 2 : ℝ) * ∑ x, ∑ a, e x a)
  simp only [← Finset.mul_sum]
  rw [← mul_left_comm (1 / 2 : ℝ) 6]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ = ∑ j : SlabDirection, ∑ x, ∑ B : SlabBlock L k, ∑ a ∈ slabLabels hL k j B, e x a :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ j : SlabDirection, ∑ B : SlabBlock L k, ∑ a ∈ slabLabels hL k j B, e x a :=
      Finset.sum_comm
    _ ≤ _ := by
      simp only [hs, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_right _ (he x a)
      exact_mod_cast slabLabelMultiplicity_le hL k a

/-- The average of the slab network-existence weights in one direction. -/
def averagedSlabPotential (k : ℕ)
    (good : SlabDirection → SlabBlock L k → Syndrome (L := L) → ℝ)
    (j : SlabDirection) (s : Syndrome (L := L)) : ℝ :=
  (((L / k : ℕ) : ℝ) ^ 2)⁻¹ * ∑ B, good j B s

theorem averagedSlabPotential_nonneg (k : ℕ)
    (good : SlabDirection → SlabBlock L k → Syndrome (L := L) → ℝ)
    (hgood : ∀ j B s, 0 ≤ good j B s) (j : SlabDirection) (s : Syndrome (L := L)) :
    0 ≤ averagedSlabPotential k good j s := by
  unfold averagedSlabPotential
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun B _ => hgood j B s)

private theorem sum_slabTranslationForm (hL : 5 ≤ L) (k : ℕ) (hq : 0 < L / k) (w : ℝ)
    (good : SlabDirection → SlabBlock L k → Syndrome (L := L) → ℝ)
    (j : SlabDirection) (f : PauliClass L → ℝ) :
    (∑ B, pauliTranslationForm hL w (logicalMembraneBasis hL j) (good j B) f) =
      ((L / k : ℕ) : ℝ) ^ 2 *
        pauliTranslationForm hL w (logicalMembraneBasis hL j) (averagedSlabPotential k good j) f := by
  let D := ((L / k : ℕ) : ℝ) ^ 2
  have hD : D ≠ 0 := by
    have hq' : 0 < ((L / k : ℕ) : ℝ) := by exact_mod_cast hq
    dsimp [D]
    positivity
  unfold pauliTranslationForm
  rw [Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let ν := pauliGibbsWeight hL w x
  let d := (f x - f (x + (logicalMembraneBasis hL j).val)) ^ 2
  change (∑ B, ν * good j B (syndrome hL x) * d) =
    D * (ν * (D⁻¹ * ∑ B, good j B (syndrome hL x)) * d)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  field_simp

/-- The weighted potential comparison from the per-slab inequalities.
The local inequalities are stated with the actual retained labels and Gibbs weights. -/
theorem pauliDirichletForm_ge_averagedSlabPotential (hL : 5 ≤ L)
    (k : ℕ) (hq : 0 < L / k) (w γ κ : ℝ) (hγ : 0 ≤ γ)
    (good : SlabDirection → SlabBlock L k → Syndrome (L := L) → ℝ)
    (f : PauliClass L → ℝ)
    (hlocal : ∀ j B, γ * κ / 4 *
        pauliTranslationForm hL w (logicalMembraneBasis hL j) (good j B) f ≤
        restrictedPauliDirichletForm hL w γ (slabLabels hL k j B) f) :
    (γ * κ * ((L / k : ℕ) : ℝ) ^ 2 / 6) / 4 *
      (∑ j, pauliTranslationForm hL w (logicalMembraneBasis hL j)
        (averagedSlabPotential k good j) f) ≤ pauliDirichletForm hL w γ f := by
  have hsum : (∑ j : SlabDirection, ∑ B : SlabBlock L k, γ * κ / 4 *
      pauliTranslationForm hL w (logicalMembraneBasis hL j) (good j B) f) ≤
        6 * pauliDirichletForm hL w γ f :=
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun B _ => hlocal j B).trans
      (sum_slabDirichletForm_le hL k w γ hγ f)
  have hform j := sum_slabTranslationForm hL k hq w good j f
  simp only [← Finset.mul_sum, hform] at hsum
  apply (mul_le_mul_iff_right₀ (by norm_num : 0 < (6 : ℝ))).1
  convert hsum using 1
  ring

end
end PaperA.PauliSlabPotential
-/
-- P1 END PaperA.PauliSlabPotential

-- P1 SOURCE PaperA.PauliSlabScanCoordinates block
/-
module

public import PaperA.ScanPathComparison

/-! Interpret the cubical scan in the physical slab's face quotient and
internal syndrome coordinates. -/

@[expose] public section
namespace PaperA.PauliSlabScan

noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.FK PaperA.FK.Slab
open PaperA.PauliSlabAuxiliary PaperA.PauliSlabReindex PaperA.PauliSlabFKLaw
open PaperA.PauliSlabPotential PaperA.PauliSlabGibbs PaperA.PauliSlabFilling
open PaperA.PauliGibbs
open PaperA.PauliQuotient PaperA.ThermalDynamics PaperA.PauliSlabOrbit
open PaperA.SlabNetworkFilms

variable {L k : ℕ} [NeZero L]

/-- Encode each actual internal check by its cubical edge. -/
def physicalEdgeCode (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) :
    SlabInternalEdge k j B ↪ Word L 4 where
  toFun := edgeWord
  inj' := by
    intro e f hef
    by_contra hne
    let s (g : SlabInternalEdge k j B) : Bit := if g = e then 1 else 0
    have he := edgeEncoding_read hL j B s e
    have hf := edgeEncoding_read hL j B s f
    rw [hef, hf] at he
    simp [s, Ne.symm hne] at he

def slabFaceProjection (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    SlabChain L →ₗ[ZMod 2] SlabFaceChains j B hk hsize :=
  (push id (fun z => insideProduct (slabProduct j B hk hsize) z ∧ degree z = 2)).codRestrict _
    (fun c _ hz => (push_origin id _ c hz).1)

/-- Move in the local quotient by the degree-two part of a word chain in the slab. -/
def slabScanMove (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :
    SlabChain L →ₗ[ZMod 2] slabFaceQuotient j B hk hsize :=
  (slabCubeBoundaries j B hk hsize).mkQ.comp (slabFaceProjection j B hk hsize)

theorem slabScanMove_eq_mkQ (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    {c : SlabChain L} (hc : c ∈ SlabFaceChains j B hk hsize) :
    slabScanMove j B hk hsize c = (slabCubeBoundaries j B hk hsize).mkQ ⟨c, hc⟩ := by
  apply congrArg (slabCubeBoundaries j B hk hsize).mkQ
  apply Subtype.ext
  exact push_fixed id _ c (fun _ _ => rfl) (fun z hz => hc hz)

/-- An out-of-slab word or a word of the wrong degree contributes zero. -/
theorem slabScanMove_atom_eq_zero (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (z : Word L 4)
    (hz : ¬ (insideProduct (slabProduct j B hk hsize) z ∧ degree z = 2)) :
    slabScanMove j B hk hsize (atom z) = 0 := by
  have h : slabFaceProjection j B hk hsize (atom z) = 0 := by
    apply Subtype.ext
    change push id (fun w => insideProduct (slabProduct j B hk hsize) w ∧ degree w = 2)
      (Finsupp.single z 1) = 0
    rw [push_single]
    exact ite_eq_right hz
  simp only [slabScanMove, LinearMap.comp_apply, h, map_zero]

omit [NeZero L] in
private theorem slabAtom_mem (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) {z : Word L 4}
    (hz : insideProduct (slabProduct j B hk hsize) z ∧ degree z = 2) :
    atom z ∈ SlabFaceChains j B hk hsize := by
  intro v hv
  exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hv)) ▸ hz

def slabScanSupport (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k)
    (hsize : k < L) (base : PauliClass L) (a : slabFaceQuotient j B hk hsize) :
    Finset (SlabInternalEdge k j B) :=
  affineSlabSupport j B hk hsize (internalBits hL j B base) a

theorem slabScanSupport_eq_internalDefects (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (base : PauliClass L) (a : slabFaceQuotient j B hk hsize) :
    slabScanSupport hL j B hk hsize base a =
      internalDefects k j B (syndrome hL (quotientOrbitEquiv hL j B hk hsize base a).val) := by
  rw [slabScanSupport, affineSlabSupport,
    ← internalBits_quotientOrbitEquiv hL j B hk hsize base a, internalBits_support]

abbrev edgeFieldWords (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (ω : Finset (SlabInternalEdge k j B)) : Set (Word L 4) :=
  physicalEdgeCode hL j B '' (↑ω : Set (SlabInternalEdge k j B))

/-- If the initial syndrome and the increment's boundary are covered then
the translated syndrome is covered in that same edge field. -/
theorem affineSlabSupport_add_subset_of_boundary (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (b : Bits (SlabInternalEdge k j B)) (a : slabFaceQuotient j B hk hsize)
    (Ω : Finset (SlabInternalEdge k j B))
    {c : SlabChain L} (hc : c ∈ SlabFaceChains j B hk hsize)
    (hstart : affineSlabSupport j B hk hsize b a ⊆ Ω)
    (hbd : ∀ e : SlabInternalEdge k j B, (d 4 c) (edgeWord e) ≠ 0 → e ∈ Ω) :
    affineSlabSupport j B hk hsize b (a + slabScanMove j B hk hsize c) ⊆ Ω := by
  intro e he
  by_contra hn
  have hbase : (b + graphBoundary j B hk hsize a) e = 0 := by
    by_contra hnbase
    exact hn (hstart (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnbase⟩))
  have hzero : (d 4 c) (edgeWord e) = 0 := by
    by_contra h
    exact hn (hbd e h)
  have hnonzero :
      (b + graphBoundary j B hk hsize (a + slabScanMove j B hk hsize c)) e ≠ 0 :=
    (Finset.mem_filter.mp he).2
  apply hnonzero
  rw [map_add, ← add_assoc, slabScanMove_eq_mkQ j B hk hsize hc, graphBoundary_mkQ]
  change (b + graphBoundary j B hk hsize a) e + (d 4 c) (edgeWord e) = 0
  rw [hbase, hzero, add_zero]

theorem slabScanSupport_add_subset_of_boundary (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (base : PauliClass L) (a : slabFaceQuotient j B hk hsize)
    (Ω : Finset (SlabInternalEdge k j B))
    {c : SlabChain L} (hc : c ∈ SlabFaceChains j B hk hsize)
    (hstart : slabScanSupport hL j B hk hsize base a ⊆ Ω)
    (hbd : ∀ e : SlabInternalEdge k j B, (d 4 c) (edgeWord e) ≠ 0 → e ∈ Ω) :
    slabScanSupport hL j B hk hsize base (a + slabScanMove j B hk hsize c) ⊆ Ω :=
  affineSlabSupport_add_subset_of_boundary j B hk hsize (internalBits hL j B base) a Ω hc hstart hbd

/-- A local boundary supported by the old edges and the strip can only
change syndrome bits in that same opened field. -/
theorem slabScanSupport_add_subset (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (base : PauliClass L) (a : slabFaceQuotient j B hk hsize)
    (ω : Finset (SlabInternalEdge k j B)) (P : Fin 4 → Arc L) (i : Word L 4)
    {c : SlabChain L} (hc : c ∈ SlabFaceChains j B hk hsize)
    (hstart : slabScanSupport hL j B hk hsize base a ⊆ ω)
    (hbd : (↑(d 4 c).support : Set (Word L 4)) ⊆
      edgeFieldWords hL j B ω ∪ scanStrip P 0 (scanAnchor P 0 i)) :
    slabScanSupport hL j B hk hsize base (a + slabScanMove j B hk hsize c) ⊆
      ω ∪ fieldStrip (physicalEdgeCode hL j B) P i := by
  apply slabScanSupport_add_subset_of_boundary hL j B hk hsize base a _ hc
    (hstart.trans Finset.subset_union_left)
  intro e he
  rcases hbd (Finsupp.mem_support_iff.mpr he) with hω | hD
  · obtain ⟨e', he', heq⟩ := hω
    have heq' : e' = e := (physicalEdgeCode hL j B).injective heq
    exact Finset.mem_union_left _ (heq' ▸ he')
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)

omit [NeZero L] in
private theorem atom_moves_sum {A : Type*} [AddMonoid A] (move : SlabChain L →+ A)
    (l : List (Word L 4)) :
    (l.map (fun v => move (atom v))).sum = move (l.map atom).sum := by
  rw [map_list_sum, List.map_map]
  rfl

omit [NeZero L] in
/-- The completed increment is the image of the sum of the completed film chains. -/
theorem completedFilmMoves_eq_sum {A : Type*} {n : ℕ} [AddMonoid A]
    (patch : CoarseVertex n → Fin 4 → Arc L) (tie : Word L 4 ↪ ℕ)
    (films : CoarseVertex n → SlabChain L) (move : SlabChain L →+ A) (v : CoarseVertex n) :
    completedFilmMoves patch tie films (fun w => move (atom w)) v =
      move ((((orderedCells n).take ((orderedCells n).idxOf v)).map films).sum) := by
  unfold completedFilmMoves ScanStep.completedMoves
  rw [atom_moves_sum]
  congr 1
  generalize (orderedCells n).take ((orderedCells n).idxOf v) = before
  induction before with
  | nil => rfl
  | cons c before ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, filmWord_sum, ih]
    rfl

/-- Express both endpoints of a sorted film step by cubical chains and
bound the boundary of each chain in the scan coordinates. -/
theorem filmStep_chain_spec {A E : Type*} [AddMonoid A]
    (r k : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (T : Fin 2 → Arc L)
    (hT : ∀ a, (T a).width + 1 = k) (tie : Word L 4 ↪ ℕ)
    (films : Finset E → CoarseVertex (L / r) → SlabChain L)
    (s : ScanStep A (fun ω c => filmWord ((ScanMesh.atSpacing L r hr hmesh).patch T c) tie (films ω c)))
    (openEdges : Set (Word L 4)) (S : Submodule (ZMod 2) (SlabChain L))
    (hlocal : ∀ c, localChains ((ScanMesh.atSpacing L r hr hmesh).patch T c) 2 ≤ S)
    (hfilm : ∀ c, films s.old c ∈ localChains ((ScanMesh.atSpacing L r hr hmesh).patch T c) 2)
    (hbd : ∀ c, (↑(d 4 (films s.old c)).support : Set (Word L 4)) ⊆ openEdges)
    (move : SlabChain L →+ A) :
    let m := ScanMesh.atSpacing L r hr hmesh
    let step (w : Word L 4) := move (atom w)
    let y := s.departure (fun ω => completedFilmMoves (m.patch T) tie (films ω) step) step
    let opened := openEdges ∪ scanStrip (m.patch T s.cell) 0 (scanAnchor (m.patch T s.cell) 0 s.label)
    ∃ c₀ c₁ : SlabChain L,
      c₀ ∈ S ∧ c₁ ∈ S ∧ (↑(d 4 c₀).support : Set (Word L 4)) ⊆ opened ∧
        (↑(d 4 c₁).support : Set (Word L 4)) ⊆ opened ∧ y = s.start + move c₀ ∧
        y + step s.label = s.start + move c₁ := by
  let m := ScanMesh.atSpacing L r hr hmesh
  let patch := m.patch T
  let l := filmWord (patch s.cell) tie (films s.old s.cell)
  let P (t : ℕ) := ((l.take t).map atom).sum
  let cells := orderedCells (L / r)
  let finished := (cells.take (cells.idxOf s.cell)).map (films s.old)
  have hfinished : finished.sum ∈ S := by
    apply list_sum_mem
    intro g hg
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
    exact hlocal c (hfilm c)
  have hfinishedBd : d 4 finished.sum ∈ Finsupp.supported (ZMod 2) (ZMod 2) openEdges := by
    rw [map_list_sum]
    apply list_sum_mem
    intro e he
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
    exact hbd c
  have hprefix (q : ℕ) : P q ∈ S := by
    apply list_sum_mem
    intro g hg
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
    have hv' := (mem_filmWord (patch s.cell) tie (films s.old s.cell) v).mp
      (List.mem_of_mem_take hv)
    obtain ⟨hi, hd⟩ := hfilm _ hv'
    exact hlocal _ (hd ▸ atom_mem hi)
  have hstrip := filmWord_twoLayerScan (patch s.cell) tie (films s.old s.cell) openEdges s.position
    (hfilm s.cell) (hbd s.cell) r k (ScanMesh.atSpacing_enlarged_width_lt L r hr hmesh s.cell.2)
    (hT 0) (hT 1)
  let opened := openEdges ∪ scanStrip (patch s.cell) 0 (scanAnchor (patch s.cell) 0 s.label)
  have hcover (q : ℕ) (hP : (↑(d 4 (P q)).support : Set (Word L 4)) ⊆ opened) :
      (↑(d 4 (finished.sum + P q)).support : Set (Word L 4)) ⊆ opened := by
    rw [map_add]
    intro e he
    rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h
    · exact Or.inl (hfinishedBd h)
    · exact hP h
  have hdep : s.departure
      (fun ω' => completedFilmMoves patch tie (films ω') (fun w => move (atom w)))
      (fun w => move (atom w)) = s.start + move (finished.sum + P s.position.val) := by
    unfold ScanStep.departure
    have hc : completedFilmMoves patch tie (films s.old) (fun w => move (atom w)) s.cell =
        move finished.sum := completedFilmMoves_eq_sum patch tie (films s.old) move s.cell
    have hp : ((l.take s.position.val).map (fun w => move (atom w))).sum = move (P s.position.val) :=
      atom_moves_sum move (l.take s.position.val)
    change s.start + (completedFilmMoves patch tie (films s.old) (fun w => move (atom w)) s.cell +
      ((l.take s.position.val).map (fun w => move (atom w))).sum) = _
    rw [hc, hp, map_add]
  have hnext : P (s.position.val + 1) = P s.position.val + atom s.label := by
    unfold P
    rw [List.take_succ_eq_append_getElem (show s.position.val < l.length from s.position.isLt),
      List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl
  dsimp only
  refine ⟨finished.sum + P s.position.val, finished.sum + P (s.position.val + 1),
    S.add_mem hfinished (hprefix _), S.add_mem hfinished (hprefix _), ?_, ?_, hdep, ?_⟩
  · exact hcover _ (by simpa only [opened, P, l, ScanStep.label, patch, m, Set.Finite.coe_toFinset]
      using hstrip.2.1)
  · exact hcover _ (by simpa only [opened, P, l, ScanStep.label, patch, m, Set.Finite.coe_toFinset]
      using hstrip.2.2)
  · change s.departure
        (fun ω' => completedFilmMoves patch tie (films ω') (fun w => move (atom w)))
        (fun w => move (atom w)) + move (atom s.label) = _
    rw [hdep]
    simp only [hnext, map_add, add_assoc]

/-- In the actual slab's syndrome coordinates, the opened strip covers both
endpoints of a sorted film step. The film patches must lie in the slab. -/
theorem filmStep_slabScanSupport_subset (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (base : PauliClass L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (T : Fin 2 → Arc L)
    (hT : ∀ a, (T a).width + 1 = k) (tie : Word L 4 ↪ ℕ)
    (films : Finset (SlabInternalEdge k j B) → CoarseVertex (L / r) → SlabChain L)
    (s : ScanStep (slabFaceQuotient j B hk hsize) (fun ω c =>
      filmWord ((ScanMesh.atSpacing L r hr hmesh).patch T c) tie (films ω c)))
    (hpatch : ∀ c z, insideWord ((ScanMesh.atSpacing L r hr hmesh).patch T c) z →
      insideProduct (slabProduct j B hk hsize) z)
    (hfilm : ∀ c, films s.old c ∈ localChains ((ScanMesh.atSpacing L r hr hmesh).patch T c) 2)
    (hbd : ∀ c, (↑(d 4 (films s.old c)).support : Set (Word L 4)) ⊆ edgeFieldWords hL j B s.old)
    (hstart : slabScanSupport hL j B hk hsize base s.start ⊆ s.old) :
    let m := ScanMesh.atSpacing L r hr hmesh
    let move := slabScanMove j B hk hsize
    let step (w : Word L 4) := move (atom w)
    let y := s.departure (fun ω => completedFilmMoves (m.patch T) tie (films ω) step) step
    let opened := s.old ∪ fieldStrip (physicalEdgeCode hL j B) (m.patch T s.cell) s.label
    slabScanSupport hL j B hk hsize base y ⊆ opened ∧
      slabScanSupport hL j B hk hsize base (y + step s.label) ⊆ opened := by
  let m := ScanMesh.atSpacing L r hr hmesh
  let patch := m.patch T
  have hlocal (c : CoarseVertex (L / r)) :
      localChains (patch c) 2 ≤ SlabFaceChains j B hk hsize := by
    intro f hf w hw
    exact ⟨hpatch c w (hf hw).1, (hf hw).2⟩
  obtain ⟨c₀, c₁, hm₀, hm₁, hb₀, hb₁, hd₀, hd₁⟩ :=
    filmStep_chain_spec r k hr hmesh T hT tie films s (edgeFieldWords hL j B s.old)
      (SlabFaceChains j B hk hsize) hlocal hfilm hbd (slabScanMove j B hk hsize).toAddMonoidHom
  let step (w : Word L 4) := slabScanMove j B hk hsize (atom w)
  let y := s.departure (fun ω => completedFilmMoves patch tie (films ω) step) step
  change y = s.start + slabScanMove j B hk hsize c₀ at hd₀
  change y + step s.label = s.start + slabScanMove j B hk hsize c₁ at hd₁
  change slabScanSupport hL j B hk hsize base y ⊆ _ ∧
    slabScanSupport hL j B hk hsize base (y + step s.label) ⊆ _
  constructor
  · rw [hd₀]
    exact slabScanSupport_add_subset hL j B hk hsize base s.start s.old (patch s.cell) s.label
      hm₀ hstart hb₀
  · rw [hd₁]
    exact slabScanSupport_add_subset hL j B hk hsize base s.start s.old (patch s.cell) s.label
      hm₁ hstart hb₁

abbrev SlabFaceWord (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L) :=
  {w : Word L 4 // insideProduct (slabProduct j B hk hsize) w ∧ degree w = 2}

theorem labelSectorFace_legal (hL : 5 ≤ L) (a : SingleFaceLabel L) :
    legalFace (labelSectorFace hL a) := by
  cases h : a.kind with
  | z => simpa only [labelSectorFace, h] using a.legal
  | x => simpa only [labelSectorFace, h] using
      ((dualToPhysicalFace hL).symm ⟨a.face, a.legal⟩).property

def slabLabelWord (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (a : ↥(slabLabels hL k j B)) : SlabFaceWord j B hk hsize := by
  let p := labelSectorFace hL a.val
  have hp := labelSectorFace_legal hL a.val
  have hin : shapeInSlab k j B p.shape := (Finset.mem_filter.mp a.property).2.2
  have hdeg : degree (faceKey p) = 2 := by
    have hc := (faceChain hL ⟨p, hp⟩).property
    apply hc
    change faceKey p ∈ (atom (faceKey p)).support
    simp [atom]
  exact ⟨faceKey p, (insideProduct_faceKey_iff hL j B hk hsize hp).mpr hin, hdeg⟩

private theorem label_eq_of_sameKind_sectorFace (hL : 5 ≤ L) {a b : SingleFaceLabel L}
    (hk : a.kind = b.kind) (hf : labelSectorFace hL a = labelSectorFace hL b) : a = b := by
  rcases a with ⟨ka, pa, ha⟩
  rcases b with ⟨kb, pb, hb⟩
  change ka = kb at hk
  subst kb
  cases ka with
  | z =>
    change pa = pb at hf
    subst pb
    rfl
  | x =>
    have hsub : (dualToPhysicalFace hL).symm ⟨pa, ha⟩ =
        (dualToPhysicalFace hL).symm ⟨pb, hb⟩ := Subtype.ext hf
    have he := congrArg Subtype.val ((dualToPhysicalFace hL).symm.injective hsub)
    cases he
    rfl

/-- Local degree-two words are in bijection with the original physical
labels of the selected slab and sector. -/
def slabLabelWordEquiv (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) :
    ↥(slabLabels hL k j B) ≃ SlabFaceWord j B hk hsize :=
  Equiv.ofBijective (slabLabelWord hL j B hk hsize) (by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply label_eq_of_sameKind_sectorFace hL
      · exact ((Finset.mem_filter.mp a.property).2.1).trans ((Finset.mem_filter.mp b.property).2.1).symm
      · exact faceKey_injective hL (labelSectorFace_legal hL a.val) (labelSectorFace_legal hL b.val)
          (congrArg Subtype.val hab)
    · intro w
      obtain ⟨p, hp, hw⟩ := every_face hL w.val w.property.2
      have hshape := (insideProduct_faceKey_iff hL j B hk hsize hp).mp (hw.symm ▸ w.property.1)
      cases hj : slabKind j with
      | z =>
        let a : SingleFaceLabel L := ⟨.z, p, hp⟩
        have ha : a ∈ slabLabels hL k j B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm, hshape⟩
        exact ⟨⟨a, ha⟩, Subtype.ext hw⟩
      | x =>
        let physical := dualToPhysicalFace hL ⟨p, hp⟩
        let a : SingleFaceLabel L := ⟨.x, physical.val, physical.property⟩
        have hs : labelSectorFace hL a = p :=
          congrArg Subtype.val ((dualToPhysicalFace hL).symm_apply_apply ⟨p, hp⟩)
        have ha : a ∈ slabLabels hL k j B := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm, ?_⟩
          change shapeInSlab k j B (labelSectorFace hL a).shape
          rwa [hs]
        refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
        change faceKey (labelSectorFace hL a) = w.val
        rw [hs, hw])

theorem physical_move_of_slabLabelWord (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (a : ↥(slabLabels hL k j B)) :
    quotientTranslationMap hL j B hk hsize
        (slabScanMove j B hk hsize (atom (slabLabelWord hL j B hk hsize a).val)) =
      labelClass hL a.val := by
  let w := slabLabelWord hL j B hk hsize a
  have hw := slabAtom_mem j B hk hsize w.property
  change quotientTranslationMap hL j B hk hsize (slabScanMove j B hk hsize (atom w.val)) = _
  rw [slabScanMove_eq_mkQ j B hk hsize hw]
  change translationOnChains j B hk hsize ⟨atom w.val, hw⟩ = _
  have hsector := (Finset.mem_filter.mp a.property).2.1
  have he : w.val = faceKey (labelSectorFace hL a.val) := rfl
  have hplace : placeFaceChain j B hk hsize ⟨atom w.val, hw⟩ = labelChain hL a.val := by
    cases ha : a.val.kind <;>
      simp only [placeFaceChain, ← hsector, ha, LinearMap.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, labelChain, Prod.mk.injEq, true_and, and_true] <;>
      apply Subtype.ext
    · change atom w.val = atom (faceKey ((dualToPhysicalFace hL).symm ⟨a.val.face, a.val.legal⟩).val)
      simp only [he, labelSectorFace, ha]
    · change atom w.val = atom (faceKey a.val.face)
      simp only [he, labelSectorFace, ha]
  unfold translationOnChains
  rw [LinearMap.comp_apply, hplace]
  cases ha : a.val.kind <;> simp [labelChain, labelClass, ha, sectorClass]

/-- Reindex any sum supported on local degree-two words by the original face labels. -/
theorem sum_cubical_eq_sum_slabLabelWords {Y : Type*} [AddCommMonoid Y] [Fintype (Word L 4)]
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (energy : Word L 4 → Y)
    (hzero : ∀ w, ¬ (insideProduct (slabProduct j B hk hsize) w ∧ degree w = 2) → energy w = 0) :
    (∑ w, energy w) = ∑ a : ↥(slabLabels hL k j B), energy (slabLabelWord hL j B hk hsize a).val := by
  let good (w : Word L 4) := insideProduct (slabProduct j B hk hsize) w ∧ degree w = 2
  let active := Finset.univ.filter good
  let e := slabLabelWordEquiv hL j B hk hsize
  let enc : ↥(slabLabels hL k j B) ↪ Word L 4 :=
    ⟨fun a => (e a).val, fun _ _ he => e.injective (Subtype.ext he)⟩
  have himage : Finset.univ.map enc = active := by
    ext w
    constructor
    · intro hw
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e a).property⟩
    · intro hw
      have hg := (Finset.mem_filter.mp hw).2
      obtain ⟨a, ha⟩ := e.surjective (⟨w, hg⟩ : SlabFaceWord j B hk hsize)
      exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, congrArg Subtype.val ha⟩
  calc
    (∑ w, energy w) = ∑ w ∈ active, energy w := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      change energy w = if good w then energy w else 0
      by_cases hw : good w
      · rw [ite_eq_left hw]
      · rw [ite_eq_right hw]
        exact hzero w hw
    _ = _ := by
      rw [← himage, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro a _
      rfl

/-- The cubical sum equals the sum over original physical face labels.
The inactive words contribute zero and the active words are reindexed bijectively. -/
theorem sum_cubicalMoves_eq_sum_slabLabels {Y : Type*} [SeminormedAddCommGroup Y] [Fintype (Word L 4)]
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k) (hk : 0 < k) (hsize : k < L)
    (f : PauliClass L → Y) (x : PauliClass L) :
    (∑ w : Word L 4, ‖f (x + quotientTranslationMap hL j B hk hsize
        (slabScanMove j B hk hsize (atom w))) - f x‖ ^ 2) =
      ∑ a ∈ slabLabels hL k j B, ‖f (PauliQuotient.move hL a x) - f x‖ ^ 2 := by
  let energy (w : Word L 4) :=
    ‖f (x + quotientTranslationMap hL j B hk hsize (slabScanMove j B hk hsize (atom w))) - f x‖ ^ 2
  calc
    (∑ w, energy w) = ∑ a : ↥(slabLabels hL k j B), energy (slabLabelWord hL j B hk hsize a).val :=
      sum_cubical_eq_sum_slabLabelWords hL j B hk hsize energy (fun w h => by
        simp [energy, slabScanMove_atom_eq_zero j B hk hsize w h])
    _ = ∑ a : ↥(slabLabels hL k j B), ‖f (PauliQuotient.move hL a.val x) - f x‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      change ‖f (x + quotientTranslationMap hL j B hk hsize
        (slabScanMove j B hk hsize (atom (slabLabelWord hL j B hk hsize a).val))) - f x‖ ^ 2 = _
      rw [physical_move_of_slabLabelWord]
      rfl
    _ = _ := (Finset.sum_subtype (p := fun a => a ∈ slabLabels hL k j B) (slabLabels hL k j B)
      (fun _ => Iff.rfl) (fun a => ‖f (PauliQuotient.move hL a x) - f x‖ ^ 2)).symm

/-- The weighted path comparison with native slab labels and conditional
Gibbs weights, for films in scan patches contained in the physical slab. -/
theorem physicalFilmScan_weightedPaths_le {Y : Type*} [SeminormedAddCommGroup Y] [Fintype (Word L 4)]
    (hL : 5 ≤ L) (j : SlabDirection) (B : SlabBlock L k)
    (hk : 0 < k) (hsize : k < L) (base : PauliClass L)
    (r : ℕ) (hr : 0 < r) (hmesh : 6 * r < L) (T : Fin 2 → Arc L)
    (hT : ∀ a, (T a).width + 1 = k) (tie : Word L 4 ↪ ℕ)
    (films : Finset (SlabInternalEdge k j B) → CoarseVertex (L / r) → SlabChain L)
    (G : Finset (SlabInternalEdge k j B) → Prop) (root : Chain (Word L 2))
    (hpatch : ∀ c z, insideWord ((ScanMesh.atSpacing L r hr hmesh).patch T c) z →
      insideProduct (slabProduct j B hk hsize) z)
    (hfilm : ∀ ω c, films ω c ∈ localChains ((ScanMesh.atSpacing L r hr hmesh).patch T c) 2)
    (hbd : ∀ ω, G ω → ∀ c, (↑(d 4 (films ω c)).support : Set (Word L 4)) ⊆ edgeFieldWords hL j B ω)
    (hfilmsum : ∀ ω, G ω → (∑ c, films ω c) = sweep (0 : Fin L) L (sweep 0 L root))
    (w : ℝ) (hw : 0 ≤ w) (f : PauliClass L → Y) :
    let M := quotientTranslationMap hL j B hk hsize
    let σ := slabScanMove j B hk hsize (sweep (0 : Fin L) L (sweep 0 L root))
    let μ (x : SlabOrbitPoint hL k j B base) :=
      pauliGibbsWeight hL w x.val / (∑ y ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w y)
    let scale := (((L / r) ^ 2 * (6 * k ^ 2 * (3 * r + 1) ^ 2) : ℕ) : ℝ) *
      (25 * (Real.exp (-w) ^ (8 * k ^ 2 * (3 * r + 1)))⁻¹)
    (∑ x : SlabOrbitPoint hL k j B base, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
        slabAuxiliaryJoint hL k j B w base x ω * ‖f (x.val + M σ) - f x.val‖ ^ 2 else 0) ≤
      scale * ∑ x : SlabOrbitPoint hL k j B base, ∑ a ∈ slabLabels hL k j B,
        μ x * ‖f (PauliQuotient.move hL a x.val) - f x.val‖ ^ 2 := by
  let Q := quotientOrbitEquiv hL j B hk hsize base
  let M := quotientTranslationMap hL j B hk hsize
  let move := slabScanMove j B hk hsize
  let σ := move (sweep (0 : Fin L) L (sweep 0 L root))
  let S := slabScanSupport hL j B hk hsize base
  let μ (x : SlabOrbitPoint hL k j B base) :=
    pauliGibbsWeight hL w x.val / (∑ y ∈ slabOrbit hL k j B base, pauliGibbsWeight hL w y)
  let scale := (((L / r) ^ 2 * (6 * k ^ 2 * (3 * r + 1) ^ 2) : ℕ) : ℝ) *
    (25 * (Real.exp (-w) ^ (8 * k ^ 2 * (3 * r + 1)))⁻¹)
  have hword := filmScan_weightedPaths_le r k hr hmesh T hT (physicalEdgeCode hL j B) tie
    films hfilm (Real.exp (-w)) (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw))
    S G root hfilmsum move.toAddMonoidHom (fun s hg hs =>
      (filmStep_slabScanSupport_subset hL j B hk hsize base r hr hmesh T hT tie films s hpatch
        (hfilm s.old) (hbd s.old hg) hs).1) (fun a => f (Q a).val)
  have horbit := weightedPaths_to_slabOrbit hL j B hk hsize w base G σ
    (fun z => move (atom z)) scale f hword
  have hsum (x : SlabOrbitPoint hL k j B base) :
      (∑ z : Word L 4, μ x * ‖f (x.val + M (move (atom z))) - f x.val‖ ^ 2) =
        ∑ a ∈ slabLabels hL k j B, μ x * ‖f (PauliQuotient.move hL a x.val) - f x.val‖ ^ 2 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact congrArg (μ x * ·) (sum_cubicalMoves_eq_sum_slabLabels hL j B hk hsize f x.val)
  change (∑ x : SlabOrbitPoint hL k j B base, ∑ ω : Finset (SlabInternalEdge k j B), if G ω then
      slabAuxiliaryJoint hL k j B w base x ω * ‖f (x.val + M σ) - f x.val‖ ^ 2 else 0) ≤
    scale * ∑ x : SlabOrbitPoint hL k j B base, ∑ a ∈ slabLabels hL k j B,
      μ x * ‖f (PauliQuotient.move hL a x.val) - f x.val‖ ^ 2
  exact horbit.trans (le_of_eq (congrArg (scale * ·) (Finset.sum_congr rfl fun x _ => hsum x)))

end
end PaperA.PauliSlabScan
-/
-- P1 END PaperA.PauliSlabScanCoordinates
