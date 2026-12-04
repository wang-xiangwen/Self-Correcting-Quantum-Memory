module

public import PaperA.R1BFullAgreement
public import PaperA.RegionSafety

/-!
# Q.1 · Finite-region one-sided safety

Paper label: univ:region-safety.

Checked Lean declarations:
- `PaperA.RegionUpdate.finite_region_one_sided_safety_phase`
- `PaperA.RegionUpdate.region_intertwiner_of_singletonLaw`
- `PaperA.ThermalFrameBridge.canonicalR1BFullData_singletonLaw`

The following Lean source blocks belong to this result. The build restores each
block to its original module so that shared imports and private declarations
retain their original scope.
-/

-- P1 SOURCE PaperA.MeasurePrepare block
/-
module

public import PaperA.QuantumChannels

/-! Projective measurement and state preparation, with arbitrary finite
references and CPTP encoders and decoders. -/

@[expose] public section
namespace PaperA.MeasurePrepare
noncomputable section

open scoped BigOperators Classical ComplexOrder Kronecker Matrix
open Matrix PaperA.DiamondNorm PaperA.EntanglementWitness PaperA.QuantumChannels

variable {I J R ι : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype ι]

omit [Fintype J] [Fintype R] in
private theorem pureState_product (u : J → ℂ) (v : R → ℂ) :
    pureState u ⊗ₖ pureState v = pureState (productVector u v) := by
  ext i j
  change pureState u i.1 j.1 * pureState v i.2 j.2 = _
  simp only [pureState, Matrix.vecMulVec_apply,
    productVector, Pi.star_apply, star_mul]
  ring

omit [Fintype I] in
/-- A trace-one sum of positive product matrices is separable, including
branches of zero trace. -/
theorem separable_sum_kronecker (A : ι → Matrix J J ℂ) (B : ι → Matrix R R ℂ)
    (hA : ∀ s, (A s).PosSemidef) (hB : ∀ s, (B s).PosSemidef)
    (ht : Matrix.trace (∑ s, A s ⊗ₖ B s) = 1) : Separable (∑ s, A s ⊗ₖ B s) := by
  classical
  let p (x : ι × J × R) := (hA x.1).1.eigenvalues x.2.1 * (hB x.1).1.eigenvalues x.2.2
  let u (x : ι × J × R) (j : J) : ℂ := ((hA x.1).1.eigenvectorUnitary : Matrix J J ℂ) j x.2.1
  let v (x : ι × J × R) (r : R) : ℂ := ((hB x.1).1.eigenvectorUnitary : Matrix R R ℂ) r x.2.2
  have hu (x) : Normalized (u x) := eigenvector_normalized (hA x.1).1 x.2.1
  have hv (x) : Normalized (v x) := eigenvector_normalized (hB x.1).1 x.2.2
  have hs : (∑ s, A s ⊗ₖ B s) = ∑ x, (p x : ℂ) • pureState (productVector (u x) (v x)) := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    conv_lhs => rw [hermitian_sum_pure (hA s).1, hermitian_sum_pure (hB s).1]
    ext i j
    rw [Matrix.kroneckerMap_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [← pureState_product]
    change (↑((hA s).1.eigenvalues a) * pureState (u (s, a, b)) i.1 j.1) *
      (↑((hB s).1.eigenvalues b) * pureState (v (s, a, b)) i.2 j.2) =
      (p (s, a, b) : ℂ) * (pureState (u (s, a, b)) i.1 j.1 * pureState (v (s, a, b)) i.2 j.2)
    simp only [p, Complex.ofReal_mul]
    ring
  have hp : ∑ x, p x = 1 := by
    have h := congrArg Matrix.trace hs
    rw [ht, Matrix.trace_sum] at h
    simp only [Matrix.trace_smul, smul_eq_mul, pureState_trace _ (productVector_normalized _ _ (hu _) (hv _)),
      mul_one, ← Complex.ofReal_sum] at h
    exact_mod_cast h.symm
  let e := (Fintype.equivFin (ι × J × R)).symm
  refine ⟨_, fun a => p (e a), fun a => u (e a), fun a => v (e a), ?_, ?_,
    fun a => hu (e a), fun a => hv (e a), ?_⟩
  · intro a
    exact mul_nonneg ((hA _).eigenvalues_nonneg _) ((hB _).eigenvalues_nonneg _)
  · simpa only [e.sum_comp] using hp
  · exact hs.trans (e.sum_comp (fun x => (p x : ℂ) • pureState (productVector (u x) (v x)))).symm

/-- Measure the effects `P` and prepare `σ` using the outcome weights. -/
def measurePrepare (P : ι → Matrix I I ℂ) (σ : ι → Matrix J J ℂ) :
    Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ :=
  ∑ s, (Matrix.traceLinearMap I ℂ ℂ |>.comp (LinearMap.mulLeft ℂ (P s))).smulRight (σ s)

omit [Fintype J] in
theorem measurePrepare_apply (P : ι → Matrix I I ℂ) (σ : ι → Matrix J J ℂ)
    (X : Matrix I I ℂ) : measurePrepare P σ X = ∑ s, Matrix.trace (P s * X) • σ s := by
  simp [measurePrepare, LinearMap.sum_apply]

theorem measurePrepare_trace [DecidableEq I] (P : ι → Matrix I I ℂ) (σ : ι → Matrix J J ℂ)
    (hP : ∑ s, P s = 1) (hσ : ∀ s, Matrix.trace (σ s) = 1) (X : Matrix I I ℂ) :
    Matrix.trace (measurePrepare P σ X) = Matrix.trace X := by
  rw [measurePrepare_apply, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, hσ, mul_one]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hP, Matrix.one_mul]

private def referenceOutcome (P : Matrix I I ℂ) (Y : Matrix (I × R) (I × R) ℂ) :
    Matrix R R ℂ := Matrix.of fun r t => Matrix.trace (P * referenceBlock Y r t)

omit [Fintype J] [Fintype R] in
private theorem amplify_measurePrepare (P : ι → Matrix I I ℂ) (σ : ι → Matrix J J ℂ)
    (Y : Matrix (I × R) (I × R) ℂ) :
    amplify R (measurePrepare P σ) Y = ∑ s, σ s ⊗ₖ referenceOutcome (P s) Y := by
  ext i j
  change measurePrepare P σ (referenceBlock Y i.2 j.2) i.1 j.1 = _
  simp [measurePrepare_apply, referenceOutcome, Matrix.sum_apply, mul_comm]

private theorem referenceOutcome_posSemidef [DecidableEq R] (P : Matrix I I ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P) {Y : Matrix (I × R) (I × R) ℂ} (hY : Y.PosSemidef) :
    (referenceOutcome P Y).PosSemidef := by
  let Q := P ⊗ₖ (1 : Matrix R R ℂ)
  let K := (LinearMap.mulRight ℂ P).comp (LinearMap.mulLeft ℂ P)
  let L := (LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ Q)
  have hQ : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_kronecker, hP]
  have hL : amplify R K = L := by
    apply amplify_eq_of_kronecker
    intro A B
    change (P ⊗ₖ (1 : Matrix R R ℂ)) * (A ⊗ₖ B) * (P ⊗ₖ (1 : Matrix R R ℂ)) =
      (P * A * P) ⊗ₖ B
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hY' : (L Y).PosSemidef := by
    simpa only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hQ]
      using hY.mul_mul_conjTranspose_same Q
  have hb (r t : R) : referenceBlock (L Y) r t = P * referenceBlock Y r t * P := by
    rw [← hL]
    rfl
  have he : referenceOutcome P Y = ∑ i : I, (L Y).submatrix (Prod.mk i) (Prod.mk i) := by
    ext r t
    rw [Matrix.sum_apply]
    change Matrix.trace (P * referenceBlock Y r t) = Matrix.trace (referenceBlock (L Y) r t)
    rw [hb, Matrix.trace_mul_comm (P * referenceBlock Y r t) P, ← mul_assoc, hPP]
  rw [he]
  exact Matrix.posSemidef_sum _ fun i _ => hY'.submatrix (Prod.mk i)

/-- Measuring a complete family of projections and preparing density
matrices is entanglement breaking. -/
theorem measurePrepare_entanglementBreaking [DecidableEq I]
    (P : ι → Matrix I I ℂ) (σ : ι → Matrix J J ℂ)
    (hP : ∀ s, (P s)ᴴ = P s) (hPP : ∀ s, P s * P s = P s) (hI : ∑ s, P s = 1)
    (hσ : ∀ s, (σ s).PosSemidef) (htσ : ∀ s, Matrix.trace (σ s) = 1) :
    IsEntanglementBreaking (measurePrepare P σ) := by
  intro d Y hY htY
  have ht := (trace_amplify _ (measurePrepare_trace P σ hI htσ) Y).trans htY
  rw [amplify_measurePrepare] at ht ⊢
  exact separable_sum_kronecker σ (fun s => referenceOutcome (P s) Y) hσ
    (fun s => referenceOutcome_posSemidef (P s) (hP s) (hPP s) hY) ht

theorem entanglementBreaking_comp_channel {M : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ}
    (hM : IsEntanglementBreaking M) {K : Type*} [Fintype K]
    {E : Matrix K K ℂ →ₗ[ℂ] Matrix I I ℂ} (hE : IsChannel E) :
    IsEntanglementBreaking (M.comp E) := by
  intro d Y hY htY
  rw [amplify_comp]
  exact hM d _ (hE.2 d Y hY) ((trace_amplify E hE.1 Y).trans htY)

omit [Fintype J] in
theorem comp_measurePrepare (P : ι → Matrix I I ℂ) (σ : ι → Matrix J J ℂ)
    {K : Type*} (D : Matrix J J ℂ →ₗ[ℂ] Matrix K K ℂ) :
    D.comp (measurePrepare P σ) = measurePrepare P (fun s => D (σ s)) := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, measurePrepare_apply, map_sum, map_smul]

theorem separable_posSemidef {ρ : Matrix (J × R) (J × R) ℂ} (hρ : Separable ρ) : ρ.PosSemidef := by
  obtain ⟨k, p, u, v, hp, _, hu, hv, rfl⟩ := hρ
  apply Matrix.posSemidef_sum
  intro a _
  have h := (pureState_posSemidef _ (productVector_normalized _ _ (hu a) (hv a))).smul (hp a)
  exact h

end
end PaperA.MeasurePrepare
-/
-- P1 END PaperA.MeasurePrepare

-- P1 SOURCE PaperA.R1BFullAgreement block
/-
module

public import PaperA.R1BFullCorrection

/-! The total R1-B decoder has the same intrinsic-box minimum rule on
every short singleton, including when unrelated components are large. -/

@[expose] public section
namespace PaperA.ThermalFrameBridge
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

theorem r1bSingletonFill_exact_intrinsic (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L)))
    {s : EC L} (hs : FillableSector s) {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet s.support) (hShort : ∃ B : ShortBox L, covers B C) :
    ∃ B : ShortBox L, covers B C ∧
      (∀ U : ShortBox L, covers U C → encloses U B) ∧
      ∀ c : FC L, c = r1bSingletonFill ord C ↔ fillsInside B (edgeChain C) c ∧
        ∀ d : FC L, fillsInside B (edgeChain C) d →
          r1bLocalPreference ord c ≤ r1bLocalPreference ord d := by
  letI := ord
  obtain ⟨hl,hc⟩ := fillable_sector_geometry hs
  obtain ⟨B,hB⟩ := hShort
  obtain ⟨_,U,hU,hLeast,hBest⟩ := singleton_decoder_agreement hL hl hc hC hB
  refine ⟨U,hU,hLeast,?_⟩
  simpa only [r1bSingletonFill,ite_eq_left (show ∃ B, covers B C from ⟨B,hB⟩),r1bLocalPreference] using hBest

theorem r1bFullSectorCorrection_eq_local (hL : 5 ≤ L) (edgeOrd : LinearOrder (Edge (Fin L)))
    (ord : LinearOrder (Face (Fin L))) (s : EC L) (hs : FillableSector s)
    (hShort : hasShortComponents s) :
    r1bFullSectorCorrection edgeOrd ord s hs = localCorrectionWith ord s := by
  letI := ord
  have hz := good_components_zeroWinding ord hL hs hShort
  have hFilter : (allParts meet s.support).filter componentZeroWinding = allParts meet s.support :=
    Finset.filter_eq_self.mpr hz
  have hRemain := r1bRemainingComponents_empty s hz
  have hGroups : r1bNonzeroGroups edgeOrd s hs = [] := by
    letI : LinearOrder (Finset (Edge (Fin L))) := componentOrder edgeOrd
    letI : Fintype (Finset (Edge (Fin L))) := Fintype.ofFinite _
    unfold r1bNonzeroGroups
    rw [minimumZeroGroups]
    rw [dite_eq_right (by rw [hRemain]; simp : ¬ (r1bRemainingComponents s).Nonempty)]
  unfold r1bFullSectorCorrection
  rw [hFilter,hGroups,List.map_nil,List.sum_nil,add_zero]
  change (∑ C ∈ allParts meet s.support, r1bSingletonFill ord C) =
    ∑ C ∈ allParts meet s.support, localFill C
  apply Finset.sum_congr rfl
  intro C hC
  unfold r1bSingletonFill
  rw [ite_eq_left (hShort C hC)]

theorem canonicalR1BFullData_singletonLaw (hL : 5 ≤ L) :
    R1BSingletonLaw hL physicalFaceOrder (canonicalR1BFullData hL) := by
  constructor
  · intro s hShort _
    exact r1bFullSectorCorrection_eq_local hL _ _ _ s.property.1 hShort
  · intro s hShort _
    exact r1bFullSectorCorrection_eq_local hL _ _ _ s.property.2 hShort

end
end PaperA.ThermalFrameBridge
-/
-- P1 END PaperA.R1BFullAgreement

-- P1 SOURCE PaperA.R1BFullCorrection block
/-
module

public import PaperA.R1BMinimumGrouping
public import PaperA.TorusWinding

/-! The full sector prescription fills each zero-winding singleton in
its intrinsic domain and each remaining minimum group on the whole
torus. Its primal and shifted-dual sectors give a filling section. -/

@[expose] public section
namespace PaperA.ThermalFrameBridge
noncomputable section
open scoped BigOperators Classical
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame PaperA.ThermalDynamics

variable {L : ℕ} [NeZero L]

def chainWindingVector : EC L →ₗ[ZMod 2] (Axis → ZMod 2) :=
  LinearMap.pi winding

def componentWindingVector (C : Finset (Edge (Fin L))) : Axis → ZMod 2 :=
  chainWindingVector (edgeChain C)

theorem componentWindingVector_eq_zero_iff (C : Finset (Edge (Fin L))) :
    componentWindingVector C = 0 ↔ componentZeroWinding C :=
  ⟨fun h k => congrFun h k, fun h => funext h⟩

def componentGroupChain (G : Finset (Finset (Edge (Fin L)))) : EC L :=
  ∑ C ∈ G, edgeChain C

theorem winding_componentGroupChain (G : Finset (Finset (Edge (Fin L)))) :
    chainWindingVector (componentGroupChain G) = groupWinding componentWindingVector G := by
  simp only [componentGroupChain,groupWinding,componentWindingVector,map_sum]

private theorem component_subset {s : EC L} {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet s.support) : C ⊆ s.support := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hC
  exact Finset.filter_subset _ _

theorem componentGroup_fillable (hL : 5 ≤ L) (s : EC L) (hS : FillableSector s)
    (G : Finset (Finset (Edge (Fin L)))) (hG : G ⊆ allParts meet s.support)
    (hW : groupWinding componentWindingVector G = 0) : FillableSector (componentGroupChain G) := by
  obtain ⟨hLegal,hClosed⟩ := fillable_sector_geometry hS
  have hContain : componentGroupChain G ∈
      Finsupp.supported (ZMod 2) (ZMod 2) (s.support : Set (Edge (Fin L))) := by
    apply Submodule.sum_mem
    intro C hC e he
    exact component_subset (hG hC) (edgeChain_support_le C he)
  apply (physical_iff_even_zero_winding hL _ (fun e he => hLegal e (hContain he))).mpr
  constructor
  · rw [componentGroupChain,map_sum]
    exact Finset.sum_eq_zero fun C hC => component_closed s hClosed C (hG hC)
  · intro j
    exact congrFun ((winding_componentGroupChain G).trans hW) j

theorem remainingComponentWinding_zero (s : EC L) (hS : FillableSector s) :
    groupWinding componentWindingVector (r1bRemainingComponents s) = 0 := by
  let T := allParts meet s.support
  let U := T.filter componentZeroWinding
  have hU : U ⊆ T := Finset.filter_subset _ _
  have hD : T \ U = r1bRemainingComponents s := by
    ext C
    simp only [T,U,r1bRemainingComponents,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  have hTotal : (∑ C ∈ T, componentWindingVector C) = 0 := by
    simp only [componentWindingVector,← map_sum,T]
    have hsum : (∑ C ∈ allParts meet s.support, edgeChain C) = s :=
      (sum_parts meet s.support atom).trans (support_edgeChain s)
    rw [hsum]
    obtain ⟨b,_,rfl⟩ := hS
    funext j
    exact winding_boundary j b
  have hUzero : (∑ C ∈ U, componentWindingVector C) = 0 :=
    Finset.sum_eq_zero fun C hC => (componentWindingVector_eq_zero_iff C).mpr (Finset.mem_filter.mp hC).2
  have he := Finset.sum_sdiff (f := componentWindingVector) hU
  rwa [hD,hUzero,add_zero,hTotal] at he

def r1bNonzeroGroups (edgeOrd : LinearOrder (Edge (Fin L))) (s : EC L)
    (hS : FillableSector s) : List (Finset (Finset (Edge (Fin L)))) :=
  letI : LinearOrder (Finset (Edge (Fin L))) := componentOrder edgeOrd
  letI : Fintype (Finset (Edge (Fin L))) := Fintype.ofFinite _
  minimumZeroGroups componentWindingVector (r1bRemainingComponents s) (remainingComponentWinding_zero s hS)

theorem r1bNonzeroGroups_mem (edgeOrd : LinearOrder (Edge (Fin L))) (s : EC L)
    (hS : FillableSector s) {G : Finset (Finset (Edge (Fin L)))}
    (hG : G ∈ r1bNonzeroGroups edgeOrd s hS) :
    G ⊆ r1bRemainingComponents s ∧ G.Nonempty ∧ groupWinding componentWindingVector G = 0 := by
  unfold r1bNonzeroGroups at hG
  letI : LinearOrder (Finset (Edge (Fin L))) := componentOrder edgeOrd
  letI : Fintype (Finset (Edge (Fin L))) := Fintype.ofFinite _
  exact minimumZeroGroups_mem_candidate _ _ (remainingComponentWinding_zero s hS) hG

theorem r1bNonzeroGroups_chain_sum (edgeOrd : LinearOrder (Edge (Fin L))) (s : EC L)
    (hS : FillableSector s) :
    ((r1bNonzeroGroups edgeOrd s hS).map componentGroupChain).sum =
      ∑ C ∈ r1bRemainingComponents s, edgeChain C := by
  letI : LinearOrder (Finset (Edge (Fin L))) := componentOrder edgeOrd
  letI : Fintype (Finset (Edge (Fin L))) := Fintype.ofFinite _
  unfold r1bNonzeroGroups componentGroupChain
  exact minimumZeroGroups_sum _ _ (remainingComponentWinding_zero s hS) edgeChain

theorem r1bWholeTorusFill_best_exists (ord : LinearOrder (Face (Fin L))) (b : EC L)
    (hb : FillableSector b) :
    ∃ c, fills b c ∧ ∀ d, fills b d → r1bLocalPreference ord c ≤ r1bLocalPreference ord d :=
  Set.exists_min_image {c | fills b c} (r1bLocalPreference ord) (Set.toFinite _) hb

def r1bWholeTorusFill (ord : LinearOrder (Face (Fin L))) (b : EC L) : FC L :=
  if hb : FillableSector b then (r1bWholeTorusFill_best_exists ord b hb).choose else 0

theorem r1bWholeTorusFill_exact (ord : LinearOrder (Face (Fin L))) {b : EC L}
    (hb : FillableSector b) (c : FC L) :
    c = r1bWholeTorusFill ord b ↔ fills b c ∧
      ∀ d, fills b d → r1bLocalPreference ord c ≤ r1bLocalPreference ord d := by
  have best : fills b (r1bWholeTorusFill ord b) ∧ ∀ d, fills b d →
      r1bLocalPreference ord (r1bWholeTorusFill ord b) ≤ r1bLocalPreference ord d := by
    rw [r1bWholeTorusFill,dite_eq_left hb]
    exact (r1bWholeTorusFill_best_exists ord b hb).choose_spec
  constructor
  · rintro rfl
    exact best
  · rintro ⟨hc,hm⟩
    letI := ord
    exact preference_injective (le_antisymm (hm _ best.1) (best.2 _ hc))

def r1bSingletonFill (ord : LinearOrder (Face (Fin L))) (C : Finset (Edge (Fin L))) : FC L :=
  letI := ord
  if ∃ B : ShortBox L, covers B C then localFill C else r1bWholeTorusFill ord (edgeChain C)

theorem r1bSingletonFill_fills (hL : 5 ≤ L) (ord : LinearOrder (Face (Fin L)))
    (s : EC L) (hS : FillableSector s) {C : Finset (Edge (Fin L))}
    (hC : C ∈ allParts meet s.support) (hW : componentZeroWinding C) :
    fills (edgeChain C) (r1bSingletonFill ord C) := by
  have hw : groupWinding componentWindingVector {C} = 0 := by
    simpa only [groupWinding,Finset.sum_singleton] using (componentWindingVector_eq_zero_iff C).mpr hW
  have hF := componentGroup_fillable hL s hS {C} (Finset.singleton_subset_iff.mpr hC) hw
  change FillableSector (∑ e ∈ ({C} : Finset (Finset (Edge (Fin L)))), edgeChain e) at hF
  rw [Finset.sum_singleton] at hF
  letI := ord
  unfold r1bSingletonFill
  split
  · rename_i hShort
    obtain ⟨B,hB⟩ := hShort
    obtain ⟨hLegal,hClosed⟩ := fillable_sector_geometry hS
    exact (localFill_spec (component_candidates hL hLegal hClosed C hC hB)).1.1
  · exact ((r1bWholeTorusFill_exact ord hF _).mp rfl).1

def r1bFullSectorCorrection (edgeOrd : LinearOrder (Edge (Fin L)))
    (ord : LinearOrder (Face (Fin L))) (s : EC L) (hS : FillableSector s) : FC L :=
  (∑ C ∈ (allParts meet s.support).filter componentZeroWinding, r1bSingletonFill ord C) +
    ((r1bNonzeroGroups edgeOrd s hS).map (fun G => r1bWholeTorusFill ord (componentGroupChain G))).sum

theorem r1bFullSectorCorrection_fills (hL : 5 ≤ L) (edgeOrd : LinearOrder (Edge (Fin L)))
    (ord : LinearOrder (Face (Fin L))) (s : EC L) (hS : FillableSector s) :
    fills s (r1bFullSectorCorrection edgeOrd ord s hS) := by
  let T := allParts meet s.support
  let U := T.filter componentZeroWinding
  let gs := r1bNonzeroGroups edgeOrd s hS
  let gfill (G : Finset (Finset (Edge (Fin L)))) := r1bWholeTorusFill ord (componentGroupChain G)
  have cond₁ (C : Finset (Edge (Fin L))) (hC : C ∈ U) :
      fills (edgeChain C) (r1bSingletonFill ord C) :=
    r1bSingletonFill_fills hL ord s hS (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2
  have cond₂ (G : Finset (Finset (Edge (Fin L)))) (hG : G ∈ gs) :
      fills (componentGroupChain G) (gfill G) := by
    obtain ⟨hSub,_,hw⟩ := r1bNonzeroGroups_mem edgeOrd s hS hG
    have hFill := componentGroup_fillable hL s hS G (hSub.trans (Finset.filter_subset _ _)) hw
    exact ((r1bWholeTorusFill_exact ord hFill _).mp rfl).1
  let legal : Submodule (ZMod 2) (FC L) :=
    Finsupp.supported (ZMod 2) (ZMod 2) {p : Face (Fin L) | legalFace p}
  have hlegal (b : EC L) (c : FC L) (h : fills b c) : c ∈ legal := h.1
  have h1 : (∑ C ∈ U, r1bSingletonFill ord C) ∈ legal :=
    Submodule.sum_mem _ (fun C hC => hlegal _ _ (cond₁ C hC))
  have h2 : (gs.map gfill).sum ∈ legal := by
    apply list_sum_mem
    intro c hc
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hc
    exact hlegal _ _ (cond₂ G hG)
  constructor
  · exact Submodule.add_mem _ h1 h2
  · change boundary₂ ((∑ C ∈ U, r1bSingletonFill ord C) + (gs.map gfill).sum) = s
    rw [map_add,map_sum,map_list_sum,List.map_map]
    have hMap : gs.map (fun G => boundary₂ (gfill G)) = gs.map componentGroupChain := by
      exact List.map_congr_left (fun G hG => (cond₂ G hG).2)
    change (∑ C ∈ U, boundary₂ (r1bSingletonFill ord C)) +
      (gs.map (fun G => boundary₂ (gfill G))).sum = s
    rw [hMap,r1bNonzeroGroups_chain_sum]
    have hDiff : T \ U = r1bRemainingComponents s := by
      ext C
      simp only [T,U,r1bRemainingComponents,Finset.mem_sdiff,Finset.mem_filter]
      tauto
    rw [← hDiff,Finset.sum_congr rfl (fun C hC => (cond₁ C hC).2),add_comm,
      Finset.sum_sdiff (Finset.filter_subset _ _)]
    exact (sum_parts meet s.support atom).trans (support_edgeChain s)

/-- Total R1-B filling data with the prescribed shifted-dual tie order. -/
def canonicalR1BFullData (hL : 5 ≤ L) : R1BData (L := L) where
  primalCorrection s := r1bFullSectorCorrection physicalEdgeOrder physicalFaceOrder s.val.1 s.property.1
  dualCorrection s := r1bFullSectorCorrection physicalEdgeOrder (dualOrderWith physicalFaceOrder hL)
    s.val.2 s.property.2
  primal_fills s := r1bFullSectorCorrection_fills hL _ _ _ _
  dual_fills s := r1bFullSectorCorrection_fills hL _ _ _ _

end
end PaperA.ThermalFrameBridge
-/
-- P1 END PaperA.R1BFullCorrection

-- P1 SOURCE PaperA.R1BMinimumGrouping block
/-
module

public import PaperA.R1BAlgorithm
public import Mathlib.Data.Set.Finite.Lemmas

/-! The minimum zero-sum subcollection recursion on the nonzero-winding
queue. The key compares cardinality before the increasing list. -/

@[expose] public section
namespace PaperA.ThermalFrameBridge
noncomputable section
open scoped BigOperators Classical

section Grouping
variable {I W M : Type*} [Fintype I] [LinearOrder I] [AddCommGroup W] [AddCommMonoid M]

def groupWinding (wind : I → W) (G : Finset I) : W := ∑ i ∈ G, wind i

def zeroSumCandidate (wind : I → W) (T : Finset I) (G : Finset I) : Prop :=
  G ⊆ T ∧ G.Nonempty ∧ groupWinding wind G = 0

def groupPreference (G : Finset I) : Lex (ℕ × List I) :=
  toLex (G.card, G.sort)

theorem bestZeroGroup_exists (wind : I → W) (T : Finset I)
    (hT : T.Nonempty) (hZero : groupWinding wind T = 0) :
    ∃ G, zeroSumCandidate wind T G ∧
      ∀ U, zeroSumCandidate wind T U → groupPreference G ≤ groupPreference U := by
  let S : Set (Finset I) := {G | zeroSumCandidate wind T G}
  exact Set.exists_min_image S groupPreference (Set.toFinite _) ⟨T,Finset.Subset.rfl,hT,hZero⟩

def bestZeroGroup (wind : I → W) (T : Finset I) (hT : T.Nonempty)
    (hZero : groupWinding wind T = 0) : Finset I :=
  (bestZeroGroup_exists wind T hT hZero).choose

theorem bestZeroGroup_spec (wind : I → W) (T : Finset I) (hT : T.Nonempty)
    (hZero : groupWinding wind T = 0) :
    zeroSumCandidate wind T (bestZeroGroup wind T hT hZero) ∧
      ∀ U, zeroSumCandidate wind T U → groupPreference (bestZeroGroup wind T hT hZero) ≤ groupPreference U :=
  (bestZeroGroup_exists wind T hT hZero).choose_spec

theorem groupPreference_injective : Function.Injective (groupPreference (I := I)) := by
  intro G U h
  have he := (Prod.mk.inj (congrArg ofLex h)).2
  exact (Finset.sort_toFinset G (· ≤ ·)).symm.trans ((congrArg List.toFinset he).trans (Finset.sort_toFinset U (· ≤ ·)))

theorem bestZeroGroup_unique (wind : I → W) (T : Finset I) (hT : T.Nonempty)
    (hZero : groupWinding wind T = 0) (U : Finset I) :
    U = bestZeroGroup wind T hT hZero ↔ zeroSumCandidate wind T U ∧
      ∀ G, zeroSumCandidate wind T G → groupPreference U ≤ groupPreference G := by
  constructor
  · rintro rfl
    exact bestZeroGroup_spec wind T hT hZero
  · rintro ⟨hU,hMin⟩
    have h := bestZeroGroup_spec wind T hT hZero
    exact groupPreference_injective (le_antisymm (hMin _ h.1) (h.2 _ hU))

omit [Fintype I] in
theorem remainder_zero (wind : I → W) (T G : Finset I)
    (hT : groupWinding wind T = 0) (hG : zeroSumCandidate wind T G) :
    groupWinding wind (T \ G) = 0 := by
  have he := Finset.sum_sdiff (f := wind) hG.1
  change groupWinding wind (T \ G) + groupWinding wind G = groupWinding wind T at he
  rwa [hG.2.2,hT,add_zero] at he

omit [Fintype I] in
private theorem remainder_card_lt {wind : I → W} {T G : Finset I} (hG : zeroSumCandidate wind T G) :
    (T \ G).card < T.card := by
  have hpos := Finset.card_pos.mpr hG.2.1
  have hb := Finset.card_le_card hG.1
  rw [Finset.card_sdiff_of_subset hG.1]
  omega

/-- At each step choose the least nonempty zero-sum set, then delete it.
The remainder again has total winding zero. -/
def minimumZeroGroups (wind : I → W) (T : Finset I)
    (hZero : groupWinding wind T = 0) : List (Finset I) :=
  if hT : T.Nonempty then
    let G := bestZeroGroup wind T hT hZero
    have hG := (bestZeroGroup_spec wind T hT hZero).1
    G :: minimumZeroGroups wind (T \ G) (remainder_zero wind T G hZero hG)
  else []
termination_by T.card
decreasing_by exact remainder_card_lt hG

theorem minimumZeroGroups_step (wind : I → W) (T : Finset I)
    (hZero : groupWinding wind T = 0) (hT : T.Nonempty) :
    minimumZeroGroups wind T hZero =
      bestZeroGroup wind T hT hZero :: minimumZeroGroups wind (T \ bestZeroGroup wind T hT hZero)
        (remainder_zero wind T _ hZero (bestZeroGroup_spec wind T hT hZero).1) := by
  rw [minimumZeroGroups, dite_eq_left hT]

theorem minimumZeroGroups_mem_candidate (wind : I → W) (T : Finset I)
    (hZero : groupWinding wind T = 0) {G : Finset I}
    (hG : G ∈ minimumZeroGroups wind T hZero) : zeroSumCandidate wind T G := by
  by_cases hT : T.Nonempty
  · rw [minimumZeroGroups_step wind T hZero hT] at hG
    let U := bestZeroGroup wind T hT hZero
    have hU := (bestZeroGroup_spec wind T hT hZero).1
    rcases List.mem_cons.mp hG with hEq | hIn
    · exact hEq.symm ▸ hU
    · have h := minimumZeroGroups_mem_candidate wind (T \ U) (remainder_zero wind T U hZero hU) hIn
      exact ⟨h.1.trans Finset.sdiff_subset,h.2⟩
  · rw [minimumZeroGroups,dite_eq_right hT] at hG
    exact (List.not_mem_nil hG).elim
termination_by T.card
decreasing_by exact remainder_card_lt hU

/-- The selected groups partition the original sum, with each index used
exactly once for any additive summand. -/
theorem minimumZeroGroups_sum (wind : I → W) (T : Finset I)
    (hZero : groupWinding wind T = 0) (f : I → M) :
    ((minimumZeroGroups wind T hZero).map (fun G => ∑ i ∈ G, f i)).sum = ∑ i ∈ T, f i := by
  by_cases hT : T.Nonempty
  · rw [minimumZeroGroups_step wind T hZero hT]
    let G := bestZeroGroup wind T hT hZero
    have hG := (bestZeroGroup_spec wind T hT hZero).1
    simp only [List.map_cons,List.sum_cons]
    rw [minimumZeroGroups_sum wind (T \ G) (remainder_zero wind T G hZero hG) f,
      add_comm,Finset.sum_sdiff hG.1]
  · have h : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    rw [minimumZeroGroups,dite_eq_right hT,h]
    simp
termination_by T.card
decreasing_by exact remainder_card_lt hG

end Grouping

end
end PaperA.ThermalFrameBridge
-/
-- P1 END PaperA.R1BMinimumGrouping

-- P1 SOURCE PaperA.RegionPauliAlgebra block
/-
module

public import PaperA.PauliBlockChannel

/-! Native Pauli representatives for finite-region updates by two face chains. -/

@[expose] public section
namespace PaperA.RegionUpdate
noncomputable section
open scoped BigOperators Classical Matrix
open Matrix PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativePauliProducts PaperA.NativeChecks PaperA.NativeCheckActions
open PaperA.NativeCheckAlgebra
open PaperA.NativeCSSChains PaperA.PauliQuotient PaperA.PauliBlockChannel

variable {L : ℕ} [NeZero L]

def faceTwoChain (hL : 5 ≤ L) (c : FC L) (hc : ∀ p ∈ c.support, legalFace p) : TwoChain L :=
  ⟨recode faceKey c, recode_faces_grade hL c hc⟩

private theorem chain_coefficient (hL : 5 ≤ L) (c : FC L)
    (hc : ∀ p ∈ c.support, legalFace p) (e : PhysicalFace (L := L)) :
    (faceTwoChain hL c hc).val (faceKey e.val) = c e.val :=
  Finsupp.mapDomain_apply' {p | legalFace p} _ hc
    (fun _ ha _ hb he => faceKey_injective hL ha hb he) e.property

private theorem ordered_product_eq_support {M : Type*} [Monoid M]
    (U : PhysicalFace (L := L) → M) (hcomm : ∀ p q, Commute (U p) (U q))
    (S : Finset (Face (Fin L))) (hS : ∀ p ∈ S, legalFace p) :
    (S.toList.map (fun p => if h : legalFace p then U ⟨p, h⟩ else 1)).prod =
      ((Finset.univ.filter (fun p : PhysicalFace (L := L) => p.val ∈ S)).toList.map U).prod := by
  let F (A : Finset (Face (Fin L))) := Finset.univ.filter (fun p : PhysicalFace (L := L) => p.val ∈ A)
  let T (p : Face (Fin L)) := if h : legalFace p then U ⟨p, h⟩ else 1
  change (S.toList.map T).prod = ((F S).toList.map U).prod
  induction S using Finset.induction_on with
  | empty => simp [F]
  | @insert a S ha ih =>
    have hlegal := hS a (Finset.mem_insert_self _ _)
    let b : PhysicalFace (L := L) := ⟨a, hlegal⟩
    have hb : b ∉ F S := fun h => ha (Finset.mem_filter.mp h).2
    have he : F (insert a S) = insert b (F S) := by
      ext p
      simp [F, b, Subtype.ext_iff]
    have hT : ∀ p ∈ insert a S, ∀ q ∈ insert a S, Commute (T p) (T q) := by
      intro p hp q hq
      simpa only [T, dite_eq_left (hS p hp), dite_eq_left (hS q hq)] using
        hcomm ⟨p, hS p hp⟩ ⟨q, hS q hq⟩
    rw [finsetListProduct_insert T a S ha hT, he,
      finsetListProduct_insert U b (F S) hb (fun p _ q _ => hcomm p q),
      ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))]
    simp [T, b, hlegal]

private theorem zWord_faceTwoChain (hL : 5 ≤ L) (c : FC L) (hc : ∀ p ∈ c.support, legalFace p) :
    zWord (faceTwoChain hL c hc) = pauliZChain c := by
  unfold pauliZChain
  rw [ordered_product_eq_support pauliZ pauliZ_commute c.support hc]
  change zProduct (binarySupport (fun p => (faceTwoChain hL c hc).val (faceKey p.val))) =
    zProduct (Finset.univ.filter (fun p : PhysicalFace (L := L) => p.val ∈ c.support))
  congr 1
  ext p
  simp [binarySupport, chain_coefficient hL c hc, Finsupp.mem_support_iff]

private theorem xWord_faceTwoChain (hL : 5 ≤ L) (c : FC L) (hc : ∀ p ∈ c.support, legalFace p) :
    xWord hL (faceTwoChain hL c hc) = pauliXChain (physicalDualCorrection hL c) := by
  let d := physicalDualCorrection hL c
  have hd : ∀ p ∈ d.support, legalFace p := by
    intro p hp
    have he : p ∈ c.support.image (dualFace hL) := Finsupp.mapDomain_support hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    exact (dualFace_spec hL (hc q hq)).1
  change xWord hL (faceTwoChain hL c hc) = pauliXChain d
  unfold pauliXChain
  rw [ordered_product_eq_support pauliX pauliX_commute d.support hd]
  change xProduct (binarySupport (fun p => (faceTwoChain hL c hc).val (dualFaceWord hL p))) =
    xProduct (Finset.univ.filter (fun p : PhysicalFace (L := L) => p.val ∈ d.support))
  congr 1
  ext p
  let q := (dualToPhysicalFace hL).symm p
  have hp : dualFace hL q.val = p.val :=
    congrArg Subtype.val ((dualToPhysicalFace hL).apply_symm_apply p)
  have hx : d p.val = c q.val := by
    rw [← hp]
    exact Finsupp.mapDomain_apply_of_injective (dualFace_injective hL) c q.val
  have ha : (faceTwoChain hL c hc).val (dualFaceWord hL p) = c q.val := chain_coefficient hL c hc q
  simp [binarySupport, ha, Finsupp.mem_support_iff, hx]

theorem wordPauli_eq_nativeFaceChains (hL : 5 ≤ L) (z x : FC L)
    (hz : ∀ p ∈ z.support, legalFace p) (hx : ∀ p ∈ x.support, legalFace p) :
    wordPauli hL (faceTwoChain hL z hz) (faceTwoChain hL x hx) =
      nativeCorrectionPauli (z, physicalDualCorrection hL x) := by
  rw [wordPauli, xWord_faceTwoChain, zWord_faceTwoChain]
  rfl

private theorem support_bit (a : PhysicalFace (L := L) → ZMod 2) (p : PhysicalFace (L := L)) :
    decide (p ∈ binarySupport a) = decide (a p = 1) := by
  by_cases h : a p = 0
  · simp [binarySupport, h]
  · simp [binarySupport, zmod_two_eq_one_of_ne_zero _ h]

private theorem xWord_add (hL : 5 ≤ L) (c b : TwoChain L) :
    xWord hL (c + b) = xWord hL c * xWord hL b := by
  have h (a b : PhysicalFace (L := L) → ZMod 2) :
      xProduct (binarySupport (a + b)) = xProduct (binarySupport a) * xProduct (binarySupport b) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    funext u
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, xProduct_mulVec_apply]
    congr 1
    funext p
    simp only [toggleFaces, support_bit, Pi.add_apply, zmod2_decide_add_eq_one, Bool.xor_assoc]
  exact h _ _

private theorem zWord_add (c b : TwoChain L) : zWord (c + b) = zWord c * zWord b := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  funext u
  have h (a : PhysicalFace (L := L) → ZMod 2) :
      (∑ p ∈ binarySupport a, bitCoefficient (u p)) = ∑ p, a p * bitCoefficient (u p) := by
    rw [binarySupport, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hc : a p = 0
    · simp [hc]
    · simp [zmod_two_eq_one_of_ne_zero _ hc]
  simp only [zWord, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, zProduct_mulVec_apply, h,
    Submodule.coe_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib, coefficientSign_add, mul_assoc]

/-- The product contributes only the commutation sign, with the two
actual sector chains adding modulo two. -/
theorem wordPauli_comp (hL : 5 ≤ L) (z x z' x' : TwoChain L) :
    ∃ c : ℂ, c * star c = 1 ∧ wordPauli hL z x * wordPauli hL z' x' =
      c • wordPauli hL (z + z') (x + x') := by
  let A := binarySupport (fun p : PhysicalFace (L := L) => x'.val (dualFaceWord hL p))
  let B := binarySupport (fun p : PhysicalFace (L := L) => z.val (faceKey p.val))
  let c := pauliCommutationSign A B
  have hc : c * c = 1 := by
    simp only [c, pauliCommutationSign, ← mul_pow, neg_mul_neg, mul_one, one_pow]
  have hstar : star c = c := by simp [c, pauliCommutationSign]
  have hcomm : zWord z * xWord hL x' = c • (xWord hL x' * zWord z) := by
    have h : xWord hL x' * zWord z = c • (zWord z * xWord hL x') :=
      xProduct_mul_zProduct A B
    rw [h, smul_smul, hc, one_smul]
  refine ⟨c, hstar.symm ▸ hc, ?_⟩
  unfold wordPauli
  rw [zWord_add, xWord_add]
  calc
    _ = xWord hL x * ((zWord z * xWord hL x') * zWord z') := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcomm, Matrix.smul_mul, Matrix.mul_smul]; simp only [Matrix.mul_assoc]

end
end PaperA.RegionUpdate
-/
-- P1 END PaperA.RegionPauliAlgebra

-- P1 SOURCE PaperA.RegionSafety block
/-
module

public import PaperA.RegionUpdateGeometry
public import PaperA.RegionPauliAlgebra
public import PaperA.R1BAlgorithm

/-! Appendix W, `univ:region-safety`: one-sided safety for a single
simultaneous finite-region Pauli in the original two CSS coordinates. -/

@[expose] public section
namespace PaperA.RegionUpdate
noncomputable section
open scoped Classical Matrix
open Matrix PaperA.Cubical PaperA.Cubical.Grid PaperA.ThermalFrame PaperA.ThermalDynamics
open PaperA.NativePauli PaperA.NativeCheckAlgebra PaperA.NativeDavies PaperA.PauliQuotient PaperA.PauliBlockChannel
open PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

/-- The two chains of a Pauli, with covers for their entire vertex supports.
The X chain uses the inverse shifted-dual map, so both widths include all
vertices of the actual sector faces. -/
structure RegionPauli (L : ℕ) [NeZero L] (r : ℕ) where
  primal : FC L
  dual : FC L
  primalLegal : ∀ p ∈ primal.support, legalFace p
  dualLegal : ∀ p ∈ dual.support, legalFace p
  primalBox : ShortBox L
  dualBox : ShortBox L
  primalInside : primal ∈ faceSpace primalBox
  dualInside : dual ∈ faceSpace dualBox
  primalWidth : ∀ i, primalBox.width i ≤ r
  dualWidth : ∀ i, dualBox.width i ≤ r

def RegionPauli.operator {r : ℕ} (hL : 5 ≤ L) (E : RegionPauli L r) : NativeOperator L :=
  nativeCorrectionPauli (E.primal, physicalDualCorrection hL E.dual)

/-- This syndrome uses both native edge boundaries, before any decoder
action on the resulting block. -/
def RegionPauli.successor {r : ℕ} (E : RegionPauli L r) (s : Syndrome (L := L)) :
    Syndrome (L := L) :=
  ⟨(s.val.1 + boundary₂ E.primal, s.val.2 + boundary₂ E.dual),
    fillable_add_boundary s.property.1 E.primalLegal,
    fillable_add_boundary s.property.2 E.dualLegal⟩

theorem RegionPauli.successor_eq_addSyndromes {r : ℕ} (hL : 5 ≤ L) (E : RegionPauli L r)
    (s : Syndrome (L := L)) :
    E.successor s = PaperA.LocalAgreement.addSyndromes s
      (syndrome hL (sectorClass (faceTwoChain hL E.primal E.primalLegal),
        sectorClass (faceTwoChain hL E.dual E.dualLegal))) := by
  have hboundary (c : FC L) (hc : ∀ p ∈ c.support, legalFace p) :
      sectorBoundary hL (sectorClass (faceTwoChain hL c hc)) = boundary₂ c := by
    rw [sectorBoundary_class]
    exact congrArg boundary₂ (physical_roundtrip hL hc)
  apply Subtype.ext
  apply Prod.ext
  · change s.val.1 + boundary₂ E.primal =
      s.val.1 + sectorBoundary hL (sectorClass (faceTwoChain hL E.primal E.primalLegal))
    rw [hboundary]
  · change s.val.2 + boundary₂ E.dual =
      s.val.2 + sectorBoundary hL (sectorClass (faceTwoChain hL E.dual E.dualLegal))
    rw [hboundary]

private theorem sector_shift_eq (hL : 5 ≤ L) (p c c' : FC L)
    (hp : ∀ f ∈ p.support, legalFace f) (hc : ∀ f ∈ c.support, legalFace f)
    (hc' : ∀ f ∈ c'.support, legalFace f)
    (g : Chain (Word L 4)) (hg : g ∈ grade 3) (hd : d 4 g = recode faceKey (c + p + c')) :
    sectorClass (faceTwoChain hL p hp + faceTwoChain hL c hc) =
      sectorClass (faceTwoChain hL c' hc') := by
  apply (Submodule.Quotient.eq (cubeBoundaries L)).mpr
  refine ⟨⟨g, hg⟩, ?_⟩
  change d 4 g = recode faceKey p + recode faceKey c - recode faceKey c'
  rw [hd, map_add, map_add, sub_eq_add_neg, ZModModule.neg_eq_self, add_comm (recode faceKey c)]

/-- The actual R1-B corrections differ across a regional update by its two
face chains, modulo the respective cube-boundary subspaces. -/
theorem region_correction_classes (hL : 5 ≤ L) {r : ℕ} (E : RegionPauli L r)
    (ord : LinearOrder (Face (Fin L))) (R : R1BData (L := L)) (hR : R1BSingletonLaw hL ord R)
    (s : Syndrome (L := L)) (τ : ℕ) (hcut : 2 * (2 * τ + r) < L)
    (hs : good s.val.1 τ ∧ good s.val.2 τ) :
    let t := E.successor s
    sectorClass (faceTwoChain hL E.primal E.primalLegal +
      faceTwoChain hL (R.primalCorrection s) (R.primal_fills s).1) =
      sectorClass (faceTwoChain hL (R.primalCorrection t) (R.primal_fills t).1) ∧
    sectorClass (faceTwoChain hL E.dual E.dualLegal +
      faceTwoChain hL (R.dualCorrection s) (R.dual_fills s).1) =
      sectorClass (faceTwoChain hL (R.dualCorrection t) (R.dual_fills t).1) := by
  let t := E.successor s
  have hcutZ (i : Axis) : 2 * (E.primalBox.width i + 2 * τ) < L := by
    have := E.primalWidth i
    omega
  have hcutX (i : Axis) : 2 * (E.dualBox.width i + 2 * τ) < L := by
    have := E.dualWidth i
    omega
  obtain ⟨hshortZ, gZ, hgZ, hdZ⟩ := local_region_residue ord hL s.val.1 s.property.1 E.primal
    E.primalLegal E.primalBox E.primalInside τ hcutZ hs.1
  obtain ⟨hshortX, gX, hgX, hdX⟩ := local_region_residue (dualOrderWith ord hL) hL s.val.2
    s.property.2 E.dual E.dualLegal E.dualBox E.dualInside τ hcutX hs.2
  have hpZ := r1b_local_primal ord hL R hR s (good_hasShortComponents _ τ hs.1)
  have hpX := r1b_local_dual ord hL R hR s (good_hasShortComponents _ τ hs.2)
  have htZ := r1b_local_primal ord hL R hR t hshortZ
  have htX := r1b_local_dual ord hL R hR t hshortX
  change d 4 gZ = recode faceKey
    (localCorrectionWith ord s.val.1 + E.primal + localCorrectionWith ord t.val.1) at hdZ
  change d 4 gX = recode faceKey
    (localCorrectionWith (dualOrderWith ord hL) s.val.2 + E.dual +
      localCorrectionWith (dualOrderWith ord hL) t.val.2) at hdX
  rw [← hpZ, ← htZ] at hdZ
  rw [← hpX, ← htX] at hdX
  exact ⟨sector_shift_eq hL _ _ _ _ _ _ gZ (fun _ hw => (hgZ hw).2) hdZ,
    sector_shift_eq hL _ _ _ _ _ _ gX (fun _ hw => (hgX hw).2) hdX⟩

/-- The matrix form of the regional intertwiner, for any correction data
satisfying the physical singleton rule on short components. -/
theorem region_intertwiner_of_singletonLaw (hL : 5 ≤ L) {r : ℕ} (E : RegionPauli L r)
    (ord : LinearOrder (Face (Fin L))) (R : R1BData (L := L)) (hR : R1BSingletonLaw hL ord R)
    (s : Syndrome (L := L)) (τ : ℕ) (hcut : 2 * (2 * τ + r) < L)
    (hs : good s.val.1 τ ∧ good s.val.2 τ)
    {J : Type*} (V : Matrix (PhysicalConfig (L := L)) J ℂ)
    (hV : nativeSyndromeProjector hL zeroSyndrome * V = V) :
    ∃ c : ℂ, c * star c = 1 ∧
      E.operator hL * (r1bNativeCorrection R hL s * V) =
        c • (r1bNativeCorrection R hL (E.successor s) * V) := by
  let t := E.successor s
  let z := faceTwoChain hL E.primal E.primalLegal
  let x := faceTwoChain hL E.dual E.dualLegal
  let Z (b : Syndrome (L := L)) := faceTwoChain hL (R.primalCorrection b) (R.primal_fills b).1
  let X (b : Syndrome (L := L)) := faceTwoChain hL (R.dualCorrection b) (R.dual_fills b).1
  have hop : E.operator hL = wordPauli hL z x :=
    (wordPauli_eq_nativeFaceChains hL E.primal E.dual E.primalLegal E.dualLegal).symm
  have hcor (b : Syndrome (L := L)) : r1bNativeCorrection R hL b = wordPauli hL (Z b) (X b) :=
    (wordPauli_eq_nativeFaceChains hL _ _ (R.primal_fills b).1 (R.dual_fills b).1).symm
  obtain ⟨c, hc, hcomp⟩ := wordPauli_comp hL z x (Z s) (X s)
  have hclass : sectorClass (z + Z s) = sectorClass (Z t) ∧
      sectorClass (x + X s) = sectorClass (X t) := region_correction_classes hL E ord R hR s τ hcut hs
  obtain ⟨d, hd, heq⟩ := wordPauli_mul_eq_phase hL V hV hclass.1 hclass.2
  refine ⟨c * d, ?_, ?_⟩
  · rw [star_mul]
    calc
      _ = (c * star c) * (d * star d) := by ring
      _ = 1 := by rw [hc, hd, mul_one]
  · rw [hop, hcor s, hcor (E.successor s), ← Matrix.mul_assoc, hcomp, Matrix.smul_mul, heq, smul_smul]

/-- `univ:region-safety` at the physical lexicographic order, without a
destination cutoff or any intermediate-update assumptions. -/
theorem finite_region_one_sided_safety (hL32 : 32 ≤ L) {r : ℕ} (E : RegionPauli L r)
    (s : Syndrome (L := L)) (τ : ℕ) (hcut : 2 * (2 * τ + r) < L)
    (hs : good s.val.1 τ ∧ good s.val.2 τ)
    {J : Type*} (V : Matrix (PhysicalConfig (L := L)) J ℂ)
    (hV : nativeSyndromeProjector (show 5 ≤ L by omega) zeroSyndrome * V = V) :
    let hL : 5 ≤ L := by omega
    let R := canonicalR1BShortBranchDataExtension hL
    ∃ c : ℂ, c * star c = 1 ∧
      E.operator hL * (r1bNativeCorrection R hL s * V) =
        c • (r1bNativeCorrection R hL (E.successor s) * V) :=
  region_intertwiner_of_singletonLaw _ E physicalFaceOrder _
    (canonicalR1BShortBranchDataExtension_singletonLaw _) s τ hcut hs V hV

/-- The arbitrary scalar phase in the physical Pauli convention is
absorbed into the same unit-modulus intertwiner. -/
theorem finite_region_one_sided_safety_phase (hL32 : 32 ≤ L) {r : ℕ} (E : RegionPauli L r)
    (s : Syndrome (L := L)) (τ : ℕ) (hcut : 2 * (2 * τ + r) < L)
    (hs : good s.val.1 τ ∧ good s.val.2 τ)
    {J : Type*} (V : Matrix (PhysicalConfig (L := L)) J ℂ)
    (hV : nativeSyndromeProjector (show 5 ≤ L by omega) zeroSyndrome * V = V)
    (phase : ℂ) (hphase : phase * star phase = 1) :
    let hL : 5 ≤ L := by omega
    let R := canonicalR1BShortBranchDataExtension hL
    ∃ c : ℂ, c * star c = 1 ∧
      (phase • E.operator hL) * (r1bNativeCorrection R hL s * V) =
        c • (r1bNativeCorrection R hL (E.successor s) * V) := by
  obtain ⟨c, hc, he⟩ := finite_region_one_sided_safety hL32 E s τ hcut hs V hV
  refine ⟨phase * c, ?_, ?_⟩
  · rw [star_mul]
    calc
      _ = (phase * star phase) * (c * star c) := by ring
      _ = 1 := by rw [hphase, hc, mul_one]
  · rw [Matrix.smul_mul, he, smul_smul]

end
end PaperA.RegionUpdate
-/
-- P1 END PaperA.RegionSafety

-- P1 SOURCE PaperA.RegionUpdateGeometry block
/-
module

public import PaperA.ThermalFrameBridge

/-! A simultaneous update by a face chain in one short vertex box.
Only the incoming syndrome is assumed to satisfy the cutoff. -/

@[expose] public section
namespace PaperA.RegionUpdate
noncomputable section
open scoped BigOperators Classical Fin.NatCast
open PaperA.Cubical PaperA.Cubical.Grid PaperA.Components PaperA.ThermalFrame
open PaperA.ThermalFrameBridge

variable {L : ℕ} [NeZero L]

private theorem mem_filter_parts {A : Type*} {P : A → Prop} {d : DecidablePred P}
    {S : Finset A} {a : A} (h : a ∈ @Finset.filter A P d S) : a ∈ S ∧ P a :=
  (@Finset.mem_filter A P d S a).mp h

private theorem mem_filter_of_parts {A : Type*} {P : A → Prop} {d : DecidablePred P}
    {S : Finset A} {a : A} (h : a ∈ S ∧ P a) : a ∈ @Finset.filter A P d S :=
  (@Finset.mem_filter A P d S a).mpr h

def enlargedBox (U : ShortBox L) (τ : ℕ) (h : ∀ i, 2 * (U.width i + 2 * τ) < L) :
    ShortBox L where
  origin i := U.origin i - τ
  width i := U.width i + 2 * τ
  short := h

private theorem incident_inside_enlargedBox (U A : ShortBox L) (τ : ℕ)
    (h : ∀ i, 2 * (U.width i + 2 * τ) < L) (hw : ∀ i, A.width i ≤ τ)
    (v : Vertex L) (hvU : ∀ i, U.inside i (v i)) (hvA : ∀ i, A.inside i (v i)) :
    encloses (enlargedBox U τ h) A := by
  intro i x hx
  let t := (v i - A.origin i).val
  let a := (x - A.origin i).val
  let b := (v i - U.origin i).val
  have ht : t ≤ τ := (hvA i).trans (hw i)
  have ha : a ≤ τ := hx.trans (hw i)
  have hb : b ≤ U.width i := hvU i
  have he : x - (U.origin i - (τ : Fin L)) = ((τ - t + b + a : ℕ) : Fin L) := by
    simp only [Nat.cast_add, Arc.cast_diff ht, t, b, a, Fin.cast_val_eq_self]
    abel
  change (x - (U.origin i - (τ : Fin L))).val ≤ U.width i + 2 * τ
  rw [he, Fin.val_natCast]
  exact (Nat.mod_le _ _).trans (by omega)

private theorem enlargedBox_encloses (U : ShortBox L) (τ : ℕ)
    (h : ∀ i, 2 * (U.width i + 2 * τ) < L) : encloses (enlargedBox U τ h) U := by
  intro i x hx
  change (x - U.origin i).val ≤ U.width i at hx
  change (x - (U.origin i - (τ : Fin L))).val ≤ U.width i + 2 * τ
  rw [show x - (U.origin i - (τ : Fin L)) = (x - U.origin i) + (τ : Fin L) by abel,
    Fin.val_add, Fin.val_natCast]
  exact (Nat.mod_le _ _).trans (by have := Nat.mod_le τ L; omega)

omit [NeZero L] in
/-- Every boundary edge of the update lies in the same box as its faces. -/
theorem boundary_localized (U : ShortBox L) {p : FC L} (hp : p ∈ faceSpace U) :
    ∀ e ∈ (boundary₂ p).support, localized U e.shape := by
  intro e he
  have hb : boundary₂ p = ∑ f ∈ p.support, p f • boundaryFace f := by
    conv_lhs => rw [← expand_atoms p]
    simp [boundary₂, atom]
  have hs : ∃ f ∈ p.support, e ∈ (boundaryFace f).support := by
    by_contra hn
    apply (Finsupp.mem_support_iff.mp he)
    rw [hb, Finset.sum_apply']
    apply Finset.sum_eq_zero
    intro f hf
    have hzero : boundaryFace f e = 0 := Finsupp.notMem_support_iff.mp (fun h => hn ⟨f, hf, h⟩)
    simp [hzero]
  obtain ⟨f, hf, hb⟩ := hs
  apply (localized_iff_corners U _).mpr
  intro v hv
  exact (localized_iff_corners U _).mp (hp hf) v (boundary_corners f hb v hv)

set_option maxHeartbeats 600000 in
/-- Unchanged components have identical edge lists. Every other component
of either syndrome is supported in the same enlarged box. -/
theorem region_update_locality (s : EC L) (p : FC L) (U : ShortBox L) (hp : p ∈ faceSpace U)
    (τ : ℕ) (h : ∀ i, 2 * (U.width i + 2 * τ) < L) (hs : good s τ) :
    let B := enlargedBox U τ h
    let t := s + boundary₂ p
    hasShortComponents t ∧
      ∀ F : Finset (Edge (Fin L)) → FC L,
        (∀ C, covers B C → F C ∈ faceSpace B) →
        correction F s + p + correction F t ∈ faceSpace B := by
  let B := enlargedBox U τ h
  let t := s + boundary₂ p
  let D := (boundary₂ p).support
  let touch (e : Edge (Fin L)) := ∃ v, corner e.shape v ∧ ∀ i, U.inside i (v i)
  let P := affected meet s.support touch
  have diff (e : Edge (Fin L)) (hd : e ∉ D) : e ∈ s.support ↔ e ∈ t.support := by
    have hz := Finsupp.notMem_support_iff.mp hd
    simp [t, Finsupp.mem_support_iff, hz]
  have onD (e : Edge (Fin L)) (he : e ∈ D) : touch e := by
    let v : Vertex L := fun i => (e.shape i).1
    have hv : corner e.shape v := fun _ => Or.inl rfl
    exact ⟨v, hv, (localized_iff_corners U _).mp (boundary_localized U hp e he) v hv⟩
  have near (e : Edge (Fin L)) (he : e ∈ D) (w : Edge (Fin L)) (h : meet e w) : touch w := by
    obtain ⟨v, ve, vw⟩ := h
    exact ⟨v, vw, (localized_iff_corners U _).mp (boundary_localized U hp e he) v ve⟩
  have loc (e : Edge (Fin L)) (he : e ∈ s.support ∨ e ∈ t.support) (hm : P e) : localized B e.shape := by
    by_cases ho : e ∈ s.support
    · obtain ⟨a, ha, ⟨v, va, vu⟩, conn⟩ := (affected_old meet ho).mp hm
      let C := part meet s.support a
      obtain ⟨A, hw, hC⟩ := hs C (Finset.mem_image_of_mem _ ha)
      have hvA := (localized_iff_corners A _).mp (hC a (Finset.mem_filter.mpr ⟨ha, .refl _⟩)) v va
      have inc := incident_inside_enlargedBox U A τ h hw v vu hvA
      have eA := hC e (Finset.mem_filter.mpr ⟨ho, conn⟩)
      exact fun i => ⟨inc i _ (eA i).1, inc i _ (eA i).2⟩
    · have hd : e ∈ D := by
        by_contra hn
        exact ho ((diff e hn).mpr (he.resolve_left ho))
      have hl := boundary_localized U hp e hd
      have hb := enlargedBox_encloses U τ h
      exact fun i => ⟨hb i _ (hl i).1, hb i _ (hl i).2⟩
  have sym {x y : Edge (Fin L)} : meet x y → meet y x := fun ⟨v, hx, hy⟩ => ⟨v, hy, hx⟩
  refine ⟨?_, ?_⟩
  · intro C hc
    by_cases all : ∀ e ∈ C, P e
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨B, fun x hx => loc x (Or.inr (Finset.mem_filter.mp hx).1) (all x hx)⟩
    · have heq := unchanged_parts meet sym s.support t.support D touch diff onD near
      have heqC := congrArg (fun S : Finset (Finset (Edge (Fin L))) => C ∈ S) heq
      have hC := heqC.mpr (mem_filter_of_parts ⟨hc, all⟩)
      obtain ⟨A, _, hA⟩ := hs C (mem_filter_parts hC).1
      exact ⟨A, hA⟩
  · intro F hF
    have heq := cancel_unchanged meet sym s.support t.support D touch diff onD near F
    have sumloc (T : Finset (Finset (Edge (Fin L))))
        (inc : ∀ C ∈ T, ∀ e ∈ C, (e ∈ s.support ∨ e ∈ t.support) ∧ P e) :
        (∑ C ∈ T, F C) ∈ faceSpace B := by
      apply Submodule.sum_mem
      intro C hc
      exact hF _ (fun e he => loc e (inc C hc e he).1 (inc C hc e he).2)
    have hpB : p ∈ faceSpace B := by
      intro f hf i
      have hl := hp hf i
      have hb := enlargedBox_encloses U τ h
      exact ⟨hb i _ hl.1, hb i _ hl.2⟩
    change correction F s + p + correction F t ∈ faceSpace B
    rw [add_right_comm, correction, correction, heq]
    apply (faceSpace B).add_mem _ hpB
    apply (faceSpace B).add_mem <;> apply sumloc <;> intro C hc
    · obtain ⟨hC, active⟩ := mem_filter_parts hc
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hC
      exact fun e he => ⟨Or.inl (Finset.mem_filter.mp he).1, active e he⟩
    · obtain ⟨hC, active⟩ := mem_filter_parts hc
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hC
      exact fun e he => ⟨Or.inr (Finset.mem_filter.mp he).1, active e he⟩

theorem fillable_add_boundary {s : EC L} (hs : FillableSector s) {p : FC L}
    (hp : ∀ f ∈ p.support, legalFace f) : FillableSector (s + boundary₂ p) := by
  obtain ⟨c, hc, hbc⟩ := hs
  refine ⟨c + p, ?_, by rw [map_add, hbc]⟩
  intro f hf
  rcases Finset.mem_union.mp (Finsupp.support_add hf) with h | h
  · exact hc _ h
  · exact hp _ h

/-- The R1-B singleton-branch residue has an explicit local three-filling. -/
theorem local_region_residue (ord : LinearOrder (Face (Fin L))) (hL : 5 ≤ L)
    (s : EC L) (hfill : FillableSector s) (p : FC L) (hp : ∀ f ∈ p.support, legalFace f)
    (U : ShortBox L) (hU : p ∈ faceSpace U)
    (τ : ℕ) (h : ∀ i, 2 * (U.width i + 2 * τ) < L) (hs : good s τ) :
    let t := s + boundary₂ p
    let r := localCorrectionWith ord s + p + localCorrectionWith ord t
    hasShortComponents t ∧
      ∃ g ∈ localChains (enlargedBox U τ h).arc 3, d 4 g = recode faceKey r := by
  let := ord
  let t := s + boundary₂ p
  let B := enlargedBox U τ h
  obtain ⟨hshort, hloc⟩ := region_update_locality s p U hU τ h hs
  have candidates_of_short (b : EC L) (hb : FillableSector b) (hshort : hasShortComponents b) :
      ∀ C ∈ allParts meet b.support, (candidates C).Nonempty := by
    obtain ⟨hv, hz⟩ := fillable_sector_geometry hb
    intro C hc
    obtain ⟨A, hA⟩ := hshort C hc
    exact component_candidates hL hv hz C hc hA
  have hpre := candidates_of_short s hfill (good_hasShortComponents s τ hs)
  have hpost := candidates_of_short t (fillable_add_boundary hfill hp) hshort
  let r := localCorrection s + p + localCorrection t
  have hr : r ∈ faceSpace B := hloc localFill (fun C => localFill_inside C B)
  have hlegal (b : EC L) (hb : ∀ C ∈ allParts meet b.support, (candidates C).Nonempty) :
      ∀ f ∈ (localCorrection b).support, legalFace f := by
    let F : Submodule (ZMod 2) (FC L) := Finsupp.supported _ _ {q | legalFace q}
    have hF : localCorrection b ∈ F := by
      apply Submodule.sum_mem
      exact fun C hC {_} hf => (localFill_spec (hb C hC)).1.1.1 _ hf
    exact fun _ hf => hF hf
  have hv : ∀ f ∈ r.support, legalFace f := by
    intro f hf
    rcases Finset.mem_union.mp (Finsupp.support_add hf) with hf | hf
    · rcases Finset.mem_union.mp (Finsupp.support_add hf) with hf | hf
      · exact hlegal s hpre f hf
      · exact hp f hf
    · exact hlegal t hpost f hf
  have hz : d 4 (recode faceKey r) = 0 := by
    rw [d_faces r hv]
    have hb : boundary₂ r = 0 := by
      change boundary₂ (localCorrection s + p + localCorrection t) = 0
      rw [map_add, map_add, correction_boundary hpre, correction_boundary hpost]
      exact ZModModule.add_self t
    rw [hb, map_zero]
  have hrl : recode faceKey r ∈ localChains B.arc 2 := by
    intro w hw
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    simpa [faceKey, f.ordered.ne] using
      word_local hL B {f.first, f.second} f.shape (by simpa [legalFace] using hv f hf) (hr hf)
  obtain ⟨hg, hbg⟩ := box_exact B.arc (by decide : 0 < 2) _ hrl hz
  exact ⟨hshort, _, hg, hbg⟩

end
end PaperA.RegionUpdate
-/
-- P1 END PaperA.RegionUpdateGeometry
